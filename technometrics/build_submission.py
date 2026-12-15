#!/usr/bin/env python3
"""Build the Technometrics review PDFs, LaTeX sources, and figure replication ZIP."""

from pathlib import Path
from fractions import Fraction
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUTPUT = ROOT / "output" / "technometrics"
FIGURES = ("peak_information", "calibration_power", "design_limits")
RELEASE = "v1.4.1"
IDENTIFYING = re.compile(r"socodato|FCAA-D-|moment-margin", re.I)


def latex(markdown):
    return subprocess.run(
        ["pandoc", "-f", "markdown-implicit_figures", "-t", "latex", "--wrap=none", "--natbib"],
        input=markdown, text=True, capture_output=True, check=True,
    ).stdout


def references():
    return r"\bibliographystyle{apalike}" + "\n" + r"\bibliography{bibliography}"


def main_body(source):
    metadata, body = source.split("## 1. Introduction", 1)
    title, front = metadata.split("\n\n## Abstract\n\n", 1)
    abstract, keywords = front.strip().split("\n\n**Keywords:** ", 1)
    words = re.findall(r"\b[\w]+(?:[.–-][\w]+)*\b", abstract)
    keyword_list = keywords.rstrip(".").split(", ")
    if len(words) > 200 or not 3 <= len(keyword_list) <= 6:
        raise ValueError(f"Front matter has {len(words)} abstract words and {len(keyword_list)} keywords")
    title = title.removeprefix("# ")
    if set(re.findall(r"[a-z]+", title.lower())) & set(re.findall(r"[a-z]+", keywords.lower())):
        raise ValueError("A keyword repeats wording in the title")
    body = "## 1. Introduction" + body
    body = body.split("\n## References\n", 1)[0]
    # Markdown previews use PNG from the repository. LaTeX embeds the vector PDFs from the ZIP.
    floats = re.compile(r"^!\[[^\n]*\]\(\.\./(figures/[a-z_]+)\.png\)\n\n\*Figure (\d+)\. (.+)\*$", re.M)

    def format_float(match):
        caption = latex("CaptionText " + match[3]).strip().removeprefix("CaptionText ")
        return (r"\begin{figure}[H]" + "\n" + r"\centering" + "\n"
                + rf"\includegraphics[width=\linewidth]{{{match[1]}.pdf}}" + "\n"
                + rf"\caption{{{caption}}}" + "\n" + r"\end{figure}")

    def float_block(match):
        return "\n\n```{=latex}\n" + format_float(match) + "\n```\n"

    body, count = floats.subn(float_block, body)
    if count != len(FIGURES):
        raise ValueError("Expected three embedded manuscript figures")
    body = re.sub(r"^## (\d+)\. (.+)$", r"# \2", body, flags=re.M)
    body = re.sub(r"^### \d+\.\d+ (.+)$", r"## \1", body, flags=re.M)
    body = re.sub(r"^## (Supplementary Material|Data Availability Statement|Code Availability)$",
                  lambda m: "\n```{=latex}\n" + rf"\section*{{{m[1]}}}" + "\n```\n", body, flags=re.M)
    front = (r"\begin{abstract}" + "\n" + latex(abstract) + r"\end{abstract}" + "\n"
             + r"\noindent\textit{Keywords:} " + latex(keywords)
             + r"\newpage" + "\n" + r"\spacingset{1.8}" + "\n")
    print(f"Abstract: {len(words)} words. Keywords: {len(keyword_list)}.")
    return title, front + latex(body.lstrip()) + "\n" + references()


def supplement_body(source):
    title, body = source.split("\n\n", 1)
    body = body.split("\n## References\n", 1)[0]
    body = re.sub(r"^##(#+)? (.+)$", lambda m:
                  "\n```{=latex}\n" + (r"\subsection*" if m[1] else r"\section*")
                  + "{" + m[2] + "}\n```\n", body, flags=re.M)
    return title.removeprefix("# "), r"\spacingset{1.8}" + "\n" + latex(body) + "\n" + references()


def manuscript_document(title, body, identified=False):
    # ASA/ASQ Technometrics submission template conventions. The body
    # uses the template's 1.8 baseline multiplier for a 12-point article.
    safe_title = latex(title).strip()
    author_input = r"\input{author-details}" if identified else ""
    author_block = (
        r"\begin{center}\CalipseAuthors\\\CalipseAffiliations\\\CalipseCorrespondence\end{center}"
        if identified else ""
    )
    if identified:
        statements = r"""
\section*{Acknowledgments}
\CalipseAcknowledgments

\section*{Funding}
\CalipseFunding

\section*{Disclosure Statement}
\CalipseDisclosure

\section*{Declaration of Generative AI Use}
\CalipseAIStatement
"""
        body = body.replace(r"\section*{Supplementary Material}",
                            statements + "\n" + r"\section*{Supplementary Material}", 1)
    return rf"""\documentclass[12pt,letterpaper]{{article}}
\usepackage[margin=0.75in]{{geometry}}
\usepackage{{amsmath,amssymb,graphicx,natbib,float}}
\usepackage[hidelinks]{{hyperref}}
{author_input}
\hypersetup{{pdftitle={{{safe_title}}},pdfauthor={{}}}}
\providecommand{{\tightlist}}{{\setlength{{\itemsep}}{{0pt}}\setlength{{\parskip}}{{0pt}}}}
\newcommand{{\spacingset}}[1]{{\renewcommand{{\baselinestretch}}{{#1}}\small\normalsize}}
\setcounter{{secnumdepth}}{{2}}
\setlength{{\emergencystretch}}{{1em}}
\begin{{document}}
\spacingset{{1}}
\begin{{center}}\Large\bfseries {safe_title}\end{{center}}
{author_block}
{body}
\end{{document}}
"""


def zip_files(destination, root, paths):
    with zipfile.ZipFile(destination, "w", compression=zipfile.ZIP_DEFLATED) as archive:
        for path in sorted(paths):
            archive.write(root / path, arcname=str(path))


def build_replication(work):
    rep = work / "replication"
    rep.mkdir()
    scripts = ["plot_" + figure + ".py" for figure in FIGURES]
    for script in scripts:
        content = (ROOT / script).read_text()
        content = content.replace("from certify_calibration import", "from figure_constants import")
        content = content.replace("from certify_family import step_box", "from reference_trace import step_box")
        (rep / script).write_text(content)
    (rep / "figure_constants.py").write_text(
        'from fractions import Fraction\nfrom pathlib import Path\n\n'
        'HERE = Path(__file__).resolve().parent\nALPHA = Fraction("0.05")\n'
    )
    sys.path.insert(0, str(ROOT))
    from certify_family import step_box

    four_moments = json.loads((ROOT / "fcaa_four_moment_intervals.json").read_text())
    (rep / "four_moment_intervals.json").write_text(json.dumps(
        {"moment_intervals": four_moments["moment_intervals"]}, indent=2
    ) + "\n")
    calibration_code = (ROOT / "certify_calibration.py").read_text()
    (rep / "certify_calibration.py").write_text(
        calibration_code.replace("fcaa_four_moment_intervals.json", "four_moment_intervals.json")
    )
    shutil.copyfile(HERE / "verify_reference.py", rep / "verify_reference.py")
    intervals = [[str(low), str(high)] for low, high in step_box(Fraction(1), count=5)]
    (rep / "reference_intervals.json").write_text(json.dumps(intervals, indent=2) + "\n")
    (rep / "reference_trace.py").write_text(
        'from fractions import Fraction\nimport json\nfrom pathlib import Path\n\n'
        'def step_box(scale, count=4):\n'
        '    if scale != 1:\n'
        '        raise ValueError("The reference figure uses a step scale of one.")\n'
        '    data = json.loads(Path(__file__).with_name("reference_intervals.json").read_text())\n'
        '    return [(Fraction(low), Fraction(high)) for low, high in data[:count]]\n'
    )
    for name in ("family_certificate.json", "five_reading_certificate.json", "precision_budget_certificate.json"):
        data = json.loads((ROOT / name).read_text())
        data = {key: value for key, value in data.items() if not key.startswith("parent_")}
        (rep / name).write_text(json.dumps(data, indent=2) + "\n")
    (rep / "README.txt").write_text(
        "Figure replication for Calibration in Peak-Normalized Spectral Exclusion\n\n"
        "The inputs are analytic. No experimental data were collected.\n"
        "Use Python 3.10 or later and Matplotlib (3.10.8 was used for the supplied figures).\n"
        "Run these commands from the extracted archive:\n\n"
        "python3 -B verify_reference.py\n"
        "python3 -B plot_peak_information.py\n"
        "python3 -B plot_calibration_power.py\n"
        "python3 -B plot_design_limits.py\n\n"
        "The verifier reports the conservative fixed cutoff, the observed-box cutoff\n"
        "and the cutoff attaining the optimum under uniform errors. It checks the three\n"
        "Hankel minor bounds for the five-reading separation in Section S1.3\n"
        "from the supplied rational reading enclosures. The plots use the supplied\n"
        "certificates. Figure 2 and Figure 3 certificate derivations are in the supplement.\n"
        "The figures directory receives the regenerated PDF and PNG files.\n"

    )
    paths = [file.relative_to(rep) for file in rep.iterdir()]
    for path in paths:
        if IDENTIFYING.search((rep / path).read_text()):
            raise ValueError(f"Identifying provenance in {path}")
    plot_environment = {**os.environ, "MPLCONFIGDIR": str(work / "matplotlib")}
    subprocess.run([sys.executable, "-B", "verify_reference.py"], cwd=rep, check=True)
    for script in scripts:
        subprocess.run([sys.executable, "-B", script], cwd=rep, env=plot_environment, check=True)
    for figure in FIGURES:
        for suffix in ("pdf", "png"):
            relative = Path("figures") / f"{figure}.{suffix}"
            if (rep / relative).read_bytes() != (ROOT / relative).read_bytes():
                raise ValueError(f"Anonymous replication differs from {relative}")
    zip_files(work / "calipse-replication-anonymous.zip", rep, paths)


def main():
    subprocess.run([sys.executable, str(ROOT / "check_callout_order.py"), str(HERE / "manuscript.md")], check=True)
    OUTPUT.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="calipse-technometrics-build-") as directory:
        work = Path(directory)
        (work / "figures").mkdir()
        for name in ("bibliography.bib",):
            shutil.copyfile(HERE / name, work / name)
        for figure in FIGURES:
            path = Path("figures") / f"{figure}.pdf"
            figure_info = subprocess.check_output(["pdfinfo", str(ROOT / path)], text=True)
            if IDENTIFYING.search(figure_info):
                raise ValueError(f"Identifying metadata in {path}")
            shutil.copyfile(ROOT / path, work / path)
        manuscript_md = (HERE / "manuscript.md").read_text()
        supplement_md = (HERE / "supplement.md").read_text()
        toc = list(dict.fromkeys(re.findall(r"^#{2,3} (S\d+(?:\.\d+)?)\b", supplement_md, re.M)))
        calls = list(dict.fromkeys(re.findall(r"\bS\d+(?:\.\d+)?\b", manuscript_md)))
        if calls != toc:
            raise ValueError(f"Supplement first use {calls} differs from display order {toc}")
        for stem, parser, source in (
            ("calipse-manuscript-anonymous", main_body, manuscript_md),
            ("calipse-supplement-anonymous", supplement_body, supplement_md),
        ):
            title, body = parser(source)
            tex = manuscript_document(title, body)
            if IDENTIFYING.search(tex):
                raise ValueError(f"Identifying text in {stem}")
            (work / f"{stem}.tex").write_text(tex)
            if stem == "calipse-manuscript-anonymous":
                identified_title, identified_body = title, body
            subprocess.run(
                ["latexmk", "-xelatex", "-interaction=nonstopmode", "-halt-on-error", f"{stem}.tex"],
                cwd=work, check=True,
            )
            log = (work / f"{stem}.log").read_text()
            for warning in ("Overfull", "Missing character:", "undefined citations", "undefined references"):
                if warning in log:
                    raise ValueError(f"{stem} final LaTeX pass reported {warning}")
            if stem.endswith("manuscript-anonymous"):
                info = subprocess.check_output(["pdfinfo", str(work / f"{stem}.pdf")], text=True)
                pages = int(re.search(r"^Pages:\s+(\d+)", info, re.M)[1])
                if pages > 25:
                    raise ValueError(f"Manuscript exceeds soft journal length target: {pages} pages")
                print(f"Main manuscript: {pages} US Letter pages.")
            text = subprocess.check_output(["pdftotext", str(work / f"{stem}.pdf"), "-"], text=True)
            if IDENTIFYING.search(text):
                raise ValueError(f"Identifying text in rendered {stem}")
        build_replication(work)
        zip_files(work / "calipse-latex-anonymous.zip", work,
                  [Path("calipse-manuscript-anonymous.tex"), Path("calipse-supplement-anonymous.tex"),
                   Path("calipse-manuscript-anonymous.bbl"), Path("calipse-supplement-anonymous.bbl"),
                   Path("bibliography.bib"),
                   *(Path("figures") / f"{figure}.pdf" for figure in FIGURES)])
        files = sorted(work.glob("*-anonymous.pdf")) + sorted(work.glob("*-anonymous.zip"))
        for file in files:
            shutil.copyfile(file, OUTPUT / file.name)
        sums = "\n".join(f"{hashlib.sha256(file.read_bytes()).hexdigest()}  {file.name}" for file in files)
        (OUTPUT / "SHA256SUMS").write_text(sums + "\n")
        # Existing reading links must always open the same paper as the review ZIP.
        reading = ROOT / "output" / "pdf" / "calipse-manuscript.pdf"
        reading.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(OUTPUT / "calipse-manuscript-anonymous.pdf", reading)


if __name__ == "__main__":
    main()
