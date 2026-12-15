"""Package an allowlist of CALIPSE science files for private review or later release."""
from hashlib import sha256
from pathlib import Path
import json
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "output" / "figshare"
OUT.mkdir(exist_ok=True, parents=True)


def build(review):
    data = {}

    def add(src, dst=None):
        data[dst or src] = (ROOT / src).read_bytes()

    add("figshare/README_review.md", "README.md")
    add("figshare/reproduce.py", "reproduce.py")
    for pattern in ("certify_*.py", "plot_*.py", "*_certificate.json",
                    "lean/*.lean", "lean/tests/*.lean", "lean/verify*.sh"):
        for path in ROOT.glob(pattern):
            add(path.relative_to(ROOT).as_posix())
    for name in ("calibration_curve_readouts.json", "verify_calibration_readouts.py",
                 "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json",
                 "lean/LICENSE"):
        add(name)
    add("fcaa_source/LICENSE", "intervals/LICENSE")
    add("fcaa_source/moment_intervals.py", "intervals/moment_intervals.py")
    add("revisao_technometrics/adversaria/enunciados.txt", "lean/statements.txt")
    add("revisao_lean/alinhamento/verify_figure_bounds.py", "verify_figure_bounds.py")
    add("technometrics/verify_reference.py", "verify_reference.py")
    src = json.loads((ROOT / "fcaa_four_moment_intervals.json").read_text())
    data["four_moment_intervals.json"] = (json.dumps({"moment_intervals": src["moment_intervals"]}, indent=2)+"\n").encode()
    for name, raw in list(data.items()):
        s = raw.decode()
        if name.endswith(".py"):
            s = s.replace("fcaa_source.", "intervals.").replace("fcaa_four_", "four_")
            s = s.replace("FCAA ", "").replace("resolve().parents[2]", "resolve().parent")
            if name == "verify_reference.py":
                s = s[:s.index("from pathlib")] + "from certify_family import step_box\n" + s[s.index("from certify_calibration"):]
        if name == "lean/verify_statements.sh":
            s = s.replace("../revisao_technometrics/adversaria/enunciados.txt", "statements.txt")
        if review:
            if name.endswith("/LICENSE"):
                s = s.replace("Renato Socodato", "[author withheld for double-anonymous review]")
            if name in ("certify_family.py", "family_certificate.json"):
                s = "".join(line for line in s.splitlines(keepends=True) if '"parent_source_commit"' not in line)
            if re.search(r"socodato|renato|6ae39f50|moment.margin|fcaa-d-|/users/|@ibmc|@gmail|/private/tmp|what-is-lost", s, re.I):
                raise ValueError(name)
        data[name] = s.encode()
    if review:
        data["README.md"] += b"\nPrivate peer-review copy. Author attribution is masked in this copy only. Retain the original copyright notices in the public release.\n"
    data["SHA256SUMS"] = "".join(f"{sha256(data[n]).hexdigest()}  {n}\n" for n in sorted(data)).encode()
    name = "CALIPSE_review.zip" if review else "CALIPSE_attributed.zip"
    with ZipFile(OUT / name, "w") as archive:
        for path in sorted(data):
            archive.writestr(ZipInfo("CALIPSE/" + path), data[path], compress_type=ZIP_DEFLATED)
    print(name, len(data), sha256((OUT / name).read_bytes()).hexdigest())


if __name__ == "__main__":
    build(False)
