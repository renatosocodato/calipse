#!/bin/sh
# Render the private manuscript with vector figures and keep captions with their plots.
set -eu
cd "$(dirname "$0")"
python3 -B check_callout_order.py
calipse_render_tmp=$(mktemp -d)
trap 'rm -rf "$calipse_render_tmp"' EXIT HUP INT TERM
python3 -B - "$calipse_render_tmp/manuscript.md" <<'PY'
from pathlib import Path
import re
import sys

text = Path("05_CALIPSE_FCAA_FAMILY.md").read_text()
group = re.compile(r"(^!\[[^\n]+\]\(figures/[a-z_]+)\.png(\)\{width=100%\})\n\n(^\*Figure \d+\.[^\n]+)", re.M)
def vector_group(match):
    image = match[1] + ".pdf" + match[2]
    if "calibration_power.pdf" in image:
        image = image.replace("100%", "92%")
    return ("~~~{=latex}\n\\noindent\\begin{minipage}{\\linewidth}\n~~~\n\n"
            + image + "\n\n" + match[3] + "\n\n"
            "~~~{=latex}\n\\end{minipage}\\par\\medskip\n~~~")
result, figures = group.subn(vector_group, text)
assert figures == len(re.findall(r"^\*Figure \d+\.", text, re.M))
Path(sys.argv[1]).write_text(result)
PY
mkdir -p output/pdf
pandoc "$calipse_render_tmp/manuscript.md" \
    --from=markdown-implicit_figures --resource-path=. --pdf-engine=xelatex \
    -V geometry:margin=1in -V geometry:top=0.9in -V geometry:bottom=0.9in -V fontsize=10pt \
    -V colorlinks=true -V urlcolor=NavyBlue \
    -o output/pdf/calipse-manuscript.pdf
