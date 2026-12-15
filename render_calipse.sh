#!/bin/sh
# Render the private working manuscript with the vector figure files.
set -eu
cd "$(dirname "$0")"
python3 -B check_callout_order.py
calipse_render_tmp=$(mktemp -d)
trap 'rm -rf "$calipse_render_tmp"' EXIT HUP INT TERM
sed 's@figures/\([a-z_]*\)\.png@figures/\1.pdf@g' \
    05_CALIPSE_FCAA_FAMILY.md > "$calipse_render_tmp/manuscript.md"
mkdir -p output/pdf
pandoc "$calipse_render_tmp/manuscript.md" \
    --from=markdown-implicit_figures --resource-path=. --pdf-engine=xelatex \
    -V geometry:margin=1in -V fontsize=10pt \
    -V colorlinks=true -V urlcolor=NavyBlue \
    -o output/pdf/calipse-working-manuscript.pdf
