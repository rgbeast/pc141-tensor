#!/bin/sh
# Run from anywhere in a checkout with XeLaTeX and Python 3 available.
set -eu
cd "$(dirname "$0")/.."
mkdir -p .work/paper
cd .work/paper
export TMPDIR="$PWD" TEMP="$PWD" TMP="$PWD" TEXMFOUTPUT="$PWD"
export TEXMFVAR="$PWD/texmf-var" TEXINPUTS="../../paper:"
export PYTHONDONTWRITEBYTECODE=1 SOURCE_DATE_EPOCH=1798502400 FORCE_SOURCE_DATE=1 TZ=UTC
python3 -B ../../paper/links.py
python3 -B ../../paper/shear_table.py
for n in 1 2 3; do
    if ! xelatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode \
            -jobname=paper ../../paper/main.tex > "run$n.txt"; then
        tail -45 "run$n.txt" >&2
        exit 1
    fi
done
if grep -Ei 'undefined|multiply defined|overfull|underfull|missing character|warning|rerun to get' run3.txt; then
    echo "Review the final XeLaTeX diagnostics in .work/paper/run3.txt" >&2
    exit 1
fi
cp paper.pdf ../../paper.pdf
printf 'Built paper.pdf with %s links to Lean declarations.\n' "$(wc -l < destinations.tex)"
