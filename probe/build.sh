#!/usr/bin/env bash
# Build the note from any directory, keeping intermediate files local.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out="$here/.build"
mkdir -p "$out"
export TMPDIR="$out" TEMP="$out" TMP="$out"
export SOURCE_DATE_EPOCH=1798502400 FORCE_SOURCE_DATE=1
cd "$out"
for pass in 1 2; do
  xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -jobname=fixed ../fixed.tex > "pass$pass.log" || {
    tail -n 26 "pass$pass.log"
    exit 1
  }
done
if grep -E 'Overfull|Missing character|undefined references|Warning:' pass2.log; then
  exit 1
fi
# XeLaTeX reports missing references, but silently accepts uncited entries.
awk -F '[{}]' '
  /^\\citation\{/ {
    n = split($2, keys, ",")
    for (i = 1; i <= n; ++i) cited[keys[i]] = 1
  }
  /^\\bibcite\{/ { entries[$2] = 1 }
  END {
    for (key in entries) if (!(key in cited)) {
      print "Uncited bibliography entry", key
      missing = 1
    }
    exit missing
  }
' fixed.aux
test "$(pdfinfo fixed.pdf | awk '/^Pages/ {print $2}')" = 3
pdftotext fixed.pdf text.txt
test "$(grep -Fxc 'Lean 4.35.0' text.txt)" = 3
pdfinfo -dests fixed.pdf > destinations.txt
pdfinfo -url fixed.pdf > links.txt
# The theorem boxes and the page references have separate destinations.
for n in {1..3}; do grep -Fq "\"page.$n\"" destinations.txt; done
for n in {1..3}; do grep -Fq "\"thm.$n\"" destinations.txt; done
grep -Fq 'https://orcid.org/0000-0002-6106-2673' links.txt
grep -Fq 'https://github.com/rgbeast/TensorWightman/tree/29dc10e95a256338594ace80c7468d945cf5fea1' links.txt
cp fixed.pdf "$here/fixed.pdf"
