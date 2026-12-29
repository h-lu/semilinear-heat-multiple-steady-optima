#!/bin/sh
set -eu
cd "$(dirname "$0")"
root=$(pwd)
mkdir -p "$root/.build"
export TZ=UTC LC_ALL=C.UTF-8 SOURCE_DATE_EPOCH=1798563660 FORCE_SOURCE_DATE=1
cd .
for pass in 1 2 3; do
 pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error -output-directory="$root/.build" main.tex > "$root/.build/pass-$pass.txt"
done
cmp "$root/.build/main.pdf" "$root/Turnpike.pdf"
echo "Rebuilt PDF matches."
