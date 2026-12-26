#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798243200
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp"/{bib,final}
cp Chemical_Polytope_VarEUS.tex refs.bib "$tmp/bib/"
if ! (cd "$tmp/bib" && tectonic "$@" --keep-intermediates --reruns 1 Chemical_Polytope_VarEUS.tex) >"$tmp/pass1" 2>&1; then
    cat "$tmp/pass1"
    exit 1
fi
test -s "$tmp/bib/Chemical_Polytope_VarEUS.bbl"
cp "$tmp/bib/Chemical_Polytope_VarEUS.bbl" "$tmp/final/References.tex"
sed 's/\\bibliographystyle{plain}\\bibliography{refs}/\\input{References}/' Chemical_Polytope_VarEUS.tex >"$tmp/final/Chemical_Polytope_VarEUS.tex"
(cd "$tmp/final" && tectonic "$@" --keep-intermediates --keep-logs Chemical_Polytope_VarEUS.tex)
test -s "$tmp/final/Chemical_Polytope_VarEUS.log"
if grep -Ei 'Overfull|Underfull|Warning:|undefined references|undefined citations|^!' "$tmp/final/Chemical_Polytope_VarEUS.log"; then
    echo "Unresolved typesetting warning" >&2
    exit 1
fi
cp "$tmp/final/Chemical_Polytope_VarEUS.pdf" .
echo "PDF rebuilt, no final TeX warnings or overfull boxes."
