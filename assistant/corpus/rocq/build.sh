#!/bin/sh
# Phase 7 : régénère les fichiers Rocq du corpus et les compile, avec les
# temps de compilation. À lancer après `make` à la racine du dépôt (les
# fichiers générés importent SF.Assistant).
set -e
cd "$(dirname "$0")/../.."
dune build
./_build/default/bin/sfc.exe rocq -o corpus/rocq --sf ../../../theories corpus
cd corpus/rocq
total=0
for f in $(grep '\.v$' _CoqProject); do
  s=$(date +%s%N)
  rocq compile -Q ../../../theories SF -Q . SFGen "$f" 2>&1 | grep -v "Running as root" || true
  e=$(date +%s%N)
  ms=$(( (e - s) / 1000000 ))
  total=$((total + ms))
  printf '%-24s %6d ms  (%d lignes)\n' "$f" "$ms" "$(wc -l < "$f")"
done
printf '%-24s %6d ms\n' total "$total"
