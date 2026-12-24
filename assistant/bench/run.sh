#!/bin/sh
# Mesures de la phase 4, à lancer depuis la racine du dépôt après `make` :
#   1. le vérificateur extrait (OCaml natif), corpus et familles de Bench.v ;
#   2. vm_compute dans Rocq sur les mêmes familles (quelques minutes).
# `run.sh quick` ne mesure que la plus petite taille de chaque famille en OCaml.
set -e
cd "$(dirname "$0")/.."
dune build
./_build/default/bench/bench.exe "$@"
[ "$1" = quick ] && exit 0
cd ..
echo "vm_compute (temps de vm_compute, puis de Qed qui revérifie) :"
rocq compile -R theories SF assistant/bench/rocq_bench.v 2>&1 | grep -v "Running as root"
