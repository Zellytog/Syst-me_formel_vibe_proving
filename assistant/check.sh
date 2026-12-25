#!/bin/sh
# Vérification de bout en bout de la preuve de concept, depuis ce dossier,
# après `make` à la racine du dépôt (theories/ compilé) :
#   1. vérification du corpus par sfc (noyau extrait) ;
#   2. génération Rocq du corpus, compilation, et un rejet ;
#   3. tests du front-end (dune test, dont la fraîcheur du corpus généré).
set -e
cd "$(dirname "$0")"
dune build
./_build/default/bin/sfc.exe corpus | tail -n 1
./corpus/rocq/build.sh
dune test --force 2>&1 | tail -n 1
