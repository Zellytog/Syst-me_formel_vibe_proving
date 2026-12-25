# L'assistant de preuve (preuve de concept)

Feuille de route : document `claude/assistant-roadmap.md` du projet. Le
noyau est en Rocq (`theories/Assistant/`) ; ce dossier contient tout le
reste.

| Dossier | Contenu |
|---|---|
| `doc/grammaire.md` | grammaire des fichiers `.sig`, `.theory`, `.formal` |
| `corpus/` | le corpus d'acceptation (HA et PA à l'ordre (2,1)) |
| `extracted/` | le noyau extrait de `theories/Assistant/Extract.v` (bibliothèque `sfkernel`, ne pas modifier à la main) |
| `front/` | le front-end (bibliothèque `sffront`) : lexique, grammaire menhir (`parser.mly`), élaboration, projet |
| `bin/` | l'exécutable `sfc` |
| `tests/` | tests du front-end (corpus accepté, fichiers fautifs refusés) |
| `bench/` | mesures du noyau extrait et de `vm_compute` (phase 4) |

## Utilisation

Depuis ce dossier, avec OCaml ≥ 4.14, dune ≥ 3 et menhir (paquet opam
`menhir`, ou paquet de la distribution ; seul l'exécutable sert, le code
généré n'a pas besoin de bibliothèque) ; le noyau extrait est versionné :
il n'est pas nécessaire de recompiler Rocq.

```sh
dune build                      # tout compiler
dune exec sfc -- corpus         # vérifier le corpus
dune test                       # les tests du front-end
./bench/run.sh quick            # les mesures, petites tailles
```

`sfc FICHIERS-OU-DOSSIERS…` charge les fichiers, résout les dépendances
(`extends`, `on`, `uses`), élabore chaque déclaration vers les tables du
noyau, et affiche pour chaque définition, axiome, règle et énoncé de
théorème son **ordre minimal**. Les erreurs sont localisées
(`fichier:ligne:colonne`).

## Le front-end (phase 5)

- **`parser.mly` : la grammaire** (menhir, sans conflit), qui fait
  référence ; `lexer.ml` : le lexique, écrit à la main (commentaires
  imbriqués, distinction `c(x)` / `f (x)`) ; `parse.ml` : le branchement des
  deux ; `ast.ml` : la syntaxe abstraite ; `pp.ml` : l'affichage.
- `sorts.ml` : sortes avec paramètres de gabarit et inconnues, unification,
  grades et ordres (comme `Free.v`).
- `elab.ml` : résolution des noms, inférence des sortes (paramètres de sorte
  des symboles omis), désucrage (`~`, `<->`, lieurs multiples) vers les
  termes bruts du noyau (indices de de Bruijn), η-expansion des paramètres
  dans les règles δ, contrôle de l'ordre de la théorie (existence des
  sortes, quantifiabilité, gardes) et ordre minimal.
- `project.ml` : chargement, graphe des fichiers, tri des définitions et
  des théorèmes d'un fichier selon leurs dépendances (D9), héritage
  (`extends`, `uses`), tables complètes du noyau, et **confrontation avec le
  noyau extrait** : chaque énoncé, règle et définition sans paramètre de
  sorte est aussi élaboré par le noyau (`kform_ok`, `krule_ok`, `kconv_ok`),
  et un désaccord est une erreur interne.

Les preuves sont analysées mais pas encore élaborées : c'est la phase 6.
