# L'assistant de preuve (preuve de concept)

Feuille de route : document `claude/assistant-roadmap.md` du projet. Le
noyau est en Rocq (`theories/Assistant/`) ; ce dossier contient tout le
reste.

| Dossier | Contenu |
|---|---|
| `doc/grammaire.md` | grammaire des fichiers `.sig`, `.theory`, `.formal` |
| `corpus/` | le corpus d'acceptation (HA et PA à l'ordre (2,1)) ; `corpus/rocq/` : les fichiers Rocq générés à partir du corpus, et `build.sh` qui les régénère et les compile |
| `extracted/` | le noyau extrait de `theories/Assistant/Extract.v` (bibliothèque `sfkernel`, ne pas modifier à la main) |
| `front/` | le front-end (bibliothèque `sffront`) : lexique, grammaire menhir (`parser.mly`), élaboration des énoncés et des preuves, projet |
| `bin/` | l'exécutable `sfc` |
| `tests/` | tests du front-end (corpus accepté, fichiers et preuves fautifs refusés) |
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
dune exec sfc -- rocq -o DOSSIER --sf THEORIES corpus   # générer les fichiers Rocq
./corpus/rocq/build.sh          # régénérer et compiler le corpus en Rocq
```

`sfc FICHIERS-OU-DOSSIERS…` charge les fichiers, résout les dépendances
(`extends`, `on`, `uses`), élabore chaque déclaration vers les tables du
noyau, **élabore et fait vérifier par le noyau extrait chaque preuve**, et
affiche pour chaque définition, axiome, règle et théorème son **ordre
minimal** (pour un théorème : énoncé et preuve), et la taille de chaque
preuve. Les erreurs sont localisées (`fichier:ligne:colonne`).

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

## Les preuves (phase 6)

- `proof.ml` : élaboration des termes de preuve vers les preuves du noyau
  (`rproof`). Termes internes à arguments annotés par leur nombre de
  lieurs, **substitution héréditaire**, inconnues de terme (instances
  omises ou `_`) et **unification du premier ordre étendue aux motifs**
  (conclusion contre but, puis prémisses contre les sous-preuves qui se
  lisent sans but) ; **recherche des certificats de conversion** par
  normalisation des deux côtés (β, δ, conversions de la `sig`, la plus
  interne d'abord), y compris pour une conversion implicite ; ordre minimal
  de la preuve ; messages localisés (formes normales en cas d'échec).
- `project.ml` : chaque théorème devient une règle dérivée du noyau
  (`dtemplate`) ; sans paramètre de sorte, il est vérifié par le noyau
  extrait (`entry_ok`) puis utilisé sans revérification (`dchecked`) ;
  paramétré par des sortes, il est revérifié par le noyau à chaque instance
  (`dlazy`) ; la table de chaque fichier `formal` est validée (`valid_b`).
  Les théorèmes des fichiers `uses` sont revalidés dans la théorie du
  fichier qui les utilise.

Détails et exemples : `doc/grammaire.md`, § « Termes de preuve ». Les tests
(`dune test`) couvrent l'inférence, la conversion implicite, la logique
classique, les théorèmes paramétrés, l'ordre minimal venu de la preuve,
une quinzaine d'erreurs de preuve, et le refus par le noyau d'une preuve
altérée.

## La génération Rocq (phase 7)

`sfc rocq -o DOSSIER --sf THEORIES FICHIERS…` écrit un fichier `.v` par
fichier source (`sig_Arith.v`, `theory_HA.v`, `formal_ArithBase.v`…) et un
`_CoqProject` (`-Q THEORIES SF -Q . SFGen`, `THEORIES` étant relatif au
dossier de sortie) ; on compile par `rocq makefile -f _CoqProject -o
Makefile && make`, après avoir compilé `theories/` (`make` à la racine).

- **sig** : un `sdecl` par symbole, un `ctemplate` par conversion
  (`Arith__s_zero`, `Arith__c_rec_zero`), puis les tables complètes
  (`Arith__table`, `Arith__convs`), signatures étendues comprises.
- **theory** : l'ordre (`HA__n`, `HA__p`, `HA__hO`), un symbole et sa δ
  par définition, un `rtemplate` par axiome ou règle, les trois tables du
  noyau (`HA__table`, `HA__convs` avec le prélude β, `HA__rules` avec le
  prélude logique) et `HA__provable`.
- **formal** : ses définitions, les tables étendues, un `dtemplate` par
  théorème (`ArithBase__t_zero_add`, avec la preuve élaborée par le
  front-end), la table des règles dérivées (`ArithBase__derived`, théorèmes
  des fichiers `uses` compris), **sa validité** (`ArithBase__valid`, par
  `valid_b_valid` et `vm_compute` : chaque théorème sans paramètre de sorte
  y est vérifié une fois), puis un `Theorem` par théorème sans paramètre
  de sorte, dont l'énoncé est écrit en entier et la preuve est
  `Kernel.valid_provable … ArithBase__valid eq_refl`, sans autre calcul.

L'énoncé d'un théorème est `F__provable Γ Ξ φ`, c'est-à-dire
`Kernel.tprovable` : le jugement s'élabore et il est dérivable **dans la
théorie de base** (règles de la `theory`, sans les règles dérivées), dans
le système de calcul étendu par les définitions δ. Chaque théorème est
précédé de son énoncé en syntaxe de surface. Les termes sont écrits avec
les abréviations transparentes de `theories/Assistant/Gen.v` (`sc "add"
[a; b]`, `teq`, `pr`, `crule`, `ccong`…). Un théorème paramétré par des
sortes n'a pas de `Theorem` à lui : il est dans la table (`dlazy`) et
vérifié à chaque instance où un autre théorème l'utilise.

Le corpus généré est versionné dans `corpus/rocq/` ; `dune test` vérifie
qu'il est à jour. Compilation (`corpus/rocq/build.sh`) : environ 2,2 s
pour les 7 fichiers, dont 0,25 s de démarrage de Rocq par fichier ;
`formal_ArithBase.v` (10 théorèmes, 467 lignes) prend 0,55 s. Une preuve
altérée dans un fichier généré fait échouer la validité (`vm_compute`
donne `false`).
