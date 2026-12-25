# sfc : l'assistant de preuve du système formel (preuve de concept)

`sfc` vérifie des théories et des preuves écrites dans le formalisme du
projet : des **signatures** d'ordre supérieur (`.sig`), des **théories**
d'ordre (n,p) sur ces signatures (`.theory`) et des fichiers de
**définitions et théorèmes** (`.formal`). Chaque preuve est vérifiée par le
**noyau Rocq extrait** (`theories/Assistant/`, prouvé correct), et `sfc
rocq` produit des fichiers Rocq où chaque théorème devient un théorème
Rocq, établi par réflexion (`vm_compute`) et sans axiome.

Feuille de route : document `claude/assistant-roadmap.md` du projet
(phases 0 à 8 faites). Grammaire complète : `doc/grammaire.md`.

## 1. Installation et commandes

Il faut OCaml ≥ 4.14, dune ≥ 3 et menhir (paquet opam `menhir`, ou
paquet de la distribution : seul l'exécutable sert). Le noyau extrait est
versionné (`extracted/`) : `sfc` se compile sans Rocq. Pour compiler les
fichiers Rocq générés, il faut avoir compilé `theories/` (`make` à la
racine du dépôt, voir le README principal).

```sh
dune build                                       # compiler sfc
dune exec sfc -- corpus                          # vérifier des fichiers ou dossiers
dune exec sfc -- rocq -o DOSSIER --sf THEORIES corpus   # générer les fichiers Rocq
dune test                                        # les tests
./check.sh                                       # tout vérifier de bout en bout
```

- `sfc [check] FICHIERS-OU-DOSSIERS…` charge les fichiers (un dossier :
  tous ses `.sig`, `.theory`, `.formal`), résout les dépendances
  (`extends`, `on`, `uses`), élabore chaque déclaration, **élabore chaque
  preuve et la fait vérifier par le noyau extrait**, et affiche l'**ordre
  minimal** de chaque définition, axiome, règle et théorème (pour un
  théorème : énoncé et preuve) et la taille de chaque preuve. Code de
  sortie : 0 si tout est accepté, 1 pour une erreur (localisée,
  `fichier:ligne:colonne: erreur : …`), 3 si le noyau refuse ce que le
  front-end a accepté (erreur interne).
- `sfc rocq -o DOSSIER --sf THEORIES FICHIERS…` fait la même vérification,
  puis écrit un fichier `.v` par fichier source et un `_CoqProject`
  (`THEORIES` : le chemin de `theories/`, relatif à `DOSSIER`). On compile
  par `cd DOSSIER && rocq makefile -f _CoqProject -o Makefile && make`.
- `check.sh` : vérification du corpus par `sfc`, régénération et
  compilation du corpus en Rocq (`corpus/rocq/build.sh`, avec les temps et
  un test de rejet), puis `dune test`.

## 2. Un exemple

Une signature, une théorie, un fichier de théorèmes (extraits du corpus) :

```
(* arith.sig *)
sig Arith
sort N
symbol zero : N
symbol succ : [N] -> N
symbol rec{s} : [s, [N, s] -> s, N] -> s   where data s
conv rec_zero{s} (z : s) (st : [N, s] -> s) :
  rec{s}(z, n r. st(n, r), zero) ~> z  where data s
conv rec_succ{s} (z : s) (st : [N, s] -> s) (m : N) :
  rec{s}(z, n r. st(n, r), succ(m)) ~> st(m, rec{s}(z, n r. st(n, r), m))  where data s

(* ha.theory *)
theory HA on Arith
order (2, 1)
logic intuitionistic
def add (m n : N) : N := rec{N}(m, k r. succ(r), n)
rule induction (P : [N] -> O) (t : N) :
  |- P(zero) ;
  [n : N] P(n) |- P(succ(n))
  ==> P(t)

(* arith_base.formal *)
formal ArithBase on HA
theorem succ_cong (a b : N) : a = b |- succ(a) = succ(b)
proof
  eq_subst[x. succ(a) = succ(x), a, b](h, eq_refl)
qed
theorem add_assoc : forall a b c : N, add(add(a, b), c) = add(a, add(b, c))
proof
  all_I(\a. all_I(\b. all_I(\c. induction[k. add(add(a, b), k) = add(a, add(b, k)), c](
    eq_refl,
    \k ih. conv succ(add(add(a, b), k)) = succ(add(a, add(b, k)))
           by succ_cong(ih)))))
qed
```

`sfc corpus` affiche, entre autres :

```
theory HA (corpus/ha.theory) : sur Arith, ordre (2,1), logique intuitionniste
  def add : ordre minimal (0,0)
  rule induction : ordre minimal (0,1)
formal ArithBase (corpus/arith_base.formal) : sur HA
  theorem add_assoc : forall a : N, forall b : N, forall c : N, add(add(a, b), c) = add(a, add(b, c))
      ordre minimal (1,1) (énoncé (1,1)) ; preuve de 9 nœud(s), vérifiée par le noyau
```

et `sfc rocq` produit, dans `formal_ArithBase.v`, entre autres :

```coq
(** add_assoc : forall a : N, forall b : N, forall c : N, add(add(a, b), c) = add(a, add(b, c)) *)
Theorem add_assoc :
  ArithBase__provable []
    []
    (tall (sB "N") (tall (sB "N") (tall (sB "N") (teq (sB "N") (sc "add" [sc "add" [v 2; v 1]; v 0]) …))))
Proof. exact (Kernel.valid_provable … ArithBase__valid Logic.eq_refl). Qed.
```

## 3. Les fichiers sources

Détails dans `doc/grammaire.md`. En bref :

- **`.sig`** (`sig S extends S₁, …`) : sortes de base, symboles (la
  spécification donne l'arité **du métalangage** : `[N, [N, s] -> s, N] ->
  s` ; `N -> N` sans crochets est une sorte flèche **objet**), paramètres de
  sorte avec gardes (`where data s`, `where quant s`), conversions
  orientées (`~>`). λ (`fun x : N. t`), l'application objet (`f u`), les
  connecteurs, ∀, ∃ et = sont fournis pour toutes les sortes qui
  conviennent.
- **`.theory`** (`theory T on S extends T₁, …`) : l'ordre `order (n, p)`
  (ou `omega`), la logique (`intuitionistic` ou `classical`, héritées),
  des définitions δ (`def`), des axiomes (`axiom`) et des règles
  (`rule … ==> …`, prémisses à variables propres et hypothèses).
- **`.formal`** (`formal F on T uses F₁, …`) : des abréviations δ (`def`)
  et des théorèmes `theorem nom{params} (métavariables) : [contexte]
  hypothèses |- énoncé proof π qed`. Un théorème prouvé devient une
  **règle dérivée** de même nom. Ils peuvent aussi contenir des **règles
  dérivées à prémisses locales** `rule nom (P : …) : base : |- … ; step :
  [n : N] … |- … ==> φ proof π qed`, où π utilise chaque prémisse locale
  comme une règle (`step[k](ih)`), les métavariables restant fixes
  (`Checker/Local.v`). Les déclarations d'un fichier peuvent
  venir dans n'importe quel ordre : `sfc` les trie et refuse les cycles.
- **Conversions modulo** (dans un `.formal`) : `conv nom (A B C : O) :
  φ ~> ψ proof π₁ ; π₂ qed`, une équivalence prouvée (deux théorèmes
  `nom_l2r`, `nom_r2l`). Dans les formal qui utilisent le fichier, `sfc`
  convertit modulo ces équivalences aux **positions logiques** (sous ∧, ∨,
  ⇒, ¬, ∀, ∃), et compile chaque pas en preuve ordinaire (règles de
  congruence `cong_*`, ajoutées au fichier qui déclare). Le noyau ne
  change pas. Exemple : `corpus/logic_assoc.formal` (associativité de ∧ et
  ∨, ∀ distribué sur ∧), utilisé par `corpus/assoc_facts.formal`.
- **`.translate`** (`translate X from T₁ to T₂ transports F₁, …`) : la
  **traduction identité** de T₁ dans T₂, quand la signature de T₁ est
  incluse dans celle de T₂ et son ordre au plus celui de T₂. Chaque règle
  de T₁ (axiome, règle, règle du prélude) doit être une règle de T₂ de même
  énoncé, ou être prouvée dans le fichier comme règle dérivée de T₂ de
  même nom et de même énoncé (une **obligation**) ; les définitions δ de
  T₁ et des formal transportés sont identiques dans T₂ ou ajoutées telles
  quelles. Les théorèmes des formal `F₁, …` (sur T₁) sont ensuite
  **revérifiés par le noyau dans T₂**. Le fichier s'utilise comme un formal
  sur T₂ : `formal G on T₂ uses X`. Exemple : `corpus/ha_to_hau.translate`
  (HA dans HAU, où la récurrence a une autre forme), utilisé par
  `corpus/hau_facts.formal`.

## 4. Écrire des preuves

Un terme de preuve est une hypothèse `h`, une application de règle
`R{sortes}[instances](sous-preuves)` ou une conversion `conv φ by π`. Une
sous-preuve d'une prémisse qui lie des variables propres ou des
hypothèses commence par `\x … h … .` ; les hypothèses non nommées sont
inaccessibles. Les règles sont celles du prélude (table ci-dessous), les
axiomes et règles de la théorie, et les théorèmes déjà prouvés.

| Règle | Instances | Prémisses | Conclusion |
|---|---|---|---|
| `imp_I` | A, B | A ⊢ B | A -> B |
| `imp_E` | A, B | A -> B ; A | B |
| `and_I` | A, B | A ; B | A /\ B |
| `and_E1`, `and_E2` | A, B | A /\ B | A (resp. B) |
| `or_I1`, `or_I2` | A, B | A (resp. B) | A \/ B |
| `or_E` | A, B, C | A \/ B ; A ⊢ C ; B ⊢ C | C |
| `top_I` | | | True |
| `bot_E` | A | False | A |
| `all_I{s}` | P : [s] -> O | [x : s] ⊢ P(x) | forall x : s, P(x) |
| `all_E{s}` | P, t : s | forall x : s, P(x) | P(t) |
| `ex_I{s}` | P, t : s | P(t) | exists x : s, P(x) |
| `ex_E{s}` | P, C | exists x : s, P(x) ; [x : s] P(x) ⊢ C | C |
| `eq_refl{s}` | t : s | | t = t |
| `eq_subst{s}` | P, t1, t2 | t1 = t2 ; P(t1) | P(t2) |
| `em` (classique) | A | | A \/ ~ A |

Ce que `sfc` fait pour l'utilisateur :

- **Inférence des instances** (`[…]` omis, ou `_`) et des sortes (`{…}`
  omis) : unification de la conclusion avec le but, puis des prémisses
  avec les hypothèses et les règles à instances données ; une inconnue
  appliquée à des variables distinctes est résolue par abstraction
  (`all_I(\n. …)`, `ex_E(h, \x hx. …)`, `eq_subst(h, eq_refl)`). Un prédicat
  appliqué à un terme qui n'est pas une variable (`induction`, `all_E`) se
  donne explicitement.
- **Conversion** : `conv φ by π` normalise φ et le but par β, les δ et
  les conversions de la `sig`, et construit le certificat. La conversion
  est aussi implicite quand une hypothèse ou une conclusion connue n'est
  pas syntaxiquement le but : `h : add(n, zero) = zero` prouve `n = zero`,
  `eq_refl` prouve `add(zero, zero) = zero`.
- **Erreurs** localisées, par exemple :

```
f.formal:3:7: erreur : l'hypothèse « h » prouve « a = zero », mais le but est « x = zero » (formules non convertibles)
f.formal:2:7: erreur : « eq_refl » prouve « add(zero, zero) = add(zero, zero) », mais le but est « add(zero, zero) = succ(zero) » (formes normales différentes : « zero = zero » et « zero = succ(zero) »)
f.formal:3:26: erreur : impossible d'inférer « t1 » (instance n°2 de « eq_subst ») : la donner explicitement
f.formal:3:7: erreur : la sorte N -> N, de grade (1,0), n'est pas quantifiable à l'ordre (1,1)
```

## 5. Ce qui est garanti

- **Le noyau** (`theories/Assistant/`, au-dessus de `theories/Checker/`)
  est prouvé correct en Rocq, sans axiome : un jugement accepté est
  dérivable dans la théorie (`kcheck_sound`), et une table de règles
  dérivées validée ne contient que des théorèmes (`valid_provable`).
- **Les fichiers Rocq générés** ne contiennent que des données et deux
  sortes de preuves : la validité de la table (`vm_compute`) et un `exact`
  par théorème. Leur énoncé est `tprovable Γ Ξ φ` : le jugement est
  dérivable **dans la théorie de base** (règles de la `theory`), dans le
  système de calcul étendu par les définitions δ. Ils ne font confiance
  qu'à Rocq et aux fichiers de `theories/` : ni au front-end, ni à
  l'extraction.
- **`sfc` seul** fait confiance, en plus, à l'extraction OCaml du noyau.
  Le front-end (analyse, inférence, recherche des certificats) n'est pas
  dans la base de confiance : une erreur de sa part donne un refus du
  noyau (code 3), pas un théorème faux.
- **Non certifié** : l'ordre minimal affiché (un calcul du front-end) ; la
  conservativité d'un fichier `formal` (ses δ) sur sa théorie, justifiée
  sur papier (§ 14 du document récapitulatif) ; les contraintes des
  définitions δ (acyclicité, pas de symbole défini dans un membre gauche),
  qui ne servent pas à la correction. Un théorème paramétré par des sortes
  n'a pas de `Theorem` Rocq : il n'est vérifié qu'aux instances utilisées.
- **Conversions modulo** : rien de nouveau à croire ; ce ne sont pas des
  conversions du noyau, chaque pas est une preuve vérifiée (équivalence
  prouvée au trou, règles de congruence prouvées au-dessus).
- **Traductions identité** : rien de nouveau à croire. Le fichier Rocq
  d'un `translate` met dans la table de T₂ les obligations puis les
  **mêmes** règles dérivées que le formal transporté
  (`ArithBase__t_zero_add`…) ; leur validité dans T₂ est établie par
  `vm_compute`, et chacune donne un `Theorem` énoncé dans T₂
  (`zero_add_HAtoHAU`). Le transport se fait par revérification ; un
  théorème Rocq de transport sans revérification n'est pas fait.

## 6. Le code

| Dossier | Contenu |
|---|---|
| `front/` | le front-end (bibliothèque `sffront`) |
| `bin/` | l'exécutable `sfc` |
| `extracted/` | le noyau extrait par `theories/Assistant/Extract.v` (bibliothèque `sfkernel` ; ne pas modifier à la main) |
| `corpus/` | le corpus d'acceptation ; `corpus/rocq/` : le corpus généré en Rocq, versionné, et `build.sh` |
| `tests/` | les tests (`dune test`) |
| `bench/` | les mesures du noyau extrait et de `vm_compute` (phase 4) |
| `doc/grammaire.md` | la grammaire |

Les modules de `front/`, dans l'ordre du traitement :

- `lexer.ml` (lexique écrit à la main : commentaires imbriqués, `c(x)`
  distingué de `f (x)`), **`parser.mly`** (la grammaire menhir, sans
  conflit, qui fait référence), `parse.ml`, `ast.ml`, `pp.ml` ;
- `sorts.ml` : sortes à paramètres et inconnues, unification, grades et
  ordres (comme `Free.v`) ;
- `elab.ml` : noms, sortes, désucrage vers les termes bruts du noyau (de
  Bruijn), η-expansion des δ, contrôle de l'ordre et ordre minimal des
  énoncés ;
- `proof.ml` : élaboration des preuves vers les preuves du noyau
  (substitution héréditaire, unification sur les motifs, certificats de
  conversion par normalisation, ordre minimal des preuves) ;
- `project.ml` : chargement, graphe des fichiers et des déclarations,
  héritage, tables complètes, confrontation de chaque énoncé avec le noyau
  extrait (`kform_ok`…), vérification des preuves (`entry_ok`, `valid_b`) ;
- `rocq.ml` : la génération Rocq ; `main.ml` : la ligne de commande.

## 7. Tests et mesures

`dune test` (environ 80 cas) : le corpus ; des fichiers acceptés
(inférence, conversion implicite, logique classique, théorèmes paramétrés,
ordre minimal venu de la preuve) ; une cinquantaine de refus avec leur
message (syntaxe, noms, sortes, arités, lieurs, gardes, cycles de
définitions, de théorèmes et de fichiers, inclusions de théories, preuves
fausses, instances non inférables, **variable propre** (∀I et ∃E),
**ordre trop petit** (dans l'énoncé et dans la preuve seule)) ; des refus
du noyau seul (preuve altérée, variable propre) ; la fraîcheur du corpus
généré. `corpus/rocq/build.sh` vérifie en plus qu'une preuve altérée dans
un fichier généré fait échouer sa compilation.

Corpus : 13 fichiers, 39 théorèmes et règles dérivées propres (HA, PA,
une extension de signature et de théorie, réutilisation par `uses`, règles
dérivées paramétrées par une sorte ou à prémisses locales, associativité
et commutativité de l'addition, 0 · n = 0, élimination de la double
négation, traduction identité de HA dans HAU avec les 14 théorèmes de
ArithBase transportés, conversions modulo et leurs règles de congruence).
`sfc corpus` : quelques millisecondes. Rocq : les 13 fichiers générés
(environ 2 200 lignes) compilent en 5 s environ, dont 0,25 s de démarrage
de Rocq par fichier ; `./check.sh` prend environ 6 s.
Mesures du noyau (phase 4) : `bench/run.sh` ; `vm_compute` est 7 à 70 fois
plus lent que le noyau extrait.

## 8. Limites et suite

- Unification d'ordre supérieur limitée aux motifs ; pas de tactiques.
- La recherche de conversion suppose les conversions de la `sig`
  confluentes et terminantes (100 000 pas au plus).
- Les preuves du noyau portent les instances complètes et les certificats
  les termes intermédiaires : leur taille croît vite avec les calculs.
- Conversions modulo : orientées, supposées terminantes ; pas encore de
  normalisation AC (commutativité), de règles prénexes classiques ni de
  gardes d'habitation ; elles ne s'appliquent qu'aux positions logiques.
  Les preuves compilées sont plus grosses qu'un certificat de conversion.
- Traductions : seulement l'identité (mêmes noms de symboles et de règles ;
  une règle de même nom et d'énoncé différent est refusée). Après la
  preuve de concept (phase 9 de la feuille de route) : fichiers `modulo`,
  symboles envoyés sur des termes, traductions par graphes entre théories
  éloignées, conservativité des
  `formal` certifiée, monotonicité en (n,p), conditions de bord sur les
  schémas (mathématiques à rebours), constructeurs de sortes, sous-types
  et quotients, définitions par description.
