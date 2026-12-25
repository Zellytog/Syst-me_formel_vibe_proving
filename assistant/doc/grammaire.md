# Grammaire des fichiers sources (preuve de concept)

La grammaire de référence est `front/parser.mly` (menhir) ; ce document
la présente avec des exemples. Mode d'emploi de l'outil : `../README.md`.

Trois sortes de fichiers : `.sig` (le système), `.theory` (la théorie),
`.formal` (définitions et théorèmes). Commentaires : `(* … *)`.

## 1. Sortes et spécifications

```
ty   ::= Base                    sorte de base déclarée (N, …)
       | O                       sorte des propositions
       | ty -> ty                sorte flèche de la langue objet (à droite)
       | s                       paramètre de sorte (`{s}`, voir § 3)
       | ( ty )

spec ::= ty                      spécification ι ty
       | [ spec , … , spec ] -> ty
```

Les crochets marquent l'arité **du métalangage** : `[N, [N, N] -> N] -> N`
prend un argument de sorte N et un corps à deux variables liées. `N -> N`
sans crochets est la sorte flèche **objet**.

Les sortes existantes et quantifiables dépendent de l'ordre (n,p) fixé par la
théorie (grades comme dans `Free.v` : base (0,0), O (0,1),
gr(a → b) = garr(gr a, gr b)).

## 2. Termes et formules

```
t ::= x                          variable (de spécification ι s)
    | x ( arg , … , arg )        variable du métalangage appliquée
    | c                          symbole sans argument
    | c{ty, …, ty}               symbole d'une famille, paramètres de sorte
    | c ( arg , … , arg )        symbole appliqué (paramètres éventuels avant)
    | fun x : ty . t             λ de la langue objet
    | t t                        application de la langue objet
    | True | False
    | t -> t | t /\ t | t \/ t   connecteurs (-> à droite)
    | ~ t                        sucre : t -> False
    | t <-> t                    sucre : (t -> t') /\ (t' -> t)
    | forall x y : ty , t        quantificateurs (sorte quantifiable)
    | exists x : ty , t
    | t = t                      égalité (sorte inférée, quantifiable)
    | ( t )

arg ::= t                        argument de spécification ι s
      | x₁ … x_k . t             corps sous k lieurs (sortes données par la
                                 spécification du symbole)
```

`->` est la sorte flèche dans `ty` et l'implication dans `t` : les deux
analyseurs sont distincts. Les noms sont résolus à l'analyse : variables liées
d'abord, puis métavariables, puis symboles et définitions.

La grammaire exacte est celle de **`front/parser.mly`** (menhir, sans
conflit) : ce document en donne le sens. Précisions fixées par le
front-end (`sfc`, phase 5) :

- **`c(…)` et `f (…)`** : une parenthèse collée au nom donne les arguments
  du symbole ou de la variable du métalangage ; séparée par une espace,
  c'est une application de la langue objet (`f (succ(n))`).
- **Priorités**, de la plus faible à la plus forte : `forall`, `exists`,
  `fun` (qui portent aussi loin que possible à droite), `<->` (non
  associatif), `->` (à droite), `\/`, `/\` (à droite), `~`, `=` (non
  associatif), l'application objet (à gauche). Sans parenthèses, un
  quantificateur ne peut être qu'en dernière position : `A /\ forall x : N, B`
  se lit `A /\ (forall x : N, (B))`, et `(forall x : N, A) /\ B` demande les
  parenthèses.
- **Paramètres de sorte** séparés par des virgules : `{s, t}`.
- **Paramètres de sorte omis** : `add(m, n)`, `rec(z, k r. succ(r), n)` ;
  ils sont inférés par unification. Un paramètre qu'aucun argument ne
  détermine doit être donné (« sorte non déterminée »).
- **Mots réservés** : `sig theory formal translate extends on uses from to transports sort symbol conv
  where order logic def axiom rule theorem proof qed forall exists fun by
  True False`.
- Les identificateurs commencent par une lettre (ou un caractère non
  ASCII) et contiennent des lettres, des chiffres, `_` et `'`.

## 3. Fichier `.sig`

```
sig Arith extends Base₁, Base₂     (* extends optionnel *)

sort N

symbol zero : N
symbol succ : [N] -> N
symbol rec{s} : [s, [N, s] -> s, N] -> s   where data s

conv rec_zero{s} (z : s) (st : [N, s] -> s) :
  rec{s}(z, n r. st(n, r), zero) ~> z
  where data s
```

- Une famille déclare ses **paramètres de sorte** entre accolades, et une
  **garde** facultative après `where` : `quant s` (s quantifiable),
  `data s` (hauteur propositionnelle nulle), combinées par `,`. Une famille
  n'existe qu'aux sortes qui satisfont la garde et pour lesquelles sa
  spécification est bien formée à l'ordre courant.
- Une **conversion** a des métavariables `(x : spec)` et deux membres. Le
  sens `~>` n'est qu'une indication pour la recherche de certificats : la
  conversion engendrée est symétrique.
- **Intégré à toute signature** : O, ⊤, ⊥, ∧, ∨, →, ∀_s, ∃_s, =_s
  (s quantifiable), λ et app (sortes flèches présentes) et la conversion β.

## 4. Fichier `.theory`

```
theory HA on Arith extends T₀      (* extends optionnel *)
order (2, 1)                       (* n, p ∈ ℕ ∪ {ω} *)
logic intuitionistic               (* ou classical : ajoute le tiers exclu *)

def add (m n : N) : N := rec{N}(m, k r. succ(r), n)
def le (m n : N) : O := exists k : N, add(m, k) = n

axiom succ_inj : forall m n : N, succ(m) = succ(n) -> m = n

rule induction (P : [N] -> O) (t : N) :
  |- P(zero) ;
  [n : N] P(n) |- P(succ(n))
  ==> P(t)
```

- `def nom{params} (x : spec …) : ty := t where garde` : une **définition
  de la théorie**, même forme et même sens qu'au § 5 (un symbole et sa
  conversion δ), mais qui fait partie de la théorie : elle peut apparaître
  dans les axiomes et les règles, et tous les fichiers `formal` de la
  théorie la voient. Le corps s'élabore à l'ordre de la théorie. Un symbole
  défini ne peut pas apparaître dans le membre gauche d'une conversion
  (`conv` d'une `sig`), seulement dans les membres droits et les règles de
  déduction.
- `axiom nom{params} (métavariables) : φ where garde` est une règle sans
  prémisse (paramètres, métavariables et garde facultatifs).
- `rule nom{params} (métavariables) : prémisses ==> conclusion`, où une
  prémisse est `[x : ty, …] h₁, …, h_k |- but` (variables propres, hypothèses
  ajoutées, but) et les prémisses sont séparées par `;`. Sans prémisse :
  `rule nom : ==> φ`.
- `order` et `logic` peuvent être omis dans une théorie qui en étend une
  autre : ils sont alors hérités.
- Les déclarations de signature (`sort`, `symbol`, `conv`) sont interdites
  dans une théorie, et les théorèmes aussi (ils vont dans un `formal`).
- La contrainte de D11 (pas de symbole défini dans le membre gauche d'une
  conversion) est automatique : les conversions sont dans les `sig`, qui ne
  voient pas les définitions des théories ni des `formal`.
- **Règles intégrées** selon `logic` : `imp_I`, `imp_E`, `and_I`,
  `and_E1`, `and_E2`, `or_I1`, `or_I2`, `or_E`, `top_I`, `bot_E`,
  `all_I{s}`, `all_E{s}`, `ex_I{s}`, `ex_E{s}`, `eq_refl{s}`,
  `eq_subst{s}`, et `em` en logique classique. Leurs formes exactes sont
  celles de `Logic/Propositional.v` et de `Quantifiers/Quant.v`.

## 5. Fichier `.formal`

```
formal ArithBase on HA uses F₀      (* uses optionnel *)

def double (n : N) : N := add(n, n)   (* add : définition de HA *)

theorem zero_add : forall n : N, add(zero, n) = n
proof
  all_I{N}[n. add(zero, n) = n](
    \n. induction[k. add(zero, k) = k, n](
      conv zero = zero by eq_refl{N}[zero],
      \k ih. conv succ(add(zero, k)) = succ(k)
             by eq_subst{N}[x. succ(add(zero, k)) = succ(x), add(zero, k), k](
                  ih, eq_refl{N}[succ(add(zero, k))])))
qed
```

- `def nom{params} (x : spec …) : ty := t` : une **abréviation**, un nouveau
  symbole d'arité `[spec, …] -> ty` et la conversion δ `nom(x⃗) ~> t`. Les
  définitions ne sont pas récursives (graphe des dépendances acyclique).
  Paramètres de sorte et garde comme pour les symboles (§ 3).
- *Plus tard (hors PoC)* : `define nom (x : ty …) : ty such that y. φ
  by π` — une **définition par description** : π prouve
  ∀x⃗ ∃!y φ(x⃗, y), et l'on ajoute le symbole avec l'axiome φ(x⃗, nom(x⃗)),
  sans conversion. Réservée aux `formal`, puisqu'elle demande une preuve.
- `theorem nom{params} (métavariables) : [x : ty, …] h₁, … |- φ where garde`,
  ou simplement `theorem nom : φ`. Un théorème prouvé devient une **règle
  dérivée** du même nom : ses métavariables et ses variables de contexte
  sont les métavariables de la règle (dans cet ordre), ses hypothèses en
  sont les prémisses.
- `rule nom{params} (métavariables) : prémisses ==> φ proof π qed` : une
  **règle dérivée à prémisses locales** (I1′). Les prémisses ont la forme
  de celles d'une règle de théorie (§ 4), avec un nom optionnel :
  `base : |- P(zero) ; step : [n : N] P(n) |- P(succ(n))` (sans nom, la
  i-ième s'appelle `p`i). Dans π, une prémisse locale s'utilise comme une
  règle sans paramètre de sorte : `step[k](ih)` — ses instances sont ses
  variables propres, ses sous-preuves ses hypothèses ; les métavariables de
  la règle (ici `P`) **restent fixes**. Les noms des prémisses masquent les
  règles de même nom. Une telle règle s'utilise ensuite comme une règle de
  la théorie : `ind_all[k. add(zero, k) = k](π₀, \k ih. π₁)`. Une règle
  sans preuve est refusée dans un `formal`, une règle avec preuve dans une
  `theory`. Exemple : `ind_all` dans `corpus/arith_base.formal`.
- Une hypothèse peut être nommée, `h : φ` ; sinon, la i-ième s'appelle `h`
  (i = 1), `h2`, `h3`, … Deux hypothèses ne peuvent pas avoir le même nom.
- Dans un fichier, les définitions et les théorèmes peuvent être donnés
  dans n'importe quel ordre (D9) : le front-end les trie selon leurs
  dépendances (symboles utilisés, règles appelées dans les preuves) et
  refuse les cycles.

### Termes de preuve

```
π ::= h                                  hypothèse nommée
    | R{ty, …}[inst, …](p, …)           règle R, paramètres de sorte,
                                         instances des métavariables, une
                                         sous-preuve par prémisse
    | conv φ by π                        π prouve φ, φ convertible au but
    | ( π )

inst ::= arg | _                         `_` : inféré par unification
p    ::= π | \x … h … . π                lie, dans l'ordre, les variables
                                         propres puis les hypothèses de la
                                         prémisse
```

`R` est une règle du prélude (`imp_I`, `all_E`, `eq_subst`, … : la table
des règles, de leurs instances et de leurs prémisses est au § 4 du
`README.md` de l'outil ; définition : `TableSig.v`), un axiome ou une règle de la théorie, ou un théorème déjà
prouvé (du fichier, ou d'un fichier `uses`) : un théorème
`T (x : σ)… [y : τ, …] h₁ : φ₁, … |- ψ` est la règle dont les métavariables
sont `x…` puis `y…` et dont les prémisses sont les `φᵢ`, sans variable
propre. Un axiome sans métavariable s'utilise comme une preuve : `zero_add`.

Élaboration (phase 6, `front/proof.ml`) :

- **Paramètres de sorte et instances omis.** `{…}` omis : des inconnues de
  sorte. `[…]` omis, ou `_` : des inconnues de terme, résolues
  1. par unification de la conclusion de la règle avec le but ;
  2. puis, prémisse par prémisse, par unification du but de la prémisse
     avec la formule que prouve la sous-preuve, quand elle se lit sans but
     (une hypothèse, ou une règle dont toutes les instances sont données),
     pour les prémisses sans variable propre ni nom lié.

  L'unification est celle du premier ordre, étendue aux **motifs** : une
  inconnue appliquée à des variables distinctes (`P(x)` sous un lieur) est
  résolue par abstraction. Une variable de la preuve passée en argument
  compte aussi comme motif : dans `eq_subst(h, eq_refl)` avec `h : a = b`
  et le but `b = a`, `P(b) ≐ b = a` donne `P := x. x = a` (toutes les
  occurrences de `b` sont abstraites). Une instance qui reste inconnue est
  une erreur : « impossible d'inférer « t1 » (instance n°2 de
  « eq_subst ») : la donner explicitement ».
- **Conversion.** `conv φ by π` : le front-end cherche le certificat en
  normalisant φ et le but (réécriture la plus interne d'abord par β, les δ
  et les conversions de la `sig`, orientées de gauche à droite) et compare
  les formes normales ; le certificat (instances de règles, congruences,
  transitivités) est vérifié par le noyau. La conversion est aussi
  **implicite** quand une hypothèse, ou la conclusion d'une règle dont les
  instances sont connues, n'est pas syntaxiquement le but : `h` prouve
  `n = zero` à partir de `h : add(n, zero) = zero`, et `eq_refl` prouve
  `add(zero, zero) = zero`. En cas d'échec, le message montre les deux
  formes normales.
- **Noms.** Les hypothèses (de l'énoncé, puis liées par `\`) masquent les
  règles de même nom ; une variable propre ou une hypothèse non nommée par
  `\` est inaccessible.
- **Vérification.** La preuve élaborée est une preuve du noyau
  (`rproof` : `Pax`, `Pconv`, `Prule`). Chaque théorème sans paramètre de
  sorte est vérifié par le noyau extrait (`entry_ok`) avec les théorèmes
  plus anciens, puis entre dans la table comme règle **vérifiée une fois**
  (`dchecked`) ; un théorème paramétré par des sortes y entre comme règle
  **revérifiée à chaque instance** (`dlazy`) : le noyau vérifie sa preuve à
  chaque sorte où il est utilisé. La table complète d'un fichier `formal`
  est enfin validée (`valid_b`). Un refus du noyau après l'acceptation du
  front-end est une erreur interne.
- **Ordre minimal.** Celui d'un théorème tient compte de l'énoncé et de la
  preuve : toutes les formules de la preuve (buts, hypothèses, instances)
  doivent exister à l'ordre de la théorie, et leurs sortes donnent l'ordre
  minimal. Ainsi `zero = zero` prouvé par `all_E` sur
  `forall f : N -> N, f zero = f zero` est d'ordre minimal (2,1).

## 5 ter. Conversions modulo (dans un `.formal`)

```
formal LogicAssoc on HA

conv and_assoc (A B C : O) : (A /\ B) /\ C ~> A /\ (B /\ C)
proof
  π₁      (* prouve A /\ (B /\ C) sous h : (A /\ B) /\ C *)
;
  π₂      (* prouve (A /\ B) /\ C sous h : A /\ (B /\ C) *)
qed
```

- `conv nom{params} (métavariables) : φ ~> ψ where garde proof π₁ ; π₂ qed`,
  φ et ψ des formules. C'est une **équivalence prouvée**, pas une
  conversion du noyau : elle donne deux théorèmes, `nom_l2r`
  (h : φ ⊢ ψ) et `nom_r2l` (h : ψ ⊢ φ).
- Elle est **active dans les formal qui utilisent le fichier** (`uses`,
  directement ou non), pas dans le fichier qui la déclare. Là, quand une
  formule doit être convertie en une autre (`conv φ by π`, hypothèse ou
  conclusion de règle qui n'est pas syntaxiquement le but) et que les
  formes normales du calcul diffèrent, `sfc` normalise aussi modulo les
  conversions modulo, orientées de gauche à droite, **aux positions
  logiques seulement** (sous ∧, ∨, ⇒, ¬, ∀, ∃ ; jamais sous un symbole non
  logique, un λ ou une variable : A ∧ B ⇔ B ∧ A n'entraîne pas
  X(A ∧ B) ⊢ X(B ∧ A)).
- Chaque pas est **compilé en preuve** : au trou, `nom_l2r` ou `nom_r2l` ;
  au-dessus, les règles de congruence `cong_and_l`, `cong_and_r`,
  `cong_or_l`, `cong_or_r`, `cong_imp_l` (contravariante), `cong_imp_r`,
  `cong_all{s}`, `cong_ex{s}`, règles dérivées à prémisses locales ajoutées
  (et prouvées) dans le premier formal qui déclare des conversions modulo.
  Le noyau ne voit que des preuves ordinaires.
- La normalisation suppose les conversions modulo terminantes (10 000 pas
  au plus) ; la commutativité, qui ne termine pas, n'est pas encore
  traitée (normalisation AC à venir).

## 5 bis. Fichier `.translate` (traduction identité)

```
translate HAtoHAU from HA to HAU transports ArithBase

rule induction (P : [N] -> O) (t : N) :
  base : |- P(zero) ;
  step : [n : N] P(n) |- P(succ(n))
  ==> P(t)
proof
  all_E{N}[n. P(n), t](ind_univ[k. P(k)](base, \n h. step[n](h)))
qed
```

- En-tête : `translate X from T₁ to T₂ transports F₁, …` (`transports`
  optionnel). La signature de T₁ doit être incluse dans celle de T₂
  (`extends`), et l'ordre de T₁ au plus celui de T₂.
- Le corps est celui d'un `formal` sur T₂ (définitions, théorèmes, règles
  dérivées), avec en plus les définitions δ de T₁ et des formal transportés
  qui manquent à T₂, ajoutées telles quelles (une définition de même nom
  doit être identique).
- **Obligations.** Chaque règle de T₁ (prélude compris) est une règle de
  T₂ de même nom et de même énoncé, ou est prouvée dans le fichier par une
  règle dérivée (ou un théorème) de même nom et de même énoncé : mêmes
  métavariables dans le même ordre, mêmes prémisses (les hypothèses d'un
  théorème comptent comme prémisses sans variable propre, avant les
  prémisses locales), même conclusion. Une règle de même nom et d'énoncé
  différent dans T₂ est refusée.
- **Transport.** Les règles dérivées des formal `Fᵢ` (sur T₁ ou une théorie
  incluse dans T₁, avec celles qu'ils utilisent) sont revérifiées par le
  noyau dans T₂, après les obligations ; elles gardent leur nom.
- Le fichier s'utilise comme un formal sur T₂ : `formal G on T₂ uses X`
  voit ses définitions, ses obligations et les théorèmes transportés.
- Fichier Rocq : `translate_X.v`, dont la table contient les obligations
  puis les mêmes `dtemplate` que les formal transportés ; un `Theorem`
  `y_X` par théorème transporté, énoncé dans T₂.

## 6. Ordre (n,p)

L'ordre est fixé par la théorie ; tout est vérifié à cet ordre. Le
front-end calcule en plus, pour chaque énoncé et chaque preuve, le plus petit
ordre qui suffit (sorte utilisée : grade ≤ (n,p) ; sorte quantifiée ou
comparée : grade < (n,p)) et l'affiche.

À l'ordre (2,1) : N et N → N sont quantifiables ; O, N → O et (N → N) → N
sont de bord, ainsi que (N → N) → O, de grade (2,1) ; (N → O) → O, de grade
(2,2), n'existe pas.
