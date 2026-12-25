# Système formel — formalisation Rocq

Ce projet formalise en Rocq la couche syntaxique du framework : signatures à
spécifications d'ordre supérieur, termes en forme η-longue, contextes de de
Bruijn typés, renommages, η-expansion, substitution héréditaire et
substitution par des vecteurs. Il fournit aussi un σ-calcul à la Autosubst
pour les égalités de substitutions.

Dépôt : <https://github.com/Zellytog/Syst-me_formel_vibe_proving> (branche `main`).

Toutes les preuves sont complètes : aucun `Admitted`, et **aucun axiome**,
pas même l'extensionnalité fonctionnelle. Les vecteurs sont des objets finis
(des listes d'arguments), donc deux vecteurs dont les composantes coïncident
sont égaux par un simple lemme (`args_ext`).

## Compilation

Dépendances (testé avec ces versions) :

- Rocq 9.1.1 et la Stdlib Rocq 9.1.0 ;
- Equations 1.3.1 (`rocq-equations`) ;
- category-theory de John Wiegley, **version de développement** (testé au
  commit `db71856b9d4bc1e8964e38f9786270e0472fd6e1`, octobre 2026), installée
  de sorte que `From Category Require Import ...` fonctionne.

Les versions publiées de `coq-category-theory` sur le dépôt opam sont
anciennes et demandent un vieux Coq (d'où des contraintes comme
`ocaml < 4.12`). Il faut épingler le dépôt GitHub, dont le fichier opam
accepte Coq/Rocq ≥ 8.19 et < 9.2 et Equations 1.2 à 1.3 :

```sh
opam pin add -y coq-category-theory \
  "git+https://github.com/jwiegley/category-theory.git#db71856b9d4bc1e8964e38f9786270e0472fd6e1"
```

ou, sans opam pour cette bibliothèque (Equations doit être installée) :

```sh
git clone https://github.com/jwiegley/category-theory.git
cd category-theory && git checkout db71856b9d4bc1e8964e38f9786270e0472fd6e1
make -j && make install
```

```sh
make
```

**Temps de compilation.** La plupart des fichiers compilent en quelques
secondes, mais `theories/SetTheory/` (IZFε et sa conservativité sur IZF)
demande à lui seul **une vingtaine de minutes** sur une machine ordinaire
(compilation séquentielle) : `IZFSound.v`, `IZFSchema.v`, `IZFCons.v`,
`IZFRepl.v`, `IZFRecW.v`, `IZFRecX.v` et `IZFRec.v` prennent chacun de une
à trois minutes, et CC et DC dans IZF (`IZFChoice*.v`) environ quatre minutes
de plus (`IZFChoice2.v` et `IZFChoice4.v` près de deux chacun). La récursion de Knaster–Tarski (`IZFKT.v`) prend près de deux minutes. Les dérivations y sont faites dans la syntaxe profonde,
et les vérifications de conversion entre instances des gros gabarits
(celui de rec en particulier) sont coûteuses. `make -j` aide peu, la chaîne
étant presque linéaire. Le modèle V(E) (`theories/VE/`) compile en une
minute environ, dont une cinquantaine de secondes pour `Sound.v` (les vérifications de la forme propre des schémas CC et DC en prennent l'essentiel) ; le cadre Mem-SCA (`VE/MemSCA.v`) en demande environ cinq, et la couche DC (`VE/DC.v`) une. Les extensions par définition
(`Extensions/Definitional.v` et `DefSound.v`) compilent en environ huit
secondes (deux et six), et le théorème de traduction (`Extensions/TrGraph.v`)
en sept secondes. Les triposes (`Models/Tripos.v`, `TriposRep.v`, `CCCGen.v`,
`TriposModel.v`, `Free/CCCFree.v`, `Free/TriposFree.v`) compilent en une quinzaine de secondes,
dont neuf pour `TriposModel.v` et moins d'une pour `TriposRep.v` ; Q[E] (`Models/QE.v`) en deux secondes, et
son instance du système libre (`Free/QEFree.v`) en une douzaine ; les
pré-assemblées (`Models/PreAsm.v`, `Free/PreAsmFree.v`) en deux secondes, et
PreAsm[E] à morphismes partiels (`Topos/PreAsmP.v`) en trois secondes, et
PreAsm[E,T] (`Topos/PreAsmT.v`) et PreAsmTot[E] (`Topos/PreAsmQ.v`) en un
peu plus d'une seconde chacun. La normalisation forte et la confluence (`theories/Normalization/`)
compilent en quatre secondes environ au total, dont moins de deux pour
`Confluence.v`. Le noyau de l'assistant (`theories/Assistant/`) compile en
sept secondes environ, dont trois pour les exemples vérifiés par
`vm_compute` ; `Extract.v` y écrit le noyau extrait
(`assistant/extracted/kernel.ml`). Les mesures de la phase 4
(`assistant/bench/run.sh`) prennent environ deux minutes, dont l'essentiel
pour `vm_compute` sur les plus grandes instances. Le front-end
(`assistant/`, `dune build`) compile en quelques secondes et vérifie le
corpus en quelques millisecondes ; le corpus généré en Rocq
(`assistant/corpus/rocq/build.sh`, 13 fichiers) compile en cinq secondes
environ, et `assistant/check.sh` prend environ six secondes.

## Organisation

Le développement est découpé en couches, chacune dans son dossier et
n'important que les couches inférieures. Les chemins logiques suivent les
dossiers : `SF.Syntax.Terms`, `SF.Calculus.System`, `SF.Logic.Judgment`, `SF.Functional.Arrow`, `SF.Quantifiers.Order`, `SF.Arithmetic.Arith`, `SF.SetTheory.Sets`, `SF.Extensions.Conservativity`, `SF.Models.Logic`, `SF.HA.Translation`, `SF.Fan.FT`, `SF.VE.Sound`, `SF.Free.Free`, `SF.Topos.PreAsmP`, `SF.Normalization.SN`, `SF.Checker.Raw`, `SF.Assistant.Kernel`.

### `theories/Syntax/` : la syntaxe

| Fichier | Contenu |
|---|---|
| `Spec.v` | `spec Srt := Spec (list spec) Srt`, contextes, variables typées `var Γ σ`, opérations `vl` / `vr` / `vsplit` sur `Θ ++ Γ`, principe d'induction `spec_rect'`, profondeur |
| `Terms.v` | signature, termes `tm Γ s` et arguments `args Γ Θ` (mutuels), renommages, affaiblissement `wk`, kits et traversée `trav`, application héréditaire `happ`, η-expansion `eta`, substitutions fonctionnelles internes `sub`, `subst` et leurs compositions |
| `Renaming.v` | calcul sur les variables (base `vsimpl`, tactiques `vcase` et `vsimp`), lois des renommages |
| `Traversal.v` | extensionnalité des kits, interaction traversée/renommage, naturalité de `happ` |
| `Eta.v` | lois η de l'application héréditaire, substitution identité, `eta_subst`, `happ_subst`, `ren_as_subst` |
| `Composition.v` | composition des traversées, **lemme de substitution héréditaire** `happ_commutes`, associativité `subst_subst` |
| `Vectors.v` | **vecteurs** `vec Γ Δ := args Δ Γ`, `vsubst`, `vcomp`, `vid`, `vcat`, `vup`, `vren`, `vpre`, leur algèbre par de vraies égalités, tactique `asimpl` |
| `Syn.v` | **la catégorie syntaxique** (instance `Category` de category-theory) et sa structure cartésienne fermée : `Syn_Terminal`, `Syn_Cartesian`, `Syn_Closed` |
| `Examples.v` | le λ-calcul comme signature, la règle β écrite avec des métavariables et instanciée par un vecteur, un exemple de substitution réellement héréditaire |

### `theories/Calculus/` : les systèmes de calcul

| Fichier | Contenu |
|---|---|
| `System.v` | relations entre termes (`trel`) et leur extension aux vecteurs (`arel`) ; **système de calcul** : relation d'équivalence `conv` telle que `t ~ t'` et `v ≃ v'` impliquent `t[v] ~ t'[v']` ; décidabilité ; propriétés dérivées (stabilité par renommage, congruence pour les symboles et les variables, compatibilité avec `happ` et `vcomp`) |
| `Rules.v` | règles (couples de termes dans un contexte de métavariables), système **engendré** par une famille de règles, instances, minimalité (`generated_least`) |
| `SynConv.v` | **la catégorie syntaxique modulo un système de calcul**, cartésienne fermée : `SynConv`, `SynConv_Terminal`, `SynConv_Cartesian`, `SynConv_Closed` |
| `Examples.v` | le λ-calcul modulo β : une instance de β, la conversion sous un lieur, la CCC `Lambda_beta` |

### `theories/Logic/` : les systèmes logiques

| Fichier | Contenu |
|---|---|
| `Judgment.v` | formules (termes de sorte `P`), **règles de déduction** (contexte de métavariables, prémisses pouvant étendre le contexte de termes et les hypothèses, conclusion), **dérivabilité** `deriv C P R Γ Ξ φ` (axiome, conversion modulo `C`, instances de règles), méta-théorèmes génériques : affaiblissement des hypothèses `deriv_weaken`, réindexation `deriv_subst` (dont l'affaiblissement du contexte `deriv_wk`), coupure `deriv_cut` ; la règle d'un théorème (`thm_rule`) ; systèmes logiques `logic` |
| `Propositional.v` | classes de connecteurs `HasImp`, `HasAnd`, `HasOr`, `HasTop`, `HasBot` ; familles de règles par connecteur, tiers exclu ; combinaison `rsum` et inclusion `Includes` ; `ipc_rules`, `cpc_rules` ; règles dérivées de déduction naturelle (`imp_I`, `imp_E`, `and_I`, `and_E1`, `and_E2`, `or_I1`, `or_I2`, `or_E`, `top_I`, `bot_E`, `excluded_middle`) |
| `Examples.v` | une signature propositionnelle, des dérivations en logique intuitionniste et classique (¬¬A ⊢ A), réindexation et coupure en action |

### `theories/Functional/` : la couche fonctionnelle

| Fichier | Contenu |
|---|---|
| `Arrow.v` | classe `Functional` : **relation** `Arr a b c` (« c est une sorte flèche de a vers b ») au lieu d'une opération partielle, symboles `s_lam`, `s_app` indexés par un témoin ; schémas β et η, familles `beta_rules`, `eta_rules`, systèmes `beta_system`, `beta_eta_system` ; conversions dérivées `beta_conv` (app(λx.t, u) ~ t[u/x]) et `eta_conv` |
| `Graded.v` | **bornes** `bound` : un entier (coercion `fin`) ou `omega`, avec `blt`/`ble` ; graduation (n,p) comme donnée `gr`, cohérence avec `Arr` (`garr`), systèmes d'ordre (n,p) (`Bounded` : sortes sous la borne, flèches du bord présentes), sortes `quantifiable`, grade de `P` ; `predicate_sort` : les prédicats sur une sorte quantifiable existent |
| `Examples.v` | le λ-calcul simplement typé (β, η, graduation) ; un système **tronqué** d'ordre (1,0), avec N et les N^k → N, sans sorte (N → N) → N |

### `theories/Quantifiers/` : quantificateurs et logiques d'ordre (n,p)

| Fichier | Contenu |
|---|---|
| `Quant.v` | classes `HasForall s`, `HasExists s`, `HasEq s` (lieurs `Spec [Spec [ι s] P] P` et égalité) ; schémas ∀I/∀E, ∃I/∃E, réflexivité et transport ; règles dérivées `all_I`, `all_E`, `ex_I`, `ex_E`, `eq_refl_d`, `eq_subst`, `eq_sym_d`, `eq_trans_d` |
| `Order.v` | classe `Quantifiers n p` : symboles ∀, ∃, = **indexés par une preuve de quantifiabilité** ; familles de règles restreintes aux sortes quantifiables ; `iorder_rules`, `corder_rules` ; règles dérivées `qall_I`, `qall_E`, `qex_I`, `qex_E`, `qeq_refl`, `qeq_subst`, `qeq_sym`, `qeq_trans` |
| `Examples.v` | une logique du premier ordre vue comme logique d'ordre (1,1) : D quantifiable, Pr non ; instanciation, échange de ∀, ∃∀ ⊢ ∀∃, chaîne d'égalités |

### `theories/Arithmetic/` : systèmes arithmétiques

| Fichier | Contenu |
|---|---|
| `Arith.v` | classe `Arithmetic N r` : 0, S et des récurseurs `rec_s : [s, [N, s] → s, N] → s` **indexés par une preuve de `rec_ok r s`** (grade (m,0) avec m < r) ; règles de calcul rec(z, st, 0) ~ z et rec(z, st, S m) ~ st[m, rec(z, st, m)], système `arith_system` ; conversions dérivées `rec_zero_conv`, `rec_succ_conv` ; règles de déduction : schéma de récurrence (`ind_rules`) et S t ≠ 0 (`peano_rules`) ; règles dérivées `induction` et `succ_neq_zero` |
| `Inductive.v` | **types inductifs à arités finies** : une famille de sortes Wᵢ indexée par un type quelconque, chaque Wᵢ décrite par une liste de constructeurs, chaque constructeur par une liste de booléens (`true` : paramètre de sorte N, `false` : argument récursif) ; classe `Inductives` (constructeurs, récurseurs rec_{i,s} dont le pas reçoit chaque sous-terme et la valeur de l'appel récursif) ; règles de calcul `wrec_rules` et conversion dérivée `wrec_conv` ; récurrence `wind_rules` et règle dérivée `windI` ; les équations de rec comme règles de déduction (`weq_rules`) |
| `Examples.v` | une arithmétique d'ordre (1,1) à récursion de hauteur 1 (seul rec_N existe : récursion primitive) ; prédécesseur et addition, leurs calculs, injectivité de S, 1 ≠ 0, et 0 + t = t par récurrence |

### `theories/SetTheory/` : théorie des ensembles en déduction modulo

| Fichier | Contenu |
|---|---|
| `Sets.v` | classe `SetSig` : ∈, ∅, ω, paire, ⋃, 𝒫, compréhension `[V, [V] → P] → V`, remplacement `[V, [V] → V] → V`, description ι `[[V] → P] → V` ; **les axiomes d'appartenance sont des règles de calcul** (`mem_rules` : x ∈ ∅ ~ ⊥, x ∈ {a,b} ~ x = a ∨ x = b, x ∈ ⋃a ~ ∃y. y ∈ a ∧ x ∈ y, x ∈ 𝒫a ~ ∀z. z ∈ x ⇒ z ∈ a, x ∈ ω ~ x = ∅ ∨ ∃y. y ∈ ω ∧ x = S(y), x ∈ {z ∈ a ∣ φ} ~ x ∈ a ∧ φ(x), y ∈ {F(x) ∣ x ∈ a} ~ ∃x. x ∈ a ∧ y = F(x)) ; conversions dérivées `mem_empty`, `mem_pair`, `mem_union`, `mem_power`, `mem_omega`, `mem_compr` ; règles de déduction extensionnalité et description (`set_rules`), règles dérivées `extensionality`, `description` |
| `Examples.v` | une théorie des ensembles d'ordre (1,1) : ∅ est vide, a ∈ {a, b}, {z ∈ a ∣ φ} ⊆ a, a ∈ 𝒫(a), **Russell restreint** ({z ∈ a ∣ z ∉ z} ∉ a, preuve intuitionniste), {z ∈ a ∣ ⊤} = a par extensionnalité, ι z.(z = a) = a par description |
| `IZFe.v` | **IZFε** (d'après les notes « Notes on IZFε ») : sortes V, Pr ; ε primitive, ∈, ⊆, ≃ définies par axiomes ; ∅, ω, paire, ⋃, P faible ; la séparation, le remplacement et rec sont des **lieurs** (Sep : [V, [V] → Pr] → V, Repl : [V, [V, V] → Pr] → V, Rec : [[V] → Pr, [V, V] → Pr, V] → V), ce qui remplace la hiérarchie de langages Lₙ ; logique intuitionniste du premier ordre sur V avec l'égalité de Leibniz (intensionnelle) ; les axiomes sont des règles sans prémisse, les schémas des règles à métavariables de formule : **IZF⁻ε** (`izfm_rules`, déf. 1.3.2) et **IZFε** (`izfe_extra`, déf. 1.3.3) |
| `IZFeBasic.v` | premiers développements dans IZF⁻ε : instances d'axiomes (`axm`), application d'un lemme ouvert par un vecteur de termes (`use`) ; lemmes 1.5.1 à 1.5.6 : x ⊆ x par ε-induction (`sub_refl`), a ε x → a ∈ x (`eps_mem`), (∀a. a ∈ x → a ∈ y) → x ⊆ y (`sub_of_mem`), 1.5.4 sans récurrence (`sub_mem_trans`), **transitivité de ⊆ par ε-induction sur le terme du milieu** (`sub_trans_all`, `sub_trans`), ≃ symétrique et transitive (`eqv_sym`, `eqv_trans`), x ⊆ y ↔ ∀a. a ∈ x → a ∈ y (`mem_of_sub`, `sub_iff_mem`) |
| `IZFeExt.v` | axiome/lemme 1.5.8 : extensionnalité pour les formules de L_IZF (prédicat `lizf` : ∈, ⊆, ≃ entre variables, connecteurs, ∀/∃ sur V). Congruence de ∈, ⊆, ≃ pour ≃ (`congr_gen`) ; relation `erel` entre substitutions, stable par affaiblissement et par passage sous un lieur (`erel_up`) ; **théorème `ext_lizf`** : si w ≃ w′ point par point, Ξ ⊢ φ[w] entraîne Ξ ⊢ φ[w′], par récurrence sur φ (le cas ⇒ utilise la récurrence dans l'autre sens) ; corollaire `ext_lizf1` : a ≃ b, φ(a) ⊢ φ(b). Aucun axiome |
| `IZFeIZF.v` | **théorème 1.5.9 : IZF⁻ε étend IZF** (`izfm_extends_izf`), IZF étant lu dans L_IZF avec ≃ pour égalité : réflexivité et transport de l'égalité (`izf_refl`, `ext_lizf1`) ; extensionnalité, paire, réunion, parties (a ⊆ x → a ∈ p, par séparation puis partie faible), vide, infini (successeur caractérisé par z ∈ m ↔ z ∈ n ∨ z ≃ n), chacun comme formule close (`izf_ext`, `izf_pair`, `izf_union`, `izf_power`, `izf_empty`, `izf_inf`) ; séparation, collection et ∈-induction prouvées pour une métavariable **extensionnelle** (`izf_sep`, `izf_coll`, `izf_ind` sous `ExtP`, `ExtR`), puis instanciées par toute formule de L_IZF avec paramètres (`izf_sep_lizf`, `izf_coll_lizf`, `izf_ind_lizf`), l'hypothèse venant de 1.5.8 (`ext_inst`, `extR_inst`) ; stabilité de L_IZF par renommage (`lizf_ren`). Aucun axiome |
| `IZF.v` | **IZF comme théorie à part** : signature `zsym` (∈ seul, connecteurs, ∀/∃ sur V, égalité de Leibniz sur V), logique intuitionniste d'ordre (1,1), axiomes `izf_rules` : extensionnalité, paire, réunion, parties (a ⊆ x → a ∈ p), infini (ensemble inductif), séparation, collection, ∈-induction (schémas à métavariable de formule) |
| `IZFTr.v` | **traduction τ de IZF⁻ε dans IZF** (élimination des définitions) : un terme t de sorte V devient son **graphe** D_t (une formule à variable 0 pour la valeur), une formule une formule ; ε et ∈ deviennent ∈, ⊆ l'inclusion, ≃ et = l'égalité ; chaque symbole est l'instance d'un **gabarit** (`Frel`, `Fpair`, `Funion`, `Fpower` (ensemble des parties), `Fsep`, `emptyT`, `omegaT` (plus petit point fixe z ∈ y ↔ z vide ∨ ∃b ∈ y. z = S(b)), `Frepl`) ; Repl est traduit par la **construction totale** de 1.5.11, y ≜ {z ∣ (∀α ∈ a. ∃!β. R(α, β)) ∧ ∃α ∈ a. R(α, z)} (`FnAt`, `ExIn`), Rec par la **construction des essais**, y ≜ {z ∣ ∃f. f essai ∧ ∃v. ⟨a, v⟩ ∈ f ∧ z ∈ v} (`Frec` ; un essai est un ensemble de couples de Kuratowski fonctionnel, clos vers le bas et correct : f(b) est l'ensemble de remplacement total pour R_f(α, β) ≜ ψ(f(α), β) ; l'argument φ ne sert pas) ; commutation aux renommages (`tr_ren`) |
| `IZFLog.v` | outils de dérivation dans IZF : règles sur ↔, ∀E/∃I en la variable 0, instanciation de deux variables (`inst2`, `zall2_E`), et **théorème de remplacement** (`repl`) : remplacer les prédicats unaires et binaires d'un gabarit par des prédicats équivalents donne une formule équivalente |
| `IZFVal.v` | **les graphes sont totaux et fonctionnels** dans IZF (`Tot`, `Fun`) : pour chaque gabarit, sous l'hypothèse que ceux de ses arguments le sont ; unicité de ∅, de S(n) et de ω (par ∈-induction) ; **existence de l'ensemble de remplacement** sans hypothèse (`tot_repl` : séparation de {α ∈ a ∣ Fn}, collection sur cet ensemble, puis séparation) |
| `IZFOmega.v` | **existence de ω** dans IZF : à partir d'un ensemble inductif w, N ≜ {n ∈ w ∣ n appartient à tout ensemble inductif} est le plus petit point fixe (`tot_omega`) |
| `IZFRecV.v` | **rec dans IZF, première partie** : couples de Kuratowski (existence `op_ex`, injectivité `op_inj`, intuitionniste) ; congruence de l'ensemble de remplacement total pour des relations égales sur b (`fn_cong`, `ex_cong`, `step_cong`, `step_uniq`) ; **unicité des essais** : deux essais s'accordent partout (`att_uniq`, par ∈-induction) ; un critère pour être un essai (`att_intro`) ; une réunion d'essais est un essai (`un_build`, `un_att`) ; fonctionnalité du graphe de rec (`fun_rec`) |
| `IZFRecW.v` | **rec dans IZF, seconde partie** : ajout d'un couple ⟨a, v⟩ à un essai défini sur a, v étant la valeur correcte (`ext_build`, `ext_att`) ; **existence d'un essai défini en tout a** (`att_ex`, par ∈-induction : collection des essais, séparation, réunion, ajout du couple) ; totalité du graphe de rec (`tot_rec`) |
| `IZFTrSem.v` | sémantique de la traduction dans les contextes d'ensembles (`vctx`) : le graphe de tout terme est total et fonctionnel (`tf_term`) ; **lemme de substitution** (`subst_tr`) : si chaque variable x est la valeur de w(x), τ(t[w]) ↔ τ(t) |
| `IZFSound.v` | correction des règles traduites : quantificateurs (`allE_sound`, `exI_sound`, via τ(φ[t]) ↔ ∃y. D_t(y) ∧ τ(φ)(y)), égalité (`eqR_sound`, `eqS_sound`) ; **clôture universelle** des métavariables d'ensembles (`closure_inst`) ; formules de L_IZF : la traduction équivaut à la lecture directe (`pcanon`, `pcanon_tr`) ; les axiomes sans métavariable de formule, prouvés dans IZF : appartenance, inclusion, ≃, paire, réunion, parties, vide, ω (`ax_mem0` … `ax_omega0`, avec le graphe du successeur `suc_graph`) |
| `IZFSchema.v` | correction des **schémas** (séparation, collection, ∈-induction) : après clôture, la métavariable de formule n'est appliquée qu'à des variables, et τ commute **exactement** avec ces substitutions, qui sont des renommages (`tr_inst_var`) ; relation `schP` entre un schéma et son gabarit dans IZF (ensembles : variables, Sep, P, Repl, Rec), `sch_tr` : τ(ψ[W]) = gabarit[τ(W)] ; gabarits prouvés une fois pour toutes (`tmpl_sep`, `tmpl_coll`, `tmpl_ind`) |
| `IZFCons.v` | **théorème 1.5.13 pour IZF⁻ε** : toute dérivation de IZF⁻ε dans un contexte d'ensembles se traduit en une dérivation de IZF (`izfm_sound`, par récurrence sur la dérivation, règle par règle) ; **IZF⁻ε est conservative sur IZF** (`izfm_conservative`, `izfm_conservative_closed`) : une formule de L_IZF (∈, ⊆, ≃, ainsi que ε et l'égalité de Leibniz) prouvée dans IZF⁻ε, lue dans IZF, y est prouvée. Aucun axiome |
| `IZFRepl.v` | **conservativité, étape 2** : IZF⁻ε plus les axiomes de IZFε autres que rec (remplacement, {α ε a ∣ φ} ε P(a), a ε P(x) → a ⊑ x), la théorie `RIZFr`, est conservative sur IZF (`izfr_sound`, `izfr_conservative`, `izfr_conservative_closed`) ; gabarits et preuves dans IZF pour le remplacement (`tmpl_repl`, qui utilise la construction totale) et la partie séparée (`tmpl_sp`), axiome clos des parties (`ax_power_sub0`). Aucun axiome |
| `IZFRecX.v` | le graphe de rec lu sur un essai f défini en a, de valeur v : z ∈ v ↔ z ∈ rec(a) (`recv_iff`), w = rec(a) ↔ w = v (`eqr_iff`), β ε rec(a) ↔ β ∈ v (`epsr_iff`), et (∃w. w = rec(α) ∧ ψ(w, β)) ↔ R_f(α, β) (`chi_rf`) |
| `IZFRec.v` | **conservativité, étape 3 : IZFε tout entier est conservative sur IZF** (`izfe_sound`, `izfe_conservative`, `izfe_conservative_closed`, théorème 1.5.13). Dans l'axiome de rec, ψ est appliquée au terme rec(α) : on passe par une variante (`ArecV`) où ψ(rec α, β) devient ∃w. w = rec(α) ∧ ψ(w, β), qui entraîne l'axiome en logique pure (`rec_var`, avec `eqL` et la monotonie de ∃!, `exu_mono`) et dont la traduction est l'instance d'un gabarit de IZF (`sch_rec`, `tmpl_rec`). Aucun axiome |
| `IZFeCC.v` | **IZFε + le choix dénombrable** (forme bornée) : le schéma `A_cc`, à paramètres X et φ, (∀n. n ε ω ⇒ ∃y. y ε X ∧ φ(n, y)) ⇒ ∃f. (∀n. n ε ω ⇒ ∃y. y ε X ∧ ⟨n, y⟩ ε f ∧ φ(n, y)) ∧ (f fonctionnelle) ∧ (f ⊆ ω × X) ; la théorie `RIZFeC` |
| `IZFeDC.v` | **IZFε + le choix dépendant** (forme bornée) : le schéma `A_dc`, à paramètres X et φ, (∀x. x ε X ⇒ ∃y. y ε X ∧ φ(x, y)) ⇒ ∀x₀. x₀ ε X ⇒ ∃f. (∀n. n ε ω ⇒ ∃y. y ε X ∧ ⟨n, y⟩ ε f) ∧ (f fonctionnelle) ∧ (f ⊆ ω × X) ∧ ⟨∅, x₀⟩ ε f ∧ (∀n y y'. ⟨n, y⟩ ε f ⇒ ⟨S(n), y'⟩ ε f ⇒ φ(y, y')) ; la théorie `RIZFeD` |
| `IZFChoice.v` | **outils pour CC et DC dans IZF** (dans IZF⁻ε) : appartenance à une paire (`pair_mem`), extensionnalité (`ext_mem`), singletons et paires définis par des formules (`sg_of_eqv`, `eqv_of_sg`, `pr_of_eqv`, `eqv_of_pr`) ; **le couple de Kuratowski défini par une formule** Op(p, a, b) (`OpF`), sa congruence pour ≃ (`op_congr`, par 1.5.8), le couple ⟨a, b⟩ en est un (`op_base`), **injectivité intuitionniste** (`op_inj1`, `op_inj2`) ; le successeur (`eps_suc`, `suc_mem`, `suc_eqv_inj`), **pas de 2-cycle pour ∈** (`nocycle`, par ε-induction) ; **sur ω, ≃ entraîne l'égalité de Leibniz** (`nat_leib`, par ε-induction) ; **ω défini par une formule**, Nat(w) := w est inductif et inclus dans tout inductif (`NatF`), ω est inductif (`ind_omega`), et Nat(w) donne w ⊆ ω (`nat_sub_omega`) et ω ⊆ w (`omega_sub_nat`, par ε-induction) |
| `IZFChoice2.v` | **CC de IZF**, énoncé dans L_IZF (`IZF_cc` : ∀w. Nat(w) → ∀X. (∀n ∈ w ∃y ∈ X. φ(n, y)) → ∃f. totalité avec Op, fonctionnalité pour ≃, f ⊆ w × X) ; l'extensionnalité en le second argument (`ExtR2`) ; un élément de f est ≃ à un ⟨n₀, y₀⟩ ε f (`rep_l`) ; la totalité, le domaine et la fonctionnalité (`cc_tot_l`, `cc_sub_l`, `cc_fun_l`, ce dernier par `nat_leib`) à partir du schéma ε |
| `IZFChoice3.v` | **IZFε + CC prouve le choix dénombrable de IZF** (`izf_cc`, puis `izf_cc_lizf` pour toute formule de L_IZF avec paramètres) ; `ExtR2` pour les formules de L_IZF (`extR2_inst`) |
| `IZFChoice4.v` | **DC de IZF**, énoncé dans L_IZF (`IZF_dc` : départ ⟨∅, x₀⟩ ∈ f, pas Succ(m, n) ∧ ⟨n, y⟩ ∈ f ∧ ⟨m, y′⟩ ∈ f ⇒ φ(y, y′)) ; congruence de Succ (`succ_congr`) ; les composantes (`dchyp_l`, `dc_tot_l`, `dc_start_l`, `dc_step_l` : n₁ ≃ S(n₀) donne n₁ = S(n₀) par `nat_leib`) |
| `IZFChoice5.v` | **IZFε + DC prouve le choix dépendant de IZF** (`izf_dc`, `izf_dc_lizf`) |
| `IZFKT.v` | **récursion sur ℕ par Knaster–Tarski, dans IZF⁻ε** (sans remplacement ni rec) : pour a ε B et g : B → B (métavariable de terme [V] → V), il existe L avec ⟨∅, a⟩ ε L, clos par ⟨n, y⟩ ↦ ⟨S n, g(y)⟩, total sur ω, fonctionnel pour l'égalité de Leibniz et inclus dans ω × B (`kt_rec`) ; L est le plus petit point fixe, {z ε A ∣ ∀X ε P(A). Cl(X) → z ε X}, avec A ⊇ ω × B obtenu par collection ; principe d'induction par le faible powerset (`lfp_ind`), clôture (`clos_start`, `clos_step`), inversion (`inv_L`, `inv2`), totalité et fonctionnalité par ε-induction (`tot_L`, `fun_L`), injectivité de Leibniz du couple et du successeur (`opair_inj1`, `opair_inj2`, `suc_inj`). Justifie le remplacement de rec par cette construction dans les notes : IZFε sans rec est `RIZFr` |

### `theories/Extensions/` : extensions et conservativité

| Fichier | Contenu |
|---|---|
| `Conservativity.v` | le cadre **abstrait**, pour des systèmes logiques sur des signatures quelconques : jugements `judg` (Γ, Ξ, φ), validité, classes de jugements (`jall`, `jincl`, `junion`, `jgoals`) ; **traductions** de jugements, traductions saines, forme structurée `strans` (contexte, formules, hypothèses ajoutées) ; **extensions** (traductions saines), identité et composition ; **conservativité** `conservative` et **conservativité partielle** `conservative_on E K` ; monotonie, union, composition et sa réciproque ; deux méthodes de preuve : `conservative_by_retraction` (une traduction saine en sens inverse) et `conservative_by_translations` (une traduction par jugement, comme la A-traduction de Friedman) |
| `RuleExt.v` | extensions par règles sur une même signature : inclusion de systèmes de calcul `sys_le`, monotonie de la dérivabilité `deriv_mono`, extension identité `rule_extension` ; **règles admissibles** et `admissible_conservative` (des règles admissibles donnent une extension conservative) ; la règle d'un théorème prouvé est admissible (`thm_rule_admissible`) |
| `Interpretation.v` | **interprétations** de signatures (sortes ↦ sortes, symboles ↦ termes), morphismes de signatures comme cas particulier ; traduction des spécifications `smap`, des contextes `cmap`, des termes `itm`/`tr` (par substitution héréditaire) ; interprétations de systèmes logiques avec **prédicats de relativisation** D_σ, hypothèses de relativisation `rel_hyps`, traduction des jugements `jtr` ; une interprétation saine donne une extension |
| `Commute.v` | **commutation de la traduction avec la substitution** : `tr_vsubst` (⟦t[v]⟧ = ⟦t⟧[⟦v⟧]) et `itm_happ` (⟦happ σ u b⟧ = happ ⟦σ⟧ ⟦u⟧ ⟦b⟧) ; lemme de traversée pour des kits reliés par la traduction (`ktr`, `itm_trav_mut`), récurrence sur la profondeur (`itm_happ_all`) ; renommages (`itm_ren_mut`, `ren_itm_mut`) et extensionnalité |
| `Soundness.v` | **correction des interprétations** : le système de L2 tiré en arrière (`pullback`) est un système de calcul, d'où la préservation des conversions dès qu'elle vaut sur les règles génératrices (`interp_conv`) ; `interp_sound` : conversions et règles préservées ⇒ traduction des jugements saine ; critère schématique `srule_sound` pour les règles dont les prémisses n'étendent pas le contexte |
| `Criterion.v` | **critère schématique général** : traduction d'une règle (`tr_rule`), dont les prémisses à variables propres deviennent des prémisses sur ⟦Λ⟧ avec les hypothèses de relativisation D(x) des nouvelles variables (`rel_ext`) ; `rule_tr_sound` : si la traduction d'une règle de L1 est une règle de L2, ses instances traduites sont admissibles ; transport des dérivations de ⟦Λ ++ Γ⟧ vers ⟦Λ⟧ ++ ⟦Γ⟧ (`deriv_ren`, `capp`), traduction des η-expansés (`itms_eta`) |
| `Admissible.v` | **correction par admissibilité** sur une classe de contextes Q : `tr_rule_adm F Q r` (la règle traduite est admissible dans L2 pour les contextes de Q, sous les hypothèses de relativisation) ; une règle de L2 l'est pour elle-même (`tr_rule_adm_rule`) ; `interp_sound_on` : conversions préservées, Q stable par les extensions des prémisses, toutes les règles traduites admissibles ⇒ tout jugement prouvable de contexte dans Q a une traduction prouvable |
| `Same.v` | **interprétations qui ne changent pas les sortes** : la même chaîne (traduction, commutation avec la substitution et l'application héréditaire, préservation des conversions, traduction des règles avec relativisation, correction par admissibilité `interp_sound_on`) sans `smap` ni `cmap`, donc sans rien à réduire quand les spécifications des symboles sont génériques ; les termes sans quantificateur sont traduits en eux-mêmes (`tr_pure`) |
| `Definitional.v` | **extensions par définition, la traduction** : signature étendue `xsym` (Sym + un symbole f : Df → b), plongement `emb` ; traduction par **continuations syntaxiques** `tr t Δ r w sp K` (la valeur de t, sous l'environnement w et appliquée à la pile sp, est passée à la formule à trou K ; f(u⃗) devient ∃y. φ(u⃗*, y) ∧ K[y]) ; positions « flottantes » (termes sans lieur, l'existentielle remonte) et « locales » (formules, traduites sur place) ; **couche du bord** : une vue des symboles (`symview` : lambda, app, autre) et une **pile d'arguments en attente** (`spine`) : app(F, u) évalue u puis traduit F avec sa valeur en attente, un lambda devant une pile non vide lie sa variable à la valeur de tête (le β-redex est contracté), toute autre tête reçoit la pile appliquée (`spK`, `apps`) ; commutation avec la substitution de l'environnement (`tr_vsubst`) ; une formule de L est traduite en sa forme β-réduite, convertible à elle-même si le calcul de L contient β (`tr_emb`, `el_emb`) |
| `DefSound.v` | **conservativité d'une extension par définition** : congruence des continuations (`tr_cong`), remplacement des équivalents dans une formule de L (`repl`), **ouverture** d'une valeur par la totalité et l'unicité (`open_mut`, avec pile ; `ex_det`), **lemme de substitution** comme relation logique (`hoistA_mut` pour des composantes termes, `hoistF_mut` avec des composantes formules), traduction des dérivations (`el_sound`) ; théorème `definitional_conservative` : si L ⊢ ∃y φ(x⃗, y) et L ⊢ φ(x⃗, y), φ(x⃗, y') ⇒ y = y', alors L + f + φ(x⃗, f(x⃗)) est conservative sur L pour les jugements de contexte du premier ordre, λ et app compris, sous l'hypothèse `HC'` (la traduction respecte le calcul de L') ; **le calcul de L'** : réécriture en contexte (`cstep`, `cconv`, contenue dans le calcul engendré : `cconv_generated`), respect de β (`beta_TRel`), de η (`eta_TRel`), des règles de calcul de L à métavariables du premier ordre (`rule_TRel`) et congruence (`TRel_tsym`, `TRel_tvar`), d'où `cconv_eqv` et le théorème `definitional_conservative_cc`, sans hypothèse sur la traduction ; congruences `cong_atom`, `cong_and`, `cong_ex` ; calcul trivial (`triv_conv`) |
| `TrGraph.v` | **traductions par graphes** (théorème de traduction général du § 14, **prouvé**, sans axiome) : chaque sorte de L1 reçoit un bloc de sortes quantifiables de L2 et une égalité E_s (équivalence partielle, domaine D_s := E_s(x⃗, x⃗)) ; un terme se traduit par son **graphe** (formule de L2 sur les valeurs du résultat), un corps sous des lieurs par une variable de graphe (`gspec`), un symbole par un **gabarit** à une variable de graphe par argument (`tr`, `tra`) ; relation logique de Kripke sur les graphes (`RelG`) ; obligations : E_s équivalence partielle, gabarits bons, conversions et règles préservées (`obligations`) ; théorèmes `translation` (toute dérivation se traduit, pour toute substitution bonne par des graphes ; L2 n'a besoin que de ⇒ et ∧) et `translation_first_order` (contextes du premier ordre : L2 ⊢ x⃗ ∣ D(x⃗), τ(Ξ) ⊢ τ(φ) ; L2 a ∀, ∃ aux sortes des blocs) ; preuve : commutation de la traduction avec la substitution, forme canonique (`tr_canon_eq`, via la traduction des η-expansés), monotonie de la relation logique dans les mondes et lemme fondamental (`fundamental`), puis récurrence sur la dérivation. **Symboles logiques standard** : obligations remplies une fois pour toutes, symbole par symbole (`gab_ok1`) et règle par règle (`rule_ok`), pour ⇒, ∧, ∨, ⊤, ⊥ et le tiers exclu envoyés sur ceux de L2 (`imp_rules_ok`, …, `em_rules_ok`), ∀/∃ relativisés par D_s (`all_rules_ok`, `ex_rules_ok`, gabarits `gab_all`, `gab_ex`), = traduite par ∃x⃗ y⃗. t(x⃗) ∧ u(y⃗) ∧ E(x⃗, y⃗) (`eq_rules_ok`, `gab_eq`) ; la variable de valeurs devient le graphe singleton (`sing_rel`). **Conversions** : `conv_ok_generated` réduit `conv_ok` aux règles génératrices du calcul de L1 (système `relsys` des termes à traductions reliées ; la relation logique est une équivalence partielle à toute spécification, `RelG_per`) |
| `Examples.v` | IPC ⊆ CPC ; IPC + (φ ⊢ ¬¬φ) est conservative sur IPC par admissibilité ; un morphisme de signatures (ajout d'un atome), le calcul de sa traduction, et la **correction** de l'interprétation de IPC dans IPC sur la signature agrandie (`incl_sound`), vérifiée règle par règle |

### `theories/Models/` : modèles

| Fichier | Contenu |
|---|---|
| `Calculus.v` | **modèle d'un système de calcul** dans une CCC : un morphisme de CCC depuis `SynConv` (`CartesianFunctor` et `ClosedFunctor` de category-theory, objet terminal préservé) ; interprétation dérivée des sortes (`sort_obj`), des symboles (`sym_mor`) et des termes (`sem`) ; deux termes convertibles ont la même interprétation (`sem_conv`), la substitution est la composition (`sem_vsubst`, `sem_tsym`) ; le **modèle syntaxique** (`syn_model`) |
| `Hyperdoctrine.v` | **hyperdoctrines de Heyting** : préordres de prédicats indexés par les objets, opérations ⊤ ⊥ ∧ ∨ ⇒, réindexation monotone, fonctorielle et compatible avec la structure de Heyting ; calcul dans une fibre |
| `Logic.v` | **modèle d'un système logique** (`lmodel`) : un modèle du calcul, une hyperdoctrine, un **prédicat générique** T au-dessus de ⟦P⟧ ; interprétation ⟦φ⟧ := M(φ)*(T), validité ⋀⟦Ξ⟧ ≤ ⟦φ⟧ ; **correction** (`soundness`) ; compatibilité des connecteurs avec la structure de Heyting (`bin_compat`, vérifiable sur la formule générique : `bin_compat_generic`) ; les règles de IPC sont saines dans tout modèle compatible (`ipc_sound`), le tiers exclu dans tout modèle booléen (`em_sound`) |
| `Quantifiers.v` | **structures de quantification** sur une sorte s (`qstruct`) : ∀_Γ et ∃_Γ adjoints à droite et à gauche à la réindexation le long de la projection M(Γ × [ι s]) → M Γ, avec Beck–Chevalley ; compatibilité des symboles (`all_compat`, `ex_compat`) ; correction de ∀I, ∀E, ∃I, ∃E (`all_sound`, `ex_sound`), Frobenius pour ∃E étant une conséquence ; le modèle syntaxique porte ces structures (`syn_qstruct`) |
| `Equality.v` | **égalité à la Lawvere** (`eqstruct`) : E_Γ, plus petit prédicat vrai le long de la diagonale δ : Γ × [ι s] → Γ × [ι s] × [ι s] ; ⟦t = u⟧ ≡ ⟨t, u⟩*(E_Γ) ; correction de la réflexivité et du transport (`eq_sound`) |
| `Order.v` | **modèles des logiques d'ordre (n,p)** : connecteurs compatibles, et une structure de quantification et d'égalité *pour chaque sorte quantifiable seulement* (`order_structure`) ; toutes les règles de la logique intuitionniste d'ordre (n,p) sont saines (`iorder_sound`), et celles de la logique classique dans un modèle booléen (`corder_sound`) ; `order_lmodel` |
| `Completeness.v` | le **modèle syntaxique** d'une logique contenant IPC : fibres = formules préordonnées par la prouvabilité, réindexation = substitution, T = la variable de [ι P] ; toute règle y est saine ; **complétude** (`completeness`) et équivalence entre prouvabilité et validité dans tous les modèles (`sound_complete`) |
| `SynOrder.v` | la **structure d'égalité du modèle syntaxique** : E_Γ := (x₁ = x₀), vraie le long de la diagonale par réflexivité, minimale par le transport (`syn_eqstruct`, `syn_eq_compat`) ; le modèle syntaxique de la logique intuitionniste d'ordre (n,p) porte une structure d'ordre (n,p) (`syn_order_structure`), d'où la **complétude structurelle** : valide dans tout modèle muni d'une structure d'ordre (n,p) ⇒ prouvable (`order_completeness`) |
| `Semantics.v` | **sémantique des termes dans une CCC** à partir de données concrètes (un objet par sorte, un morphisme ⟦dom σ⟧ → ⟦cod σ⟧ par symbole) : ⟦Θ → b⟧ := ⟦b⟧^⟦Θ⟧ (`ispec`), ⟦Γ⟧ := produit (`ictx`), ⟦t⟧ρ relatif à un environnement (`stm`, `sargs`, `stms`) ; extensionnalité, naturalité, renommage, η (`stms_eta`, `sargs_vid`) ; **lemme de substitution** ⟦t[v]⟧ρ ≈ ⟦t⟧ ∘ ⟦v⟧ρ (`stm_vsubst`), via un lemme de traversée pour les kits corrects et la correction de `happ` par récurrence sur la profondeur (`good_happ`) |
| `LLS.v` | **théorème de Lawvere–Lambek–Scott** : des données concrètes qui valident le calcul s'étendent en un morphisme de CCC `SynConv` → C (`lls_model`) ; foncteur (`lls_fun`), préservation du terminal, des produits (`sp_iso` : ⟦D ++ Γ⟧ ≅ ⟦Γ⟧ × ⟦D⟧, `lls_cartesian`) et des exponentielles (`eiso` : ⟦Γ^Δ⟧ ≅ ⟦Γ⟧^⟦Δ⟧, `lls_closed`) ; le modèle étend les données : `lls_sem` (un terme s'interprète par sa sémantique) et `lls_sym` (un symbole par le morphisme donné), à l'isomorphisme M[ι b] ≅ ⟦b⟧ près |
| `PSet.v` | **la catégorie `PSet` des setoïdes propositionnels** (équivalence à valeurs dans `Prop`), cartésienne fermée sans axiome ; objets discrets `disc A` (égalité de Leibniz), `PropS` (les propositions modulo ↔) |
| `SetModels.v` | **set-modèles** : l'hyperdoctrine des prédicats `phd` sur `PSet` (prédicats respectueux, implication point par point) ; pour tout modèle du calcul dans `PSet` et **toute** sorte, une structure de quantification (`set_qstruct`) et une structure d'égalité E⟨γ, a, b⟩ := a ≡ b (`set_eqstruct`) |
| `Tarski.v` | set-modèles **à partir de données** (un setoïde par sorte, un morphisme par symbole) : valeur ponctuelle `sval` ; pour un système **engendré par des règles, il suffit de valider les règles** (`pset_generated`) ; symboles logiques standard ⇒ modèle de la logique intuitionniste d'ordre (n,p) (`tarski_lmodel`) et correction tarskienne (`tarski_sound`) |
| `SetExamples.v` | le modèle standard de l'arithmétique d'ordre (1,1) de `Arithmetic/Examples.v` (N ↦ nat, rec_N ↦ `nat_rect`) ; 1 = 0 n'est pas prouvable, cohérence |
| `Frame.v` | **cadres d'évidence** (d'après Cohen–Miquey–Tate) : setoïde Φ de propositions, évidences, φ —e→ ψ ; identité, composition, ⊤, ∧, ⇒, ⋀ sur les **parties de Φ** (prédicats Φ → Prop, comme dans l'article) ; ⋀ indexé par un type **dérivé** (`fall` : ⋀ᵢ f(i) := ⋀{ψ ∣ ∃i. ψ ≡ f(i)}, polymorphe en univers, sans univers d'index fixé par le cadre) ; ⊥, ∨, ∃ **codés imprédicativement** avec leurs évidences ; changement d'index ; le cadre `prop_frame` (Φ = Prop, `prop_fall`) |
| `FrameModel.v` | **le tripos d'un cadre** (`fhd`) : prédicats X → Φ, ordre **uniforme** (une même évidence pour tous les points) ; pour tout modèle du calcul dans `PSet` et toute sorte, quantification ⋀/⋁ (`fqstruct`) et égalité de Leibniz E := ⋀_ψ (ψ a ⇒ ψ b) (`feqstruct`) |
| `FrameTarski.v` | modèles standard **à valeurs dans un cadre** : symboles logiques standard à ≡ près dans Φ (pour ⊥ et =, à **équivalence uniforme** près : `fequiv`) ⇒ modèle de la logique intuitionniste d'ordre (n,p) (`frame_lmodel`) ; correction **en réalisabilité** : une preuve donne une évidence uniforme (`frame_sound`, `frame_sound_closed`) |
| `FrameExamples.v` | le modèle standard de l'arithmétique repassé par la construction générique avec `prop_frame` ; cohérence par `frame_sound_closed` |
| `PCA.v` | **le cadre d'évidence d'une PCA** (`pca_frame`) : PCA donnée par une application partielle relationnelle et K, S (dont les applications partielles sont des fonctions, pour calculer les réalisateurs) ; expressions, évaluation, **abstraction** en S et K (`lam`, `lval`, `lam_ap`) ; identité, couples, projections ; Φ := parties de A, φ —e→ ψ := e envoie φ dans ψ, ⋀ par réalisateurs retardés (a·K) |
| `K1.v` | **K1, la PCA de Kleene sur ℕ** : les réalisateurs sont des codes de programmes d'un petit langage universel (entrée, constantes, couples de Cantor et projections, successeur, test à zéro, **appel universel**), exécutés par un interprète à carburant (`eval`) ; a·b ↓ c := le programme a sur b s'arrête sur c ; monotonie en carburant, **déterminisme** (`ap_det` : PCA au sens strict) ; K et S sont des programmes qui fabriquent des codes (gabarits `tpl`) ; l'équivalence avec les fonctions μ-récursives n'est pas prouvée |
| `Tripos.v` | **triposes au-dessus d'une catégorie cartésienne quelconque** (`tripos` ; la clôture n'est demandée que pour construire des modèles, d'où des triposes aussi sur des bases à exponentielles faibles) : une hyperdoctrine de Heyting, des quantificateurs ∀ ⊣ et ⊣ ∃ le long de *toutes* les projections X × Y → X avec Beck–Chevalley le long de *tous* les morphismes (sens non trivial demandé, l'autre déduit : `all_bc`, `ex_bc`), l'égalité de Lawvere sur chaque objet, un **prédicat générique** σ ∈ H(Ω) avec χ_p*(σ) ≡ p ; calcul à équivalence près (`peq`) ; **égalité avec paramètres** déduite de l'égalité sans paramètres par ∀ et Beck–Chevalley (`eq_least_param`) ; triposes booléens (`tboolean`) |
| `TriposRep.v` | **la présentation représentable d'un tripos** (`rep_tripos`) : fibre au-dessus de X = le homset C(X, Ω), préordonné par f ⊑ g ssi f*σ ≤ g*σ (`rle`), réindexation = précomposition ; connecteurs propositionnels par des **opérations internes** sur Ω (∧_Ω := χ(π₁*σ ∧ π₂*σ) : Ω × Ω → Ω, etc. : `andO`, `orO`, `impO`, `topO`, `botO`) composées point à point, ∀, ∃, = par χ ; prédicat générique id_Ω, χ = identité ; **équivalence avec le tripos de départ** (`tripos_rep_equiv`) : χ et (−)*σ sont inverses à ≡ près, monotones dans les deux sens, naturels en X, et (−)*σ préserve toute la structure (`toP_and`, `toP_or`, `toP_imp`, `toP_top`, `toP_bot`, `toP_all`, `toP_ex`, `toP_eq`, `toP_id`) |
| `CCCGen.v` | **systèmes engendrés dans une CCC quelconque** : si les données valident les règles génératrices, elles valident toute la conversion (`ccc_generated`), pourvu que les homsets soient **propositionnels** (`prop_homs` : ≈ vit dans `Type`, la conversion dans `Prop`) ; le modèle du calcul engendré (`gen_model`) ; ⟦[ι b]⟧ = 1 × ⟦b⟧^1 et l'évaluation au point (`d1`, `d1_lam0`) |
| `TriposModel.v` | **modèles à valeurs dans un tripos** : pour une logique d'ordre (n,p), un modèle du calcul par Lawvere–Lambek–Scott et T₀ ∈ H(⟦P⟧), ⟦φ⟧ ≡ ⟦φ⟧ₜ*(T₀) (`interp_stm`) ; si les symboles logiques sont **standard** (hypothèses sur les seuls morphismes ⟦f⟧ : connecteurs des fibres, ∀/∃ du tripos, égalité de Lawvere), structure d'ordre (n,p) (`tripos_order_structure`), modèle de la logique intuitionniste d'ordre (n,p) (`tripos_lmodel`), classique si le tripos est booléen (`tripos_corder_sound`) ; correction ⋀Ξ ≤ φ dans H(⟦Γ⟧) (`tripos_sound`) |
| `QE.v` | **la catégorie Q[E] d'un cadre d'évidence** : objets = types munis d'une **égalité interne** ≈ à valeurs dans Φ, symétrique et transitive uniformément (une PER), existence E(x) := x ≈ x ; morphismes = fonctions **suivies** (x ≈ x' —e→ f x ≈ f x') ; égalité des morphismes réalisée (E(x) —e→ f x ≈ g x), donc des **homsets propositionnels** (`qe_prop_homs`) ; **cartésienne fermée pour tout cadre** (`QE_Terminal`, `QE_Cartesian`, `QE_Closed`), l'exponentielle portant sur toutes les fonctions avec l'égalité extensionnelle ⋀_{x,x'}(x ≈ x' ⇒ f x ≈ g x'), sans extensionnalité de Rocq ; objets discrets (`qdisc`) et **diagonaux** (`qdiag` : x ≈ y := E(x) ∧ x =_L y, les objets de PreAsm[E]) ; **le tripos** (`qe_tripos`) : prédicats compatibles avec ≈, ordre relatif à l'existence, ∀/∃ par ⋀_y(E y ⇒ ·) et ⋁_y(E y ∧ ·), égalité de Lawvere = égalité interne, prédicat générique (Φ, ⇔) |
| `PreAsm.v` | **les pré-assemblées d'un cadre d'évidence**, version intensionnelle (`PA`) : objets = setoïdes X munis d'un prédicat d'existence E : X → Φ respectueux ; morphismes = fonctions **totales suivies** (E(x) —e→ E(f x)), comparées **point par point pour l'égalité du métalangage** (et non par l'égalité interne ~ de Kleene), d'où des homsets propositionnels (`pa_prop_homs`) ; **cartésienne fermée pour tout cadre, sans (F1)** (`PA_Terminal`, `PA_Cartesian`, `PA_Closed`) : l'exponentielle est celle, faible, de PreAsm[E] (toutes les fonctions, E(f) := ⋀_x (E x ⇒ E(f x))), qui ne devient faible qu'après quotient par ~ ; **le tripos** (`pa_tripos`) : prédicats respectueux, ordre relatif à l'existence, ∀/∃ par ⋀_y(E y ⇒ ·) et ⋁_y(E y ∧ ·), égalité de Lawvere = **égalité de Leibniz** relative aux prédicats respectueux, prédicat générique (Φ, ⊤) avec σ = id |

### `theories/HA/` : HA_ω^{ω,ω} avec types inductifs, sa traduction dans le système libre, ses modèles

Tout le dossier est paramétré par une famille de types inductifs (un type d'indices `Ind` et des descriptions `dsc`) ; HA_ω^{ω,ω} au sens strict est le cas `Ind = ∅`.

| Fichier | Contenu |
|---|---|
| `Signature.v` | les types simples sur N, O et les Wᵢ (`ty`), leur graduation ; la signature (`hsym` : λ, app, 0, S, rec_s pour toute sorte de hauteur propositionnelle nulle, connecteurs, ∀_s, ∃_s, =_s pour toute sorte, constructeurs et récurseurs des Wᵢ) ; **HA** (logique d'ordre (ω,ω), β + règles de rec et de rec_W comme conversions, récurrence sur N et sur chaque Wᵢ, S t ≠ 0), **HAE** (la version équationnelle : les équations de rec_W sont des règles de déduction) et **Free**, le système « libre » (ω,ω,ω) : même logique, mêmes conversions plus la réécriture S t = 0 ~ ⊥, aucune règle arithmétique ; la relativisation D_N(x) := ∀X. X(0) ⇒ (∀n. X(n) ⇒ X(S n)) ⇒ X(x), D_W(x) := ∀X. Cl₁(X) ⇒ … ⇒ Clₙ(X) ⇒ X(x) (X clos par chaque constructeur), D_O := ⊤, D_{a→b}(f) := ∀x. D_a(x) ⇒ D_b(f x) ; l'interprétation `Rel` (identité sauf ∀/∃, relativisés), dans le cadre « même sorte » |
| `Closure.v` | **lemme de clôture** dans Free : sous D(x₁), …, D(xₖ), tout terme t : s vérifie D_s(t) (`closure`), par un lemme fondamental sur les vecteurs (`fundamental`) ; les cas λ/app par la définition de D_{a→b} et β, 0/S par celle de D_N, rec par la récurrence contenue dans D_N (X := λm. D_N(m) ∧ D_s(rec(z, st, m))) ; les constructeurs par celle de D_W (`DW_con`), rec_W par la récurrence contenue dans D_W (X := λy. D_W(y) ∧ D_s(rec(y, st⃗))), avec la conversion `wrec_conv` |
| `Translation.v` | **traduction de HA dans Free** : préservation des conversions (`HC`, les règles de calcul étant sans quantificateur), admissibilité de chaque règle traduite pour les contextes de sortes (`adm_allI`, `adm_allE`, `adm_exI`, `adm_exE`, `adm_ind`, `adm_peano`, `adm_wind`, `adm_all`) ; `ha_to_free` : Γ ∣ Ξ ⊢_HA φ ⇒ Γ ∣ D(Γ), Ξ^D ⊢_Free φ^D ; cas clos `ha_to_free_closed` |
| `Equational.v` | tout théorème de HAE est un théorème de HA (`hae_to_ha`) : chaque équation de rec_W se prouve par réflexivité modulo la conversion |
| `Model.v` | **un modèle de HA dans tout cadre d'évidence** : données N ↦ nat, O ↦ Φ, a → b ↦ ⟦b⟧^⟦a⟧, Wᵢ ↦ arbres finis (`wtree`), constructeurs et rec_W ↦ construction et récursion sur les arbres (validation de rec_W : `wrec_valid`), rec_s ↦ `nat_rect`, ∀/∃ ↦ ⋀/⋁, = ↦ Leibniz, sauf =_N ↦ « (a =? b) = true » et ⊥ ↦ « false = true » (Leibniz sur bool), pour valider S t = 0 ~ ⊥ à égalité près ; validation du calcul (β, rec, S t = 0 ~ ⊥ : `calc_valid`) ; modèle de Free (`free_model`, `free_sound`) ; **modèle de HA par composition** avec la traduction (`ha_sound`, `ha_sound_closed`) ; **cohérence de HA_ω^{ω,ω}** avec n'importe quelle famille de types inductifs (`ha_consistent`, cadre `prop_frame`), et de HAE (`hae_sound_closed`, `hae_consistent`) |
| `Realizability.v` | instanciation avec `pca_frame` : **tout théorème clos de HA est réalisé** dans toute PCA (`ha_realizable`) ; ⊥ n'est pas réalisé, d'où la cohérence (`ha_consistent_pca`) ; instances : la PCA triviale, et **K1** : tout théorème clos de HA est réalisé par un code (`kleene_realizable`) |

### `theories/Fan/` : le théorème de l'éventail (« Oracles just for Fan », section 5), énoncé dans HA_ω^{ω,ω} + listes

| Fichier | Contenu |
|---|---|
| `Ent.v` | **entailments uniformes** `ENT Γ Δ` (une évidence pour tous les paramètres) et leur logique : coupure, ⊤, ∧, λ et application, ⋀ (généralisation, instanciation), ∃ (introduction, élimination avec contexte), réindexation ; **vérité méta** [P] := ⋁_{p:P} ⊤ (`fprop_of`), introduction, transport, élimination |
| `Statement.v` | EFdata (codes ⌜n⌝ et, sous forme d'existentiels, les évidences de 0, S et de la récurrence) ; codes de fonctions, chemins, fonctionnelles ; Mono (le long des chemins codés, longueurs codées), Bar, Unif, **FT** ; les trois hypothèses en entailments uniformes : **recherche** (Markov interne : ⌜f⌝ ∧ [∃n, f n = 0] ≤ ∃n. ⌜n⌝ ∧ [f n = 0]), **existentiel fort** au type (N→B)→N (AC₁,₀ sur les codes), **continuité partout** (⌜F⌝ ≤ [F continue en tout α]) ; WKL et Markov méta ; énoncé `robust_fan` |
| `PR.v` | **récursion primitive avec oracles** dans tout EFdata : `RZ Γ f`, constantes, S, récursion (`rz_rec`), appel d'oracles, abstraction en codes de fonctions et de chemins ; arithmétique réalisée et corrigée : +, pred, −, ×, tests, ≤, <, parité, div2, bits, 2ⁿ, ∧ |
| `Bounded.v` | quantificateurs bornés `ball`, `bex` et recherche bornée `blast`, avec leurs spécifications |
| `Meta.v` | le **lemme méta** (`fan_meta`) : sous WKL et Markov, une fonctionnelle continue partout a une borne uniforme décidable C'_G(n) ; `t0_meta` : ce que cherche le réalisateur |
| `Robust.v` | **le théorème robuste abstrait** (`fan_realized`, `robust_fan_holds`) : tout EFdata avec recherche, existentiel fort et continuité réalise FT ; réalisateur explicite, uniforme en B ; la monotonie sert en α, avec les longueurs codées G(β) et n − G(β) |
| `Terms.v` | la signature de HA_ω^{ω,ω} avec **une sorte de listes d'entiers** L (nil, cons) ; termes de Gödel (sg, isz, pred, +, −, tests, ≤, <, parité, div2, bits, 2ⁿ, quantificateurs et recherche bornés, path, trunc, C'_G, j*) et sur L (`snoct` par rec_L, `pret` : α ↦ n ↦ sg∘α↾n) ; **leur valeur dans le modèle** de tout cadre (`pre_sem`, `cp_sem`, `jst_sem`…) |
| `FT.v` | **FT dans HA_ω^{ω,ω} + listes** : B : L → O, Mono (B(α↾n) ⇒ B(α↾(n+k))), Bar, Unif, sur α : N → N ; sa relativisée calculée (`ltr_FT : ltr Rel FT = FT^D`, par `reflexivity`) ; sémantique des formules (`sv_All`, `sv_Ex`, `sv_Imp`, `sv_And`, `sv_Dat`, `Dsem_arr`, `Dsem_N`, `sv_FTD`) ; **D_N est une donnée d'entiers sur tout cadre** (`efD`) ; transfert : les codes d'une EFdata quelconque et D_N sont uniformément équivalents (`code_N`, `N_code`), d'où FT(E) ≤ ⟦FT^D⟧ (`FT_FTS`) ; **le théorème** `ft_realized` (et `ft_realized_frame` sur un cadre quelconque avec D_N) ; `ha_not_refutes_FT` : sur une EF cohérente qui satisfait les hypothèses, HA + listes ⊬ ¬FT |
| `Worlds.v` | **le théorème 41 avec des mondes** : morphismes stricts d'EFdata (définition 35 : préservation des entailments, de ⊤, ∧, ⇒, ⋀ et des codes ; `smor_cfun`, `smor_cpath`, `smor_cfun2`), préordre de mondes avec minimum et foncteur W → EFdata ; conditions **en contexte** : recherche non bornée (définition 39, `search_of_unbounded`), choix dans E, continuité en contexte ⌜G⌝ ∧ ⌜α⌝ ≤ [G continue en α] sur un ensemble dense de mondes, tout α codé dans un monde futur (`paths`), **localité** (un fait méta entraîné dans un monde futur pour chaque α est entraîné dans E) ; `continuity_of_worlds`, puis `fan_worlds` : FT est réalisé dans le modèle de HA + listes sur E |
| `WKL.v` | **WKL dans HA_ω^{ω,ω} + listes**, le long des chemins : Tree(T) := ∀α ∀n. T(α↾(n+1)) ⇒ T(α↾n), Inf(T) := ∀n ∃β. T(β↾n), WKL := ∀T. Tree(T) ⇒ Inf(T) ⇒ ∃α ∀n. T(α↾n) ; relativisée calculée (`ltr_WKL`) et sémantique (`sv_WKLD`) ; **réduction abstraite** `wkl_reduce` : si un prédicat méta K sur les mots est clos par préfixe et a des témoins ℓₙ uniformément réalisés (⊤ ≤ ∀n. ⌜n⌝ ⊃ ⌜ℓₙ⌝), un réalisateur de WKL donne un réalisateur de ∃α. ⌜sg∘α⌝ ∧ ∀n. ⌜n⌝ ⊃ [K(α↾n)] (WKL appliqué à T(ℓ) := [K(ℓ)]) |

### `theories/Fan/Examples/` : deux modèles qui réalisent FT

| Fichier | Contenu |
|---|---|
| `Lam.v` | **le λ-calcul à oracles** de l'article (définitions 6 et 9, sans booléens ni listes) : termes de de Bruijn, renommages et substitutions parallèles et leurs lois, termes clos, numéraux, occurrences de constantes, **substitution d'un oracle par un terme** (`csub`), réduction paramétrée par l'interprétation des oracles, congruences, monotonie |
| `Confluence.v` | **confluence** (Tait–Martin-Löf–Takahashi : réduction parallèle, développement complet) ; un terme se réduit vers au plus un numéral (`num_unique`) |
| `Reach.v` | énumération des réduits, accessibilité bornée décidable, **extraction constructive** du numéral calculé (`eval_num`) |
| `Kripke.v` | **le modèle de réalisabilité de Kripke à oracles**, pour des mondes et une interprétation des oracles quelconques avec oracles frais : l'EF (familles croissantes de termes bien formés, évidences = termes clos sans oracle), l'EFdata (récurseur natif), ⊥ non réalisé ; **rejeu** d'une réduction en remplaçant un oracle (`replay`) ; les trois hypothèses : recherche (combinateur de Turing), continuité partout (oracle frais, rejeu, confluence), existentiel fort (substitution de l'oracle frais par un code quelconque) ; la localité de `Worlds.v` pour un seul monde (`k_locality`) ; **un chemin réalisé est calculable** avec les oracles du monde (`k_extract`) ; `kripke_fan` |
| `Instances.v` | **ESAT** (mondes = listes d'oracles, ordre préfixe) et la variante **« oracles partout »** (un monde, un oracle étiqueté par fonction, qui tient le rôle de K2) ; dans les deux, ⊥ n'est pas réalisé et FT est réalisé, sous la forme abstraite (`esat_fan`, `oracles_fan`) comme dans le modèle de HA + listes (`esat_ft`, `oracles_ft`) ; **HA + listes ne réfute pas FT** (`ha_not_refutes_FT_esat`, sous WKL et Markov méta) |
| `Kleene.v` | **le théorème 29** : énumération surjective des termes (`tm_of`), arbre de Kleene K (diagonale contre les termes sans oracle, réduits bornés par `Reach.reach`), clos par préfixe (`K_prefix`) et infini (`K_witness`) ; sous l'hypothèse `kleene_realized` (les témoins ℓₙ sont uniformément réalisés dans ESAT, ce qui demande un interpréteur universel écrit comme λ-terme), **ESAT ne réalise pas WKL** (`esat_not_wkl`), HA + listes ne prouve pas WKL (`ha_not_proves_WKL`), et ESAT sépare FT de WKL (`esat_separates`) |

### `theories/VE/` : les modèles V(E) de IZFε sur un cadre d'évidence (section 2.2)

Les ensembles sont des **arbres à la Aczel** à deux étages : une *forme*
(`shape := node (T : Type) (T → shape)`) et des *étiquettes* dans Φ en
chaque nœud. L'égalité de V(E) (le setoïde `Vset`) est : même forme (au
sens de Leibniz) et étiquettes ≡ point par point. Comme les cadres ne sont
pas invariants par bijection des index, les ⋁ indexés par les branches ne
sont propres que si les formes des constructions ne dépendent que des
formes des arguments : chaque construction donne sa forme explicitement,
ce qui évite toute extensionnalité fonctionnelle.

| Fichier | Contenu |
|---|---|
| `Trees.v` | formes, étiquettes (`lab`), V = Σ forme. étiquettes, `leq`, `teq`, le setoïde `Vset` ; accès aux branches au niveau des formes (`idxS`, `subS`, `labS`), `mk` |
| `Base.v` | α = β (Leibniz de Φ sur `Vset`), α ε a := ⋁ₜ aₜ ∧ α = a(t), et ⊆, ≃, ∈ bornés, définis par récurrence sur la forme du premier argument (une paire ⊆/⊇, `subP`, avec la symétrie `subP_swap`) : pas besoin de point fixe |
| `ND.v` | règles de déduction naturelle en contexte pour les évidences (`n_app`, `n_lam`, `n_exE`, `n_leib`, `n_sym`, `n_trans`, …) : les réalisateurs sont inférés, uniformes |
| `Real1.v` | réalisateurs des définitions de ∈ et ⊆ |
| `Cons.v` | ∅, {a, b} (étiquettes « booléens de Church » tagT/tagF), ⋃, séparation (étiquettes aₜ ∧ φ(a(t))), puissance (indexée par idx x → Φ₀, Φ étant **essentiellement petit** : `enc`, `dec`), successeur, ω |
| `Real2.v` | réalisateurs : vide, paire, réunion, séparation, puissance (les deux formes de IZFε), ω |
| `Ind.v` | la **ε-induction**, avec un combinateur de point fixe `yfix` en hypothèse nommée, sur des expressions d'évidence (`eexp`, définition 2.1.2) |
| `Coll.v` | la **collection** en hypothèse nommée (`coll`, propre, de spécification `coll_spec`, sur une famille indexée) ; l'ensemble de remplacement `vrepl`, `vrec` par récurrence sur la forme ; réalisateurs de la collection, du remplacement et de rec (`coll_real`, `W_to`, `W_from`) |
| `Model.v` | l'interprétation des sortes (V ↦ `Vset`, Pr ↦ Φ) et des symboles de IZFε ; les lieurs reçoivent des morphismes de setoïdes (`b1`, `b2`) |
| `Axioms.v` | chaque axiome de IZF⁻ε et de IZFε, sous forme sémantique « propre », est réalisé uniformément (`R_mem`, …, `R_rec`, `R_power_sub`) |
| `CC.v` | **le choix dénombrable dans V(E)** : l'hypothèse sur le cadre `frame_cc` (CC au niveau du tripos : une relation R(t, i) totale sur les étiquettes ⌜t⌝ de ω a une sous-relation S totale et déterminée, uniformément en I et R) ; la fonction f ≜ {⟨sₜ, X(s)⟩ ∣ ⌜t⌝ ∧ S(t, s)} (`fS`) ; faits méta : un couple de Kuratowski détermine ses composantes (`vop_inj`, par l'appartenance au niveau des arbres, sans injectivité des formes) et sₜ détermine t (`snat_inj`) ; **le schéma CC borné est réalisé** (`R_cc`) |
| `DC.v` | **le choix dépendant dans V(E)** : l'hypothèse sur le cadre `frame_dc` (DC au niveau du tripos : d'un départ ⋁ᵢ A(i) ∧ P₀(i) et d'une relation totale ⋀ᵢ A(i) ⇒ ⋁ⱼ A(j) ∧ R(i, j), une suite S(t, i) totale, déterminée, dans A, issue de P₀ et qui suit R, uniformément en I, A, P₀, R) ; la suite est la même `fS` que pour CC, le pas utilise S(sₜ) = sₜ₊₁ et `snat_inj` ; **le schéma DC borné est réalisé** (`R_dc`) |
| `Sound.v` | **V(E) ⊨ IZFε** (théorème 2.2.2, `ve_sound`) : règles logiques par `FrameTarski`, axiomes par `fax_sound` et la tactique `psolve` (valeur calculée ≡ forme propre, en ne réduisant la valeur que par unification de tête, pour que le noyau ne compare jamais de gros termes réduits) ; dans `prop_frame`, **IZFε est cohérente** relativement à la collection (`izfe_consistent`) ; si le cadre valide CC au niveau du tripos, **V(E) ⊨ IZFε + CC** (`ve_sound_cc`) ; de même pour DC (`ve_sound_dc`) |
| `PCAFix.v` | **le point fixe dans toute PCA** : chaque expression de l'opérade a un point fixe (`pfix`, `pfix_spec`), le combinateur de Turing paresseux δδ avec δ := λw.λx. H (w w) x, où H calcule eeval en interne (`qexp`, `lq`) ; Φ = parties de A est petit (Φ₀ := A → Prop) ; d'où **V(A) ⊨ IZFε pour toute PCA sous la seule collection** (`ve_sound_pca`), et la réalisabilité de Kleene pour IZFε (`ve_sound_K1`) |
| `MemSCA.v` | **le cadre Mem-SCA** (Cohen–Faro–Tate) : un langage de combinateurs catégoriques avec **non-déterminisme** (`cNd`), **état** (table d'allocation, table de mémoïsation) et **mémoïsation** (`cMemo`, `cLook ℓ`), sémantique à grands pas `ev`, terminaison sur toutes les branches `safe` (inductive), états atteignables `reach` ; propositions = prédicats stables par les futurs (extensions de l'état) ; le cadre `MF` ; ⊥ n'est pas réalisé (`progress`, `not_top_bot`) ; décodage déterministe des entiers ⌜t⌝ (`m_dec`) ; invariant de la table (`reach_inv` : toute entrée est un résultat effectif du générateur) ; **la mémoïsation réalise CC au niveau du tripos** (`m_memo`, `memo_cc : frame_cc MF cCC`), sous la seule hypothèse méta `CC_N` (choix sur les parties de ℕ), via un codage injectif des entrées dans ℕ (`enc_x_inj`, sans axiome) ; Φ₀ := état → code → Prop, point fixe `cFix` ; d'où **V(Mem) ⊨ IZFε + CC** (`ve_mem_cc`) et la cohérence de IZFε + CC (`izfe_cc_consistent`), relativement à `CC_N` et à la collection ; **le choix dépendant par mémoïsation récursive** (`cMemoR` : le générateur reçoit sa propre case ; `cCase` : analyse de cas sur un numéral) : spécification du générateur (`m_gen`), totalité de `cLook ℓ` par récurrence sur t (`look_tot`), la suite lue dans la table suit R (`Sd_step`), `memo_dc : frame_dc MF cDC` sous `CC_N` et `DC_N` (le choix dépendant méta), d'où **V(Mem) ⊨ IZFε + DC** (`ve_mem_dc`) et la cohérence de IZFε + DC (`izfe_dc_consistent`) |
| `MemIZF.v` | **CC et DC de IZF dans V(Mem)** : pour toute formule de L_IZF, le choix dénombrable (`ve_mem_izf_cc`, sous `CC_N`) et le choix dépendant (`ve_mem_izf_dc`, sous `CC_N` et `DC_N`) de IZF, énoncés dans L_IZF, sont réalisés |

### `theories/Free/` : le système libre engendré par une signature

| Fichier | Contenu |
|---|---|
| `Free.v` | pour un type `S` de sortes de base, des bornes (n, p) et une famille `K` de constantes : les types simples sur S et O (`fty`, grades `tgr`, sortes de base de grade (0,0)) restreints à ceux dont le grade est sous (n, p) (`srt`, appartenance booléenne `inb`) ; la signature `fsym` (λ et app pour toutes les flèches présentes, connecteurs, ∀, ∃, = pour toutes les sortes quantifiables, constantes de K) ; les instances `Functional`, `Graded`, **`Bounded n p`**, `PropGrade`, connecteurs, `Quantifiers n p` ; le **système libre** `Free` (calcul β, logique intuitionniste d'ordre (n, p), aucun axiome) et sa version classique `FreeC` ; `Theory CR DR`, qui ajoute des règles de calcul et de déduction, et `free_in_theory` ; le cas **(ω,ω)** (`osort`, `Free_omega`, `FreeC_omega`), où toute sorte est quantifiable (`o_quantifiable`) |
| `Examples.v` | une sorte ι, une constante c et une relation R ; en (ω,ω) : ⊢ ∀x. x = x, ⊢ ∀P : ι → O. ∀x. P(x) ⇒ P(x) (quantification sur les prédicats), (λx. R x x) c ⊢ R c c par β ; à l'ordre (1,1), ι → O est une sorte non quantifiable et (ι → O) → O n'est pas une sorte |
| `CCCFree.v` | **la partie fonctionnelle du système libre, dans toute CCC** à homsets propositionnels : un objet par sorte de base, un objet O pour la sorte des propositions, un morphisme pour chaque symbole autre que λ et app (connecteurs, quantificateurs et égalité compris, qui ne sont au niveau du calcul que des constantes) et un **rétract d'exponentielle** pour les sortes flèches (`arr_retract` : W(A, B) avec lam : B^⟦A⟧ → W et app : W → B^⟦A⟧, app ∘ lam = id, une exponentielle faible à la Hayashi–Martini ; le cas strict est `exp_retract`) ; ⟦a → b⟧ = W(⟦a⟧, ⟦b⟧) (`fsem`), λ par curryfication puis lam, app par app puis évaluation (`lamI`, `appI`) ; β valide (`f_beta`, ni η ni l'extensionnalité quand app n'est pas mono ; η vaut avec `exp_retract`) ; **modèle du calcul** du système libre par Lawvere–Lambek–Scott (`func_model`) |
| `TriposFree.v` | **tout tripos est un modèle du système libre** : la partie fonctionnelle de `CCCFree.v` avec O ↦ Ω, plus la couche logique : connecteurs, ∀ₛ, ∃ₛ, =ₛ par les **morphismes caractéristiques** (prédicat générique) des opérations du tripos ; β valide (`tf_beta`) ; modèle de `Free` (`tripos_free_lmodel`), de `FreeC` pour un tripos booléen (`tripos_freec_lmodel`), correction (`tripos_free_sound`, `tripos_free_sound_closed`), cas (ω,ω) (`tripos_free_omega_lmodel`) |
| `QEFree.v` | **le système libre dans Q[E]**, pour tout cadre (`qe_free_lmodel`, `qe_free_omega_lmodel`) ; dans un cadre cohérent, le système libre ne prouve pas ⊥ (`qe_free_consistent`) ; avec `prop_frame`, l'objet terminal pour les sortes de base et des éléments par défaut pour les constantes : **le système libre est cohérent**, pour toute signature et tout ordre (n,p) (`free_consistent`) |
| `PreAsmFree.v` | **le système libre dans les pré-assemblées** (`pa_free_lmodel`, `pa_free_omega_lmodel`) : le modèle **intensionnel**, où A → B est l'exponentielle de `PA` et Ω = (Φ, ⊤) avec l'égalité de Leibniz, sans extensionnalité des fonctions ni des propositions imposée ; cohérence pour un cadre cohérent (`pa_free_consistent`) |

### `theories/Topos/` : de PreAsm[E] au topos Set[E] (en cours)

Feuille de route : PreAsm[E] des notes, ses limites finies, son
exponentielle faible, son tripos et le foncteur de comparaison depuis les
pré-assemblées à égalité méta (fait) ; PreAsm[E,T] (la catégorie 𝒟 des
notes) et le foncteur graphe (fait) ; PreAsmTot[E] et son foncteur vers
Q[E] (fait) ; PreAsm[E,T]_ex/reg ≃ Set[E].
Le dossier utilise la déduction naturelle pour les évidences de `VE/ND.v`.

| Fichier | Contenu |
|---|---|
| `PreAsmP.v` | **PreAsm[E] des notes, pour tout cadre** (`PAP`) : objets ceux de `PA` (le cas discret est celui des notes) ; morphismes = **fonctions partielles données par leur graphe** (`pmap` : relation respectueuse, fonctionnelle à ≡ près), **suivies sur le domaine**, et **internement totales** (Tot : E(x) ≤ [x ∈ dom f], appartenance de Leibniz `lmem`) ; égalité = **égalité de Kleene interne** (`pm_eq` : E(x) ≤ ∃y. f(x) ≃ y ∧ g(x) ≃ y, où f(x) ≃ y := ⋁_{(d,w) ∈ f} x =_L d ∧ w =_L y, `rval`) ; logique des valeurs : totalité (`rval_tot`), transport de l'existence (`rval_E`), **unicité interne** (`rval_uniq`), composition (`rval_comp`), couples (`rval_fork`, `leib_pair`) ; deux graphes inclus l'un dans l'autre sont égaux (`pm_eq_incl`) ; composition (Tot se compose par transports de Leibniz), lois de catégorie à ∼ près, homsets propositionnels (`pap_prop_homs`), **objet terminal et produits** avec leur propriété universelle (`PAP_Terminal`, `PAP_Cartesian`) ; **égalisateurs** par restriction, (X, E(x) ∧ ∃y. f(x) ≃ y ∧ g(x) ≃ y) (`pequ`, `pequ_eq`, factorisation `pequ_lift`, `pequ_lift_fac`, unicité `pequ_mono`) ; **exponentielle faible** (`paexpw`) : les fonctions **partielles** Y ⇀ Z (graphes, `pgraph`) avec E(φ) := ∀y. E(y) ⊃ ⋁_{z ∣ φ(y,z)} E(z), évaluation `peval`, curryfication `pcurryw` (la section h(x, ·)), β (`pcurryw_beta`), sans unicité ; **le tripos** (`pap_tripos`) : réindexation f*(q)(x) := ∃y. f(x) ≃ y ∧ q(y) le long des flèches partielles (`preidxP`, hyperdoctrine `pap_hd`), ∀, ∃, égalité de Leibniz et prédicat générique (Φ, ⊤) transférés de `PA` (`pj_reidx`, `reidxP_pj`), Beck–Chevalley prouvé directement (`rval_first`) ; **foncteur de comparaison** `PAJ : PA F → PAP` (identité sur les objets, graphe d'une fonction totale) ; aucune hypothèse sur le cadre, pas même la vacuité de ⊥ |
| `PreAsmT.v` | **PreAsm[E,T]**, la catégorie 𝒟 des notes lue directement (`PAT`) : mêmes objets ; morphismes = **relations internes** R : X × Y → Φ (respectueuses) **fonctionnelles et totales dans le tripos**, uniformément (`frel` : stricte R(x,y) ≤ E(x) ∧ E'(y), univoque R(x,y) ∧ R(x,y') ≤ y =_L y', totale E(x) ≤ ∃y. R(x,y)) ; égalité = entraînement mutuel, une inclusion suffisant (`fr_le_eq`) ; composition par ∃, identité E(x) ∧ x =_L y ; homsets propositionnels (`pat_prop_homs`) ; **foncteur graphe** `PGr : PAP → PAT` (identité sur les objets, f ↦ E(x) ∧ f(x) ≃ y), **fidèle** (`PGr_faithful`), et plein exactement sous le **choix unique** de PreAsm[E] (`unique_choice`, `PGr_full_iff`) |
| `PreAsmQ.v` | **PreAsmTot[E]**, la version totale de PreAsm[E] (`PATot`) : objets de `PA`, fonctions **totales** suivies, égalité de Kleene interne f ∼ g ssi E(x) ≤ f x =_L g x (`tot_eq`) ; c'est `PA F` quotientée par ∼ (`PATotJ : PA F → PATot`) ; plongement **fidèle** dans PreAsm[E] (`TotP : PATot → PAP`, `TotP_faithful`) ; **foncteur vers Q[E]** (`TotQ`) : (X, E) ↦ l'objet diagonal x ≈ y := E(x) ∧ x =_L y (`qdiagS`, version setoïde de `QE.qdiag`), f ↦ f, **fidèle** (`TotQ_faithful`) ; pas plein en général (une flèche de Q[E] entre objets diagonaux n'a pas à respecter ≡) |

### `theories/Normalization/` : normalisation forte et confluence de la β-réduction

**Théorème** (`strong_normalization`) : dans tout système fonctionnel gradué,
tout terme est fortement normalisant pour la β-réduction. Les bornes (n,p) et
la conversion du système n'interviennent pas : les connecteurs,
quantificateurs et autres symboles sont des constantes sans règle. Hypothèses
nommées : égalité décidable des sortes, injectivité de lambda et app en leur
témoin, une vue des symboles qui reconnaît lambda et app, et un **rang** sur
les sortes qui décroît vers la source et le but de toute flèche (bonne
fondation de la structure des flèches). **Théorème** (`confluence`) : la
β-réduction est confluente, sous les mêmes hypothèses sauf le rang
(et sans l'injectivité de lambda) ; d'où Church–Rosser (`church_rosser`) et
l'unicité des formes normales (`normal_unique`). Aucun axiome.

| Fichier | Contenu |
|---|---|
| `Reduction.v` | **β en un pas** (`red1`, `ared1`, mutuels : la règle app_w(lambda_w(t), u) → t[u/x] pour un même témoin, close par congruence partout, y compris sous les lieurs du métalangage), **SN** inductive ; stabilité par renommage (`red1_ren`) et par substitution **du premier ordre** (`fo` : les variables à arguments vont sur des variables ; c'est le cas du contractum et des renommages), une étape restant une étape (`red1_subst`, `red1_inst1`) ; inversions par « small inversion » (`red1_inv`, `red1_App_inv`, `red1_Lam_inv`, `red1_var_inv`, `red1_sym_inv`) sous l'égalité décidable des sortes (`spec_dec`, `tsym_inj`, sans axiome par `Eqdep_dec`) ; la vue des symboles `fview` (lambda, app, ou autre avec la preuve qu'il n'est ni l'un ni l'autre) ; **réflexion par renommage** : un réduit d'un renommé est le renommé d'un réduit (`red1_ren_refl`), d'où `SN_ren` |
| `Candidates.v` | **candidats « de Kripke »** (prédicats sur les termes de tout contexte) : RED(s) := SN ∩ ⋂_{w : Arr a b s} { t ∣ ∀ρ, ∀u ∈ RED(a), app_w(tρ, u) ∈ RED(b) }, définie par récursion sur un carburant puis caractérisée par `RED_unfold` (le rang rend la définition bien fondée) ; CR1 (`RED_SN`), stabilité par renommage (`RED_ren`), CR2 (`RED_red`), CR3 (`RED_neutral`, neutre = qui n'est pas une abstraction) ; **termes fortement neutres** (`sneu` : variable ou symbole « autre » appliqués à des arguments SN, puis appliqués par app à des termes SN), réductibles (`sneu_RED`) ; **candidats des spécifications** (`REDs` : un corps est réductible si happ(bρ, A) ∈ RED(s) pour tout renommage et tous arguments réductibles), `REDs_nil` (REDs = RED sur une sorte), `REDs_ren` ; par récurrence sur la profondeur : les variables η-expansées sont réductibles (`REDs_eta`) et les corps réductibles sont SN (`REDs_SN`) |
| `SN.v` | **lemme d'abstraction** (`RED_App_Lam`, `RED_Lam`, par récurrence sur SN du corps et de l'argument, et CR3) ; composition « appliquer un corps substitué » (`happ_vsubst_tms`) ; **lemme fondamental** (`fundamental` : t[v] ∈ RED pour toute substitution réductible, par récurrence structurelle sur t, la vue distinguant lambda, app et les autres symboles) ; **le théorème** `strong_normalization` |
| `Confluence.v` | clôture réflexive et transitive `star`, propriété du diamant, lemme de la bande (`strip`, `diamond_star`) ; **réduction parallèle** (`par`, `apar` : un pas réduit en même temps un ensemble quelconque de redex) ; red1 ⊆ par ⊆ red1* (`red1_par`, `par_reds`, `reds_star_par`) ; renommage (`par_ren`) ; **lemme de substitution** `par_subst` : t ⇒ t' et v ⇒ v' composante par composante donnent t[v] ⇒ t'[v'], par récurrence sur la profondeur des composantes non triviales du vecteur (`vpar m`, `Qsub`, `Hhapp` : substituer un corps à une variable appliquée est une nouvelle substitution, par a⃗ ++ id, de profondeur plus petite) ; inversions (`par_inv`, `par_App_inv`, `par_Lam_inv`, `par_sym_inv`) ; **diamant** de la réduction parallèle (`par_diamond`, Tait–Martin-Löf, par récurrence sur le terme et la vue des symboles) ; **confluence** (`confluence`) ; la conversion engendrée par β (`bconv`), **Church–Rosser** (`church_rosser`), **unicité des formes normales** (`normal_unique`) |
| `FreeSN.v` | **normalisation forte du système libre** (`free_strong_normalization`), pour toute signature et tout ordre (n,p), sous la seule hypothèse que l'égalité des sortes de base est décidable : sortes décidables (`srt_dec`), injectivité des constructeurs, vue par filtrage (`free_view`), rang = taille du type (`frk`) ; **confluence** et unicité des formes normales (`free_confluence`, `free_normal_unique`) |

### `theories/Checker/` : vers un vérificateur certifié (en cours)

Objectif : un mini-assistant de preuve pour les systèmes logiques de ce
formalisme. Un front-end en OCaml produit des objets de preuve explicites ;
un vérificateur écrit en Rocq, prouvé correct et extrait, les vérifie. Le
même vérificateur, exécuté dans Rocq par `vm_compute`, transforme une preuve
acceptée en un théorème Rocq « Théorie ⊢ énoncé » (preuve par réflexion).
Feuille de route : syntaxe brute et élaboration (fait) ; vérificateur de
dérivations et théorème de correction (fait, conversions par une interface
abstraite) ; certificats de réécriture pour les conversions ;
format de description des théories, conditions de bord sur les schémas
(pour les sous-systèmes de l'arithmétique du second ordre) ; front-end ;
élaboration et tactiques ; bibliothèque de mathématiques à rebours.

| Fichier | Contenu |
|---|---|
| `Raw.v` | **termes bruts** (`rtm`, `rargs` : indices de de Bruijn entiers, symboles dans un type quelconque, sans types dépendants) ; signature brute (`rspec`, `rsym_of`) ; **élaboration** `elab Γ t : option {s & tm Γ s}` (recherche typée des variables `lookup`, vérification des arités et des sortes des arguments), version booléenne `check` et `realize` (un terme brut accepté désigne un terme intrinsèque) ; **effacement** `erase` ; **aller-retour** : `elab_erase` (complétude, d'où `check_erase`) et `erase_elab` (adéquation). Aucun axiome : l'unicité des preuves d'égalité entre sortes vient de leur décidabilité |
| `RawExamples.v` | la syntaxe brute du λ-calcul ; vérifications par `vm_compute` (λx. x bien formé, variable libre et mauvaise arité rejetées) ; aller-retour sur le membre gauche de β |
| `Check.v` | **le vérificateur de dérivations** : règles brutes **nommées** (un type de noms quelconque et une fonction de recherche `rule_of` ; une liste indexée par sa position en est un cas particulier, les gabarits paramétrés par des sortes de `Assistant/` un autre) (`rrule` : métavariables, prémisses `rpremise` avec extension du contexte et hypothèses, conclusion), de la même forme que `drule` ; **preuves brutes** (`rproof` : `pax n`, la n-ième hypothèse ; `pconv c ψ π`, conversion avec certificat ; `prule i v ps`, règle i instanciée par le vecteur brut v, une sous-preuve par prémisse) ; élaboration des formules et des règles (`elab_form`, `elab_rule`) ; la famille intrinsèque `Rfam` des élaborations des règles brutes ; égalité des formules par effacement (`form_eqb`, injectivité de `erase`) ; le vérificateur `chk`, qui instancie les prémisses par la substitution héréditaire intrinsèque ; **correction** `chk_sound : chk Γ Ξ φ π = true → deriv C P Rfam Γ Ξ φ`, et `check_judgment_sound` pour un jugement donné en brut ; la règle brute d'un théorème (`thm_rrule`) s'élabore en `thm_rule` (`elab_rule_thm`). Les conversions passent par une interface (type de certificats, vérification correcte pour C). Aucun axiome |
| `Conv.v` | **certificats de conversion** : règles de conversion brutes nommées (`rcrule` : métavariables, deux membres ; recherche `crule_of`), leur élaboration (`elab_crule`), le système engendré `Csys` ; un certificat est une **dérivation de conversion** vérifiée sur les termes bruts (`ccert` : réflexivité, instance d'une règle à la racine dans un sens, symétrie, transitivité par un terme intermédiaire, congruence sur la tête, variable ou symbole, arguments reliés sous leurs lieurs ; les positions de réécriture sont implicites dans les nœuds de congruence) ; vérificateur `rcc` et correction par l'élaboration (`rcc_sound_mut`) ; l'interface de `Check.v` : `conv_check`, `conv_check_sound`. Aucun axiome |
| `Local.v` | **règles dérivées à prémisses locales** : un jugement Θ ∣ H ; L ⊢ G où les prémisses L ont leurs propres variables (extension) et hypothèses ; le vérificateur `chkL` applique une prémisse locale comme une règle **dont les variables de Θ restent fixes** (on suit θ : Θ → Γ sous les lieurs ; une instance est `vcat u θ`), les autres règles comme dans `chk` ; correction par une forme généralisée aux substitutions (`PS`, `LocOK`, `chkL_sound_mut`) ; `chkL_admissible` : la règle `loc_rule H G` (prémisses H puis L) est **admissible**. Laisser varier Θ dans une prémisse locale serait incorrect. Aucun axiome |
| `CheckExamples.v` | l'implication intuitionniste comme théorie brute : ⊢ A ⇒ (B ⇒ A) vérifié par `vm_compute` et transformé en `deriv` (`K_deriv`), preuve fausse rejetée ; un fragment du premier ordre avec ∀I (variable propre, métavariable φ : [D] → P) et ∀E : ⊢ ∀x. Q(x) ⇒ Q(x) et ∀x. Q(x) ⊢ Q(c) acceptés, Q(c) ⊢ ∀x. Q(x) rejeté (contrôle de la variable propre) |

### `theories/Assistant/` : le noyau de l'assistant de preuve

Feuille de route : document `claude/assistant-roadmap.md` du projet. Les
fichiers sources (`.sig`, `.theory`, `.formal`) sont décrits dans
`assistant/doc/grammaire.md`, et le corpus d'acceptation (arithmétique HA et
PA à l'ordre (2,1)) est dans `assistant/corpus/`. Le compilateur n'émettra
que des **données** (des tables) ; tout ce qui demande une preuve est ici,
une fois pour toutes. Le vérificateur est extrait en OCaml
(`assistant/extracted/`, bibliothèque dune `sfkernel`) ; les mesures sont
dans `assistant/bench/` (`run.sh`). Le **front-end** `sfc`
(`assistant/front/`, phases 5 et 6) analyse les trois sortes de fichiers
(grammaire menhir), résout les noms, infère les sortes, désucre vers les
tables du noyau, contrôle l'ordre de la théorie ; chaque énoncé élaboré est
aussi soumis au noyau extrait (`kform_ok`, `krule_ok`, `kconv_ok`). Il
élabore les **preuves** vers les preuves du noyau (instances omises
inférées par unification sur les motifs, certificats de conversion trouvés
par normalisation) et les fait **vérifier par le noyau extrait** : chaque
théorème devient une règle dérivée, vérifiée une fois (`dchecked`) ou, s'il
est paramétré par des sortes, à chaque instance (`dlazy`). Il affiche
l'ordre minimal de chaque déclaration et de chaque théorème (énoncé et
preuve). Enfin, `sfc rocq` **génère un fichier Rocq** par fichier source :
des tables (données seulement), la validité de la table des règles
dérivées d'un fichier `formal` établie une fois par `vm_compute`, et un
`Theorem` par théorème, énoncé par `tprovable` dans la théorie de base
(le corpus généré est dans `assistant/corpus/rocq/`). La preuve de
concept est complète (phases 0 à 8) : `assistant/check.sh` vérifie le
corpus de bout en bout (39 théorèmes et règles dérivées propres de HA, PA et HAU, dont
l'associativité et la commutativité de l'addition). Après la preuve de
concept : règles dérivées à **prémisses locales** (`Checker/Local.v`) et
fichiers **`translate`** (traduction identité d'une théorie dans une autre :
les règles manquantes sont des obligations prouvées dans le fichier, les
théorèmes des `formal` transportés sont revérifiés par le noyau dans la
théorie d'arrivée ; exemple : HA dans HAU) et **conversions modulo**
(équivalences prouvées déclarées dans un `formal`, appliquées aux positions
logiques par les formal qui l'utilisent, chaque pas étant compilé en preuve
ordinaire). Mode d'emploi, garanties et limites :
`assistant/README.md`.

| Fichier | Contenu |
|---|---|
| `TableSig.v` | **signatures par tables** : sortes nommées (`fty string`), gabarits de sortes à variables (`sexp`) et de spécifications (`sspec`), gardes (`gQuant`, `gData`) ; une table de déclarations (nom, nombre de paramètres de sorte, gardes, gabarit) donne les constantes du **système libre** à l'ordre (n,p) (`kspec`, `K`, `Sym`), avec troncature automatique ; **symboles bruts** = symboles intrinsèques (`RSym := {σ & Sym σ}`), égalité décidable par une clé concrète injective (`key_of`, `key_inj`, `rsym_eq_dec`) ; **égalité des sortes transparente** (`sdec`, avec une unicité des preuves de `b = true` écrite à la main, `uip_true`) pour que `vm_compute` réduise les transports ; gabarits de symboles et de termes (`tsym`, `inst_rtm`), **gabarits de règles** paramétrés par des sortes (`rtemplate`, `inst_rule`) et leur recherche par nom (`rule_of`) ; **gabarits de conversions** (`ctemplate`, `crule_of`) et de certificats (`inst_cert`) ; β pour toute flèche (`beta_conv`) ; **prélude logique** (déduction naturelle intuitionniste d'ordre (n,p), tiers exclu en option) ; normalisation forte et confluence de β pour tout système par table (`table_strong_normalization`, `table_confluence`) |
| `Kernel.v` | **le noyau** : une théorie est donnée par trois tables (constantes, conversions, règles) ; son système de calcul est engendré par les conversions (`KC`), ses certificats sont ceux de `Checker/Conv.v` (`kcert_check`, `kcert_sound`) ; les **définitions δ** (d'une `theory` comme d'un `formal`) ne sont que des entrées de ces tables ; instanciation des jugements, preuves et certificats gabarits par des sortes (`inst_proof`, noms de règles gabarits `tname`) ; **règles dérivées** (`dtemplate` : un théorème Θ ∣ H ⊢ G, éventuellement paramétré par des sortes, avec sa preuve ; champ `dt_lprems` : des **prémisses locales nommées**, à variables propres, vérifiées par `chkL` de `Checker/Local.v` (`check_loc`, nom local `loc_of` prioritaire quand il est sans paramètre de sorte) ; une telle entrée est une règle admissible, pas un énoncé `tprovable`), de deux sortes (`dentry`) : `dlazy`, disponible à une instance de sortes seulement si sa preuve instanciée est acceptée avec les règles plus anciennes, revérifiée à chaque usage (`derived_inst`) ; `dchecked`, sans paramètre de sorte, **vérifiée une fois pour toutes** : la table porte une preuve de validité (`valid`, calculable par `valid_b`) et le noyau l'utilise sans revérifier (`checked_inst`) ; une règle dérivée acceptée est admissible et s'élimine (`fam_step`, `fam_base`) ; vérificateur `kcheck`, énoncé des théorèmes `kprovable` (« le jugement s'élabore et il est dérivable dans la théorie de base »), correction `kcheck_sound` (pour une table valide) ; pour les fichiers générés, `tprovable` (le même énoncé pour un contexte gabarit) et `valid_provable` : toute entrée `dchecked` sans prémisse locale d'une table valide est un théorème |
| `Examples.v` | HA à l'ordre (2,1) écrit à la main comme le compilateur le produira : table `Arith` (zéro, successeur, `rec{s}` aux sortes de données), définitions de la théorie (`add`, `mul`, `le` et leurs δ), règles HA (prélude, axiomes, récurrence) ; conversions β, `rec_zero`, `rec_succ` ; théorèmes vérifiés par `vm_compute` (∀n. n = n directement et par récurrence, succ(0) = 0 ⇒ ⊥, et par conversion : un β-redex, un pas de rec, une chaîne de deux pas sous succ, le(0, 0)) ; le fichier `arith_base.formal` : une abréviation `double`, ∀n. add(0, n) = n par récurrence (δ et rec dans les certificats), les règles dérivées `zero_add`, `succ_cong` et `eq_sym{s}` (utilisée aux sortes N et N → N) ; rejets (preuve fausse, ∀ sur N → O, de bord à l'ordre (2,1), certificat faux, `eq_sym` à N → O, règle dérivée à preuve fausse, règle qui utilise une règle plus récente) ; `zero_add` et `succ_cong` sont vérifiées une fois (`ab_valid`), `eq_sym{s}` à chaque usage |
| `Gen.v` | abréviations transparentes pour les fichiers générés par `sfc rocq` : termes (`sc`, `scp`, `var`, `tlam`, `tapp`, à partir de listes d'arguments), certificats (`crule`, `ccong`), preuves (`pr`) |
| `Bench.v` | familles de preuves pour les mesures (phase 4) : n conjonctions de ⊤ ; add(0, succⁿ(0)) = succⁿ(0) par un certificat de n + 2 pas ; une chaîne de k règles dérivées dont chacune applique deux fois la précédente (coût 2ᵏ si elles sont revérifiées à chaque usage, linéaire si elles sont vérifiées une fois : `chain_16`) |
| `Extract.v` | **extraction** en OCaml du vérificateur (`kcheck`, `rules_of`, `valid_b`…), des contrôles pour le front-end (`kform_ok`, `krule_ok`, `kconv_ok`, définis dans `Kernel.v`), des préludes, du corpus et des familles de `Bench.v`, vers `assistant/extracted/kernel.ml` (chaînes natives d'OCaml, entiers et booléens d'OCaml ; les preuves disparaissent) |

## Choix de conception

**Typage intrinsèque.** Un terme `t : tm Γ s` est bien typé par construction.
Une variable `x : var Γ σ` est un indice de de Bruijn qui porte sa
spécification.

```coq
Inductive tm : ctx -> Srt -> Type :=
| tvar {Γ σ} : var Γ σ -> args Γ (dom σ) -> tm Γ (cod σ)
| tsym {Γ σ} : Sym σ -> args Γ (dom σ) -> tm Γ (cod σ)
with args : ctx -> list spec -> Type :=
| anil {Γ} : args Γ []
| acons {Γ σ Θ} : tm (dom σ ++ Γ) (cod σ) -> args Γ Θ -> args Γ (σ :: Θ).
```

**Convention de de Bruijn.** Dans `Θ ++ Γ`, les variables de `Θ` sont les
plus récentes. Le corps d'un argument de spécification `Spec Θ b` vit dans
`Θ ++ Γ`, et le premier élément de `Θ` est l'indice 0. Le terme d'une
spécification σ dans Γ est `tms Γ σ := tm (dom σ ++ Γ) (cod σ)`.

**Vecteurs.** Un vecteur de Γ = [σ1,…,σn] vers Δ est une liste de termes
[t1,…,tn] avec `ti : tms Δ σi`, c'est-à-dire exactement `args Δ Γ`.
`vsubst t v` fait passer de `tm Γ s` à `tm Δ s`. Dans la catégorie des
contextes, c'est un morphisme Δ → Γ. Les substitutions fonctionnelles
`sub Γ Δ` ne servent qu'en interne, dans des énoncés point par point.

**Kits.** Toutes les opérations (renommage, instanciation, substitution) sont
des instances d'une seule traversée `trav`, structurelle sur le terme. Un kit
envoie chaque variable soit sur une variable, soit sur un corps accompagné
d'une fonction d'application.

**Substitution héréditaire.** `happ σ Ξ u a` instancie les variables liées
du corps `u : tms Ξ σ` par les arguments `a`. Elle est définie par
récursion structurelle sur σ : les appels récursifs portent sur les
spécifications de `dom σ`. Il n'y a ni carburant ni récursion bien fondée,
donc tout calcule par `reflexivity` (voir `Examples.v`).

**Termination des preuves.** Le lemme de substitution héréditaire
(`happ_commutes`) est prouvé par récurrence sur `depth σ + m`, où `m`
majore les profondeurs des spécifications substituées par le kit.

## La catégorie syntaxique (`Syn.v`)

- **Objets** : les contextes. **Morphismes** Γ ~> Δ : les vecteurs `args Γ Δ`
  (des termes de Γ pour les variables de Δ). Identité `vid`, composition
  `vcomp`. Les homs sont des setoïdes ; pour l'instant leur relation est
  l'égalité de Leibniz. La catégorie modulo conversion s'obtiendra en
  changeant seulement cette relation.
- **Terminal** : le contexte vide `[]`.
- **Produit** : `Γ × Δ := Δ ++ Γ` (les variables du second facteur sont les
  plus récentes). Appariement `vcat`, projections par vecteurs de variables
  η-expansées.
- **Exponentielle** : `Γ^Δ` remplace chaque spécification `Spec D c` de Γ par
  `Spec (D ++ Δ) c`. La curryfication est le renommage de réassociation
  `D ++ (Δ ++ Ξ) ≃ (D ++ Δ) ++ Ξ`. La propriété universelle découle de la
  naturalité de la décurryfication (`vuncurry_nat`).

Les quatre instances sont prouvées **sans axiome** (`Print Assumptions`).

## Systèmes de calcul (`Calculus/`)

- **Définition minimale.** Un système de calcul est une relation
  d'équivalence `conv` sur les termes (même contexte, même sorte) qui vérifie
  une seule condition : si `t ~ t'` et si les vecteurs `v`, `v'` sont reliés
  composante par composante, alors `vsubst t v ~ vsubst t' v'`. La stabilité
  par substitution et la congruence pour les symboles et les variables en
  découlent (`conv_tsym`, `conv_tvar`). La décidabilité est une propriété à
  part.
- **Règles.** Une règle est un couple de termes dans un contexte de
  métavariables. Une famille de règles, indexée par un type quelconque pour
  couvrir les schémas, engendre le plus petit système qui la contient.
- **Catégorie modulo conversion.** Mêmes objets, mêmes morphismes et mêmes
  constructions que `Syn` ; seule la relation de setoïde des homs change.

## Systèmes logiques (`Logic/`)

- **Pas d'opération sur les sortes à ce niveau.** La logique propositionnelle
  ne demande qu'une sorte `P` et des symboles. Les flèches entre sortes
  viendront avec la couche fonctionnelle, sous forme de *relation*
  `Arr a b c` plutôt que de fonction partielle.
- **Structures sur une signature.** Chaque connecteur est une classe : la
  signature *contient* un symbole de la bonne arité. Les couches ultérieures
  (arithmétique, quantificateurs, ordres (n,p)) ajouteront leurs propres
  classes sans modifier les précédentes.
- **Règles schématiques.** Une règle est donnée dans un contexte de
  métavariables et instanciée par un vecteur. Les prémisses peuvent étendre
  le contexte de termes : c'est ce qui servira pour ∀I et sa variable propre.
- **Méta-théorèmes une fois pour toutes.** L'affaiblissement, la
  réindexation et la coupure valent pour toute famille de règles.
- **Modularité des fragments.** Les familles de règles se combinent par
  somme ; les règles dérivées valent pour toute famille qui contient celles
  du connecteur (classe `Includes`).

## Couche fonctionnelle (`Functional/`)

- **Une relation plutôt qu'une fonction partielle.** `Arr a b c` est une
  famille de types ; les symboles lambda et app prennent un témoin. Une sorte
  trop haute n'a pas de témoin, ce qui donne la troncature sans `option` ni
  preuves de bornes dans les sortes. L'unicité de c est une propriété à part
  (`arr_functional`).
- **β et η comme schémas.** Une règle par témoin ; le corps `t(x)` de β est
  l'η-expansé de la métavariable t, ce qui rend l'instanciation immédiate
  (`vsubst_eta`). Les familles de règles de calcul se combinent par `crsum`
  et `CIncludes` (dans `Calculus/Rules.v`).
- **La graduation est une donnée**, contrainte par `Arr`. La borne (n,p) et
  la clôture « au bord » sont une classe à part ; on ne quantifiera que sur
  les sortes strictement sous la borne.
- **Bornes infinies.** Les bornes n, p de l'ordre et la hauteur r des
  récurseurs sont des `bound` : un entier ou ω. Avec n = ω ou p = ω, toutes
  les sortes de hauteur finie correspondante sont quantifiables ; avec
  r = ω, il y a des récurseurs à toutes les sortes de hauteur
  propositionnelle nulle. Grâce à la coercion `fin`, les entiers s'écrivent
  tels quels (`(n := 1)`).

## Quantificateurs (`Quantifiers/`)

- **Les quantificateurs sont des lieurs** de spécification
  `Spec [Spec [ι s] P] P`, l'égalité un symbole `Spec [ι s; ι s] P`.
- **Variable propre structurelle.** La prémisse de ∀I étend le contexte de
  termes ; les hypothèses y sont affaiblies, donc la variable propre
  n'apparaît pas dans Ξ par construction. Dans le schéma, la formule φ(x) de
  la prémisse est l'η-expansé de la métavariable φ sous le nouveau lieur.
  ∃E suit le même principe.
- **Ordre (n,p).** Les symboles de quantification et d'égalité demandent une
  preuve que la sorte est quantifiable (grade strictement sous (n,p)). Les
  familles de règles sont indexées par les sortes quantifiables et
  contiennent, pour chacune, les règles génériques de `Quant.v`.

## Arithmétique (`Arithmetic/`)

- **Deux bornes indépendantes.** L'ordre logique (n,p) borne les
  quantifications ; la hauteur `r` borne les récurseurs : rec_s n'existe que
  pour les sortes de grade (m,0) avec m < r. Comme pour les quantificateurs,
  le symbole demande une preuve, donc une signature ne peut pas en contenir
  de trop haut. Une hauteur propositionnelle nulle exclut l'élimination forte.
- **Calcul et déduction séparés.** Les équations de rec sont des règles du
  système de calcul ; la récurrence et S t ≠ 0 sont des règles de déduction.
  Dans les preuves, les calculs passent par `d_conv`.
- **Récurrence sans quantificateur.** Le schéma conclut φ(t) pour tout
  terme t ; le pas est une prémisse qui étend le contexte par une variable
  propre x, sous l'hypothèse φ(x). Il vaut donc aussi pour les sortes
  non quantifiables.

## Théorie des ensembles (`SetTheory/`)

- **Opérations comme termes.** Compréhension, remplacement et description
  sont des lieurs de la signature : ils prennent une formule ou une fonction
  en argument. Ce ne sont pas des quantifications, donc ils ne dépendent pas
  de l'ordre (n,p).
- **Déduction modulo à la Dowek–Miquel.** Chaque axiome d'appartenance
  devient une règle de calcul sur `P`, et les preuves les utilisent par
  conversion. La règle de ω se déplie sans fin : le système engendré n'est
  pas terminant, ce que la définition (une simple congruence) autorise.
- **Le reste en déduction.** L'extensionnalité et la description ne sont pas
  des équivalences entre une proposition atomique et sa définition ; elles
  restent des règles de déduction, à prémisses avec variable propre.

- **CC et DC de IZF à partir des schémas ε.** Les schémas de
  `IZFeCC.v` et `IZFeDC.v` parlent de ε, de l'égalité de Leibniz et des
  termes ω et ⟨·,·⟩ ; ceux de IZF (`IZF_cc`, `IZF_dc`) sont des formules de
  L_IZF, où ω est « le plus petit ensemble inductif » et les couples sont
  définis par une formule de Kuratowski. Le passage de l'un à l'autre
  représente chaque élément de IZF par un élément intensionnel (a ∈ x donne
  a ≃ a′ ε x), et le seul point délicat est la fonctionnalité : un entier
  n de IZF a plusieurs représentants n′ ε ω, alors que le schéma ε ne donne
  l'unicité que pour un même représentant. Elle vient de ce que **sur ω,
  ≃ entraîne l'égalité de Leibniz** (`nat_leib`) : par ε-induction, si
  S(y) ≃ S(y′) alors y ≃ y′, le cas y ∈ y′ ∧ y′ ∈ y étant exclu par
  l'absence de 2-cycle pour ∈. Pour DC, il donne aussi n₁ = S(n₀) dès que
  n₁ ≃ S(n₀), ce qui ramène le pas de IZF (Succ(m, n)) au pas ε.

## Extensions (`Extensions/`)

- **Deux niveaux.** La conservativité est définie abstraitement, sur des
  traductions de jugements quelconques ; les interprétations syntaxiques en
  sont une source. Les théorèmes génériques (composition, rétraction,
  famille de traductions) ne dépendent donc pas de la syntaxe.
- **Conservativité partielle.** Une classe K de jugements de la base ;
  l'extension est K-conservative si elle n'ajoute aucun jugement valide
  de K. La Π₂-conservativité est le cas où K est la classe des énoncés
  Π₂ clos. La méthode par famille de traductions couvre l'argument de
  Friedman, où la traduction dépend de l'énoncé.
- **Relativisation.** Une interprétation de systèmes logiques fournit, en
  plus des symboles, un prédicat D_σ par spécification ; la traduction d'un
  jugement ajoute D_σ(x) pour chaque variable x : σ du contexte. Pour un
  sous-type {x : S | P(x)}, D vaut P sur la nouvelle sorte et ⊤ ailleurs, et
  les quantificateurs relativisés ne sont que des interprétations de
  symboles.
- **Commutation avec la substitution.** Elle suit la preuve de
  `happ_commutes` : un lemme de traversée pour deux kits reliés par la
  traduction, dont le cas des variables substituées utilise la commutation
  avec `happ` à une profondeur plus petite, et une récurrence sur la
  profondeur. Les contextes ⟦D ++ Γ⟧ et ⟦D⟧ ++ ⟦Γ⟧, égaux mais pas
  définitionnellement, sont reliés par un renommage (`capp`).
- **Traduction bien typée sans transport.** `smap` ne se réduit pas sur une
  spécification variable ; la traduction des termes fait une analyse de cas
  sur σ là où le type doit se réduire, et prend l'environnement des
  variables après le filtrage (comme `ren_tm`).
- **Extensions par définition.** Pour éliminer un symbole f défini par
  ∀x⃗ ∃!y φ(x⃗, y), la traduction est écrite par continuation : chaque
  occurrence de f(u⃗) introduit ∃y. φ(u⃗, y) ∧ …, qui remonte jusqu'à la
  position de formule la plus proche. La difficulté est la substitution :
  t[u/x] traduit place une copie de l'existentielle de u à chaque
  occurrence de x, alors que l'instance de la règle dans L nomme une seule
  valeur. On la traite comme une relation logique : une composante terme
  est reliée à une valeur « déterminée » (`DetT` : pour toute
  continuation, la traduction équivaut à la continuation appliquée à la
  valeur), et l'ouverture (`open_mut`) fournit ces valeurs dans un contexte
  étendu, par la totalité, l'unicité donnant la détermination. Les
  formules de L respectent l'équivalence (`repl`) dès que les symboles de
  sorte P la respectent à leurs positions de formules : c'est le seul point
  où la logique du premier ordre intervient.
- **La couche du bord.** Un terme λ d'une sorte flèche non quantifiable
  n'a pas de valeur dans L (λx. f(x) n'est pas un terme de L), mais il
  n'apparaît qu'en tête d'une application. La traduction transporte donc
  une **pile** des valeurs des arguments en attente : un λ devant une pile
  non vide lie sa variable à la valeur de tête, ce qui contracte le
  β-redex au moment de la traduction. Les arguments de app étant de sorte
  non flèche, la valeur substituée ne crée jamais de nouveau redex : c'est
  « normaliser par β puis traduire », en une seule passe structurelle. Les
  valeurs déterminées (`DetS`) sont celles d'une application t·sp, et le
  lemme de substitution passe sous un λ en liant sa variable à la même
  valeur des deux côtés (`CRA_cons1`, `CRF_cons1`). La traduction d'une
  formule de L n'est plus elle-même mais sa forme β-réduite, d'où une
  conversion par β dans L. Pour η, il faut que la sorte flèche détermine son
  domaine, son codomaine et le témoin de `Arr` : λx. app(F, x) devant la
  pile v⃗ se traduit alors exactement comme F devant v⃗.

## Modèles (`Models/`)

- **Sémantique fonctorielle.** Un modèle du calcul est un morphisme de CCC
  depuis la catégorie syntaxique modulo conversion, à isomorphisme canonique
  près. La correction du calcul et l'interprétation de la substitution par
  la composition sont alors immédiates. Les données concrètes (objets pour
  les sortes, morphismes pour les symboles) s'en déduisent ; réciproquement
  (Lawvere–Lambek–Scott, `LLS.v`), des données concrètes qui valident le
  calcul s'étendent en un morphisme de CCC qui les redonne.
- **Lawvere–Lambek–Scott par environnements.** Un terme de Γ s'interprète
  relativement à un environnement ρ : ∀ σ, var Γ σ → X ~> ⟦σ⟧, et non
  directement sur ⟦Γ⟧ : sous les lieurs d'un argument, le contexte devient
  D ++ Γ, dont l'interprétation n'est pas définitionnellement ⟦Γ⟧ × ⟦D⟧.
  L'environnement relevé (`ext`) évite tout transport. La substitution étant
  héréditaire, le lemme de substitution suit `Commute.v` : un lemme de
  traversée pour les kits dont les fonctions d'application sont correctes,
  puis la correction de `happ σ` par récurrence sur la profondeur de σ.
- **Les isomorphismes canoniques sont explicites.** ⟦D ++ Γ⟧ ≅ ⟦Γ⟧ × ⟦D⟧ se
  prouve par la monomorphie conjointe des projections (`proj_ext`) ;
  ⟦b⟧^⟦D ++ Δ⟧ ≅ (⟦b⟧^⟦D⟧)^⟦Δ⟧ et ⟦Γ^Δ⟧ ≅ ⟦Γ⟧^⟦Δ⟧ sont construits à la
  main, car l'isomorphisme `exp_respects_iso` de la bibliothèque est opaque.
  La cohérence `fmap_curry` se déduit de `fmap_uncurry`, qui se calcule
  composante par composante sur Γ.
- **P représente les prédicats définissables.** Une formule est un
  morphisme Γ → [ι P] ; elle s'interprète par la réindexation du prédicat
  générique T. On ne demande pas que tout prédicat soit de cette forme : le
  modèle n'est pas forcément « plein », ce qui évite de retomber sur HOL.
- **Les règles sont des conditions sur le modèle.** Un modèle d'une logique
  est une structure où chaque règle est saine ; la correction en découle.
  Les propriétés structurelles (compatibilité des connecteurs, fibres
  booléennes) rendent saines les familles de règles correspondantes.
- **L'ordre (n,p) dans la sémantique.** Les quantificateurs sont des
  adjoints à la réindexation le long des projections Γ × [ι s] → Γ, et
  l'égalité un « ∃ le long de la diagonale » ; on ne les demande que pour
  les sortes quantifiables. Les sortes du bord sont interprétées, mais on
  ne peut ni quantifier ni comparer le long de leurs projections.
- **Complétude tautologique.** Le modèle syntaxique, dont les fibres sont
  les formules modulo prouvabilité, est un modèle de toute logique qui
  contient IPC ; un jugement valide partout y est valide, donc prouvable.
  Comme rien n'impose de modèle plein, cette sémantique est « à la Henkin ».
- **Set-modèles dans `PSet` plutôt que dans `Sets`.** La catégorie `Sets`
  de la bibliothèque est cartésienne fermée sans axiome, mais l'égalité de
  ses morphismes vit dans `Type`. Dans `PSet` (setoïdes à équivalence dans
  `Prop`), elle vit dans `Prop` ; on peut donc la prouver par récurrence sur
  une preuve de conversion, et un système engendré se valide en ne vérifiant
  que ses règles (`pset_generated`). Une catégorie des types nus demanderait
  l'extensionnalité fonctionnelle.
- **Cadres d'évidence et tripos.** Un prédicat sur X est une famille
  X → Φ ; l'ordre est uniforme : φ ≤ ψ s'il existe *une* évidence e avec
  φ(x) —e→ ψ(x) pour tout x. Les évidences dérivées (pour ∨, ∃, l'égalité,
  le changement d'index) ne dépendent que des évidences données, ce qui
  rend la construction stable. Φ est un setoïde, ce qui évite
  l'extensionnalité (pour la réalisabilité, des parties de E comparées par
  double inclusion, comme dans `PCA.v`). Seuls ⊤, ∧, ⇒ et ⋀ (sur les parties de Φ) sont primitifs ; ⊥, ∨ et ∃
  sont codés en quantifiant sur Φ lui-même. Le cas Φ = Prop redonne la
  sémantique tarskienne.
- **Triposes sur une base quelconque.** Les triposes (`Tripos.v`) sont pris
  au-dessus d'une CCC quelconque et non de Set, pour pouvoir changer de
  catégorie de base (setoïdes, assemblées…). Beck–Chevalley n'est demandé
  que dans le sens non trivial, et l'égalité sans paramètres : la forme
  paramétrée, celle qu'utilisent les modèles, s'en déduit. Le prédicat
  générique ne sert pas à la correction d'un modèle donné (`TriposModel.v`
  ne l'utilise pas) mais à sa **construction** pour le système libre : les
  connecteurs, ∀ₛ, ∃ₛ et =ₛ y sont des constantes du calcul, qu'il faut
  interpréter par des morphismes de C ; on prend les morphismes
  caractéristiques des opérations du tripos (`TriposFree.v`). Les sortes
  flèches de la langue objet ne sont pas forcément interprétées par les
  exponentielles de la base : il suffit d'un rétract (`arr_retract`), car le
  système libre ne demande que β. Les fonctions du métalangage (lieurs,
  métavariables) restent interprétées par de vraies exponentielles ; c'est
  là que la base doit être cartésienne fermée. Dans
  `TriposModel.v`, l'hypothèse « symboles standard » porte sur les seuls
  morphismes ⟦f⟧ ; la compatibilité avec toutes les formules s'en déduit
  par le calcul de `stm`. Pour valider β par récurrence sur la conversion,
  on demande que les homsets de la base soient propositionnels
  (`prop_homs`), ce qui est le cas des catégories de setoïdes.
- **Deux couches pour le système libre.** Le calcul du système libre
  (β seul) ne voit les connecteurs, ∀ₛ, ∃ₛ et =ₛ que comme des constantes :
  son modèle fonctionnel vit dans **toute CCC** (`CCCFree.v`), avec un objet
  quelconque pour O et des morphismes quelconques pour ces constantes. Un
  tripos n'ajoute que la couche logique (`TriposFree.v`) : O ↦ Ω, et les
  constantes logiques interprétées par les morphismes caractéristiques des
  opérations des fibres.
- **Présentation représentable.** Un tripos est équivalent à celui dont les
  fibres sont les homsets C(X, Ω), ordonnés par f ⊑ g ssi f*σ ≤ g*σ
  (`TriposRep.v`) : χ et (−)*σ sont inverses à ≡ près et préservent toute
  la structure. Les connecteurs propositionnels deviennent des opérations
  internes Ω × Ω → Ω composées point à point ; ∀, ∃ et = restent donnés
  fibre par fibre (sans exponentielles, ∀_Y n'est pas une opération interne
  sur Ω). Un tripos est donc entièrement décrit par Ω et le préordre sur
  les homsets C(X, Ω), ce qui est le point de vue « on interprète P par Ω,
  puis on définit les fibres par les morphismes vers Ω ».
- **Q[E] pour les versions extensionnelles.** Dans Q[E], chaque objet
  porte son égalité interne : c'est elle, et non l'égalité de Rocq, qui
  fait de l'exponentielle (toutes les fonctions, égalité extensionnelle)
  une vraie exponentielle, sans extensionnalité fonctionnelle ni logique
  classique, pour *tout* cadre.
- **PreAsm[E] pour les versions intensionnelles.** La faiblesse de
  l'exponentielle de PreAsm[E] ne vient que du quotient des morphismes par
  l'égalité interne ~ de Kleene : deux fonctions qui ne diffèrent qu'en des
  points sans réalisateur y sont identifiées, alors que leurs codes restent
  distincts dans l'exponentielle. Si l'on compare les morphismes (fonctions
  totales suivies, sur des setoïdes) par l'égalité **du métalangage**, point
  par point, cette même exponentielle devient une vraie exponentielle,
  pour tout cadre, sans (F1) ni raisonnement classique (`PreAsm.v`). Le
  tripos et le système libre s'y construisent alors comme pour Q[E], et
  donnent directement le modèle intensionnel : pas besoin de passer par un
  rétract d'exponentielle ni par un second niveau. Les setoïdes jouent le
  rôle de la méta-théorie ensembliste extensionnelle des notes ; avec des
  supports nus, ξ demanderait l'extensionnalité fonctionnelle de Rocq.
- **Complétude structurelle d'ordre (n,p).** Le modèle syntaxique porte aussi
  des structures de quantification et d'égalité pour chaque sorte
  quantifiable. Pour l'égalité, E_Γ est la formule x₁ = x₀ ; sa minimalité
  parmi les prédicats vrais le long de la diagonale est exactement le
  transport. La complétude vaut donc pour la notion *structurelle* de
  modèle d'ordre (n,p), et pas seulement pour « un modèle où chaque règle est
  saine ».

- **Mémoïsation et choix dénombrable (`VE/MemSCA.v`).** Le générateur g
  d'une relation totale R(t, i) peut rendre, d'un appel à l'autre, des
  témoins différents (non-déterminisme) : il ne réalise pas une fonction.
  `cMemo` · g alloue une case ℓ et rend `cLook ℓ`, qui fige le premier
  résultat de g · ⌜t⌝ dans la table. La sous-relation déterminée est
  S(t, i) : « la première entrée (ℓ, t) vaut c, et i est l'indice choisi
  pour elle ». Le choix de i porte sur l'entrée et le préfixe de l'état qui
  la précède, objet dénombrable (codé dans ℕ par `enc_x`) ; c'est là, et
  là seulement, que sert `CC_N`. Comme un état futur prolonge la liste
  sans la modifier, ce préfixe et donc i sont les mêmes dans tous les
  futurs, d'où la stabilité de S, et S est fonctionnelle parce que la
  première entrée pour (ℓ, t) est unique (`first_unique`). La validité des
  entrées n'est pas une condition sur les états (qui serait
  autoréférente) mais un invariant des états atteignables (`reach_inv`).
  Les clés de la table sont des numéraux canoniques : un réaliseur de ⌜t⌝
  est décodé en appliquant ses étiquettes (tagT, tagF) aux numéraux 0 et 1,
  ce qui donne un résultat déterminé quel que soit le réaliseur (`m_dec`).
  Les ⋀ sont gelés (`cGen` e := λc. λ⊤. e · c), sans quoi ⋀∅ = ⊤
  exigerait la terminaison de e.

- **Le choix dépendant par mémoïsation récursive.** Le générateur de la
  case ℓ reçoit `cLook ℓ` (primitive `cMemoR`) : l'entrée 0 est le départ,
  l'entrée t + 1 est h · a, où a est la première composante de l'entrée t,
  *lue dans la table*. Une issue de `cLook ℓ` · ⌜t⌝ étant toujours la
  première entrée (ℓ, t) de l'état d'arrivée, la suite est figée sur chaque
  branche et chaque entrée suit la précédente. La totalité de `cLook ℓ` se
  prouve par récurrence sur t (`look_tot`), la spécification du générateur
  au rang t + 1 utilisant la totalité au rang t (`m_gen`). Les indices se
  choisissent niveau par niveau : celui de l'entrée t + 1 doit vérifier
  R(i, ·), où i est l'indice choisi pour l'entrée t, élément de I et non
  entier ; on ne peut donc plus choisir entrée par entrée sur un domaine
  dénombrable. On choisit une suite de fonctions de choix (une par
  niveau, chacune compatible avec la précédente) par le choix dépendant
  méta `DC_N`, chaque pas étant un choix dénombrable (`CC_N`).

## HA et le système libre (`HA/`)

- **HA sans axiome arithmétique.** La récurrence n'est pas une règle de
  Free : elle est *contenue* dans la relativisation D_N, définie
  imprédicativement (ce qui demande X : N → O quantifiable, d'où l'ordre
  (ω,ω), ou au moins (2,1)). S t ≠ 0 devient la réécriture S t = 0 ~ ⊥.
- **Relativisation de toutes les sortes.** D est défini par récurrence sur
  les types : imprédicatif sur N, ⊤ sur O, héréditaire sur les flèches. Les
  conditions de clôture « s₁(t₁), …, sₙ(tₙ) ⇒ s(f(t⃗)) » ne sont pas des
  hypothèses : elles sont *prouvées* pour chaque symbole (`fundamental`).
- **Admissibilité plutôt qu'identité des règles.** Les règles
  propositionnelles et d'égalité se traduisent en elles-mêmes
  (`tr_rule_adm_rule`, par `reflexivity`) ; ∀I, ∀E, ∃I, ∃E, la récurrence
  et S t ≠ 0 se traduisent en règles seulement admissibles, et seulement
  pour les contextes de sortes (`sctx`), d'où `interp_sound_on`.
- **Modèle de HA par composition.** On ne construit pas de modèle de HA
  directement : on modélise Free, qui n'a aucune règle arithmétique, dans le
  tripos d'un cadre quelconque, et l'on pose ⟦φ⟧_HA := ⟦φ^D⟧_Free. La
  récurrence, qui ne vaut pas uniformément sur nat dans un cadre
  quelconque, est réalisée *à travers* D_N.
- **Règles de calcul à égalité près.** La réécriture S t = 0 ~ ⊥ demande
  ⟦S a = 0⟧ ≡ ⟦⊥⟧ dans Φ, ce que ne donnent pas l'égalité de Leibniz et le
  ⊥ codé. D'où =_N ↦ « (a =? b) = true » et ⊥ ↦ « false = true », qui se
  calculent l'un en l'autre, et une condition de compatibilité affaiblie en
  équivalence uniforme.

- **Types inductifs à arités finies.** Les paramètres sont de sorte N et
  les arguments récursifs de sorte Wᵢ, ce qui garde le modèle discret (des
  arbres finis). La relativisation D_W est imprédicative comme D_N ; la
  récurrence sur Wᵢ n'est donc pas une règle de Free, elle est contenue dans
  D_W. Les équations de rec_W existent en deux versions : des conversions
  (HA, la version d'usage) et des règles de déduction (HAE, la version que
  vise la conservativité par codage).
- **Interprétations « même sorte ».** Les spécifications des constructeurs
  et des récurseurs dépendent de la description, qui est un paramètre : la
  traduction générale, qui calcule ⟦σ⟧ par `smap`, ne se réduit plus. La
  relativisation ne change pas les sortes ; elle passe par la variante
  `Extensions/Same.v`, où une interprétation envoie f : σ sur un terme de
  spécification σ elle-même, et tous les symboles autres que ∀ et ∃ sont
  interprétés uniformément par f(x⃗).

## Le théorème de l'éventail (`Fan/`)

- **Tout en entailments.** Un EF n'a pas d'éléments : la preuve de
  l'article, qui raisonne sur *un* réalisateur de la barre, est reformulée
  sans points ni mondes. Les faits méta (« f s'annule », « F est continue »)
  sont portés par [P] := ⋁_{p:P} ⊤, sans contenu calculatoire, et produits
  dans l'entailment elle-même ; la recherche est donc une forme interne du
  principe de Markov.
- **La barre donne une fonctionnelle.** L'existentiel fort au type
  (N → B) → N remplace « regarder ce que calcule b » : tout dépend ensuite
  d'une fonctionnelle méta G, indice d'un ⋁.
- **Les oracles, c'est la continuité partout.** ⌜G⌝ ≤ [G continue en *tout*
  chemin] : dans ESAT, un réalisateur de ⌜G⌝ reste réalisateur dans le
  monde où α est un oracle. Les mondes de Kripke servent à prouver cette
  hypothèse, ils n'apparaissent plus dans le théorème.
- **Une barre décidable simple.** C_G(ℓ) :⇔ ∃ j ≤ |ℓ|, G(ℓ↾j 0^∞) ≤ j, sans
  énumération des mots ; les mots de longueur n sont les bits des k < 2ⁿ.
- **FT dans HA, sans EFdata imposée.** L'énoncé vit dans HA_ω^{ω,ω} +
  listes, et son interprétation est celle du modèle de HA sur un cadre
  quelconque (relativisation D). Les entiers de ce modèle (D_N) forment une
  EFdata sur tout cadre (`efD`) : les EFdata ne servent plus que de
  présentation des hypothèses. Le transfert ne dépend pas du choix des
  codes, car deux EFdata sur un même cadre ont des codes uniformément
  équivalents ; la preuve abstraite de `Robust.v` est donc réutilisée telle
  quelle. Deux ajustements à l'énoncé de l'article : la monotonie est
  énoncée le long des chemins (B(α↾n) ⇒ B(α↾(n+k)), avec α, n, k
  relativisés) et les chemins sont des α : N → N lus par sg.

- **Le théorème 41 en contexte.** Les conditions de l'article portent sur
  des réalisateurs (« pour tout t ⊩ ⊤ ≤ ⌜f⌝ »), alors qu'un EF abstrait n'a
  pas de points : on les énonce comme des entailments. Deux ingrédients
  implicites dans l'article deviennent des hypothèses : le **choix** (un
  réalisateur de ∀α. ∃n est un code de fonctionnelle) et la **localité**
  (ce qu'entraîne l'image de φ dans les mondes futurs, pour un fait méta,
  φ l'entraîne dans E), qui remplace le transport des réalisateurs le long
  des morphismes. Les EFdata restent nécessaires dans le foncteur : un
  morphisme strict préserve les codes, pas D_N (dont le ⋀ porte sur les
  prédicats de chaque fibre) ; le passage à HA se fait ensuite par
  l'équivalence des codes.

- **Les modèles à oracles.** L'application est la réduction quelconque
  (relationnelle) : les axiomes de l'EF ne demandent pas de stratégie. La
  confluence sert seulement à identifier les numéraux calculés. Un oracle
  *frais* (étiquette plus grande que toutes celles du réalisateur) donne à
  la fois la continuité (une réduction ne lit qu'un nombre fini de valeurs
  de l'oracle, on la rejoue avec un autre chemin) et l'existentiel fort (on
  substitue l'oracle par un code quelconque du même chemin : la valeur
  calculée par la barre ne dépend pas du code, ce que la preuve du
  théorème 28 utilise implicitement). Les réalisateurs d'un monde ne
  contiennent que des oracles interprétés dans ce monde.

## Normalisation forte et confluence (`Normalization/`)

- **Tait–Girard, en Kripke.** Les candidats sont des prédicats sur les termes
  de tout contexte, stables par renommage : les corps des arguments vivent
  dans des contextes étendus, et l'on quantifie sur les renommages dans la
  définition de RED, ce qui donne la stabilité par renommage sans
  récurrence.
- **Pas de stabilité par substitution héréditaire générale.** Une réduction
  dans un argument substitué peut être copiée ou effacée par la substitution
  héréditaire : t → t' n'entraîne t[v] → t'[v] que pour des substitutions du
  premier ordre, et le cas général demanderait une récurrence sur la
  profondeur des spécifications. On l'évite : seuls le contractum t[u/x] (x
  sans argument) et les renommages sont utilisés. Pour les têtes neutres
  (variables, symboles sans règle), on raisonne sur la **SN** des arguments et
  non sur leur réductibilité (`sneu`) : les réduits d'une tête neutre ne
  touchent que ses arguments, et une application de tête neutre n'est jamais
  un redex.
- **Le rang à la place du point fixe.** RED est définie par récursion sur un
  rang des sortes, qui décroît vers la source et le but des flèches. Pour le
  système libre, c'est la taille du type. Une sorte récursive positive
  (a ≅ s → a, permise par une relation `Arr` quelconque) demanderait de
  définir RED par un plus petit point fixe à chaque niveau (Mendler) ; ce
  n'est pas fait.
- **Inversions sans axiome.** Les inversions de la réduction comparent des
  symboles de spécifications a priori différentes : l'égalité décidable des
  sortes donne l'unicité des preuves d'égalité entre spécifications
  (`Eqdep_dec`). La « small inversion » (`red1_inv`, `ared1_inv`, prédicats
  calculés sur le terme de départ) évite les équations entre termes à
  inverser.
- **La confluence demande la substitution héréditaire générale.**
  Contrairement à SN, la confluence a besoin de « t ⇒ t' et v ⇒ v'
  donnent t[v] ⇒ t'[v'] » pour des vecteurs quelconques : au cas d'une
  variable appliquée x(a⃗), on obtient happ(v(x), a⃗) = v(x)[a⃗, id], une
  nouvelle substitution. La récurrence porte sur un majorant m des
  profondeurs des composantes du vecteur qui ne sont pas des η-expansés de
  variables (celles-ci se traitent par happ(η(y), a⃗) = y(a⃗)) : la
  nouvelle substitution a⃗ ++ id a ses composantes non triviales de
  profondeur < depth(σ) ≤ m. La réduction parallèle, plutôt que le
  lemme de Newman, évite d'avoir à traiter la duplication des redex.

## Résultats principaux

Sur les vecteurs (`Vectors.v`) :

- `vsubst_vid : vsubst t (vid Γ) = t`
- `vsubst_vsubst : vsubst (vsubst t v) w = vsubst t (vcomp v w)`
- `vcomp_assoc`, `vcomp_vid_l`, `vcomp_vid_r` : les vecteurs forment une catégorie
- `vcomp_vcat : vcomp (vcat Θ a v) w = vcat Θ (vsubst_args a w) (vcomp v w)`
- `happ_vsubst : happ σ u a = vsubst u (vcat (dom σ) a (vid Ξ))` (β comme substitution)
- `vsubst_happ : vsubst (happ σ u a) w = happ σ (vsubst_tms u w) (vsubst_args a w)`
- `vsubst_tms_vup`, `ren_vsubst`, `vsubst_ren`, `ren_as_vsubst`

Au niveau interne (`Eta.v`, `Composition.v`) : `subst_id`, `subst_subst`,
`subst_happ` (le lemme de substitution héréditaire), `happ_eta`, `eta_subst`.

## Limites actuelles

- `asimpl` est une base de réécriture, pas une procédure de décision complète
  comme celle d'Autosubst 2. Elle couvre les compositions usuelles.
- Les renommages restent des fonctions `ren Γ Δ`. Leurs lois sont énoncées
  sur les termes (`ren_ren`, `ren_id`), ce qui suffit pour `asimpl`. Si l'on
  veut aussi des égalités entre renommages, on pourra les représenter par des
  vecteurs de variables de la même façon.
- `apply` ne résout pas toujours l'instance `Includes` ; dans les exemples, la
  tactique `nd` enchaîne `eapply` et `typeclasses eauto`.
- Les règles dérivées de `Order.v` demandent les instances d'inclusion des
  familles de règles ; dans les exemples, la tactique `qap` enchaîne
  `eapply` et `typeclasses eauto`.
- Les règles dérivées n'agissent que sur le but. Pour utiliser une hypothèse
  modulo conversion, on dérive sa forme convertie par `d_conv` et l'axiome.
- Les conversions de `Sets.v` pour le remplacement ne sont pas encore
  énoncées comme lemmes dérivés : la règle est dans `mem_rules`, mais aucun
  exemple ne s'en sert.
- `smap f σ` ne se réduit pas pour σ variable, même si f est l'identité (pour
  les interprétations qui ne changent pas les sortes, la variante
  `Extensions/Same.v` contourne le problème) :
  l'interprétation d'un symbole de base « par lui-même » dans une signature
  agrandie ne se définit donc génériquement qu'avec un transport le long de
  l'égalité (propositionnelle) `smap g (smap Some σ) = σ`. C'est l'obstacle
  à lever pour énoncer génériquement les extensions par sous-sortes
  (seuls des exemples concrets, où les spécifications calculent, passent
  aujourd'hui par `reflexivity`).
- Extensions par définition (`DefSound.v`) : les positions d'arguments
  sont des termes sans lieur de sorte non flèche (autre que P), des
  formules liant de tels termes, ou les positions de λ et de app ; les
  symboles de sorte P doivent respecter l'équivalence à leurs positions de
  formules (`Hcong`, prouvée pour les prédicats, ∧ et ∃) ; les
  métavariables des règles sont des termes non flèches ou des formules à
  arguments de tels termes. Le bord est celui du premier ordre : les
  arguments de app sont de sorte non flèche, et les λ à valeur
  propositionnelle (b = P) ne sont pas traités. Pour un calcul de L'
  engendré par des règles, il reste à identifier ses conversions entre
  formules à la réécriture en contexte (`cconv`, dont l'inclusion dans le
  calcul engendré est prouvée, `cconv_generated`) : c'est un lemme
  générique sur les systèmes engendrés, indépendant de la traduction, qui
  demande une récurrence sur la profondeur des spécifications à cause de
  la substitution héréditaire. L'enveloppe dans le cadre abstrait
  (`extension`, qui demande la correction du plongement de L dans L')
  reste aussi à faire.
- Côté modèles, Lawvere–Lambek–Scott : l'existence du morphisme de CCC
  est prouvée, pas son **unicité** (à isomorphisme près) parmi les modèles
  qui redonnent les données. L'hypothèse de validation `Hc` porte sur toutes
  les conversions. Dans une CCC quelconque, on ne peut pas la déduire des
  seules règles génératrices : `gconv` est dans `Prop` et `≈` dans `Type`.
  On le fait dans `PSet` (`pset_generated`) et, plus généralement, dans
  toute CCC à homsets propositionnels (`CCCGen.ccc_generated`).
- Triposes (`Tripos.v`, `TriposFree.v`) : deux instances sont construites,
  Q[E] (`QE.v`, flèches extensionnelles) et les pré-assemblées à égalité
  méta des morphismes (`PreAsm.v`, flèches intensionnelles). La catégorie
  PreAsm[E] des notes (morphismes partiels internement totaux, quotient par
  ~) est formalisée (`Topos/PreAsmP.v`) avec ses limites finies, son
  exponentielle faible et son tripos ; le modèle du système libre n'y est
  pas instancié (`TriposFree.v` demande une base cartésienne fermée, pour
  les lieurs). PreAsm[E,T] (`Topos/PreAsmT.v`) et le foncteur graphe sont
  formalisés, ainsi que PreAsmTot[E] et son foncteur fidèle vers Q[E]
  (`Topos/PreAsmQ.v`) ; ni le choix unique sous (F1)+(F2), ni les limites finies de
  PreAsm[E,T], ni l'équivalence PreAsm[E,T]_ex/reg ≃ Set[E] ne le sont. Le
  prédicat générique est faible (χ_p n'est pas unique), comme chez Pitts.
- Cadres d'évidence : la définition est une reformulation (⇒ et ⋀ séparés,
  les parties de Φ étant des prédicats Φ → Prop) de celle de
  Cohen–Miquey–Tate, dont l'équivalence n'est pas prouvée. Le cadre de réalisabilité d'une PCA est construit
  (`PCA.v`). La correction ne couvre que la logique d'ordre (n,p) :
  le schéma de récurrence de l'arithmétique n'est pas validé directement
  dans le tripos d'un cadre quelconque (avec N ↦ nat et un ordre uniforme,
  il faudrait une évidence qui itère le pas). On le valide en passant par
  la relativisation à D_N (`HA/Model.v`).
- Assistant (`Assistant/`) : le front-end élabore les énoncés et les
  preuves, les fait vérifier par le noyau extrait et génère les fichiers
  Rocq (preuve de concept terminée ; la suite est la phase 9 de la feuille
  de route). Un théorème paramétré par des sortes n'a pas de `Theorem` dans le fichier
  généré : il n'y est vérifié qu'à ses instances utilisées. L'inférence des instances est l'unification du
  premier ordre étendue aux motifs ; un prédicat appliqué à un terme qui
  n'est pas une variable (récurrence, `all_E`) se donne explicitement s'il
  ne se lit pas sur une sous-preuve. Un théorème paramétré par des sortes
  n'est vérifié par le noyau qu'à ses instances utilisées. Une règle dérivée paramétrée par des sortes est
  revérifiée à chaque utilisation : le coût est exponentiel en la
  profondeur des chaînes de telles règles (les règles sans paramètre de
  sorte sont vérifiées une fois). Les preuves portent les instances
  complètes des règles (vecteurs de formules), et les certificats les
  termes intermédiaires : leur taille, donc le temps de vérification, est
  quadratique pour des formules imbriquées ou des calculs longs (pas de
  partage). `vm_compute` est de 7 à 70 fois plus lent que le vérificateur
  extrait, et `Qed` refait le calcul ; `native_compute` n'est pas
  disponible dans l'installation testée. Les contraintes des définitions δ (acyclicité, pas de symbole
  défini dans un membre gauche de conversion) sont à la charge du
  front-end : elles ne servent pas à la correction. La conservativité des
  définitions δ (dépliage, `Extensions/Same.v`) n'est pas certifiée. Le
  système de calcul de la théorie (`KC`) n'est pas encore relié à celui du
  système libre (`free_calc`, β engendré par `beta_rules`) : la normalisation
  forte et la confluence de `TableSig.v` portent sur ce dernier.
- Normalisation (`Normalization/`) : l'**existence** effective d'une forme
  normale (une fonction de normalisation) n'est pas énoncée ; elle demande
  de décider la présence d'un redex, donc de comparer les témoins de `Arr`.
  Le lien entre `bconv` et la conversion du système β engendré par règles
  (`Functional/Arrow.v`, `beta_system`) n'est pas encore établi ; il
  donnerait la décidabilité de la conversion du système libre.
- En dehors des cohérences obtenues par un modèle (l'arithmétique d'ordre
  (1,1) de l'exemple, HA_ω^{ω,ω} dans `HA/Model.v`, relativement à
  l'imprédicativité de `Prop`, IZFε dans `VE/Sound.v`, relativement en
  plus à la collection, et IZFε + CC, IZFε + DC dans `VE/MemSCA.v`,
  relativement en plus au choix méta ; d'où, par `IZFChoice3.v` et
  `IZFChoice5.v`, des modèles de réalisabilité de IZF + CC et IZF + DC, au
  sens où les axiomes de IZF lus dans L_IZF y sont réalisés), aucun résultat de cohérence ou de
  normalisation n'est prouvé, en dehors de la normalisation forte et de la
  confluence de la β-réduction seule (`Normalization/`). Rien n'est prouvé sur la
  terminaison des systèmes engendrés par d'autres règles (récurseurs,
  réécritures) : leur ajout modulaire aux candidats (récurseurs à la
  Tait, schéma général) reste à faire, de même que le cas des sortes
  récursives positives.
- Pour HA, la famille de relativisation D est **définie** sur la signature
  concrète `hsym`, et non prise en paramètre avec ses conditions de clôture
  en hypothèses : le schéma générique (une famille D_s quelconque, close par
  les symboles) reste à extraire de `Closure.v`. La traduction ne porte que
  sur les contextes de sortes. K1 est défini (`Models/K1.v`) par un langage
  universel à interprète ; son équivalence avec les fonctions μ-récursives
  (forme normale de Kleene) n'est pas prouvée, et l'extraction de
  programmes (un réalisateur de ∀x ∃y calcule une fonction) n'est pas
  encore énoncée.
- Types inductifs : la **conservativité** de HAE (équations de rec_W comme
  règles) sur HA_ω^{ω,ω} n'est pas encore prouvée (codage des Wᵢ dans N, pour
  des descriptions concrètes) ; celle de HA (équations comme conversions) sur
  HAE est ouverte : la réflexion des égalités en conversions rendrait
  l'extensionnalité dérivable.
- Pour FT (`Fan/`), ESAT et la variante « oracles partout » sont
  formalisés comme EFdata uniques ; le foncteur σ ↦ ESAT_σ de l'article
  (évidences pouvant contenir les oracles de σ), qui instancierait
  `fan_worlds`, ne l'est pas : seule la localité est vérifiée dans les
  modèles de Kripke (`k_locality`). La condition sur les chemins est la
  forme forte (tout α codé dans le futur), et non celle de l'article
  (chemins des arbres codés) ; une partie des termes de `Fan/Terms.v` (C'_G, j*, trunc,
  path, bornés) a sa sémantique calculée mais ne sert plus, la preuve
  abstraite construisant elle-même ces réalisateurs ; K2 littéral (l'algèbre de Kleene sur N^N) ne l'est pas, ni les
  booléens et listes du λ-calcul de l'article. La réfutation de WKL
  (théorème 29) repose sur l'hypothèse nommée `kleene_realized` : il
  faudrait, pour la lever, un codage des termes par des entiers et un
  λ-terme qui les exécute pendant n pas (un interpréteur universel), avec
  sa preuve de correction ; l'évaluation bornée méta est déjà là
  (`Reach.reach`). Le modèle utilise la
  réduction relationnelle plutôt que les ensembles saturés.
- Pour IZFε (`SetTheory/IZFe*.v`), la syntaxe, les deux théories,
  les lemmes 1.5.1 à 1.5.8, le théorème 1.5.9 et le théorème 1.5.13
  (IZFε est conservative sur IZF) sont formalisés. Pour 1.5.9,
  IZF n'est pas une théorie à part sur sa propre signature : ses axiomes
  sont énoncés dans L_IZF et prouvés dans IZF⁻ε, la logique étant la même ;
  la collection est la forme faible (sans ∀β ∈ c ∃α ∈ a), équivalente à la
  forte en présence de la séparation pleine. La conservativité est prouvée
  en trois étapes : IZF⁻ε (`IZFCons.v`), IZFε sans rec (`IZFRepl.v`),
  IZFε (`IZFRec.v`). Repl est traduit par la construction totale, le
  lemme 1.5.11 étant faux intuitionnistiquement dans le cas général ; rec
  par la construction des essais (une variante des fonctions héréditaires
  de 1.5.12, rendue totale de la même façon : la valeur en b est toujours
  l'ensemble de remplacement total, qui existe sans hypothèse), si bien
  que son graphe est total et fonctionnel sans hypothèse sur φ et ψ.
  La récursion sur ℕ de 1.4.6 se fait sans rec, par Knaster–Tarski
  (`IZFKT.v`) : rec peut donc être retiré de la théorie, qui devient
  `RIZFr`, et son ajout reste une extension conservative. Le reste
  de la section 1.4 n'est pas formalisé. La
  traduction ne porte que sur les contextes
  d'ensembles, et IZF n'est relié à `IZFeIZF.v` (1.5.9) que par la lecture
  des axiomes, pas par une traduction formelle.
- Pour V(E) (`VE/`), trois hypothèses nommées restent : Φ essentiellement
  petit (`enc`, `dec`, `dec_enc`), un combinateur de point fixe (`yfix`) et
  la collection (`coll`). La première ne vient pas de ⋀ (qui, sur les
  parties de Φ, n'impose aucun univers d'index), mais du modèle : V et Pr
  sont interprétés dans le même `PSet`, donc dans le même univers que Φ,
  alors que les branches de P(x), indexées par idx x → Φ₀, placent V
  strictement au-dessus de Φ₀. La collection ne se construit pas en Rocq sans
  axiome : il faudrait indexer par les témoins β ∈ V, d'un univers trop
  grand, et les choisir. Dans `prop_frame` et dans le cadre de toute PCA
  (`VE/PCAFix.v`, dont K1), Φ₀ et le point fixe sont fournis : seule la
  collection reste une hypothèse.
- Choix dénombrable et dépendant dans V(E) (`VE/CC.v`, `VE/DC.v`,
  `VE/MemSCA.v`) : le cadre Mem-SCA valide `frame_cc` sous l'hypothèse méta
  `CC_N` (choix sur les parties de ℕ, à valeurs dans un type quelconque),
  et `frame_dc` sous `CC_N` et `DC_N` (le choix dépendant méta, pour une
  relation indexée par l'étape) ; ce sont les seules hypothèses
  méta-théoriques, et `DC_N` n'est pas dérivé de `CC_N` ni l'inverse (en
  ZF, DC entraîne CC, mais la preuve usuelle n'est pas constructive) ; la collection reste, comme pour toute instance de V(E),
  une hypothèse. Le décodage des entiers (`cDec`), le codage canonique
  (`cCan`), les constantes (`cCst`), la mémoïsation récursive (`cMemoR`)
  et l'analyse de cas (`cCase`) sont des primitives du langage plutôt
  que des termes définis par récursion, et la sémantique ne fixe pas de
  stratégie d'allocation au-delà de « la case ℓ est la position de son
  entrée ».
