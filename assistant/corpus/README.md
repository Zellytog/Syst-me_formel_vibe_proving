# Corpus d'acceptation de la preuve de concept

| Fichier | Rôle |
|---|---|
| `arith.sig` | N, zéro, successeur, récurseur `rec{s}` (famille aux sortes de données) et ses conversions |
| `ha.theory` | HA à l'ordre (2,1), logique intuitionniste, définitions de la théorie (`add`, `mul` par rec, `le`), récurrence en règle |
| `pa.theory` | PA : HA en logique classique (`extends`) |
| `arith_base.formal` | une abréviation locale `double` ; théorèmes par conversion, par récurrence, une règle dérivée (`succ_cong`), un énoncé d'ordre (2,1), des règles dérivées paramétrées (`eq_sym{s}`, `eq_trans{s}`), la commutativité et l'associativité de l'addition, 0 · n = 0 |
| `arith_pred.sig` | extension de signature : `pred` et ses conversions |
| `ha_pred.theory` | extension de théorie sur la signature étendue |
| `pred_facts.formal` | réutilisation (`uses`) d'un théorème de `ArithBase` dans une théorie plus riche |
| `pa_facts.formal` | logique classique : élimination de la double négation (règle dérivée), une instance arithmétique, tiers exclu ; réutilisation de `ArithBase` dans PA |

Toutes les preuves sont vérifiées par le noyau extrait (`dune exec sfc --
corpus`). Ordres minimaux attendus : `add_zero`, `add_succ`, `zero_add`,
`succ_add`, `add_comm`, `add_assoc`, `zero_mul`, `pred_add_succ`,
`double_succ`, `succ_cong`, `stable_zero`, `zero_dec`, `nn_zero_add` :
(1,1) ; `dn` : (0,1) ; `succ_is_function` : (2,1) ; `eq_sym`, `eq_trans` (paramétrés) :
(0,1) hors instance.

Les fichiers Rocq générés à partir du corpus sont dans `rocq/` (`rocq/build.sh` les régénère et les compile).

Les tests de rejet (preuve fausse, variable propre, ordre trop petit,
instance non inférable, conversion impossible, quantification sur N → O,
cycles…) sont dans `../tests/` ; `../check.sh` vérifie tout de bout en
bout.
