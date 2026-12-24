(** * Extraction du noyau en OCaml (phase 4)

    On extrait le vérificateur [kcheck] (élaboration, instanciation des
    gabarits, vérification des dérivations et des certificats), la
    recherche des règles dérivées, et, pour les mesures, le corpus de
    [Examples.v] et les familles de [Bench.v]. Le fichier produit,
    [assistant/extracted/kernel.ml], est celui qu'utilisera le front-end.

    Les chaînes de Rocq sont extraites vers les chaînes natives d'OCaml
    ([ExtrOcamlNativeString]), les entiers naturels et les booléens vers
    les types d'OCaml ([ExtrOcamlBasic], [ExtrOcamlNatInt]) ; les preuves
    disparaissent. *)

From Stdlib Require Import List String Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlNativeString.
Import ListNotations.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Examples Bench.

Open Scope string_scope.

(** Le corpus : nom, résultat attendu, vérification. *)
Definition corpus : list (string * bool * (unit -> bool)) := [
  ("refl_all", true, fun _ => ha_check [] [] refl_stmt refl_proof);
  ("refl_all_ind", true, fun _ => ha_check [] [] refl_stmt ind_proof);
  ("succ_zero_neq", true, fun _ => ha_check [] [] sz_stmt sz_proof);
  ("beta_example", true, fun _ => ha_check [] [] beta_stmt beta_proof);
  ("rec_zero_example", true, fun _ => ha_check [] [] rz_stmt rz_proof);
  ("rec_succ_example", true, fun _ => ha_check [] [] rs_stmt rs_proof);
  ("le_zero_zero", true, fun _ => ha_check [] [] (tle tzero tzero) le00_proof);
  ("double_zero", true,
     fun _ => kcheck n2 p1 hO21 ab_table ab_convs ha_rules [] [] [] (teq N (tdouble tzero) tzero) double0_proof);
  ("zero_add", true, fun _ => ab_check [] [] za_stmt za_proof);
  ("succ_zero_add", true, fun _ => ab_check [] [] sza_stmt sza_proof);
  ("zero_eq_sym", true, fun _ => ab_check [] [] zs_stmt zs_proof);
  ("fun_eq_sym", true, fun _ => ab_check [] [] fs_stmt fs_proof);
  ("reject_wrong", false, fun _ => ha_check [] [] (tall N (teq N (v 0) tzero)) refl_proof);
  ("reject_order", false,
     fun _ => ha_check [] [] (tall NO ttop)
                (prule (R "all_I" [sArr N sOO]) (rcons ttop rnil) (pcons (prule (R "top_I" []) rnil pnil) pnil)))
].

Extraction Language OCaml.
Set Extraction Output Directory "assistant/extracted".

Extraction "kernel.ml" kcheck rules_of derived_inst valid_b dlazy dchecked
  kform_ok krule_ok kconv_ok intuitionistic_prelude classical_prelude conv_prelude corpus
  check_conj check_addn check_chain check_chain_checked chain_valid_b.
