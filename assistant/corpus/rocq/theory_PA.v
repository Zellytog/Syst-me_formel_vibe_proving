(** Généré par sfc à partir de pa.theory : ne pas modifier. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Gen.
From SFGen Require Import sig_Arith theory_HA.

Local Open Scope string_scope.
Local Notation v i := (rvar i rnil).

(** * Théorie PA : sur Arith, ordre (2,1), logique classique *)

Definition PA__n : bound := fin 2.
Definition PA__p : bound := fin 1.
Definition PA__hO : inb string PA__n PA__p tO = true := eq_refl.

(** Les tables du noyau : constantes, conversions, règles. *)
Definition PA__table : table :=
  (Arith__table ++ [HA__s_add; HA__s_mul; HA__s_le])%list.

Definition PA__convs : ctable :=
  (conv_prelude ++ Arith__convs ++ [HA__c_add; HA__c_mul; HA__c_le])%list.

Definition PA__rules : rtable :=
  (classical_prelude ++ [HA__r_succ_neq_zero; HA__r_succ_inj; HA__r_induction])%list.

(** Γ ∣ Ξ ⊢ φ est dérivable dans la théorie. *)
Definition PA__provable := tprovable PA__n PA__p PA__hO PA__table PA__convs PA__rules.
