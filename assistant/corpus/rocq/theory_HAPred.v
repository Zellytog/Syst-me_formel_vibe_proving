(** Généré par sfc à partir de ha_pred.theory : ne pas modifier. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Gen.
From SFGen Require Import sig_ArithPred theory_HA.

Local Open Scope string_scope.
Local Notation v i := (rvar i rnil).

(** * Théorie HAPred : sur ArithPred, ordre (2,1), logique intuitionniste *)

Definition HAPred__n : bound := fin 2.
Definition HAPred__p : bound := fin 1.
Definition HAPred__hO : inb string HAPred__n HAPred__p tO = true := eq_refl.

(** Les tables du noyau : constantes, conversions, règles. *)
Definition HAPred__table : table :=
  (ArithPred__table ++ [HA__s_add; HA__s_mul; HA__s_le])%list.

Definition HAPred__convs : ctable :=
  (conv_prelude ++ ArithPred__convs ++ [HA__c_add; HA__c_mul; HA__c_le])%list.

Definition HAPred__rules : rtable :=
  (intuitionistic_prelude ++ [HA__r_succ_neq_zero; HA__r_succ_inj; HA__r_induction])%list.

(** Γ ∣ Ξ ⊢ φ est dérivable dans la théorie. *)
Definition HAPred__provable := tprovable HAPred__n HAPred__p HAPred__hO HAPred__table HAPred__convs HAPred__rules.
