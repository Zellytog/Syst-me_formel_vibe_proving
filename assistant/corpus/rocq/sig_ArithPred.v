(** Généré par sfc à partir de arith_pred.sig : ne pas modifier. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Gen.
From SFGen Require Import sig_Arith.

Local Open Scope string_scope.
Local Notation v i := (rvar i rnil).

(** * Signature ArithPred *)

(** symbole pred (ligne 4) *)
Definition ArithPred__s_pred : sdecl :=
  {| sd_name := "pred"; sd_arity := 0; sd_guards := []; sd_spec := SSpec [sι (sB "N")] (sB "N") |}.

(** conversion pred_zero *)
Definition ArithPred__c_pred_zero : ctemplate :=
  {| ct_name := "pred_zero";
     ct_arity := 0;
     ct_guards := [];
     ct_ctx := [];
     ct_lhs := sc "pred" [sc "zero" []];
     ct_rhs := sc "zero" [] |}.

(** conversion pred_succ *)
Definition ArithPred__c_pred_succ : ctemplate :=
  {| ct_name := "pred_succ";
     ct_arity := 0;
     ct_guards := [];
     ct_ctx := [sι (sB "N")];
     ct_lhs := sc "pred" [sc "succ" [v 0]];
     ct_rhs := v 0 |}.

(** Les tables complètes (signatures étendues comprises). *)
Definition ArithPred__table : table :=
  [Arith__s_zero; Arith__s_succ; Arith__s_rec; ArithPred__s_pred].

Definition ArithPred__convs : ctable :=
  [Arith__c_rec_zero; Arith__c_rec_succ; ArithPred__c_pred_zero; ArithPred__c_pred_succ].

