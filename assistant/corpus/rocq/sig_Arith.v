(** Généré par sfc à partir de arith.sig : ne pas modifier. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Gen.

Local Open Scope string_scope.
Local Notation v i := (rvar i rnil).

(** * Signature Arith *)

(** symbole zero (ligne 6) *)
Definition Arith__s_zero : sdecl :=
  {| sd_name := "zero"; sd_arity := 0; sd_guards := []; sd_spec := sι (sB "N") |}.

(** symbole succ (ligne 7) *)
Definition Arith__s_succ : sdecl :=
  {| sd_name := "succ"; sd_arity := 0; sd_guards := []; sd_spec := SSpec [sι (sB "N")] (sB "N") |}.

(** symbole rec (ligne 8) *)
Definition Arith__s_rec : sdecl :=
  {| sd_name := "rec";
     sd_arity := 1;
     sd_guards := [gData (sV 0)];
     sd_spec := SSpec [sι (sV 0); SSpec [sι (sB "N"); sι (sV 0)] (sV 0); sι (sB "N")] (sV 0) |}.

(** conversion rec_zero *)
Definition Arith__c_rec_zero : ctemplate :=
  {| ct_name := "rec_zero";
     ct_arity := 1;
     ct_guards := [gData (sV 0)];
     ct_ctx := [sι (sV 0); SSpec [sι (sB "N"); sι (sV 0)] (sV 0)];
     ct_lhs := scp "rec" [sV 0] [v 0; var 3 [v 0; v 1]; sc "zero" []];
     ct_rhs := v 0 |}.

(** conversion rec_succ *)
Definition Arith__c_rec_succ : ctemplate :=
  {| ct_name := "rec_succ";
     ct_arity := 1;
     ct_guards := [gData (sV 0)];
     ct_ctx := [sι (sV 0); SSpec [sι (sB "N"); sι (sV 0)] (sV 0); sι (sB "N")];
     ct_lhs := scp "rec" [sV 0] [v 0; var 3 [v 0; v 1]; sc "succ" [v 2]];
     ct_rhs := var 1 [v 2; scp "rec" [sV 0] [v 0; var 3 [v 0; v 1]; v 2]] |}.

(** Les tables complètes (signatures étendues comprises). *)
Definition Arith__table : table :=
  [Arith__s_zero; Arith__s_succ; Arith__s_rec].

Definition Arith__convs : ctable :=
  [Arith__c_rec_zero; Arith__c_rec_succ].

