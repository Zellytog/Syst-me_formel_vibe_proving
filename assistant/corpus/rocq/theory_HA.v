(** Généré par sfc à partir de ha.theory : ne pas modifier. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Gen.
From SFGen Require Import sig_Arith.

Local Open Scope string_scope.
Local Notation v i := (rvar i rnil).

(** * Théorie HA : sur Arith, ordre (2,1), logique intuitionniste *)

Definition HA__n : bound := fin 2.
Definition HA__p : bound := fin 1.
Definition HA__hO : inb string HA__n HA__p tO = true := eq_refl.

(** définition add : un symbole et sa conversion δ *)
Definition HA__s_add : sdecl :=
  {| sd_name := "add";
     sd_arity := 0;
     sd_guards := [];
     sd_spec := SSpec [sι (sB "N"); sι (sB "N")] (sB "N") |}.

Definition HA__c_add : ctemplate :=
  {| ct_name := "add";
     ct_arity := 0;
     ct_guards := [];
     ct_ctx := [sι (sB "N"); sι (sB "N")];
     ct_lhs := sc "add" [v 0; v 1];
     ct_rhs := scp "rec" [sB "N"] [v 0; sc "succ" [v 1]; v 1] |}.

(** définition mul : un symbole et sa conversion δ *)
Definition HA__s_mul : sdecl :=
  {| sd_name := "mul";
     sd_arity := 0;
     sd_guards := [];
     sd_spec := SSpec [sι (sB "N"); sι (sB "N")] (sB "N") |}.

Definition HA__c_mul : ctemplate :=
  {| ct_name := "mul";
     ct_arity := 0;
     ct_guards := [];
     ct_ctx := [sι (sB "N"); sι (sB "N")];
     ct_lhs := sc "mul" [v 0; v 1];
     ct_rhs := scp "rec" [sB "N"] [sc "zero" []; sc "add" [v 1; v 2]; v 1] |}.

(** définition le : un symbole et sa conversion δ *)
Definition HA__s_le : sdecl :=
  {| sd_name := "le";
     sd_arity := 0;
     sd_guards := [];
     sd_spec := SSpec [sι (sB "N"); sι (sB "N")] sOO |}.

Definition HA__c_le : ctemplate :=
  {| ct_name := "le";
     ct_arity := 0;
     ct_guards := [];
     ct_ctx := [sι (sB "N"); sι (sB "N")];
     ct_lhs := sc "le" [v 0; v 1];
     ct_rhs := tex (sB "N") (teq (sB "N") (sc "add" [v 1; v 0]) (v 2)) |}.

(** axiome succ_neq_zero *)
Definition HA__r_succ_neq_zero : rtemplate :=
  {| rt_name := "succ_neq_zero";
     rt_arity := 0;
     rt_guards := [];
     rt_ctx := [];
     rt_prems := [];
     rt_concl := tall (sB "N") (timp (teq (sB "N") (sc "succ" [v 0]) (sc "zero" [])) tbot) |}.

(** axiome succ_inj *)
Definition HA__r_succ_inj : rtemplate :=
  {| rt_name := "succ_inj";
     rt_arity := 0;
     rt_guards := [];
     rt_ctx := [];
     rt_prems := [];
     rt_concl := tall (sB "N")
                   (tall (sB "N")
                      (timp (teq (sB "N") (sc "succ" [v 1]) (sc "succ" [v 0]))
                         (teq (sB "N") (v 1) (v 0)))) |}.

(** règle induction *)
Definition HA__r_induction : rtemplate :=
  {| rt_name := "induction";
     rt_arity := 0;
     rt_guards := [];
     rt_ctx := [SSpec [sι (sB "N")] sOO; sι (sB "N")];
     rt_prems := [ {| tp_ext := []; tp_hyps := []; tp_goal := var 0 [sc "zero" []] |};
                   {| tp_ext := [sι (sB "N")];
                      tp_hyps := [var 1 [v 0]];
                      tp_goal := var 1 [sc "succ" [v 0]] |} ];
     rt_concl := var 0 [v 1] |}.

(** Les tables du noyau : constantes, conversions, règles. *)
Definition HA__table : table :=
  (Arith__table ++ [HA__s_add; HA__s_mul; HA__s_le])%list.

Definition HA__convs : ctable :=
  (conv_prelude ++ Arith__convs ++ [HA__c_add; HA__c_mul; HA__c_le])%list.

Definition HA__rules : rtable :=
  (intuitionistic_prelude ++ [HA__r_succ_neq_zero; HA__r_succ_inj; HA__r_induction])%list.

(** Γ ∣ Ξ ⊢ φ est dérivable dans la théorie. *)
Definition HA__provable := tprovable HA__n HA__p HA__hO HA__table HA__convs HA__rules.
