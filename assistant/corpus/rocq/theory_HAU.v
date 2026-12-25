(** Généré par sfc à partir de ha_univ.theory : ne pas modifier. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Gen.
From SFGen Require Import sig_Arith.

Local Open Scope string_scope.
Local Notation v i := (rvar i rnil).

(** * Théorie HAU : sur Arith, ordre (2,1), logique intuitionniste *)

Definition HAU__n : bound := fin 2.
Definition HAU__p : bound := fin 1.
Definition HAU__hO : inb string HAU__n HAU__p tO = true := eq_refl.

(** définition add : un symbole et sa conversion δ *)
Definition HAU__s_add : sdecl :=
  {| sd_name := "add";
     sd_arity := 0;
     sd_guards := [];
     sd_spec := SSpec [sι (sB "N"); sι (sB "N")] (sB "N") |}.

Definition HAU__c_add : ctemplate :=
  {| ct_name := "add";
     ct_arity := 0;
     ct_guards := [];
     ct_ctx := [sι (sB "N"); sι (sB "N")];
     ct_lhs := sc "add" [v 0; v 1];
     ct_rhs := scp "rec" [sB "N"] [v 0; sc "succ" [v 1]; v 1] |}.

(** définition mul : un symbole et sa conversion δ *)
Definition HAU__s_mul : sdecl :=
  {| sd_name := "mul";
     sd_arity := 0;
     sd_guards := [];
     sd_spec := SSpec [sι (sB "N"); sι (sB "N")] (sB "N") |}.

Definition HAU__c_mul : ctemplate :=
  {| ct_name := "mul";
     ct_arity := 0;
     ct_guards := [];
     ct_ctx := [sι (sB "N"); sι (sB "N")];
     ct_lhs := sc "mul" [v 0; v 1];
     ct_rhs := scp "rec" [sB "N"] [sc "zero" []; sc "add" [v 1; v 2]; v 1] |}.

(** axiome succ_neq_zero *)
Definition HAU__r_succ_neq_zero : rtemplate :=
  {| rt_name := "succ_neq_zero";
     rt_arity := 0;
     rt_guards := [];
     rt_ctx := [];
     rt_prems := [];
     rt_concl := tall (sB "N") (timp (teq (sB "N") (sc "succ" [v 0]) (sc "zero" [])) tbot) |}.

(** axiome succ_inj *)
Definition HAU__r_succ_inj : rtemplate :=
  {| rt_name := "succ_inj";
     rt_arity := 0;
     rt_guards := [];
     rt_ctx := [];
     rt_prems := [];
     rt_concl := tall (sB "N")
                   (tall (sB "N")
                      (timp (teq (sB "N") (sc "succ" [v 1]) (sc "succ" [v 0]))
                         (teq (sB "N") (v 1) (v 0)))) |}.

(** règle ind_univ *)
Definition HAU__r_ind_univ : rtemplate :=
  {| rt_name := "ind_univ";
     rt_arity := 0;
     rt_guards := [];
     rt_ctx := [SSpec [sι (sB "N")] sOO];
     rt_prems := [ {| tp_ext := []; tp_hyps := []; tp_goal := var 0 [sc "zero" []] |};
                   {| tp_ext := [sι (sB "N")];
                      tp_hyps := [var 1 [v 0]];
                      tp_goal := var 1 [sc "succ" [v 0]] |} ];
     rt_concl := tall (sB "N") (var 1 [v 0]) |}.

(** Les tables du noyau : constantes, conversions, règles. *)
Definition HAU__table : table :=
  (Arith__table ++ [HAU__s_add; HAU__s_mul])%list.

Definition HAU__convs : ctable :=
  (conv_prelude ++ Arith__convs ++ [HAU__c_add; HAU__c_mul])%list.

Definition HAU__rules : rtable :=
  (intuitionistic_prelude ++ [HAU__r_succ_neq_zero; HAU__r_succ_inj; HAU__r_ind_univ])%list.

(** Γ ∣ Ξ ⊢ φ est dérivable dans la théorie. *)
Definition HAU__provable := tprovable HAU__n HAU__p HAU__hO HAU__table HAU__convs HAU__rules.
