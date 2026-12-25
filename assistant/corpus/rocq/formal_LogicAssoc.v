(** Généré par sfc à partir de logic_assoc.formal : ne pas modifier. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Gen.
From SFGen Require Import theory_HA.

Local Open Scope string_scope.
Local Notation v i := (rvar i rnil).

(** * Fichier formal LogicAssoc, sur HA *)

(** Les tables : celles de la théorie, étendues par les définitions. *)
Definition LogicAssoc__table : table :=
  (HA__table ++ [])%list.

Definition LogicAssoc__convs : ctable :=
  (HA__convs ++ [])%list.

(** théorème and_assoc_l2r (A B C : O) : h : (A /\ B) /\ C |- A /\ B /\ C
    ordre minimal (0,1) ; preuve de 10 nœud(s) *)
Definition LogicAssoc__t_and_assoc_l2r : dtemplate :=
  {| dt_name := "and_assoc_l2r";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [sι sOO; sι sOO; sι sOO];
     dt_hyps := [tand (tand (v 0) (v 1)) (v 2)];
     dt_lprems := [];
     dt_concl := tand (v 0) (tand (v 1) (v 2));
     dt_proof := pr ("and_I", []) [v 0; tand (v 1) (v 2)]
                   [ pr ("and_E1", []) [v 0; v 1]
                       [pr ("and_E1", []) [tand (v 0) (v 1); v 2] [pax 0]];
                     pr ("and_I", []) [v 1; v 2]
                       [ pr ("and_E2", []) [v 0; v 1]
                           [pr ("and_E1", []) [tand (v 0) (v 1); v 2] [pax 0]];
                         pr ("and_E2", []) [tand (v 0) (v 1); v 2] [pax 0] ] ] |}.

(** théorème and_assoc_r2l (A B C : O) : h : A /\ B /\ C |- (A /\ B) /\ C
    ordre minimal (0,1) ; preuve de 10 nœud(s) *)
Definition LogicAssoc__t_and_assoc_r2l : dtemplate :=
  {| dt_name := "and_assoc_r2l";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [sι sOO; sι sOO; sι sOO];
     dt_hyps := [tand (v 0) (tand (v 1) (v 2))];
     dt_lprems := [];
     dt_concl := tand (tand (v 0) (v 1)) (v 2);
     dt_proof := pr ("and_I", []) [tand (v 0) (v 1); v 2]
                   [ pr ("and_I", []) [v 0; v 1]
                       [ pr ("and_E1", []) [v 0; tand (v 1) (v 2)] [pax 0];
                         pr ("and_E1", []) [v 1; v 2]
                           [pr ("and_E2", []) [v 0; tand (v 1) (v 2)] [pax 0]] ];
                     pr ("and_E2", []) [v 1; v 2]
                       [pr ("and_E2", []) [v 0; tand (v 1) (v 2)] [pax 0]] ] |}.

(** théorème or_assoc_l2r (A B C : O) : h : (A \/ B) \/ C |- A \/ B \/ C
    ordre minimal (0,1) ; preuve de 12 nœud(s) *)
Definition LogicAssoc__t_or_assoc_l2r : dtemplate :=
  {| dt_name := "or_assoc_l2r";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [sι sOO; sι sOO; sι sOO];
     dt_hyps := [tor (tor (v 0) (v 1)) (v 2)];
     dt_lprems := [];
     dt_concl := tor (v 0) (tor (v 1) (v 2));
     dt_proof := pr ("or_E", []) [tor (v 0) (v 1); v 2; tor (v 0) (tor (v 1) (v 2))]
                   [ pax 0;
                     pr ("or_E", []) [v 0; v 1; tor (v 0) (tor (v 1) (v 2))]
                       [ pax 0;
                         pr ("or_I1", []) [v 0; tor (v 1) (v 2)] [pax 0];
                         pr ("or_I2", []) [v 0; tor (v 1) (v 2)]
                           [pr ("or_I1", []) [v 1; v 2] [pax 0]] ];
                     pr ("or_I2", []) [v 0; tor (v 1) (v 2)] [pr ("or_I2", []) [v 1; v 2] [pax 0]] ] |}.

(** théorème or_assoc_r2l (A B C : O) : h : A \/ B \/ C |- (A \/ B) \/ C
    ordre minimal (0,1) ; preuve de 12 nœud(s) *)
Definition LogicAssoc__t_or_assoc_r2l : dtemplate :=
  {| dt_name := "or_assoc_r2l";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [sι sOO; sι sOO; sι sOO];
     dt_hyps := [tor (v 0) (tor (v 1) (v 2))];
     dt_lprems := [];
     dt_concl := tor (tor (v 0) (v 1)) (v 2);
     dt_proof := pr ("or_E", []) [v 0; tor (v 1) (v 2); tor (tor (v 0) (v 1)) (v 2)]
                   [ pax 0;
                     pr ("or_I1", []) [tor (v 0) (v 1); v 2] [pr ("or_I1", []) [v 0; v 1] [pax 0]];
                     pr ("or_E", []) [v 1; v 2; tor (tor (v 0) (v 1)) (v 2)]
                       [ pax 0;
                         pr ("or_I1", []) [tor (v 0) (v 1); v 2]
                           [pr ("or_I2", []) [v 0; v 1] [pax 0]];
                         pr ("or_I2", []) [tor (v 0) (v 1); v 2] [pax 0] ] ] |}.

(** théorème all_and_l2r{s} (P Q : [s] -> O) : h : forall x : s, P(x) /\ Q(x) |- (forall x : s, P(x)) /\ (forall x : s, Q(x))
    ordre minimal (0,1) ; preuve de 9 nœud(s) ; paramétré par des sortes : revérifié à chaque instance *)
Definition LogicAssoc__t_all_and_l2r : dtemplate :=
  {| dt_name := "all_and_l2r";
     dt_arity := 1;
     dt_guards := [gQuant (sV 0)];
     dt_ctx := [SSpec [sι (sV 0)] sOO; SSpec [sι (sV 0)] sOO];
     dt_hyps := [tall (sV 0) (tand (var 1 [v 0]) (var 2 [v 0]))];
     dt_lprems := [];
     dt_concl := tand (tall (sV 0) (var 1 [v 0])) (tall (sV 0) (var 2 [v 0]));
     dt_proof := pr ("and_I", []) [tall (sV 0) (var 1 [v 0]); tall (sV 0) (var 2 [v 0])]
                   [ pr ("all_I", [sV 0]) [var 1 [v 0]]
                       [ pr ("and_E1", []) [var 1 [v 0]; var 2 [v 0]]
                           [pr ("all_E", [sV 0]) [tand (var 2 [v 0]) (var 3 [v 0]); v 0] [pax 0]] ];
                     pr ("all_I", [sV 0]) [var 2 [v 0]]
                       [ pr ("and_E2", []) [var 1 [v 0]; var 2 [v 0]]
                           [pr ("all_E", [sV 0]) [tand (var 2 [v 0]) (var 3 [v 0]); v 0] [pax 0]] ] ] |}.

(** théorème all_and_r2l{s} (P Q : [s] -> O) : h : (forall x : s, P(x)) /\ (forall x : s, Q(x)) |- forall x : s, P(x) /\ Q(x)
    ordre minimal (0,1) ; preuve de 8 nœud(s) ; paramétré par des sortes : revérifié à chaque instance *)
Definition LogicAssoc__t_all_and_r2l : dtemplate :=
  {| dt_name := "all_and_r2l";
     dt_arity := 1;
     dt_guards := [gQuant (sV 0)];
     dt_ctx := [SSpec [sι (sV 0)] sOO; SSpec [sι (sV 0)] sOO];
     dt_hyps := [tand (tall (sV 0) (var 1 [v 0])) (tall (sV 0) (var 2 [v 0]))];
     dt_lprems := [];
     dt_concl := tall (sV 0) (tand (var 1 [v 0]) (var 2 [v 0]));
     dt_proof := pr ("all_I", [sV 0]) [tand (var 1 [v 0]) (var 2 [v 0])]
                   [ pr ("and_I", []) [var 1 [v 0]; var 2 [v 0]]
                       [ pr ("all_E", [sV 0]) [var 2 [v 0]; v 0]
                           [ pr ("and_E1", [])
                               [tall (sV 0) (var 2 [v 0]); tall (sV 0) (var 3 [v 0])]
                               [pax 0] ];
                         pr ("all_E", [sV 0]) [var 3 [v 0]; v 0]
                           [ pr ("and_E2", [])
                               [tall (sV 0) (var 2 [v 0]); tall (sV 0) (var 3 [v 0])]
                               [pax 0] ] ] ] |}.

(** règle dérivée (prémisses locales) cong_and_l (A A' B : O) : step ; src ==> A /\ B
    ordre minimal (0,1) ; preuve de 6 nœud(s) *)
Definition LogicAssoc__t_cong_and_l : dtemplate :=
  {| dt_name := "cong_and_l";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [sι sOO; sι sOO; sι sOO];
     dt_hyps := [];
     dt_lprems := [ pair "step" {| tp_ext := []; tp_hyps := [v 1]; tp_goal := v 0 |};
                    pair "src" {| tp_ext := []; tp_hyps := []; tp_goal := tand (v 1) (v 2) |} ];
     dt_concl := tand (v 0) (v 2);
     dt_proof := pr ("and_I", []) [v 0; v 2]
                   [ pr ("step", []) [] [pr ("and_E1", []) [v 1; v 2] [pr ("src", []) [] []]];
                     pr ("and_E2", []) [v 1; v 2] [pr ("src", []) [] []] ] |}.

(** règle dérivée (prémisses locales) cong_and_r (A B B' : O) : step ; src ==> A /\ B
    ordre minimal (0,1) ; preuve de 6 nœud(s) *)
Definition LogicAssoc__t_cong_and_r : dtemplate :=
  {| dt_name := "cong_and_r";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [sι sOO; sι sOO; sι sOO];
     dt_hyps := [];
     dt_lprems := [ pair "step" {| tp_ext := []; tp_hyps := [v 2]; tp_goal := v 1 |};
                    pair "src" {| tp_ext := []; tp_hyps := []; tp_goal := tand (v 0) (v 2) |} ];
     dt_concl := tand (v 0) (v 1);
     dt_proof := pr ("and_I", []) [v 0; v 1]
                   [ pr ("and_E1", []) [v 0; v 2] [pr ("src", []) [] []];
                     pr ("step", []) [] [pr ("and_E2", []) [v 0; v 2] [pr ("src", []) [] []]] ] |}.

(** règle dérivée (prémisses locales) cong_or_l (A A' B : O) : step ; src ==> A \/ B
    ordre minimal (0,1) ; preuve de 7 nœud(s) *)
Definition LogicAssoc__t_cong_or_l : dtemplate :=
  {| dt_name := "cong_or_l";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [sι sOO; sι sOO; sι sOO];
     dt_hyps := [];
     dt_lprems := [ pair "step" {| tp_ext := []; tp_hyps := [v 1]; tp_goal := v 0 |};
                    pair "src" {| tp_ext := []; tp_hyps := []; tp_goal := tor (v 1) (v 2) |} ];
     dt_concl := tor (v 0) (v 2);
     dt_proof := pr ("or_E", []) [v 1; v 2; tor (v 0) (v 2)]
                   [ pr ("src", []) [] [];
                     pr ("or_I1", []) [v 0; v 2] [pr ("step", []) [] [pax 0]];
                     pr ("or_I2", []) [v 0; v 2] [pax 0] ] |}.

(** règle dérivée (prémisses locales) cong_or_r (A B B' : O) : step ; src ==> A \/ B
    ordre minimal (0,1) ; preuve de 7 nœud(s) *)
Definition LogicAssoc__t_cong_or_r : dtemplate :=
  {| dt_name := "cong_or_r";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [sι sOO; sι sOO; sι sOO];
     dt_hyps := [];
     dt_lprems := [ pair "step" {| tp_ext := []; tp_hyps := [v 2]; tp_goal := v 1 |};
                    pair "src" {| tp_ext := []; tp_hyps := []; tp_goal := tor (v 0) (v 2) |} ];
     dt_concl := tor (v 0) (v 1);
     dt_proof := pr ("or_E", []) [v 0; v 2; tor (v 0) (v 1)]
                   [ pr ("src", []) [] [];
                     pr ("or_I1", []) [v 0; v 1] [pax 0];
                     pr ("or_I2", []) [v 0; v 1] [pr ("step", []) [] [pax 0]] ] |}.

(** règle dérivée (prémisses locales) cong_imp_l (A A' B : O) : step ; src ==> A -> B
    ordre minimal (0,1) ; preuve de 5 nœud(s) *)
Definition LogicAssoc__t_cong_imp_l : dtemplate :=
  {| dt_name := "cong_imp_l";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [sι sOO; sι sOO; sι sOO];
     dt_hyps := [];
     dt_lprems := [ pair "step" {| tp_ext := []; tp_hyps := [v 0]; tp_goal := v 1 |};
                    pair "src" {| tp_ext := []; tp_hyps := []; tp_goal := timp (v 1) (v 2) |} ];
     dt_concl := timp (v 0) (v 2);
     dt_proof := pr ("imp_I", []) [v 0; v 2]
                   [pr ("imp_E", []) [v 1; v 2] [pr ("src", []) [] []; pr ("step", []) [] [pax 0]]] |}.

(** règle dérivée (prémisses locales) cong_imp_r (A B B' : O) : step ; src ==> A -> B
    ordre minimal (0,1) ; preuve de 5 nœud(s) *)
Definition LogicAssoc__t_cong_imp_r : dtemplate :=
  {| dt_name := "cong_imp_r";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [sι sOO; sι sOO; sι sOO];
     dt_hyps := [];
     dt_lprems := [ pair "step" {| tp_ext := []; tp_hyps := [v 2]; tp_goal := v 1 |};
                    pair "src" {| tp_ext := []; tp_hyps := []; tp_goal := timp (v 0) (v 2) |} ];
     dt_concl := timp (v 0) (v 1);
     dt_proof := pr ("imp_I", []) [v 0; v 1]
                   [pr ("step", []) [] [pr ("imp_E", []) [v 0; v 2] [pr ("src", []) [] []; pax 0]]] |}.

(** règle dérivée (prémisses locales) cong_all{s} (P P' : [s] -> O) : step ; src ==> forall x : s, P(x)
    ordre minimal (0,1) ; preuve de 4 nœud(s) ; paramétré par des sortes : revérifié à chaque instance *)
Definition LogicAssoc__t_cong_all : dtemplate :=
  {| dt_name := "cong_all";
     dt_arity := 1;
     dt_guards := [gQuant (sV 0)];
     dt_ctx := [SSpec [sι (sV 0)] sOO; SSpec [sι (sV 0)] sOO];
     dt_hyps := [];
     dt_lprems := [ pair "step"
                      {| tp_ext := [sι (sV 0)]; tp_hyps := [var 2 [v 0]]; tp_goal := var 1 [v 0] |};
                    pair "src"
                      {| tp_ext := []; tp_hyps := []; tp_goal := tall (sV 0) (var 2 [v 0]) |} ];
     dt_concl := tall (sV 0) (var 1 [v 0]);
     dt_proof := pr ("all_I", [sV 0]) [var 1 [v 0]]
                   [ pr ("step", []) [v 0]
                       [pr ("all_E", [sV 0]) [var 3 [v 0]; v 0] [pr ("src", []) [] []]] ] |}.

(** règle dérivée (prémisses locales) cong_ex{s} (P P' : [s] -> O) : step ; src ==> exists x : s, P(x)
    ordre minimal (0,1) ; preuve de 5 nœud(s) ; paramétré par des sortes : revérifié à chaque instance *)
Definition LogicAssoc__t_cong_ex : dtemplate :=
  {| dt_name := "cong_ex";
     dt_arity := 1;
     dt_guards := [gQuant (sV 0)];
     dt_ctx := [SSpec [sι (sV 0)] sOO; SSpec [sι (sV 0)] sOO];
     dt_hyps := [];
     dt_lprems := [ pair "step"
                      {| tp_ext := [sι (sV 0)]; tp_hyps := [var 2 [v 0]]; tp_goal := var 1 [v 0] |};
                    pair "src"
                      {| tp_ext := []; tp_hyps := []; tp_goal := tex (sV 0) (var 2 [v 0]) |} ];
     dt_concl := tex (sV 0) (var 1 [v 0]);
     dt_proof := pr ("ex_E", [sV 0]) [var 2 [v 0]; tex (sV 0) (var 1 [v 0])]
                   [ pr ("src", []) [] [];
                     pr ("ex_I", [sV 0]) [var 2 [v 0]; v 0] [pr ("step", []) [v 0] [pax 0]] ] |}.

(** Les règles dérivées, la plus récente en tête. *)
Definition LogicAssoc__derived : dtable :=
  [ dlazy LogicAssoc__t_cong_ex;
    dlazy LogicAssoc__t_cong_all;
    dchecked LogicAssoc__t_cong_imp_r;
    dchecked LogicAssoc__t_cong_imp_l;
    dchecked LogicAssoc__t_cong_or_r;
    dchecked LogicAssoc__t_cong_or_l;
    dchecked LogicAssoc__t_cong_and_r;
    dchecked LogicAssoc__t_cong_and_l;
    dlazy LogicAssoc__t_all_and_r2l;
    dlazy LogicAssoc__t_all_and_l2r;
    dchecked LogicAssoc__t_or_assoc_r2l;
    dchecked LogicAssoc__t_or_assoc_l2r;
    dchecked LogicAssoc__t_and_assoc_r2l;
    dchecked LogicAssoc__t_and_assoc_l2r ].

(** Validité : chaque théorème sans paramètre de sorte est vérifié ici, une fois. *)
Lemma LogicAssoc__valid : valid HA__n HA__p HA__hO LogicAssoc__table LogicAssoc__convs HA__rules LogicAssoc__derived.
Proof. apply valid_b_valid. vm_compute. reflexivity. Qed.

Definition LogicAssoc__provable := tprovable HA__n HA__p HA__hO LogicAssoc__table LogicAssoc__convs HA__rules.

(** and_assoc_l2r (A B C : O) : h : (A /\ B) /\ C |- A /\ B /\ C *)
Theorem and_assoc_l2r :
  LogicAssoc__provable [sι sOO; sι sOO; sι sOO] [tand (tand (v 0) (v 1)) (v 2)]
    (tand (v 0) (tand (v 1) (v 2))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO LogicAssoc__table LogicAssoc__convs HA__rules LogicAssoc__derived 13 LogicAssoc__t_and_assoc_l2r LogicAssoc__valid Logic.eq_refl Logic.eq_refl). Qed.

(** and_assoc_r2l (A B C : O) : h : A /\ B /\ C |- (A /\ B) /\ C *)
Theorem and_assoc_r2l :
  LogicAssoc__provable [sι sOO; sι sOO; sι sOO] [tand (v 0) (tand (v 1) (v 2))]
    (tand (tand (v 0) (v 1)) (v 2)).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO LogicAssoc__table LogicAssoc__convs HA__rules LogicAssoc__derived 12 LogicAssoc__t_and_assoc_r2l LogicAssoc__valid Logic.eq_refl Logic.eq_refl). Qed.

(** or_assoc_l2r (A B C : O) : h : (A \/ B) \/ C |- A \/ B \/ C *)
Theorem or_assoc_l2r :
  LogicAssoc__provable [sι sOO; sι sOO; sι sOO] [tor (tor (v 0) (v 1)) (v 2)]
    (tor (v 0) (tor (v 1) (v 2))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO LogicAssoc__table LogicAssoc__convs HA__rules LogicAssoc__derived 11 LogicAssoc__t_or_assoc_l2r LogicAssoc__valid Logic.eq_refl Logic.eq_refl). Qed.

(** or_assoc_r2l (A B C : O) : h : A \/ B \/ C |- (A \/ B) \/ C *)
Theorem or_assoc_r2l :
  LogicAssoc__provable [sι sOO; sι sOO; sι sOO] [tor (v 0) (tor (v 1) (v 2))]
    (tor (tor (v 0) (v 1)) (v 2)).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO LogicAssoc__table LogicAssoc__convs HA__rules LogicAssoc__derived 10 LogicAssoc__t_or_assoc_r2l LogicAssoc__valid Logic.eq_refl Logic.eq_refl). Qed.

