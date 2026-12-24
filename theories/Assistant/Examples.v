(** * Exemple de bout en bout : HA à l'ordre (2,1), écrit à la main

    Ce que le compilateur produira à partir de [assistant/corpus/arith.sig]
    et [ha.theory] : une table de symboles et une table de règles, puis des
    preuves (gabarits clos) vérifiées par [kcheck] sous [vm_compute].
    Les conversions sont β (prélude) et les deux règles de [rec] ; les
    preuves qui en ont besoin portent des certificats de conversion. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Syntax Require Import Spec Terms.
From SF.Calculus Require Import System.
From SF.Logic Require Import Judgment.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel.

Local Open Scope string_scope.

(** ** La signature [Arith] *)

Definition N : sexp := sB "N".

Definition arith_table : table := [
  {| sd_name := "zero"; sd_arity := 0; sd_guards := []; sd_spec := sι N |};
  {| sd_name := "succ"; sd_arity := 0; sd_guards := []; sd_spec := SSpec [sι N] N |};
  {| sd_name := "rec"; sd_arity := 1; sd_guards := [gData (sV 0)];
     sd_spec := SSpec [sι (sV 0); SSpec [sι N; sι (sV 0)] (sV 0); sι N] (sV 0) |}
].

Notation v i := (rvar i rnil).
Definition tzero : rtm tsym := rsym (tConst "zero" []) rnil.
Definition tsucc (t : rtm tsym) : rtm tsym := rsym (tConst "succ" []) (rcons t rnil).
Definition trec (s : sexp) (z st m : rtm tsym) : rtm tsym :=
  rsym (tConst "rec" [s]) (rcons z (rcons st (rcons m rnil))).
Definition tlam (a b : sexp) (body : rtm tsym) : rtm tsym := rsym (tLam a b) (rcons body rnil).
Definition tapp (a b : sexp) (f u : rtm tsym) : rtm tsym := rsym (tApp a b) (rcons f (rcons u rnil)).

(** ** Les conversions de [Arith] *)

(** rec_zero{s} : z = 0, st = 1 ; sous n r, st = 3. *)
Definition rec_zero : ctemplate :=
  {| ct_name := "rec_zero"; ct_arity := 1; ct_guards := [gData (sV 0)];
     ct_ctx := [sι (sV 0); SSpec [sι N; sι (sV 0)] (sV 0)];
     ct_lhs := trec (sV 0) (v 0) (rvar 3 (rcons (v 0) (rcons (v 1) rnil))) tzero;
     ct_rhs := v 0 |}.

(** rec_succ{s} : z = 0, st = 1, m = 2 ; sous n r, st = 3. *)
Definition rec_succ : ctemplate :=
  {| ct_name := "rec_succ"; ct_arity := 1; ct_guards := [gData (sV 0)];
     ct_ctx := [sι (sV 0); SSpec [sι N; sι (sV 0)] (sV 0); sι N];
     ct_lhs := trec (sV 0) (v 0) (rvar 3 (rcons (v 0) (rcons (v 1) rnil))) (tsucc (v 2));
     ct_rhs := rvar 1 (rcons (v 2)
                 (rcons (trec (sV 0) (v 0) (rvar 3 (rcons (v 0) (rcons (v 1) rnil))) (v 2)) rnil)) |}.

Definition arith_convs : ctable := (conv_prelude ++ [rec_zero; rec_succ])%list.

(** ** La théorie [HA] *)

Definition ha_rules : rtable := (intuitionistic_prelude ++ [
  rule0 "succ_neq_zero" [] []
        (tall N (timp (teq N (tsucc (v 0)) tzero) tbot));
  rule0 "succ_inj" [] []
        (tall N (tall N (timp (teq N (tsucc (v 1)) (tsucc (v 0))) (teq N (v 1) (v 0)))));
  (* récurrence : P = 0, t = 1 ; sous k, P = 1. *)
  rule0 "induction" [SSpec [sι N] sOO; sι N]
        [prem [] [] (tapp1 0 tzero); prem [sι N] [tapp1 1 (v 0)] (tapp1 1 (tsucc (v 0)))]
        (tapp1 0 (v 1))
])%list.

(** ** L'ordre (2,1) et le noyau *)

Definition n2 : bound := fin 2.
Definition p1 : bound := fin 1.
Definition hO21 : inb string n2 p1 tO = true := eq_refl.

Definition ha_check := kcheck n2 p1 hO21 arith_table arith_convs ha_rules.
Definition HA_provable := kprovable n2 p1 hO21 arith_table arith_convs ha_rules.

Notation TP := (Check.rproof tsym (ccert tsym rname) rname).

Definition R (nm : string) (ps : list bty) : rname := (nm, ps).
Definition bN : bty := tbase "N".

(** ** Preuves *)

(** ⊢ ∀n. n = n, par ∀I et la réflexivité. *)
Definition refl_stmt : rtm tsym := tall N (teq N (v 0) (v 0)).
Definition refl_proof : TP :=
  prule (R "all_I" [bN]) (rcons (teq N (v 0) (v 0)) rnil)
    (pcons (prule (R "eq_refl" [bN]) (rcons (v 0) rnil) pnil) pnil).

Theorem refl_all : HA_provable [] [] refl_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 arith_table arith_convs ha_rules) with (π := refl_proof). vm_compute. reflexivity. Qed.

(** La même par récurrence : P(k) := k = k. *)
Definition ind_proof : TP :=
  prule (R "all_I" [bN]) (rcons (teq N (v 0) (v 0)) rnil)
    (pcons
       (prule (R "induction" []) (rcons (teq N (v 0) (v 0)) (rcons (v 0) rnil))
          (pcons (prule (R "eq_refl" [bN]) (rcons tzero rnil) pnil)
          (pcons (prule (R "eq_refl" [bN]) (rcons (tsucc (v 0)) rnil) pnil)
           pnil)))
     pnil).

Theorem refl_all_ind : HA_provable [] [] refl_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 arith_table arith_convs ha_rules) with (π := ind_proof). vm_compute. reflexivity. Qed.

(** ⊢ succ(0) = 0 ⇒ ⊥, par l'axiome et ∀E. *)
Definition sz_stmt : rtm tsym := timp (teq N (tsucc tzero) tzero) tbot.
Definition sz_proof : TP :=
  prule (R "all_E" [bN])
    (rcons (timp (teq N (tsucc (v 0)) tzero) tbot) (rcons tzero rnil))
    (pcons (prule (R "succ_neq_zero" []) rnil pnil) pnil).

Theorem succ_zero_neq : HA_provable [] [] sz_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 arith_table arith_convs ha_rules) with (π := sz_proof). vm_compute. reflexivity. Qed.

(** ** Preuves par conversion *)

(** β : ⊢ (λx. succ(x)) 0 = succ(0). On prouve succ(0) = succ(0), puis le
    certificat relie cette formule au but : congruence sur =, β à gauche
    (lu de droite à gauche), réflexivité à droite. *)
Definition beta_stmt : rtm tsym :=
  teq N (tapp N N (tlam N N (tsucc (v 0))) tzero) (tsucc tzero).
Definition beta_proof : TP :=
  pconv (cc_cong (cc_cons (cc_sym (cc_rule (R "beta" [bN; bN]) (rcons (tsucc (v 0)) (rcons tzero rnil)) true))
                 (cc_cons cc_refl cc_nil)))
        (teq N (tsucc tzero) (tsucc tzero))
        (prule (R "eq_refl" [bN]) (rcons (tsucc tzero) rnil) pnil).

Theorem beta_example : HA_provable [] [] beta_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 arith_table arith_convs ha_rules) with (π := beta_proof). vm_compute. reflexivity. Qed.

(** Un pas de rec : ⊢ rec{N}(0, n r. succ(r), 0) = 0. *)
Definition st_succ : rtm tsym := tsucc (v 1).     (* n r. succ(r) *)
Definition rz_stmt : rtm tsym := teq N (trec N tzero st_succ tzero) tzero.
Definition rz_proof : TP :=
  pconv (cc_cong (cc_cons (cc_sym (cc_rule (R "rec_zero" [bN]) (rcons tzero (rcons st_succ rnil)) true))
                 (cc_cons cc_refl cc_nil)))
        (teq N tzero tzero)
        (prule (R "eq_refl" [bN]) (rcons tzero rnil) pnil).

Theorem rec_zero_example : HA_provable [] [] rz_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 arith_table arith_convs ha_rules) with (π := rz_proof). vm_compute. reflexivity. Qed.

(** Deux pas : ⊢ rec{N}(0, n r. succ(r), succ(0)) = succ(0), par
    rec_succ puis rec_zero sous succ (transitivité par le terme
    intermédiaire succ(rec{N}(0, n r. succ(r), 0))). *)
Definition rs_stmt : rtm tsym := teq N (trec N tzero st_succ (tsucc tzero)) (tsucc tzero).
Definition rs_mid : rtm tsym := tsucc (trec N tzero st_succ tzero).
Definition rs_proof : TP :=
  pconv (cc_cong
           (cc_cons
              (cc_sym (cc_trans rs_mid
                         (cc_rule (R "rec_succ" [bN]) (rcons tzero (rcons st_succ (rcons tzero rnil))) true)
                         (cc_cong (cc_cons (cc_rule (R "rec_zero" [bN]) (rcons tzero (rcons st_succ rnil)) true)
                                   cc_nil))))
              (cc_cons cc_refl cc_nil)))
        (teq N (tsucc tzero) (tsucc tzero))
        (prule (R "eq_refl" [bN]) (rcons (tsucc tzero) rnil) pnil).

Theorem rec_succ_example : HA_provable [] [] rs_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 arith_table arith_convs ha_rules) with (π := rs_proof). vm_compute. reflexivity. Qed.

(** ** Rejets *)

(** Un certificat faux : rec_zero ne s'applique pas à succ(0). *)
Example reject_cert :
  ha_check [] [] (teq N (trec N tzero st_succ (tsucc tzero)) tzero)
    (pconv (cc_cong (cc_cons (cc_sym (cc_rule (R "rec_zero" [bN]) (rcons tzero (rcons st_succ rnil)) true))
                    (cc_cons cc_refl cc_nil)))
           (teq N tzero tzero) (prule (R "eq_refl" [bN]) (rcons tzero rnil) pnil)) = false.
Proof. vm_compute. reflexivity. Qed.


(** Une preuve qui ne prouve pas l'énoncé. *)
Example reject_wrong : ha_check [] [] (tall N (teq N (v 0) tzero)) refl_proof = false.
Proof. vm_compute. reflexivity. Qed.

(** À l'ordre (2,1), N → O est de bord : ∀ sur N → O n'existe pas, et
    la règle ∀I à cette sorte ne s'instancie pas. *)
Definition NO : sexp := sArr N sOO.
Example reject_order :
  ha_check [] [] (tall NO ttop) (prule (R "all_I" [tarr bN tO]) (rcons ttop rnil)
                                       (pcons (prule (R "top_I" []) rnil pnil) pnil)) = false.
Proof. vm_compute. reflexivity. Qed.
