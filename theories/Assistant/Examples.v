(** * Exemple de bout en bout : HA à l'ordre (2,1), écrit à la main

    Ce que le compilateur produira à partir de [assistant/corpus/arith.sig]
    et [ha.theory] : une table de symboles et une table de règles, puis des
    preuves (gabarits clos) vérifiées par [kcheck] sous [vm_compute].
    Les conversions (δ, rec) viendront avec les certificats de la phase 2 :
    ici, aucune conversion n'est utilisée. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Syntax Require Import Spec Terms.
From SF.Calculus Require Import System.
From SF.Logic Require Import Judgment.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check.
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

Definition HAcalc := free_calc string n2 p1 hO21 (K n2 p1 arith_table).

Definition no_cert (Γ : ctx (srt string n2 p1)) (_ : unit)
  (_ _ : form (Sym n2 p1 hO21 arith_table) (sO hO21) Γ) : bool := false.

Lemma no_cert_sound Γ c φ ψ : no_cert Γ c φ ψ = true -> conv HAcalc φ ψ.
Proof. discriminate. Qed.

Definition ha_check := kcheck n2 p1 hO21 arith_table ha_rules unit no_cert.
Definition HA_provable := kprovable n2 p1 hO21 arith_table ha_rules HAcalc.

Definition R (nm : string) (ps : list bty) : rname := (nm, ps).
Definition bN : bty := tbase "N".

(** ** Preuves *)

(** ⊢ ∀n. n = n, par ∀I et la réflexivité. *)
Definition refl_stmt : rtm tsym := tall N (teq N (v 0) (v 0)).
Definition refl_proof : Check.rproof tsym unit rname :=
  prule (R "all_I" [bN]) (rcons (teq N (v 0) (v 0)) rnil)
    (pcons (prule (R "eq_refl" [bN]) (rcons (v 0) rnil) pnil) pnil).

Theorem refl_all : HA_provable [] [] refl_stmt.
Proof. apply (kcheck_sound _ _ _ _ _ _ _ _ no_cert_sound) with (π := refl_proof). vm_compute. reflexivity. Qed.

(** La même par récurrence : P(k) := k = k. *)
Definition ind_proof : Check.rproof tsym unit rname :=
  prule (R "all_I" [bN]) (rcons (teq N (v 0) (v 0)) rnil)
    (pcons
       (prule (R "induction" []) (rcons (teq N (v 0) (v 0)) (rcons (v 0) rnil))
          (pcons (prule (R "eq_refl" [bN]) (rcons tzero rnil) pnil)
          (pcons (prule (R "eq_refl" [bN]) (rcons (tsucc (v 0)) rnil) pnil)
           pnil)))
     pnil).

Theorem refl_all_ind : HA_provable [] [] refl_stmt.
Proof. apply (kcheck_sound _ _ _ _ _ _ _ _ no_cert_sound) with (π := ind_proof). vm_compute. reflexivity. Qed.

(** ⊢ succ(0) = 0 ⇒ ⊥, par l'axiome et ∀E. *)
Definition sz_stmt : rtm tsym := timp (teq N (tsucc tzero) tzero) tbot.
Definition sz_proof : Check.rproof tsym unit rname :=
  prule (R "all_E" [bN])
    (rcons (timp (teq N (tsucc (v 0)) tzero) tbot) (rcons tzero rnil))
    (pcons (prule (R "succ_neq_zero" []) rnil pnil) pnil).

Theorem succ_zero_neq : HA_provable [] [] sz_stmt.
Proof. apply (kcheck_sound _ _ _ _ _ _ _ _ no_cert_sound) with (π := sz_proof). vm_compute. reflexivity. Qed.

(** ** Rejets *)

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
