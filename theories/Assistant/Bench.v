(** * Familles de preuves pour mesurer le coût du noyau (phase 4)

    Trois familles paramétrées par une taille, vérifiées dans HA et dans la
    théorie de [arith_base.formal] ([Examples.v]) :

    - [conj_proof n] : ⊢ ⊤ ∧ (⊤ ∧ (… ∧ ⊤)), n conjonctions : preuve et
      formule de taille linéaire ;
    - [addn_proof n] : ⊢ add(0, succⁿ(0)) = succⁿ(0), par conversion : un
      certificat de n + 2 pas (δ de add, n fois rec_succ, rec_zero) ;
    - [chain_proof k] : une chaîne de règles dérivées c₀, …, c_k, où cⱼ₊₁
      est prouvée en appliquant deux fois cⱼ ; comme une règle dérivée est
      revérifiée à chaque usage, la vérification coûte 2ᵏ.

    Les mesures sont faites par [assistant/bench/run.sh], dans Rocq
    ([vm_compute]) et par le vérificateur extrait ([Extract.v]). Ici, une
    petite instance de chaque famille est vérifiée. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Examples.

Open Scope string_scope.

(** ** Conjonctions *)

Fixpoint conj_stmt (n : nat) : rtm tsym :=
  match n with 0 => ttop | S k => tand ttop (conj_stmt k) end.

Fixpoint conj_proof (n : nat) : TP :=
  match n with
  | 0 => prule (R "top_I" []) rnil pnil
  | S k => prule (R "and_I" []) (rcons ttop (rcons (conj_stmt k) rnil))
             (pcons (prule (R "top_I" []) rnil pnil) (pcons (conj_proof k) pnil))
  end.

(** ** Calcul par conversion : add(0, succⁿ(0)) = succⁿ(0) *)

Fixpoint num (n : nat) : rtm tsym :=
  match n with 0 => tzero | S k => tsucc (num k) end.

(** rec{N}(0, n r. succ(r), succᵏ(0)) ~ succᵏ(0). *)
Fixpoint rec_cert (k : nat) : ccert tsym tname :=
  match k with
  | 0 => cc_rule (R "rec_zero" [N]) (rcons tzero (rcons st_succ rnil)) true
  | S j => cc_trans (tsucc (trec N tzero st_succ (num j)))
             (cc_rule (R "rec_succ" [N]) (rcons tzero (rcons st_succ (rcons (num j) rnil))) true)
             (cc_cong (cc_cons (rec_cert j) cc_nil))
  end.

Definition addn_stmt (n : nat) : rtm tsym := teq N (tadd tzero (num n)) (num n).

Definition addn_proof (n : nat) : TP :=
  pconv (cc_cong (cc_cons
           (cc_sym (cc_trans (trec N tzero st_succ (num n))
                      (cc_rule (R "add" []) (rcons tzero (rcons (num n) rnil)) true)
                      (rec_cert n)))
           (cc_cons cc_refl cc_nil)))
    (teq N (num n) (num n))
    (prule (R "eq_refl" [N]) (rcons (num n) rnil) pnil).

(** ** Chaîne de règles dérivées *)

Fixpoint cname_of (j : nat) : string :=
  match j with 0 => "c" | S i => "c" ++ cname_of i end.

(** cⱼ (a b : N) : a = b ⊢ a = b. *)
Definition chain_rule (j : nat) : dtemplate :=
  {| dt_name := cname_of j; dt_arity := 0; dt_guards := []; dt_ctx := NN;
     dt_hyps := [teq N (v 0) (v 1)]; dt_concl := teq N (v 0) (v 1); dt_lprems := [];
     dt_proof :=
       match j with
       | 0 => pax 0
       | S i => prule (R (cname_of i) []) (rcons (v 0) (rcons (v 1) rnil))
                  (pcons (prule (R (cname_of i) []) (rcons (v 0) (rcons (v 1) rnil))
                            (pcons (pax 0) pnil)) pnil)
       end |}.

(** [c_k; …; c_0], la plus récente en tête. *)
Fixpoint chain_table (k : nat) : dtable :=
  match k with 0 => [dlazy (chain_rule 0)] | S j => dlazy (chain_rule (S j)) :: chain_table j end.

(** La même chaîne, chaque règle vérifiée une fois pour toutes : coût
    linéaire en k. *)
Fixpoint chain_table_checked (k : nat) : dtable :=
  match k with
  | 0 => [dchecked (chain_rule 0)]
  | S j => dchecked (chain_rule (S j)) :: chain_table_checked j
  end.

Definition chain_stmt : rtm tsym := timp (teq N tzero tzero) (teq N tzero tzero).

Definition chain_proof (k : nat) : TP :=
  prule (R "imp_I" []) (rcons (teq N tzero tzero) (rcons (teq N tzero tzero) rnil))
    (pcons (prule (R (cname_of k) []) (rcons tzero (rcons tzero rnil)) (pcons (pax 0) pnil)) pnil).

(** ** Les vérifications *)

Definition check_conj (n : nat) : bool := ha_check [] [] (conj_stmt n) (conj_proof n).
Definition check_addn (n : nat) : bool := ha_check [] [] (addn_stmt n) (addn_proof n).
Definition check_chain (k : nat) : bool :=
  kcheck n2 p1 hO21 ha_table ha_convs ha_rules (chain_table k) [] [] chain_stmt (chain_proof k).

Definition check_chain_checked (k : nat) : bool :=
  kcheck n2 p1 hO21 ha_table ha_convs ha_rules (chain_table_checked k) [] [] chain_stmt (chain_proof k).

Definition chain_valid_b (k : nat) : bool :=
  valid_b n2 p1 hO21 ha_table ha_convs ha_rules (chain_table_checked k).

Example conj_10 : check_conj 10 = true.
Proof. vm_compute. reflexivity. Qed.

Example addn_10 : check_addn 10 = true.
Proof. vm_compute. reflexivity. Qed.

Example chain_4 : check_chain 4 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma chain_valid_16 : valid n2 p1 hO21 ha_table ha_convs ha_rules (chain_table_checked 16).
Proof. apply valid_b_valid. vm_compute. reflexivity. Qed.

Theorem chain_16 : HA_provable [] [] chain_stmt.
Proof.
  apply (kcheck_sound n2 p1 hO21 ha_table ha_convs ha_rules (chain_table_checked 16) chain_valid_16)
    with (π := chain_proof 16).
  vm_compute. reflexivity.
Qed.

Theorem add_zero_10 : HA_provable [] [] (addn_stmt 10).
Proof. apply (kcheck_sound n2 p1 hO21 ha_table ha_convs ha_rules [] I) with (π := addn_proof 10). vm_compute. reflexivity. Qed.
Print Assumptions chain_16.
