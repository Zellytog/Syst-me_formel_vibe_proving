(** * Normalisation forte et confluence du système libre

    Instance du théorème de [SN.v] pour le système libre ([Free/Free.v]),
    à toute signature (sortes de base S, constantes K) et tout ordre
    (n, p), sous la seule hypothèse que l'égalité des sortes de base est
    décidable. Les hypothèses du théorème se prouvent :
    - les sortes sont des types simples, d'où l'égalité décidable ;
    - [f_lam] et [f_app] sont des constructeurs, donc injectifs ;
    - la vue des symboles est un simple filtrage ;
    - le rang est la taille du type, qui décroît vers la source et le but
      d'une flèche. *)

From Stdlib Require Import List Arith Lia Eqdep_dec Bool.
Import ListNotations.
From SF.Syntax Require Import Spec Terms.
From SF.Functional Require Import Arrow Graded.
From SF.Free Require Import Free.
From SF.Normalization Require Import Reduction SN Confluence.

Local Notation ι a := (Spec [] a).

Section FreeSN.

Context (S : Type) (n p : bound) (hO : inb S n p tO = true) (K : spec (srt S n p) -> Type).
Context (Sdec_S : forall x y : S, {x = y} + {x <> y}).

Local Notation srt := (srt S n p).
Local Notation fsym := (@fsym S n p hO K).

Lemma fty_dec : forall x y : fty S, {x = y} + {x <> y}.
Proof. decide equality. Defined.

Lemma srt_dec : forall x y : srt, {x = y} + {x <> y}.
Proof.
  intros [x hx] [y hy]. destruct (fty_dec x y) as [<-|ne].
  - left. f_equal. apply UIP_dec, bool_dec.
  - right. intros E. injection E. exact ne.
Defined.

Lemma spec_dec' : forall σ τ : spec srt, {σ = τ} + {σ <> τ}.
Proof. exact (spec_dec srt_dec). Defined.

Lemma free_inj_lam (a b c : srt) (w w' : farr S n p a b c) :
  s_lam (Sym := fsym) w = s_lam w' -> w = w'.
Proof.
  cbn. intros E. injection E as E. repeat apply (inj_pair2_eq_dec _ srt_dec) in E. exact E.
Qed.

Lemma free_inj_app (a b c : srt) (w w' : farr S n p a b c) :
  s_app (Sym := fsym) w = s_app w' -> w = w'.
Proof.
  cbn. intros E. injection E as E. repeat apply (inj_pair2_eq_dec _ srt_dec) in E. exact E.
Qed.

(** Étiquette d'un symbole : 0 pour lambda, 1 pour app, 2 sinon. *)
Definition ftag (x : { σ : spec srt & fsym σ }) : nat :=
  match projT2 x with
  | f_lam _ _ _ _ _ _ _ _ _ => 0
  | f_app _ _ _ _ _ _ _ _ _ => 1
  | _ => 2
  end.

Lemma oth_notlam {σ} (c : fsym σ) : ftag (existT _ σ c) = 2 ->
  forall a b c' (w : Arr (Functional := free_functional S n p hO K) a b c'),
    existT fsym σ c <> existT fsym _ (s_lam w).
Proof. intros H a b c0 w E. assert (F : 2 = ftag (existT fsym _ (s_lam w))) by (rewrite <- H; exact (f_equal ftag E)). discriminate. Qed.

Lemma oth_notapp {σ} (c : fsym σ) : ftag (existT _ σ c) = 2 ->
  forall a b c' (w : Arr (Functional := free_functional S n p hO K) a b c'),
    existT fsym σ c <> existT fsym _ (s_app w).
Proof. intros H a b c0 w E. assert (F : 2 = ftag (existT fsym _ (s_app w))) by (rewrite <- H; exact (f_equal ftag E)). discriminate. Qed.

Definition free_view σ (c : fsym σ) : fview σ c :=
  match c as c0 in @Free.fsym _ _ _ _ _ σ0 return fview σ0 c0 with
  | f_lam _ _ _ _ _ a b c w => fv_lam (Sym := fsym) w
  | f_app _ _ _ _ _ a b c w => fv_app (Sym := fsym) w
  | c0 => fv_oth c0 (oth_notlam c0 eq_refl) (oth_notapp c0 eq_refl)
  end.

(** Le rang : la taille du type. *)
Fixpoint tsize (t : fty S) : nat :=
  match t with tbase _ => 0 | tO => 0 | tarr a b => 1 + tsize a + tsize b end.

Definition frk (s : srt) : nat := tsize (proj1_sig s).

Lemma frk_src a b c : farr S n p a b c -> frk a < frk c.
Proof. intros w. destruct w. unfold frk; cbn. lia. Qed.

Lemma frk_tgt a b c : farr S n p a b c -> frk b < frk c.
Proof. intros w. destruct w. unfold frk; cbn. lia. Qed.

(** **Normalisation forte du système libre.** *)
Theorem free_strong_normalization {Γ s} (t : Terms.tm fsym Γ s) : SN t.
Proof.
  exact (strong_normalization srt_dec free_inj_lam free_inj_app free_view frk frk_src frk_tgt t).
Qed.

(** **Confluence de β dans le système libre**, et unicité des formes
    normales : deux termes β-convertibles ont la même forme normale. *)
Theorem free_confluence {Γ s} (t t1 t2 : Terms.tm fsym Γ s) :
  reds t t1 -> reds t t2 -> exists t3, reds t1 t3 /\ reds t2 t3.
Proof. exact (confluence srt_dec free_inj_app free_view t t1 t2). Qed.

Theorem free_normal_unique {Γ s} (t u : Terms.tm fsym Γ s) :
  bconv t u -> normal t -> normal u -> t = u.
Proof. exact (normal_unique srt_dec free_inj_app free_view t u). Qed.

End FreeSN.
