(** * Les candidats de réductibilité

    Méthode de Tait–Girard, adaptée à la syntaxe intrinsèque : un candidat
    pour une sorte s est un prédicat sur les termes de sorte s **dans tout
    contexte** (relation logique « de Kripke »), stable par renommage.

    - Sorte s : RED(s) := SN ∩ ⋂_{w : Arr a b s} { t ∣ ∀ ρ, ∀ u ∈ RED(a),
      app_w(t ρ, u) ∈ RED(b) }. La définition est bien fondée grâce à un
      **rang** sur les sortes qui décroît vers la source et le but de toute
      flèche (hypothèse nommée [rk_src], [rk_tgt]) ; c'est le cas des sortes
      libres (le système libre) ; le cas récursif positif a ≅ s → a
      demanderait un point fixe (Mendler).
    - Spécification Θ → s : REDs(Θ → s) := les corps b tels que
      happ(b ρ, A) ∈ RED(s) pour tout renommage ρ et tous arguments A
      réductibles. L'application du métalangage est la substitution
      héréditaire.

    Les termes **fortement neutres** ([sneu]) — variable ou symbole « autre »
    appliqués à des arguments SN, puis appliqués par app à des termes SN —
    sont réductibles. Cela évite d'avoir à montrer que la réduction est
    stable par substitution héréditaire générale : on n'a besoin que de la
    SN des arguments, pas de leur réductibilité. *)

From Stdlib Require Import List Arith Lia Eqdep_dec.
Import ListNotations.
From SF.Syntax Require Import Spec Terms Renaming Traversal Eta Composition Vectors.
From SF.Logic Require Import Judgment.
From SF.Functional Require Import Arrow.
From SF.Normalization Require Import Reduction.

Set Default Proof Using "Type".

Section Candidates.

Context {Srt : Type} {Sym : spec Srt -> Type} `{FS : Functional Srt Sym}.

Local Notation ι a := (Spec [] a).
Local Notation tm := (Terms.tm Sym).
Local Notation args := (Terms.args Sym).
Local Notation tms := (Terms.tms Sym).
Local Notation vec := (Vectors.vec Sym).

Context (Sdec : forall s s' : Srt, {s = s'} + {s <> s'}).
Context (inj_lam : forall a b c (w w' : Arr a b c), s_lam w = s_lam w' -> w = w').
Context (inj_app : forall a b c (w w' : Arr a b c), s_app w = s_app w' -> w = w').

(** Le rang des sortes. *)
Context (rk : Srt -> nat).
Context (rk_src : forall a b c, Arr a b c -> rk a < rk c).
Context (rk_tgt : forall a b c, Arr a b c -> rk b < rk c).

Definition cand (s : Srt) : Type := forall Γ, tm Γ s -> Prop.

(** ** Définition de RED par récursion sur un carburant *)

Fixpoint REDn (n : nat) (s : Srt) {struct n} : cand s :=
  match n with
  | 0 => fun Γ t => SN t
  | S m => fun Γ t => SN t /\
      forall a b (w : Arr a b s) Δ (ρ : ren Γ Δ) (u : tm Δ a),
        REDn m a Δ u -> REDn m b Δ (App w (ren_tm t ρ) u)
  end.

Definition RED (s : Srt) : cand s := REDn (rk s) s.

Lemma REDn_eq n : forall m s, rk s <= n -> rk s <= m ->
  forall Γ (t : tm Γ s), REDn n s Γ t <-> REDn m s Γ t.
Proof using rk_src rk_tgt.
  induction n as [|n IH]; intros [|m] s Hn Hm Γ t; cbn [REDn].
  - reflexivity.
  - split; [intros H; split; [exact H|]|intros [H _]; exact H].
    intros a b w. exfalso. pose proof (rk_src _ _ _ w). lia.
  - split; [intros [H _]; exact H|intros H; split; [exact H|]].
    intros a b w. exfalso. pose proof (rk_src _ _ _ w). lia.
  - apply and_iff_compat_l. split; intros H a b w Δ ρ u Hu;
      pose proof (rk_src _ _ _ w); pose proof (rk_tgt _ _ _ w).
    + apply (IH m b); try lia. apply H. apply (IH m a); try lia. exact Hu.
    + apply (IH m b); try lia. apply H. apply (IH m a); try lia. exact Hu.
Qed.

(** La seule propriété de RED dont on se sert ensuite. *)
Lemma RED_unfold s Γ (t : tm Γ s) :
  RED s Γ t <-> SN t /\ forall a b (w : Arr a b s) Δ (ρ : ren Γ Δ) (u : tm Δ a),
                          RED a Δ u -> RED b Δ (App w (ren_tm t ρ) u).
Proof using rk_src rk_tgt.
  unfold RED. remember (rk s) as k eqn:Ek. destruct k as [|k]; cbn [REDn].
  - split; [intros H; split; [exact H|]|intros [H _]; exact H].
    intros a b w. exfalso. pose proof (rk_src _ _ _ w). lia.
  - apply and_iff_compat_l. split; intros H a b w Δ ρ u Hu;
      pose proof (rk_src _ _ _ w); pose proof (rk_tgt _ _ _ w).
    + apply (REDn_eq k (rk b)); try lia. apply H. apply (REDn_eq (rk a) k); try lia. exact Hu.
    + apply (REDn_eq (rk b) k); try lia. apply H. apply (REDn_eq k (rk a)); try lia. exact Hu.
Qed.

(** ** Les propriétés de candidat *)

Lemma RED_SN s Γ (t : tm Γ s) : RED s Γ t -> SN t.
Proof using rk_src rk_tgt. intros H. apply RED_unfold in H. apply H. Qed.

Lemma RED_ren s Γ Δ (t : tm Γ s) (ρ : ren Γ Δ) : RED s Γ t -> RED s Δ (ren_tm t ρ).
Proof using Sdec inj_lam inj_app rk_src rk_tgt.
  intros H. apply RED_unfold in H as [Hsn H]. apply RED_unfold. split.
  - apply SN_ren; assumption.
  - intros a b w Ξ ξ u Hu. rewrite ren_ren. apply H, Hu.
Qed.

Lemma red1_App_l {a b c} (w : Arr a b c) {Γ} (t t' : tm Γ c) (u : tm Γ a) :
  red1 t t' -> red1 (App w t u) (App w t' u).
Proof. intros H. unfold App. apply (red_sym (σ := Spec [ι c; ι a] b)). constructor. exact H. Qed.

Lemma red1_App_r {a b c} (w : Arr a b c) {Γ} (t : tm Γ c) (u u' : tm Γ a) :
  red1 u u' -> red1 (App w t u) (App w t u').
Proof. intros H. unfold App. apply (red_sym (σ := Spec [ι c; ι a] b)). apply ared_tl. constructor. exact H. Qed.

(** CR2 : stabilité par réduction. *)
Lemma RED_red_aux k : forall s, rk s < k -> forall Γ (t t' : tm Γ s),
  RED s Γ t -> red1 t t' -> RED s Γ t'.
Proof using rk_src rk_tgt.
  induction k as [|k IH]; intros s Hk Γ t t' H Ht; [lia|].
  apply RED_unfold in H as [Hsn H]. apply RED_unfold. split.
  - exact (SN_red _ _ Hsn Ht).
  - intros a b w Δ ρ u Hu. pose proof (rk_tgt _ _ _ w).
    apply (IH b ltac:(lia) _ (App w (ren_tm t ρ) u)).
    + apply H, Hu.
    + apply red1_App_l, red1_ren, Ht.
Qed.

Lemma RED_red s Γ (t t' : tm Γ s) : RED s Γ t -> red1 t t' -> RED s Γ t'.
Proof using rk_src rk_tgt. apply (RED_red_aux (S (rk s))). lia. Qed.

(** Un terme est neutre s'il n'est pas une abstraction. *)
Definition neutral {Γ s} (t : tm Γ s) : Prop :=
  forall a b (w : Arr a b s) (t0 : tm (ι a :: Γ) b), t <> Lam w t0.

Lemma App_neutral {a b c} (w : Arr a b c) {Γ} (t : tm Γ c) (u : tm Γ a) : neutral (App w t u).
Proof. intros a' b' w' t0 E. unfold App, Lam in E. injection E as E. discriminate. Qed.

(** CR3 : un terme neutre dont tous les réduits sont réductibles l'est. *)
Lemma RED_neutral_aux k : forall s, rk s < k -> forall Γ (t : tm Γ s),
  neutral t -> (forall t', red1 t t' -> RED s Γ t') -> RED s Γ t.
Proof using Sdec inj_lam inj_app rk_src rk_tgt.
  induction k as [|k IH]; intros s Hk Γ t Hn Hr; [lia|].
  apply RED_unfold. split.
  - constructor. intros t' Ht. apply (RED_SN _ _ _ (Hr t' Ht)).
  - intros a b w Δ ρ u Hu. pose proof (rk_tgt _ _ _ w).
    pose proof (RED_SN _ _ _ Hu) as Hsn. revert Hu. induction Hsn as [u _ IHu]. intros Hu.
    apply (IH b ltac:(lia)); [apply App_neutral|]. intros r Hr'.
    apply (red1_App_inv Sdec inj_app) in Hr'.
    destruct Hr' as [[t1 [H1 ->]]|[[u1 [H1 ->]]|[t0 [E ->]]]].
    + apply (red1_ren_refl Sdec inj_lam inj_app) in H1. destruct H1 as [t' [Ht' ->]].
      pose proof (Hr t' Ht') as HR. apply RED_unfold in HR. apply HR, Hu.
    + apply IHu; [exact H1|]. exact (RED_red _ _ _ _ Hu H1).
    + exfalso. apply (ren_Lam_inv Sdec inj_lam) in E. destruct E as [b0 [E _]].
      exact (Hn _ _ _ _ E).
Qed.

Lemma RED_neutral s Γ (t : tm Γ s) :
  neutral t -> (forall t', red1 t t' -> RED s Γ t') -> RED s Γ t.
Proof using Sdec inj_lam inj_app rk_src rk_tgt. apply (RED_neutral_aux (S (rk s))). lia. Qed.

(** ** Arguments fortement normalisants *)

Fixpoint AllSN {Γ Θ} (a : args Γ Θ) : Prop :=
  match a with
  | anil => True
  | acons t a' => SN t /\ AllSN a'
  end.

Inductive ASN {Γ Θ} (a : args Γ Θ) : Prop :=
| ASN_intro : (forall a', ared1 a a' -> ASN a') -> ASN a.

Lemma ASN_cons {Γ σ Θ} (t : tms Γ σ) : SN t -> forall (a : args Γ Θ), ASN a -> ASN (acons t a).
Proof.
  induction 1 as [t _ IHt]. induction 1 as [a Ha IHa]. constructor. intros x Hx.
  apply ared1_inv in Hx; cbn in Hx. destruct Hx as [[t' [Ht ->]]|[a' [Ha' ->]]].
  - apply IHt; [exact Ht|constructor; exact Ha].
  - apply IHa, Ha'.
Qed.

Lemma AllSN_ASN {Γ Θ} (a : args Γ Θ) : AllSN a -> ASN a.
Proof.
  induction a as [|Γ σ Θ t a IH]; cbn.
  - intros _. constructor. intros a' H. apply ared1_inv in H. destruct H.
  - intros [Ht Ha]. apply ASN_cons; [exact Ht|apply IH, Ha].
Qed.

Lemma AllSN_red {Γ Θ} (a a' : args Γ Θ) : AllSN a -> ared1 a a' -> AllSN a'.
Proof.
  revert a'. induction a as [|Γ σ Θ t a IH]; intros a' Ha H; apply ared1_inv in H; cbn in H |- *.
  - destruct H.
  - destruct Ha as [Ht Ha]. destruct H as [[t' [H' ->]]|[a1 [H' ->]]]; cbn.
    + split; [exact (SN_red _ _ Ht H')|exact Ha].
    + split; [exact Ht|exact (IH _ Ha H')].
Qed.

Lemma AllSN_ren {Γ Δ Θ} (a : args Γ Θ) (ρ : ren Γ Δ) : AllSN a -> AllSN (ren_args a ρ).
Proof using Sdec inj_lam inj_app.
  revert Δ ρ. induction a as [|Γ σ Θ t a IH]; intros Δ ρ; cbn; [auto|].
  intros [Ht Ha]. split; [apply (SN_ren Sdec inj_lam inj_app), Ht|apply IH, Ha].
Qed.

Lemma AllSN_aget {Γ Θ} (a : args Γ Θ) : AllSN a <-> forall σ (z : var Θ σ), SN (aget z a).
Proof.
  induction a as [|Γ σ Θ t a IH]; cbn.
  - split; [intros _ σ z; destruct (var_nil z)|auto].
  - split.
    + intros [Ht Ha]. refine (var_inv _ _ _); cbn; [exact Ht|]. intros τ y. apply IH, Ha.
    + intros H. split; [apply (H σ vz)|]. apply IH. intros τ y. apply (H τ (vs y)).
Qed.

(** ** Termes fortement normalisants de tête neutre *)

Lemma SN_var {Γ σ} (x : var Γ σ) (a : args Γ (dom σ)) : ASN a -> SN (tvar x a).
Proof.
  induction 1 as [a _ IH]. constructor. intros r Hr.
  apply red1_var_inv in Hr as [a' [Ha ->]]. apply IH, Ha.
Qed.

Definition notlam {σ} (c : Sym σ) : Prop :=
  forall a b c' (w : Arr a b c'), existT Sym σ c <> existT Sym _ (s_lam w).
Definition notapp {σ} (c : Sym σ) : Prop :=
  forall a b c' (w : Arr a b c'), existT Sym σ c <> existT Sym _ (s_app w).

Lemma SN_sym {Γ σ} (c : Sym σ) (a : args Γ (dom σ)) : notapp c -> ASN a -> SN (tsym c a).
Proof.
  intros Hc. induction 1 as [a _ IH]. constructor. intros r Hr.
  apply (red1_sym_inv c a r Hc) in Hr as [a' [Ha ->]]. apply IH, Ha.
Qed.

Lemma SN_Lam {a b c} (w : Arr a b c) {Γ} (t : tm (ι a :: Γ) b) : SN t -> SN (Lam w t).
Proof.
  induction 1 as [t _ IH]. constructor. intros r Hr.
  apply red1_Lam_inv in Hr as [tt [Ht ->]]. apply IH, Ht.
Qed.

(** Les termes fortement neutres. *)
Inductive sneu : forall {Γ s}, tm Γ s -> Prop :=
| sn_var {Γ σ} (x : var Γ σ) (a : args Γ (dom σ)) : AllSN a -> sneu (tvar x a)
| sn_sym {Γ σ} (c : Sym σ) (a : args Γ (dom σ)) : notlam c -> notapp c -> AllSN a -> sneu (tsym c a)
| sn_app {a b c} (w : Arr a b c) {Γ} (t : tm Γ c) (u : tm Γ a) : sneu t -> SN u -> sneu (App w t u).

Lemma sneu_neutral {Γ s} (t : tm Γ s) : sneu t -> neutral t.
Proof.
  intros H. destruct H as [Γ σ x a _|Γ σ c a Hl _ _|a b c w Γ t u _ _].
  - intros a0 b0 w0 t0 E. discriminate.
  - intros a0 b0 w0 t0 E. unfold Lam in E. injection E; intros. eapply Hl. eassumption.
  - apply App_neutral.
Qed.

Lemma sneu_red {Γ s} (t t' : tm Γ s) : sneu t -> red1 t t' -> sneu t'.
Proof using Sdec inj_app.
  intros H. revert t'. induction H as [Γ σ x a Ha|Γ σ c a Hl Hp Ha|a b c w Γ t u Ht IH Hu]; intros r Hr.
  - apply red1_var_inv in Hr as [a' [H ->]]. constructor. exact (AllSN_red _ _ Ha H).
  - apply (red1_sym_inv c a r Hp) in Hr as [a' [H ->]]. constructor; try assumption.
    exact (AllSN_red _ _ Ha H).
  - apply (red1_App_inv Sdec inj_app) in Hr.
    destruct Hr as [[t1 [H1 ->]]|[[u1 [H1 ->]]|[t0 [E ->]]]].
    + constructor; [apply IH, H1|exact Hu].
    + constructor; [exact Ht|exact (SN_red _ _ Hu H1)].
    + exfalso. exact (sneu_neutral _ Ht _ _ _ _ E).
Qed.

Lemma SN_App_sneu {a b c} (w : Arr a b c) {Γ} (t : tm Γ c) : SN t -> sneu t ->
  forall u : tm Γ a, SN u -> SN (App w t u).
Proof using Sdec inj_app.
  induction 1 as [t Ht IHt]. intros Hn u Hu. induction Hu as [u Hu IHu]. constructor. intros r Hr.
  apply (red1_App_inv Sdec inj_app) in Hr.
  destruct Hr as [[t1 [H1 ->]]|[[u1 [H1 ->]]|[t0 [E ->]]]].
  - apply IHt; [exact H1|exact (sneu_red _ _ Hn H1)|constructor; exact Hu].
  - apply IHu, H1.
  - exfalso. exact (sneu_neutral _ Hn _ _ _ _ E).
Qed.

Lemma SN_sneu {Γ s} (t : tm Γ s) : sneu t -> SN t.
Proof using Sdec inj_app.
  induction 1 as [Γ σ x a Ha|Γ σ c a Hl Hp Ha|a b c w Γ t u Ht IH Hu].
  - apply SN_var, AllSN_ASN, Ha.
  - apply SN_sym; [exact Hp|apply AllSN_ASN, Ha].
  - apply SN_App_sneu; assumption.
Qed.

Lemma ren_App {a b c} (w : Arr a b c) {Γ Δ} (t : tm Γ c) (u : tm Γ a) (ρ : ren Γ Δ) :
  ren_tm (App w t u) ρ = App w (ren_tm t ρ) (ren_tm u ρ).
Proof. reflexivity. Qed.

Lemma sneu_ren {Γ Δ s} (t : tm Γ s) (ρ : ren Γ Δ) : sneu t -> sneu (ren_tm t ρ).
Proof using Sdec inj_lam inj_app.
  intros H. revert Δ ρ. induction H as [Γ σ x a Ha|Γ σ c a Hl Hp Ha|a b c w Γ t u Ht IH Hu]; intros Δ ρ.
  - constructor. apply AllSN_ren, Ha.
  - constructor; try assumption. apply AllSN_ren, Ha.
  - rewrite ren_App. constructor; [apply IH|apply (SN_ren Sdec inj_lam inj_app), Hu].
Qed.

Lemma sneu_RED_aux k : forall s, rk s < k -> forall Γ (t : tm Γ s), sneu t -> RED s Γ t.
Proof using Sdec inj_lam inj_app rk_src rk_tgt.
  induction k as [|k IH]; intros s Hk Γ t Ht; [lia|].
  apply RED_unfold. split; [apply SN_sneu, Ht|].
  intros a b w Δ ρ u Hu. pose proof (rk_tgt _ _ _ w).
  apply (IH b ltac:(lia)). constructor; [apply sneu_ren, Ht|apply (RED_SN _ _ _ Hu)].
Qed.

Lemma sneu_RED s Γ (t : tm Γ s) : sneu t -> RED s Γ t.
Proof using Sdec inj_lam inj_app rk_src rk_tgt. apply (sneu_RED_aux (S (rk s))). lia. Qed.

(** ** Candidats pour les spécifications *)

Definition AllP {Δ} (P : forall τ, tms Δ τ -> Prop) : forall Θ, args Δ Θ -> Prop :=
  fix go (Θ0 : list (spec Srt)) : args Δ Θ0 -> Prop :=
    match Θ0 as Θ1 return args Δ Θ1 -> Prop with
    | [] => fun _ => True
    | τ :: Θ1 => fun A0 => P τ (ahd A0) /\ go Θ1 (atl A0)
    end.

Fixpoint REDs (σ : spec Srt) : forall Γ, tms Γ σ -> Prop :=
  match σ as σ0 return forall Γ, tms Γ σ0 -> Prop with
  | Spec Θ s => fun Γ b => forall Δ (ρ : ren Γ Δ) (A : args Δ Θ),
      AllP (fun τ => REDs τ Δ) Θ A ->
      RED s Δ (happ (Spec Θ s) (ren_tms (σ := Spec Θ s) b ρ) A)
  end.

(** Des arguments réductibles. *)
Definition REDa {Δ} (Θ : list (spec Srt)) (A : args Δ Θ) : Prop := AllP (fun τ => REDs τ Δ) Θ A.

Lemma REDs_Spec Θ s Γ (b : tms Γ (Spec Θ s)) :
  REDs (Spec Θ s) Γ b <->
  forall Δ (ρ : ren Γ Δ) (A : args Δ Θ), REDa Θ A -> RED s Δ (happ (Spec Θ s) (ren_tms b ρ) A).
Proof. reflexivity. Qed.

Lemma REDa_aget {Δ Θ} (A : args Δ Θ) : REDa Θ A <-> forall τ (z : var Θ τ), REDs τ Δ (aget z A).
Proof.
  unfold REDa. induction Θ as [|σ Θ IH]; cbn [AllP].
  - split; [intros _ τ z; destruct (var_nil z)|auto].
  - rewrite (args_eta A). cbn. split.
    + intros [Hh Ht]. refine (var_inv _ _ _); cbn; [exact Hh|]. intros τ y. apply IH, Ht.
    + intros H. split; [apply (H σ vz)|]. apply IH. intros τ y. apply (H τ (vs y)).
Qed.

(** Pour une sorte, REDs est RED. *)
Lemma REDs_nil s Γ (b : tms Γ (ι s)) : REDs (ι s) Γ b <-> RED s Γ b.
Proof using Sdec inj_lam inj_app rk_src rk_tgt.
  rewrite REDs_Spec. split.
  - intros H. specialize (H Γ rid anil I). rewrite happ_nil, ren_tms_id in H. exact H.
  - intros H Δ ρ A _. rewrite (args_nil A), happ_nil. exact (RED_ren _ _ _ b ρ H).
Qed.

Lemma REDs_ren σ Γ Δ (b : tms Γ σ) (ρ : ren Γ Δ) : REDs σ Γ b -> REDs σ Δ (ren_tms b ρ).
Proof.
  destruct σ as [Θ s]. rewrite !REDs_Spec. intros H Ξ ξ A HA. rewrite ren_tms_ren. apply H, HA.
Qed.

Lemma REDa_AllSN {Δ Θ} (A : args Δ Θ) :
  (forall τ (z : var Θ τ) (b : tms Δ τ), REDs τ Δ b -> SN b) -> REDa Θ A -> AllSN A.
Proof.
  intros H HA. apply AllSN_aget. intros τ z. apply (H τ z). apply REDa_aget, HA.
Qed.

(** Les variables sont réductibles, et les corps réductibles sont SN, par
    récurrence sur la profondeur des spécifications. *)
Lemma vars_aux n : forall σ, depth σ < n ->
  (forall Γ (x : var Γ σ), REDs σ Γ (eta σ x)) /\
  (forall Γ (b : tms Γ σ), REDs σ Γ b -> SN b).
Proof using Sdec inj_lam inj_app rk_src rk_tgt.
  induction n as [|n IH]; intros [Θ s] Hd; [lia|].
  assert (IHΘ : forall τ (z : var Θ τ),
             (forall Γ (x : var Γ τ), REDs τ Γ (eta τ x)) /\
             (forall Γ (b : tms Γ τ), REDs τ Γ b -> SN b)).
  { intros τ z. apply IH. pose proof (depth_dom s z). lia. }
  split.
  - intros Γ x. apply REDs_Spec. intros Δ ρ A HA.
    rewrite eta_ren, happ_eta. apply sneu_RED. apply (sn_var (σ := Spec Θ s)).
    apply (REDa_AllSN A); [|exact HA]. intros τ z. apply (IHΘ τ z).
  - intros Γ b H. apply REDs_Spec in H.
    specialize (H (Θ ++ Γ) (wk Θ) (etas Θ (fun τ z => vl Γ z))).
    rewrite (happ_eta_unit (Spec Θ s)) in H. apply (RED_SN s), H.
    apply REDa_aget. intros τ z. rewrite aget_etas. apply (IHΘ τ z).
Qed.

Lemma REDs_eta σ Γ (x : var Γ σ) : REDs σ Γ (eta σ x).
Proof using Sdec inj_lam inj_app rk_src rk_tgt. apply (vars_aux (S (depth σ))). lia. Qed.

Lemma REDs_SN σ Γ (b : tms Γ σ) : REDs σ Γ b -> SN b.
Proof using Sdec inj_lam inj_app rk_src rk_tgt. apply (vars_aux (S (depth σ))). lia. Qed.

End Candidates.
