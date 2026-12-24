(** * Confluence de la β-réduction

    Méthode de Tait et Martin-Löf : la **réduction parallèle** [par] réduit
    en un pas un ensemble quelconque de redex présents dans le terme. Elle
    est comprise entre la réduction en un pas et sa clôture réflexive et
    transitive, et elle a la propriété du **diamant**. La confluence de la
    β-réduction s'en déduit.

    Le point délicat est le **lemme de substitution** : t ⇒ t' et v ⇒ v'
    (composante par composante) donnent t[v] ⇒ t'[v']. La substitution
    étant héréditaire, substituer un corps u à une variable appliquée
    x(a⃗) produit happ(u, a⃗), soit u[a⃗, id] : une nouvelle substitution,
    dont les composantes non triviales ont des spécifications de
    profondeur strictement plus petite. D'où une récurrence sur la
    profondeur des composantes non triviales du vecteur (les autres
    composantes, des η-expansés de variables, se traitent par [happ_eta]). *)

From Stdlib Require Import List Arith Lia Eqdep_dec.
Import ListNotations.
From SF.Syntax Require Import Spec Terms Renaming Traversal Eta Composition Vectors.
From SF.Logic Require Import Judgment.
From SF.Functional Require Import Arrow.
From SF.Normalization Require Import Reduction.

Set Default Proof Using "Type".

(** ** Clôture réflexive et transitive *)

Inductive star {A : Type} (R : A -> A -> Prop) : A -> A -> Prop :=
| star_refl x : star R x x
| star_step x y z : R x y -> star R y z -> star R x z.

Arguments star_refl {A R} x.
Arguments star_step {A R} x y z.

Lemma star_one {A} (R : A -> A -> Prop) x y : R x y -> star R x y.
Proof. intros H. apply (star_step x y y H), star_refl. Qed.

Lemma star_trans {A} (R : A -> A -> Prop) x y z : star R x y -> star R y z -> star R x z.
Proof. induction 1; intros; [assumption|]. eapply star_step; eauto. Qed.

Lemma star_map {A B} (R : A -> A -> Prop) (S : B -> B -> Prop) (f : A -> B) :
  (forall x y, R x y -> S (f x) (f y)) -> forall x y, star R x y -> star S (f x) (f y).
Proof. intros H x y; induction 1; [apply star_refl|]. eapply star_step; eauto. Qed.

Lemma star_mono {A} (R S : A -> A -> Prop) :
  (forall x y, R x y -> S x y) -> forall x y, star R x y -> star S x y.
Proof. intros H. apply (star_map R S (fun x => x)), H. Qed.

(** Une relation qui a la propriété du diamant a une clôture confluente. *)
Definition diamond {A} (R : A -> A -> Prop) : Prop :=
  forall x y z, R x y -> R x z -> exists w, R y w /\ R z w.

Lemma strip {A} (R : A -> A -> Prop) : diamond R ->
  forall x y z, R x y -> star R x z -> exists w, star R y w /\ R z w.
Proof.
  intros D x y z Hy Hz; revert y Hy. induction Hz as [x|x x' z Hx' _ IH]; intros y Hy.
  - exists y; split; [apply star_refl|exact Hy].
  - destruct (D _ _ _ Hy Hx') as [w [Hyw Hx'w]].
    destruct (IH _ Hx'w) as [w' [Hww' Hzw']].
    exists w'; split; [eapply star_step; eauto|exact Hzw'].
Qed.

Lemma diamond_star {A} (R : A -> A -> Prop) : diamond R -> diamond (star R).
Proof.
  intros D x y z Hy; revert z. induction Hy as [x|x x' y Hx' _ IH]; intros z Hz.
  - exists z; split; [exact Hz|apply star_refl].
  - destruct (strip R D _ _ _ Hx' Hz) as [w [Hx'w Hzw]].
    destruct (IH _ Hx'w) as [w' [Hyw' Hww']].
    exists w'; split; [exact Hyw'|eapply star_step; eauto].
Qed.

Section Confluence.

Context {Srt : Type} {Sym : spec Srt -> Type} `{FS : Functional Srt Sym}.

Local Notation ι a := (Spec [] a).
Local Notation tm := (Terms.tm Sym).
Local Notation args := (Terms.args Sym).
Local Notation tms := (Terms.tms Sym).
Local Notation vec := (Vectors.vec Sym).

(** ** Réduction parallèle *)

Inductive par : forall {Γ s}, tm Γ s -> tm Γ s -> Prop :=
| par_beta {a b c} (w : Arr a b c) {Γ} (t t' : tm (ι a :: Γ) b) (u u' : tm Γ a) :
    par t t' -> par u u' -> par (App w (Lam w t) u) (vsubst t' (inst1 u'))
| par_var {Γ σ} (x : var Γ σ) (a a' : args Γ (dom σ)) :
    apar a a' -> par (tvar x a) (tvar x a')
| par_sym {Γ σ} (c : Sym σ) (a a' : args Γ (dom σ)) :
    apar a a' -> par (tsym c a) (tsym c a')
with apar : forall {Γ Θ}, args Γ Θ -> args Γ Θ -> Prop :=
| apar_nil {Γ} : apar (@anil _ Sym Γ) anil
| apar_cons {Γ σ Θ} (t t' : tms Γ σ) (a a' : args Γ Θ) :
    par t t' -> apar a a' -> apar (acons t a) (acons t' a').

Scheme par_mut := Induction for par Sort Prop
  with apar_mut := Induction for apar Sort Prop.

Lemma par_refl_mut :
  (forall Γ s (t : tm Γ s), par t t) /\ (forall Γ Θ (a : args Γ Θ), apar a a).
Proof. apply tm_args_ind; intros; constructor; assumption. Qed.

Lemma par_refl {Γ s} (t : tm Γ s) : par t t.
Proof. apply (proj1 par_refl_mut). Qed.

Lemma apar_refl {Γ Θ} (a : args Γ Θ) : apar a a.
Proof. apply (proj2 par_refl_mut). Qed.

(** La réduction en un pas est une réduction parallèle. *)
Lemma red1_par_mut :
  (forall Γ s (t t' : tm Γ s), red1 t t' -> par t t') /\
  (forall Γ Θ (a a' : args Γ Θ), ared1 a a' -> apar a a').
Proof.
  split; [apply (red1_mut (fun Γ s t t' _ => par t t') (fun Γ Θ a a' _ => apar a a'))
         |apply (ared1_mut (fun Γ s t t' _ => par t t') (fun Γ Θ a a' _ => apar a a'))].
  all: intros; try (constructor; auto using par_refl, apar_refl; fail).
  all: apply par_beta; apply par_refl.
Qed.

Lemma red1_par {Γ s} (t t' : tm Γ s) : red1 t t' -> par t t'.
Proof. apply (proj1 red1_par_mut). Qed.

(** ** Réduction en plusieurs pas *)

Definition reds {Γ s} : tm Γ s -> tm Γ s -> Prop := star red1.
Definition areds {Γ Θ} : args Γ Θ -> args Γ Θ -> Prop := star ared1.

Lemma reds_App_l {a b c} (w : Arr a b c) {Γ} (f f' : tm Γ c) (u : tm Γ a) :
  reds f f' -> reds (App w f u) (App w f' u).
Proof.
  apply (star_map red1 red1 (fun f => App w f u)). intros x y H.
  apply (red_sym (σ := Spec [ι c; ι a] b)). constructor. exact H.
Qed.

Lemma reds_App_r {a b c} (w : Arr a b c) {Γ} (f : tm Γ c) (u u' : tm Γ a) :
  reds u u' -> reds (App w f u) (App w f u').
Proof.
  apply (star_map red1 red1 (fun u => App w f u)). intros x y H.
  apply (red_sym (σ := Spec [ι c; ι a] b)). apply ared_tl. constructor. exact H.
Qed.

Lemma reds_Lam {a b c} (w : Arr a b c) {Γ} (t t' : tm (ι a :: Γ) b) :
  reds t t' -> reds (Lam w t) (Lam w t').
Proof.
  apply (star_map red1 red1 (fun t => Lam w t)). intros x y H.
  apply (red_sym (σ := Spec [Spec [ι a] b] c)). constructor. exact H.
Qed.

(** Une réduction parallèle se décompose en pas de réduction. *)
Lemma par_reds_mut :
  (forall Γ s (t t' : tm Γ s), par t t' -> reds t t') /\
  (forall Γ Θ (a a' : args Γ Θ), apar a a' -> areds a a').
Proof.
  split; [apply (par_mut (fun Γ s t t' _ => reds t t') (fun Γ Θ a a' _ => areds a a'))
         |apply (apar_mut (fun Γ s t t' _ => reds t t') (fun Γ Θ a a' _ => areds a a'))].
  all: intros; first
    [ (* β *)
      eapply star_trans; [apply reds_App_l, reds_Lam; eassumption|];
      eapply star_trans; [apply reds_App_r; eassumption|];
      apply star_one, red_beta
    | apply (star_map ared1 red1 (fun a => tvar x a)); [intros; constructor; assumption|assumption]
    | apply (star_map ared1 red1 (fun a => tsym c a)); [intros; constructor; assumption|assumption]
    | apply star_refl
    | eapply star_trans;
      [ apply (star_map red1 ared1 (fun t => acons t a)); [intros; constructor; assumption|eassumption]
      | apply (star_map ared1 ared1 (fun a => acons t' a)); [intros; constructor; assumption|assumption] ] ].
Qed.

Lemma par_reds {Γ s} (t t' : tm Γ s) : par t t' -> reds t t'.
Proof. apply (proj1 par_reds_mut). Qed.

Lemma reds_star_par {Γ s} (t t' : tm Γ s) : reds t t' <-> star par t t'.
Proof.
  split.
  - apply star_mono, red1_par.
  - induction 1; [apply star_refl|]. eapply star_trans; [apply par_reds|]; eassumption.
Qed.

(** ** Renommage *)

Lemma par_ren_mut :
  (forall Γ s (t t' : tm Γ s), par t t' -> forall Δ (ρ : ren Γ Δ), par (ren_tm t ρ) (ren_tm t' ρ)) /\
  (forall Γ Θ (a a' : args Γ Θ), apar a a' -> forall Δ (ρ : ren Γ Δ), apar (ren_args a ρ) (ren_args a' ρ)).
Proof.
  split; [apply (par_mut
                  (fun Γ s t t' _ => forall Δ (ρ : ren Γ Δ), par (ren_tm t ρ) (ren_tm t' ρ))
                  (fun Γ Θ a a' _ => forall Δ (ρ : ren Γ Δ), apar (ren_args a ρ) (ren_args a' ρ)))
         |apply (apar_mut
                  (fun Γ s t t' _ => forall Δ (ρ : ren Γ Δ), par (ren_tm t ρ) (ren_tm t' ρ))
                  (fun Γ Θ a a' _ => forall Δ (ρ : ren Γ Δ), apar (ren_args a ρ) (ren_args a' ρ)))].
  all: cbn; intros.
  all: try (constructor; auto; fail).
  all: rewrite ren_inst1;
    change (par (App w (Lam w (ren_tm t (upr [ι a] ρ))) (ren_tm u ρ))
                (vsubst (ren_tm t' (upr [ι a] ρ)) (inst1 (ren_tm u' ρ))));
    apply par_beta; auto.
Qed.

Lemma par_ren {Γ Δ s} (t t' : tm Γ s) (ρ : ren Γ Δ) : par t t' -> par (ren_tm t ρ) (ren_tm t' ρ).
Proof. intros H. exact (proj1 par_ren_mut _ _ _ _ H _ ρ). Qed.

Lemma par_ren_tms {Γ Δ σ} (u u' : tms Γ σ) (ρ : ren Γ Δ) : par u u' -> par (ren_tms u ρ) (ren_tms u' ρ).
Proof. apply par_ren. Qed.

Lemma apar_aget {Γ Θ σ} (z : var Θ σ) (a a' : args Γ Θ) : apar a a' -> par (aget z a) (aget z a').
Proof.
  intros H; revert σ z; induction H as [Γ|Γ τ Θ t t' a a' Ht Ha IH]; intros σ z; [inversion z|].
  revert σ z. refine (var_inv _ _ _); [exact Ht|].
  intros ρ y. exact (IH ρ y).
Qed.

(** ** Lemme de substitution *)

(** Deux vecteurs reliés « jusqu'à la profondeur m » : chaque composante est
    soit le même η-expansé d'une variable des deux côtés, soit une
    réduction parallèle, la spécification étant alors de profondeur ≤ m. *)
Definition vpar (m : nat) {Γ Δ} (v v' : vec Γ Δ) : Prop :=
  forall σ (x : var Γ σ),
    (exists y, aget x v = eta σ y /\ aget x v' = eta σ y) \/
    (depth σ <= m /\ par (aget x v) (aget x v')).

Lemma vpar_vup m Λ {Γ Δ} (v v' : vec Γ Δ) : vpar m v v' -> vpar m (vup Λ v) (vup Λ v').
Proof.
  intros Hv σ x. unfold vup. vcase x.
  - left. exists (vl Δ z). rewrite !aget_vcat_l, !aget_etas. split; reflexivity.
  - rewrite !aget_vcat_r. unfold vren; rewrite !aget_vmap.
    destruct (Hv σ z) as [[y [E E']]|[Hd Hp]].
    + left. exists (vr Λ y). rewrite E, E'. split; apply eta_ren.
    + right. split; [exact Hd|]. apply par_ren_tms, Hp.
Qed.

Definition Qsub (m : nat) : Prop :=
  (forall Γ s (t t' : tm Γ s), par t t' ->
     forall Δ (v v' : vec Γ Δ), vpar m v v' -> par (vsubst t v) (vsubst t' v')) /\
  (forall Γ Θ (a a' : args Γ Θ), apar a a' ->
     forall Δ (v v' : vec Γ Δ), vpar m v v' -> apar (vsubst_args a v) (vsubst_args a' v')).

Definition Hhapp (m : nat) : Prop :=
  forall σ Δ (u u' : tms Δ σ) (b b' : args Δ (dom σ)),
    depth σ <= m -> par u u' -> apar b b' -> par (happ σ u b) (happ σ u' b').

Lemma Qsub_of_Hhapp m : Hhapp m -> Qsub m.
Proof.
  intros HH.
  split; [apply (par_mut
                  (fun Γ s t t' _ => forall Δ (v v' : vec Γ Δ), vpar m v v' -> par (vsubst t v) (vsubst t' v'))
                  (fun Γ Θ a a' _ => forall Δ (v v' : vec Γ Δ), vpar m v v' -> apar (vsubst_args a v) (vsubst_args a' v')))
         |apply (apar_mut
                  (fun Γ s t t' _ => forall Δ (v v' : vec Γ Δ), vpar m v v' -> par (vsubst t v) (vsubst t' v'))
                  (fun Γ Θ a a' _ => forall Δ (v v' : vec Γ Δ), vpar m v v' -> apar (vsubst_args a v) (vsubst_args a' v')))].
  all: intros; first
    [ (* β *)
      rewrite vsubst_inst1, vsubst_App, vsubst_Lam, vsubst_tms_vup; apply par_beta;
      [ match goal with H : forall _ _ _, _ -> par (vsubst ?t _) _ |- par (vsubst ?t _) _ => apply H end;
        refine (vpar_vup _ [ι _] _ _ _); eassumption
      | auto ]
    | (* variable *)
      match goal with |- par (vsubst (tvar ?x ?a) ?v) (vsubst (tvar ?x ?a') ?v') =>
        change (par (happ _ (aget x v) (vsubst_args a v)) (happ _ (aget x v') (vsubst_args a' v')));
        match goal with Hv : vpar _ v v' |- _ => destruct (Hv _ x) as [[y [E E']]|[Hd Hp]] end;
        [ rewrite E, E', !happ_eta; constructor; auto
        | apply HH; auto ] end
    | (* symbole *)
      rewrite !vsubst_tsym; constructor; auto
    | exact apar_nil
    | rewrite !vsubst_args_acons; constructor; [|auto];
      rewrite !vsubst_tms_vup;
      match goal with H : forall _ _ _, _ -> par (vsubst ?t _) _ |- par (vsubst ?t _) _ => apply H end;
      apply vpar_vup; assumption ].
Qed.

Lemma Hhapp_0 : Hhapp 0.
Proof. intros [Θ k] Δ u u' b b' Hd. rewrite depth_Spec in Hd. lia. Qed.

Lemma Hhapp_S m : Qsub m -> Hhapp (S m).
Proof.
  intros [Q _] [Θ k] Δ u u' b b' Hd Hu Hb. rewrite depth_Spec in Hd.
  rewrite !happ_vsubst. apply Q; [exact Hu|].
  intros τ x. cbn [dom] in x |- *. vcase x.
  - right. rewrite !aget_vcat_l. split.
    + pose proof (depth_var z). lia.
    + apply apar_aget, Hb.
  - left. exists z. rewrite !aget_vcat_r, !aget_vid. split; reflexivity.
Qed.

Lemma Qsub_all m : Qsub m.
Proof. induction m; apply Qsub_of_Hhapp; [apply Hhapp_0|apply Hhapp_S, IHm]. Qed.

(** Vecteurs reliés composante par composante. *)
Definition vpar_all {Γ Δ} (v v' : vec Γ Δ) : Prop :=
  forall σ (x : var Γ σ), par (aget x v) (aget x v').

Lemma vpar_all_vpar {Γ Δ} (v v' : vec Γ Δ) : vpar_all v v' -> vpar (depths Γ) v v'.
Proof. intros H σ x. right. split; [exact (depth_var x)|apply H]. Qed.

Theorem par_subst {Γ Δ s} (t t' : tm Γ s) (v v' : vec Γ Δ) :
  par t t' -> vpar_all v v' -> par (vsubst t v) (vsubst t' v').
Proof.
  intros Ht Hv. apply (proj1 (Qsub_all (depths Γ)) _ _ _ _ Ht), vpar_all_vpar, Hv.
Qed.

Lemma par_inst1 {Γ a s} (t t' : tm (ι a :: Γ) s) (u u' : tm Γ a) :
  par t t' -> par u u' -> par (vsubst t (inst1 u)) (vsubst t' (inst1 u')).
Proof.
  intros Ht Hu. apply par_subst; [exact Ht|].
  refine (var_inv _ _ _); [exact Hu|].
  intros σ y. apply par_refl.
Qed.

(** ** Inversions *)

Definition pbeta {Γ s} (t r : tm Γ s) : Prop :=
  exists a c (w : Arr a s c) (t0 t0' : tm (ι a :: Γ) s) (u0 u0' : tm Γ a),
    t = App w (Lam w t0) u0 /\ par t0 t0' /\ par u0 u0' /\ r = vsubst t0' (inst1 u0').

Definition pinv {Γ s} (t : tm Γ s) : tm Γ s -> Prop :=
  match t in Terms.tm _ Γ0 s0 return Terms.tm Sym Γ0 s0 -> Prop with
  | tvar x a => fun r => exists a', apar a a' /\ r = tvar x a'
  | tsym c a => fun r => (exists a', apar a a' /\ r = tsym c a') \/ pbeta (tsym c a) r
  end.

Lemma par_inv {Γ s} (t r : tm Γ s) : par t r -> pinv t r.
Proof.
  intros H; destruct H; cbn.
  - right. exists a, c, w, t, t', u, u'. repeat split; assumption.
  - exists a'; split; [assumption|reflexivity].
  - left. exists a'; split; [assumption|reflexivity].
Qed.

Definition apinv {Γ Θ} (a : args Γ Θ) : args Γ Θ -> Prop :=
  match a in Terms.args _ Γ0 Θ0 return Terms.args Sym Γ0 Θ0 -> Prop with
  | anil => fun a' => a' = anil
  | acons t a0 => fun a' => exists t' a1, par t t' /\ apar a0 a1 /\ a' = acons t' a1
  end.

Lemma apar_inv {Γ Θ} (a a' : args Γ Θ) : apar a a' -> apinv a a'.
Proof.
  intros H; destruct H; cbn; [reflexivity|].
  exists t', a'. repeat split; assumption.
Qed.

Lemma par_Lam {a b c} (w : Arr a b c) {Γ} (t t' : tm (ι a :: Γ) b) :
  par t t' -> par (Lam w t) (Lam w t').
Proof. intros H. apply (par_sym (σ := Spec [Spec [ι a] b] c)). constructor; [exact H|constructor]. Qed.

Lemma par_App {a b c} (w : Arr a b c) {Γ} (f f' : tm Γ c) (u u' : tm Γ a) :
  par f f' -> par u u' -> par (App w f u) (App w f' u').
Proof. intros Hf Hu. apply (par_sym (σ := Spec [ι c; ι a] b)). constructor; [exact Hf|constructor; [exact Hu|constructor]]. Qed.

Lemma par_Lam_inv {a b c} (w : Arr a b c) {Γ} (t : tm (ι a :: Γ) b) r :
  par (Lam w t) r -> exists t', par t t' /\ r = Lam w t'.
Proof.
  intros H. apply par_inv in H. cbn in H.
  destruct H as [[a' [H ->]]|[a0 [c0 [w' [t0 [t0' [u0 [u0' [E _]]]]]]]]].
  - apply apar_inv in H; cbn in H. destruct H as [t' [a1 [Ht [Ha ->]]]].
    apply apar_inv in Ha; cbn in Ha; subst a1.
    exists t'; split; [exact Ht|reflexivity].
  - unfold Lam, App in E. injection E as E1. discriminate.
Qed.

Lemma lam_not_app {a b c a' b' c'} (w : Arr a b c) (w' : Arr a' b' c') :
  existT Sym _ (s_lam w) <> existT Sym _ (s_app w').
Proof. intros E. discriminate (f_equal (fun p => length (dom (projT1 p))) E). Qed.

Lemma par_sym_inv {Γ σ} (c : Sym σ) (a : args Γ (dom σ)) r :
  (forall a0 b0 c0 (w : Arr a0 b0 c0), existT Sym σ c <> existT Sym _ (s_app w)) ->
  par (tsym c a) r -> exists a', apar a a' /\ r = tsym c a'.
Proof.
  intros Hc H. apply par_inv in H. cbn in H.
  destruct H as [H|[a0 [c0 [w' [t0 [t0' [u0 [u0' [E _]]]]]]]]]; [exact H|].
  exfalso. unfold App in E. injection E as Es Ec _. apply (Hc _ _ _ w'). exact Ec.
Qed.

Section Dec.

Context (Sdec : forall s s' : Srt, {s = s'} + {s <> s'}).
Context (inj_app : forall a b c (w w' : Arr a b c), s_app w = s_app w' -> w = w').
Context (view : forall σ (c : Sym σ), fview σ c).

Lemma Lam_inj {a b c} (w : Arr a b c) {Γ} (t t' : tm (ι a :: Γ) b) : Lam w t = Lam w t' -> t = t'.
Proof using Sdec.
  intros E. unfold Lam in E.
  apply (tsym_inj Sdec (σ := Spec [Spec [ι a] b] c)) in E. destruct E as [_ E].
  exact (f_equal ahd E).
Qed.

Lemma par_App_inv {a b c} (w : Arr a b c) {Γ} (f : tm Γ c) (u : tm Γ a) r :
  par (App w f u) r ->
  (exists f' u', par f f' /\ par u u' /\ r = App w f' u') \/
  (exists t0 t0' u', f = Lam w t0 /\ par t0 t0' /\ par u u' /\ r = vsubst t0' (inst1 u')).
Proof using Sdec inj_app.
  intros H. apply par_inv in H. cbn in H.
  destruct H as [[a' [H ->]]|[a0 [c0 [w' [t0 [t0' [u0 [u0' [E [Ht [Hu ->]]]]]]]]]]].
  - apply apar_inv in H; cbn in H. destruct H as [f' [a1 [Hf [H ->]]]].
    apply apar_inv in H; cbn in H. destruct H as [u' [a2 [Hu [H ->]]]].
    apply apar_inv in H; cbn in H; subst a2.
    left. exists f', u'. repeat split; assumption.
  - unfold App in E. assert (a0 = a /\ c0 = c) as [-> ->] by (injection E; intros; split; congruence).
    apply (tsym_inj Sdec (σ := Spec [ι c; ι a] b)) in E. destruct E as [Ew Eargs].
    apply inj_app in Ew; subst w'.
    cbn [dom] in Eargs.
    pose proof (f_equal ahd Eargs) as Et. pose proof (f_equal (fun x => ahd (atl x)) Eargs) as Eu.
    cbn in Et, Eu. subst.
    right. exists t0, t0', u0'. repeat split; assumption.
Qed.

(** ** La propriété du diamant *)

Lemma par_diamond_mut :
  (forall Γ s (t : tm Γ s) t1 t2, par t t1 -> par t t2 -> exists t3, par t1 t3 /\ par t2 t3) /\
  (forall Γ Θ (a : args Γ Θ) a1 a2, apar a a1 -> apar a a2 -> exists a3, apar a1 a3 /\ apar a2 a3).
Proof using Sdec inj_app view.
  apply tm_args_ind.
  - (* variable *)
    intros Γ σ x a IHa t1 t2 H1 H2. apply par_inv in H1, H2; cbn in H1, H2.
    destruct H1 as [a1 [Ha1 ->]], H2 as [a2 [Ha2 ->]].
    destruct (IHa _ _ Ha1 Ha2) as [a3 [H13 H23]].
    exists (tvar x a3); split; constructor; assumption.
  - (* symbole *)
    intros Γ σ c a IHa t1 t2 H1 H2. revert a IHa H1 H2.
    destruct (view σ c) as [a0 b0 c0 w|a0 b0 c0 w|σ c Hl Hp]; intros a IHa H1 H2.
    + (* lambda : pas de redex de tête *)
      apply par_sym_inv in H1; [|intros; apply lam_not_app].
      apply par_sym_inv in H2; [|intros; apply lam_not_app].
      destruct H1 as [a1 [Ha1 ->]], H2 as [a2 [Ha2 ->]].
      destruct (IHa _ _ Ha1 Ha2) as [a3 [H13 H23]].
      exists (tsym (s_lam w) a3); split; constructor; assumption.
    + (* app *)
      cbn [dom] in a |- *.
      rewrite (args_eta a), (args_eta (atl a)), (args_nil (atl (atl a))) in H1, H2, IHa.
      set (f := ahd a) in *. set (u := ahd (atl a)) in *. clearbody f u. clear a.
      change (par (App w f u) t1) in H1. change (par (App w f u) t2) in H2.
      (* hypothèses de récurrence sur les deux arguments *)
      assert (IHf : forall f1 f2, par f f1 -> par f f2 -> exists f3, par f1 f3 /\ par f2 f3).
      { intros f1 f2 Hf1 Hf2.
        destruct (IHa (acons f1 (acons u anil)) (acons f2 (acons u anil))) as [a3 [H13 H23]].
        - constructor; [exact Hf1|constructor; [apply par_refl|constructor]].
        - constructor; [exact Hf2|constructor; [apply par_refl|constructor]].
        - apply apar_inv in H13; cbn in H13. destruct H13 as [f3 [a4 [Hf13 [_ ->]]]].
          apply apar_inv in H23; cbn in H23. destruct H23 as [f3' [a5 [Hf23 [_ E]]]].
          pose proof (f_equal ahd E) as Ef; cbn in Ef. subst f3'.
          exists f3; split; assumption. }
      assert (IHu : forall u1 u2, par u u1 -> par u u2 -> exists u3, par u1 u3 /\ par u2 u3).
      { intros u1 u2 Hu1 Hu2.
        destruct (IHa (acons f (acons u1 anil)) (acons f (acons u2 anil))) as [a3 [H13 H23]].
        - constructor; [apply par_refl|constructor; [exact Hu1|constructor]].
        - constructor; [apply par_refl|constructor; [exact Hu2|constructor]].
        - apply apar_inv in H13; cbn in H13. destruct H13 as [f3 [a4 [_ [H13 ->]]]].
          apply apar_inv in H13; cbn in H13. destruct H13 as [u3 [a6 [Hu13 [_ ->]]]].
          apply apar_inv in H23; cbn in H23. destruct H23 as [f3' [a5 [_ [H23 E]]]].
          pose proof (f_equal atl E) as Ea; cbn in Ea. subst a5.
          apply apar_inv in H23; cbn in H23. destruct H23 as [u3' [a7 [Hu23 [_ E']]]].
          pose proof (f_equal ahd E') as Eu; cbn in Eu. subst u3'.
          exists u3; split; assumption. }
      (* hypothèse de récurrence sur le corps d'une abstraction en tête *)
      assert (IHb : forall t0, f = Lam w t0 ->
                 forall x1 x2, par t0 x1 -> par t0 x2 -> exists x3, par x1 x3 /\ par x2 x3).
      { intros t0 -> x1 x2 Hx1 Hx2.
        destruct (IHf (Lam w x1) (Lam w x2)) as [f3 [H13 H23]]; [apply par_Lam; assumption..|].
        apply par_Lam_inv in H13. destruct H13 as [x3 [Hx13 ->]].
        apply par_Lam_inv in H23. destruct H23 as [x3' [Hx23 E]].
        apply Lam_inj in E. subst x3'. exists x3; split; assumption. }
      apply par_App_inv in H1, H2.
      destruct H1 as [[f1 [u1 [Hf1 [Hu1 ->]]]]|[t0 [t1' [u1 [Ef [Ht1 [Hu1 ->]]]]]]];
      destruct H2 as [[f2 [u2 [Hf2 [Hu2 ->]]]]|[t0' [t2' [u2 [Ef' [Ht2 [Hu2 ->]]]]]]].
      * (* congruence / congruence *)
        destruct (IHf _ _ Hf1 Hf2) as [f3 [H13 H23]]. destruct (IHu _ _ Hu1 Hu2) as [u3 [K13 K23]].
        exists (App w f3 u3); split; apply par_App; assumption.
      * (* congruence / β *)
        subst f. apply par_Lam_inv in Hf1. destruct Hf1 as [t1' [Ht1 ->]].
        destruct (IHb t0' eq_refl _ _ Ht1 Ht2) as [t3 [H13 H23]].
        destruct (IHu _ _ Hu1 Hu2) as [u3 [K13 K23]].
        exists (vsubst t3 (inst1 u3)); split; [apply par_beta|apply par_inst1]; assumption.
      * (* β / congruence *)
        subst f. apply par_Lam_inv in Hf2. destruct Hf2 as [t2' [Ht2 ->]].
        destruct (IHb t0 eq_refl _ _ Ht1 Ht2) as [t3 [H13 H23]].
        destruct (IHu _ _ Hu1 Hu2) as [u3 [K13 K23]].
        exists (vsubst t3 (inst1 u3)); split; [apply par_inst1|apply par_beta]; assumption.
      * (* β / β *)
        subst f. apply Lam_inj in Ef'. subst t0'.
        destruct (IHb t0 eq_refl _ _ Ht1 Ht2) as [t3 [H13 H23]].
        destruct (IHu _ _ Hu1 Hu2) as [u3 [K13 K23]].
        exists (vsubst t3 (inst1 u3)); split; apply par_inst1; assumption.
    + (* autre symbole *)
      apply par_sym_inv in H1; [|exact Hp]. apply par_sym_inv in H2; [|exact Hp].
      destruct H1 as [a1 [Ha1 ->]], H2 as [a2 [Ha2 ->]].
      destruct (IHa _ _ Ha1 Ha2) as [a3 [H13 H23]].
      exists (tsym c a3); split; constructor; assumption.
  - (* arguments vides *)
    intros Γ a1 a2 H1 H2. apply apar_inv in H1, H2; cbn in H1, H2; subst.
    exists anil; split; constructor.
  - (* arguments *)
    intros Γ σ Θ t IHt a IHa a1 a2 H1 H2. apply apar_inv in H1, H2; cbn in H1, H2.
    destruct H1 as [t1 [b1 [Ht1 [Hb1 ->]]]], H2 as [t2 [b2 [Ht2 [Hb2 ->]]]].
    destruct (IHt _ _ Ht1 Ht2) as [t3 [H13 H23]]. destruct (IHa _ _ Hb1 Hb2) as [b3 [K13 K23]].
    exists (acons t3 b3); split; constructor; assumption.
Qed.

Theorem par_diamond {Γ s} : diamond (@par Γ s).
Proof using Sdec inj_app view.
  intros t t1 t2. apply (proj1 par_diamond_mut).
Qed.

(** ** Confluence *)

Theorem confluence {Γ s} (t t1 t2 : tm Γ s) :
  reds t t1 -> reds t t2 -> exists t3, reds t1 t3 /\ reds t2 t3.
Proof using Sdec inj_app view.
  rewrite !reds_star_par. intros H1 H2.
  destruct (diamond_star _ par_diamond _ _ _ H1 H2) as [t3 [H13 H23]].
  exists t3. rewrite !reds_star_par. split; assumption.
Qed.

(** ** Conséquences : Church–Rosser et unicité des formes normales *)

(** La conversion engendrée par β : clôture réflexive, symétrique et
    transitive de la réduction en un pas. *)
Inductive bconv {Γ s} : tm Γ s -> tm Γ s -> Prop :=
| bc_refl t : bconv t t
| bc_fwd t u v : red1 t u -> bconv u v -> bconv t v
| bc_bwd t u v : red1 u t -> bconv u v -> bconv t v.

Lemma bconv_trans {Γ s} (t u v : tm Γ s) : bconv t u -> bconv u v -> bconv t v.
Proof.
  induction 1; intros; [assumption|eapply bc_fwd; eauto|eapply bc_bwd; eauto].
Qed.

Lemma bconv_sym {Γ s} (t u : tm Γ s) : bconv t u -> bconv u t.
Proof.
  induction 1 as [t|t u v H _ IH|t u v H _ IH]; [constructor| |].
  - eapply bconv_trans; [exact IH|]. eapply bc_bwd; [exact H|constructor].
  - eapply bconv_trans; [exact IH|]. eapply bc_fwd; [exact H|constructor].
Qed.

Lemma reds_bconv {Γ s} (t u : tm Γ s) : reds t u -> bconv t u.
Proof. induction 1; [constructor|eapply bc_fwd; eauto]. Qed.

Theorem church_rosser {Γ s} (t u : tm Γ s) :
  bconv t u <-> exists v, reds t v /\ reds u v.
Proof using Sdec inj_app view.
  split.
  - induction 1 as [t|t u v H _ [w [Hu Hv]]|t u v H _ [w [Hu Hv]]].
    + exists t; split; apply star_refl.
    + exists w; split; [eapply star_step; eauto|exact Hv].
    + destruct (confluence u t w (star_one _ _ _ H) Hu) as [z [Htz Hwz]].
      exists z; split; [exact Htz|eapply star_trans; eauto].
  - intros [v [Hu Hv]]. eapply bconv_trans; [apply reds_bconv, Hu|].
    apply bconv_sym, reds_bconv, Hv.
Qed.

Definition normal {Γ s} (t : tm Γ s) : Prop := forall t', ~ red1 t t'.

Lemma reds_normal {Γ s} (t t' : tm Γ s) : normal t -> reds t t' -> t' = t.
Proof. intros Hn H; destruct H as [|x y z Hxy _]; [reflexivity|exfalso; eapply Hn; eauto]. Qed.

(** Deux formes normales convertibles sont égales. *)
Theorem normal_unique {Γ s} (t u : tm Γ s) : bconv t u -> normal t -> normal u -> t = u.
Proof using Sdec inj_app view.
  intros H Ht Hu. apply church_rosser in H. destruct H as [v [Htv Huv]].
  pose proof (reds_normal _ _ Ht Htv). pose proof (reds_normal _ _ Hu Huv). congruence.
Qed.

End Dec.

End Confluence.
