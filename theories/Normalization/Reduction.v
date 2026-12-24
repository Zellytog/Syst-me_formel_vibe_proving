(** * La β-réduction en un pas et la normalisation forte

    Dans un système fonctionnel ([Functional]), la β-réduction est la
    clôture par congruence (y compris sous les lieurs du métalangage, dans
    les corps des arguments) de la règle

        app_w(lambda_w(t), u) → t[u/x]

    pour un même témoin w de [Arr]. Les symboles autres que lambda et app,
    connecteurs et quantificateurs compris, n'ont pas de règle : ce sont des
    constantes. Il n'y a pas de redex au niveau du métalangage, la
    substitution étant héréditaire.

    Ce fichier définit la réduction ([red1], [ared1]), la normalisation
    forte ([SN]), et établit la stabilité de la réduction par renommage et
    par substitution « du premier ordre » (qui n'envoie sur des termes
    quelconques que des variables sans argument), ainsi que les lemmes
    d'inversion utilisés par la méthode des candidats. *)

From Stdlib Require Import List Eqdep_dec.
Import ListNotations.
From SF.Syntax Require Import Spec Terms Renaming Traversal Eta Composition Vectors.
From SF.Logic Require Import Judgment.
From SF.Functional Require Import Arrow.

Set Default Proof Using "Type".

Section Reduction.

Context {Srt : Type} {Sym : spec Srt -> Type} `{FS : Functional Srt Sym}.

Local Notation ι a := (Spec [] a).
Local Notation tm := (Terms.tm Sym).
Local Notation args := (Terms.args Sym).
Local Notation tms := (Terms.tms Sym).
Local Notation vec := (Vectors.vec Sym).

(** ** La réduction en un pas *)

Inductive red1 : forall {Γ s}, tm Γ s -> tm Γ s -> Prop :=
| red_beta {a b c} (w : Arr a b c) {Γ} (t : tm (ι a :: Γ) b) (u : tm Γ a) :
    red1 (App w (Lam w t) u) (vsubst t (inst1 u))
| red_var {Γ σ} (x : var Γ σ) (a a' : args Γ (dom σ)) :
    ared1 a a' -> red1 (tvar x a) (tvar x a')
| red_sym {Γ σ} (c : Sym σ) (a a' : args Γ (dom σ)) :
    ared1 a a' -> red1 (tsym c a) (tsym c a')
with ared1 : forall {Γ Θ}, args Γ Θ -> args Γ Θ -> Prop :=
| ared_hd {Γ σ Θ} (t t' : tms Γ σ) (a : args Γ Θ) :
    red1 t t' -> ared1 (acons t a) (acons t' a)
| ared_tl {Γ σ Θ} (t : tms Γ σ) (a a' : args Γ Θ) :
    ared1 a a' -> ared1 (acons t a) (acons t a').

Scheme red1_mut := Induction for red1 Sort Prop
  with ared1_mut := Induction for ared1 Sort Prop.

(** Normalisation forte : tout chemin de réduction est fini. *)
Inductive SN {Γ s} (t : tm Γ s) : Prop :=
| SN_intro : (forall t', red1 t t' -> SN t') -> SN t.

Lemma SN_red {Γ s} (t t' : tm Γ s) : SN t -> red1 t t' -> SN t'.
Proof. intros [H] Ht. exact (H t' Ht). Qed.

(** ** Stabilité par renommage *)

Lemma ren_upr_nil {Γ Δ s} (t : tm Γ s) (ρ : ren Γ Δ) : ren_tm t (upr [] ρ) = ren_tm t ρ.
Proof. apply ren_ext; intros σ x; reflexivity. Qed.

(** Le contractum commute aux renommages. *)
Lemma ren_inst1 {Γ Δ a s} (t : tm (ι a :: Γ) s) (u : tm Γ a) (ρ : ren Γ Δ) :
  ren_tm (vsubst t (inst1 u)) ρ = vsubst (ren_tm t (upr [ι a] ρ)) (inst1 (ren_tm u ρ)).
Proof.
  rewrite ren_vsubst, vsubst_ren. f_equal. apply vec_ext; intros σ x.
  unfold vget, vren. rewrite aget_vmap, aget_vpre. revert σ x.
  refine (var_inv _ _ _); cbn.
  - unfold ren_tms. apply ren_upr_nil.
  - intros σ y. rewrite !aget_vid. exact (eta_ren σ ρ y).
Qed.

Lemma red1_ren_mut :
  (forall Γ s (t t' : tm Γ s), red1 t t' -> forall Δ (ρ : ren Γ Δ), red1 (ren_tm t ρ) (ren_tm t' ρ)) /\
  (forall Γ Θ (a a' : args Γ Θ), ared1 a a' -> forall Δ (ρ : ren Γ Δ), ared1 (ren_args a ρ) (ren_args a' ρ)).
Proof.
  split; [apply (red1_mut
                  (fun Γ s t t' _ => forall Δ (ρ : ren Γ Δ), red1 (ren_tm t ρ) (ren_tm t' ρ))
                  (fun Γ Θ a a' _ => forall Δ (ρ : ren Γ Δ), ared1 (ren_args a ρ) (ren_args a' ρ)))
         |apply (ared1_mut
                  (fun Γ s t t' _ => forall Δ (ρ : ren Γ Δ), red1 (ren_tm t ρ) (ren_tm t' ρ))
                  (fun Γ Θ a a' _ => forall Δ (ρ : ren Γ Δ), ared1 (ren_args a ρ) (ren_args a' ρ)))].
  all: cbn; intros.
  all: try (constructor; auto; fail).
  all: try (rewrite ren_inst1; cbn;
            change (red1 (App w (Lam w (ren_tm t (upr [ι a] ρ))) (ren_tm u ρ))
                         (vsubst (ren_tm t (upr [ι a] ρ)) (inst1 (ren_tm u ρ))));
            apply red_beta).
Qed.

Lemma red1_ren {Γ Δ s} (t t' : tm Γ s) (ρ : ren Γ Δ) : red1 t t' -> red1 (ren_tm t ρ) (ren_tm t' ρ).
Proof. intros H. exact (proj1 red1_ren_mut _ _ _ _ H _ ρ). Qed.

Lemma ared1_ren {Γ Δ Θ} (a a' : args Γ Θ) (ρ : ren Γ Δ) : ared1 a a' -> ared1 (ren_args a ρ) (ren_args a' ρ).
Proof. intros H. exact (proj2 red1_ren_mut _ _ _ _ H _ ρ). Qed.

(** ** Stabilité par substitution du premier ordre

    Une substitution est **du premier ordre** si elle envoie toute variable
    qui prend des arguments sur (l'η-expansé d') une variable. Seules les
    variables sans argument peuvent recevoir des termes quelconques. C'est le
    cas du contractum t[u/x] (x : ι a) et des renommages. Une telle
    substitution ne déclenche aucune application héréditaire : une étape de
    réduction reste exactement une étape. *)

Definition fo {Γ Δ} (v : vec Γ Δ) : Prop :=
  forall σ (x : var Γ σ), (exists y, aget x v = eta σ y) \/ dom σ = [].

Lemma fo_vup Λ {Γ Δ} (v : vec Γ Δ) : fo v -> fo (vup Λ v).
Proof.
  intros Hv σ x. unfold vup. vcase x.
  - left. exists (vl Δ z). rewrite aget_vcat_l, aget_etas. reflexivity.
  - rewrite aget_vcat_r. unfold vren; rewrite aget_vmap.
    destruct (Hv σ z) as [[y E]|E]; [left|right; exact E].
    exists (vr Λ y). rewrite E. apply eta_ren.
Qed.

Lemma fo_inst1 {Γ a} (u : tm Γ a) : fo (inst1 u).
Proof.
  revert a u. intros a u. refine (var_inv _ _ _).
  - right; reflexivity.
  - intros σ y. left. exists y. cbn. apply aget_vid.
Qed.

Lemma ared1_cons {Γ Θ} (a a' : args Γ Θ) : ared1 a a' -> Θ <> [].
Proof. intros H; destruct H; discriminate. Qed.

(** Substituer dans un terme affaibli par [inst1] le laisse inchangé. *)
Lemma vsubst_tms_wk_inst1 {Γ a σ} (t : tms Γ σ) (w : tm Γ a) :
  vsubst_tms (ren_tms t (wk [ι a])) (inst1 w) = t.
Proof.
  unfold vsubst_tms. rewrite subst_tms_ren. rewrite <- (subst_tms_id t) at 2.
  apply subst_tms_ext; intros ρ y. unfold rs_comp, vget, wk, ids. cbn. apply aget_vid.
Qed.

(** Le contractum commute aux substitutions. *)
Lemma vsubst_inst1 {Γ Δ a s} (t : tm (ι a :: Γ) s) (u : tm Γ a) (v : vec Γ Δ) :
  vsubst (vsubst t (inst1 u)) v = vsubst (vsubst t (vup [ι a] v)) (inst1 (vsubst u v)).
Proof.
  rewrite !vsubst_vsubst. f_equal. apply vec_ext; intros σ x; unfold vget.
  rewrite !aget_vcomp. revert σ x. refine (var_inv _ _ _).
  - cbn [aget inst1]. rewrite vsubst_tms_nil.
    unfold vup. change (vsubst u v = vsubst_tms (aget (vl Γ vz) (vcat [ι a] (etas [ι a] (fun ρ z => vl Δ z)) (vren v (wk [ι a])))) (inst1 (vsubst u v))).
    rewrite aget_vcat_l, aget_etas, vsubst_eta. reflexivity.
  - intros σ y. cbn [aget inst1]. unfold inst1 at 1. cbn [atl].
    rewrite aget_vid, vsubst_eta. unfold vup. cbn [vcat atl].
    unfold vren; rewrite aget_vmap. symmetry. apply vsubst_tms_wk_inst1.
Qed.

Lemma red1_subst_mut :
  (forall Γ s (t t' : tm Γ s), red1 t t' ->
     forall Δ (v : vec Γ Δ), fo v -> red1 (vsubst t v) (vsubst t' v)) /\
  (forall Γ Θ (a a' : args Γ Θ), ared1 a a' ->
     forall Δ (v : vec Γ Δ), fo v -> ared1 (vsubst_args a v) (vsubst_args a' v)).
Proof.
  split; [apply (red1_mut
                  (fun Γ s t t' _ => forall Δ (v : vec Γ Δ), fo v -> red1 (vsubst t v) (vsubst t' v))
                  (fun Γ Θ a a' _ => forall Δ (v : vec Γ Δ), fo v -> ared1 (vsubst_args a v) (vsubst_args a' v)))
         |apply (ared1_mut
                  (fun Γ s t t' _ => forall Δ (v : vec Γ Δ), fo v -> red1 (vsubst t v) (vsubst t' v))
                  (fun Γ Θ a a' _ => forall Δ (v : vec Γ Δ), fo v -> ared1 (vsubst_args a v) (vsubst_args a' v)))].
  all: intros; first
    [ (* β *)
      rewrite vsubst_inst1, vsubst_App, vsubst_Lam, vsubst_tms_vup; apply red_beta
    | (* variable *)
      match goal with Hv : fo ?v |- red1 (vsubst (tvar ?x ?a) ?v) (vsubst (tvar ?x ?a') ?v) =>
        destruct (Hv _ x) as [[y E]|E];
        [change (red1 (happ _ (aget x v) (vsubst_args a v)) (happ _ (aget x v) (vsubst_args a' v)));
         rewrite E, !happ_eta; apply red_var; auto
        |exfalso; eapply ared1_cons; eauto] end
    | (* symbole *)
      rewrite !vsubst_tsym; apply red_sym; auto
    | (* arguments *)
      rewrite !vsubst_args_acons; constructor; auto;
      rewrite !vsubst_tms_vup; match goal with H : forall Δ v, fo v -> red1 _ _ |- _ => apply H end;
      apply fo_vup; assumption ].
Qed.

Lemma red1_subst {Γ Δ s} (t t' : tm Γ s) (v : vec Γ Δ) :
  fo v -> red1 t t' -> red1 (vsubst t v) (vsubst t' v).
Proof. intros Hv H. exact (proj1 red1_subst_mut _ _ _ _ H _ v Hv). Qed.

(** Le cas du contractum : t → t' entraîne t[u/x] → t'[u/x]. *)
Lemma red1_inst1 {Γ a s} (t t' : tm (ι a :: Γ) s) (u : tm Γ a) :
  red1 t t' -> red1 (vsubst t (inst1 u)) (vsubst t' (inst1 u)).
Proof. apply red1_subst, fo_inst1. Qed.

(** ** Inversions

    Pour inverser la réduction, il faut savoir reconnaître les symboles
    lambda et app, et comparer des symboles de spécifications a priori
    différentes. On suppose donc :
    - l'égalité décidable des sortes ([Sdec]), d'où l'unicité des preuves
      d'égalité entre spécifications (sans axiome, [Eqdep_dec]) ;
    - l'injectivité de [s_lam] et [s_app] en leur témoin ;
    - une **vue** des symboles ([fview]) : tout symbole est un lambda, un
      app, ou un « autre » symbole, avec la preuve qu'il n'est ni l'un ni
      l'autre. *)

Inductive fview : forall σ, Sym σ -> Type :=
| fv_lam {a b c} (w : Arr a b c) : fview _ (s_lam w)
| fv_app {a b c} (w : Arr a b c) : fview _ (s_app w)
| fv_oth {σ} (c : Sym σ) :
    (forall a b c' (w : Arr a b c'), existT Sym σ c <> existT Sym _ (s_lam w)) ->
    (forall a b c' (w : Arr a b c'), existT Sym σ c <> existT Sym _ (s_app w)) ->
    fview σ c.

(** Forme des réduits, par « small inversion » : un prédicat calculé sur le
    terme de départ, sans équation entre termes à inverser. *)
Definition beta_shape {Γ s} (t r : tm Γ s) : Prop :=
  exists a c (w : Arr a s c) (t0 : tm (ι a :: Γ) s) (u0 : tm Γ a),
    t = App w (Lam w t0) u0 /\ r = vsubst t0 (inst1 u0).

Definition inv1 {Γ s} (t : tm Γ s) : tm Γ s -> Prop :=
  match t in Terms.tm _ Γ0 s0 return Terms.tm Sym Γ0 s0 -> Prop with
  | tvar x a => fun r => exists a', ared1 a a' /\ r = tvar x a'
  | tsym c a => fun r => (exists a', ared1 a a' /\ r = tsym c a') \/ beta_shape (tsym c a) r
  end.

Lemma red1_inv {Γ s} (t r : tm Γ s) : red1 t r -> inv1 t r.
Proof.
  intros H; destruct H; cbn.
  - right. exists a, c, w, t, u. split; reflexivity.
  - exists a'; split; [assumption|reflexivity].
  - left. exists a'; split; [assumption|reflexivity].
Qed.

Definition ainv1 {Γ Θ} (a : args Γ Θ) : args Γ Θ -> Prop :=
  match a in Terms.args _ Γ0 Θ0 return Terms.args Sym Γ0 Θ0 -> Prop with
  | anil => fun _ => False
  | acons t a0 => fun a' => (exists t', red1 t t' /\ a' = acons t' a0) \/
                            (exists a1, ared1 a0 a1 /\ a' = acons t a1)
  end.

Lemma ared1_inv {Γ Θ} (a a' : args Γ Θ) : ared1 a a' -> ainv1 a a'.
Proof.
  intros H; destruct H; cbn.
  - left; exists t'; split; [assumption|reflexivity].
  - right; exists a'; split; [assumption|reflexivity].
Qed.

Section Dec.

Context (Sdec : forall s s' : Srt, {s = s'} + {s <> s'}).

Lemma spec_dec : forall σ τ : spec Srt, {σ = τ} + {σ <> τ}.
Proof using Sdec.
  refine (fix go (σ τ : spec Srt) {struct σ} : {σ = τ} + {σ <> τ} := _).
  destruct σ as [Θ b], τ as [Θ' b'].
  destruct (Sdec b b') as [<-|nb]; [|right; congruence].
  assert (L : {Θ = Θ'} + {Θ <> Θ'}).
  { revert Θ'. induction Θ as [|σ Θ IH]; intros [|σ' Θ'];
      [left; reflexivity|right; discriminate|right; discriminate|].
    destruct (go σ σ') as [<-|ns]; [|right; congruence].
    destruct (IH Θ') as [<-|nt]; [left; reflexivity|right; congruence]. }
  destruct L as [<-|nl]; [left; reflexivity|right; congruence].
Defined.

Definition ctx_dec : forall Γ Δ : ctx Srt, {Γ = Δ} + {Γ <> Δ} := list_eq_dec spec_dec.

(** Retirer les paires dépendantes d'une égalité, indice par indice. *)
Ltac inj_ex H :=
  repeat first [ apply (inj_pair2_eq_dec _ ctx_dec) in H
               | apply (inj_pair2_eq_dec _ spec_dec) in H
               | apply (inj_pair2_eq_dec _ Sdec) in H ].

(** Égalité de deux symboles appliqués : même spécification, même symbole,
    mêmes arguments. *)
Lemma tsym_inj {Γ σ} (c c' : Sym σ) (a a' : args Γ (dom σ)) :
  tsym c a = tsym c' a' -> c = c' /\ a = a'.
Proof using Sdec.
  intros E. injection E as E1 E2.
  inj_ex E1. inj_ex E2. split; assumption.
Qed.

Context (inj_lam : forall a b c (w w' : Arr a b c), s_lam w = s_lam w' -> w = w').
Context (inj_app : forall a b c (w w' : Arr a b c), s_app w = s_app w' -> w = w').

(** Les réduits d'une application. *)
Lemma red1_App_inv {a b c} (w : Arr a b c) {Γ} (t : tm Γ c) (u : tm Γ a) r :
  red1 (App w t u) r ->
  (exists t', red1 t t' /\ r = App w t' u) \/
  (exists u', red1 u u' /\ r = App w t u') \/
  (exists t0, t = Lam w t0 /\ r = vsubst t0 (inst1 u)).
Proof using Sdec inj_app.
  intros H. apply red1_inv in H. cbn in H. destruct H as [[a' [H ->]]|[a0 [c0 [w' [t0 [u0 [E ->]]]]]]].
  - apply ared1_inv in H; cbn in H. destruct H as [[t' [Ht ->]]|[a1 [H ->]]].
    + left. exists t'; split; [exact Ht|reflexivity].
    + apply ared1_inv in H; cbn in H. destruct H as [[u' [Hu ->]]|[a2 [H _]]].
      * right; left. exists u'; split; [exact Hu|reflexivity].
      * apply ared1_inv in H; destruct H.
  - unfold App in E. assert (a0 = a /\ c0 = c) as [-> ->] by (injection E; intros; split; congruence).
    apply (tsym_inj (σ := Spec [ι c; ι a] b)) in E. destruct E as [Ew Eargs].
    apply inj_app in Ew; subst w'.
    cbn [dom] in Eargs.
    pose proof (f_equal ahd Eargs) as Et. pose proof (f_equal (fun x => ahd (atl x)) Eargs) as Eu.
    cbn in Et, Eu. subst.
    right; right. exists t0; split; reflexivity.
Qed.

(** Les réduits d'une abstraction. *)
Lemma red1_Lam_inv {a b c} (w : Arr a b c) {Γ} (t : tm (ι a :: Γ) b) r :
  red1 (Lam w t) r -> exists t', red1 t t' /\ r = Lam w t'.
Proof.
  intros H. apply red1_inv in H. cbn in H. destruct H as [[a' [H ->]]|[a0 [c0 [w' [t0 [u0 [E _]]]]]]].
  - apply ared1_inv in H; cbn in H. destruct H as [[t' [Ht ->]]|[a1 [H _]]].
    + exists t'; split; [exact Ht|reflexivity].
    + apply ared1_inv in H; destruct H.
  - unfold Lam, App in E. injection E as E1. discriminate.
Qed.

(** Les réduits d'une variable appliquée. *)
Lemma red1_var_inv {Γ σ} (x : var Γ σ) (a : args Γ (dom σ)) r :
  red1 (tvar x a) r -> exists a', ared1 a a' /\ r = tvar x a'.
Proof. intros H. exact (red1_inv _ _ H). Qed.

(** Les réduits d'un symbole qui n'est pas un app. *)
Lemma red1_sym_inv {Γ σ} (c : Sym σ) (a : args Γ (dom σ)) r :
  (forall a0 b0 c0 (w : Arr a0 b0 c0), existT Sym σ c <> existT Sym _ (s_app w)) ->
  red1 (tsym c a) r -> exists a', ared1 a a' /\ r = tsym c a'.
Proof.
  intros Hc H. apply red1_inv in H. cbn in H. destruct H as [H|[a0 [c0 [w' [t0 [u0 [E _]]]]]]].
  - exact H.
  - exfalso. unfold App in E. injection E as Es Ec _. apply (Hc _ _ _ w'). exact Ec.
Qed.

(** ** Réflexion de la réduction par renommage

    Un réduit d'un terme renommé est le renommé d'un réduit. D'où la
    stabilité de SN par renommage, nécessaire aux candidats « de Kripke ». *)

Definition tm_spec {Γ s} (t : tm Γ s) : option (spec Srt) :=
  match t with tvar _ _ => None | @tsym _ _ _ σ _ _ => Some σ end.

Lemma ren_Lam_inv {a b c} (w : Arr a b c) {Γ Δ} (t : tm Γ c) (ρ : ren Γ Δ) (t0 : tm (ι a :: Δ) b) :
  ren_tm t ρ = Lam w t0 -> exists b0, t = Lam w b0 /\ t0 = ren_tm b0 (upr [ι a] ρ).
Proof using Sdec inj_lam.
  destruct t as [Γ0 σ0 x a0|Γ0 [Θ0 k] c0 a0]; cbn; intros E; [discriminate|].
  pose proof (f_equal tm_spec E) as Es; cbn in Es; injection Es as EΘ; subst Θ0.
  apply (tsym_inj (σ := Spec [Spec [ι a] b] k)) in E. destruct E as [-> E].
  rewrite (args_eta a0), (args_nil (atl a0)) in E |- *. simpl in E.
  pose proof (f_equal ahd E) as E1; simpl in E1.
  exists (ahd a0). split; [reflexivity|symmetry; exact E1].
Qed.

Lemma red1_ren_refl_mut :
  (forall Γ s (t : tm Γ s) Δ (ρ : ren Γ Δ) r,
      red1 (ren_tm t ρ) r -> exists t', red1 t t' /\ r = ren_tm t' ρ) /\
  (forall Γ Θ (a : args Γ Θ) Δ (ρ : ren Γ Δ) a'',
      ared1 (ren_args a ρ) a'' -> exists a', ared1 a a' /\ a'' = ren_args a' ρ).
Proof using Sdec inj_lam inj_app.
  apply tm_args_ind.
  - intros Γ σ x a IHa Δ ρ r H. simpl in H. apply red1_var_inv in H as [a'' [Ha ->]].
    destruct (IHa _ _ _ Ha) as [a' [H' ->]].
    exists (tvar x a'); split; [constructor; exact H'|reflexivity].
  - intros Γ [Θ k] c a IHa Δ ρ r H. simpl in H. apply red1_inv in H; simpl in H.
    destruct H as [[a'' [Ha ->]]|[a0 [c0 [w [t0 [u0 [E ->]]]]]]].
    + destruct (IHa _ _ _ Ha) as [a' [H' ->]].
      exists (tsym c a'); split; [constructor; exact H'|reflexivity].
    + unfold App in E. pose proof (f_equal tm_spec E) as Es; cbn in Es; injection Es as EΘ; subst Θ.
      apply (tsym_inj (σ := Spec [ι c0; ι a0] k)) in E. destruct E as [-> E].
      rewrite (args_eta a), (args_eta (atl a)), (args_nil (atl (atl a))) in E |- *. simpl in E.
      pose proof (f_equal ahd E) as E1. pose proof (f_equal (fun x => ahd (atl x)) E) as E2.
      simpl in E1, E2.
      assert (E1' : ren_tm (ahd a : tm Γ c0) ρ = Lam w t0) by (rewrite <- E1; apply ren_ext; intros; reflexivity).
      assert (E2' : ren_tm (ahd (atl a) : tm Γ a0) ρ = u0) by (rewrite <- E2; apply ren_ext; intros; reflexivity).
      clear E1 E2.
      apply ren_Lam_inv in E1'. destruct E1' as [b0 [Eb ->]]. subst u0.
      set (a2 := ahd (atl a)) in *.
      rewrite Eb.
      exists (vsubst b0 (inst1 a2)). split.
      * change (red1 (App w (Lam w b0) a2) (vsubst b0 (inst1 a2))). apply red_beta.
      * rewrite ren_inst1. reflexivity.
  - intros Γ Δ ρ a'' H. apply ared1_inv in H. destruct H.
  - intros Γ σ Θ t IHt a IHa Δ ρ a'' H. simpl in H. apply ared1_inv in H; simpl in H.
    destruct H as [[t'' [Ht ->]]|[a1 [Ha ->]]].
    + destruct (IHt _ _ _ Ht) as [t' [H' ->]].
      exists (acons t' a); split; [constructor; exact H'|reflexivity].
    + destruct (IHa _ _ _ Ha) as [a' [H' ->]].
      exists (acons t a'); split; [constructor; exact H'|reflexivity].
Qed.

Lemma red1_ren_refl {Γ Δ s} (t : tm Γ s) (ρ : ren Γ Δ) r :
  red1 (ren_tm t ρ) r -> exists t', red1 t t' /\ r = ren_tm t' ρ.
Proof using Sdec inj_lam inj_app. apply (proj1 red1_ren_refl_mut). Qed.

Lemma SN_ren {Γ Δ s} (t : tm Γ s) (ρ : ren Γ Δ) : SN t -> SN (ren_tm t ρ).
Proof using Sdec inj_lam inj_app.
  induction 1 as [t _ IH]. constructor. intros r Hr.
  destruct (red1_ren_refl t ρ r Hr) as [t' [Ht ->]]. apply IH, Ht.
Qed.

End Dec.

End Reduction.
