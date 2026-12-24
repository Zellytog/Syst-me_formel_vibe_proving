(** * Normalisation forte de la β-réduction

    **Théorème** ([strong_normalization]). Dans tout système fonctionnel
    gradué dont la β-réduction est la seule réduction, tout terme est
    fortement normalisant, sous les hypothèses suivantes :
    - égalité décidable des sortes ([Sdec]) ;
    - injectivité de [s_lam] et [s_app] en leur témoin ;
    - une vue des symboles ([view]) qui reconnaît lambda et app ;
    - un rang sur les sortes, qui décroît vers la source et le but de toute
      flèche ([rk_src], [rk_tgt]).

    Les bornes (n,p) et la conversion du système n'interviennent pas : les
    connecteurs, quantificateurs et autres symboles sont des constantes sans
    règle.

    La preuve est celle de Tait–Girard : lemme d'abstraction
    ([RED_Lam]), puis lemme fondamental ([fundamental]) par récurrence
    structurelle sur les termes, pour toute substitution réductible. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
From SF.Syntax Require Import Spec Terms Renaming Traversal Eta Composition Vectors.
From SF.Logic Require Import Judgment.
From SF.Functional Require Import Arrow.
From SF.Normalization Require Import Reduction Candidates.

Set Default Proof Using "Type".

Section SN.

Context {Srt : Type} {Sym : spec Srt -> Type} `{FS : Functional Srt Sym}.

Local Notation ι a := (Spec [] a).
Local Notation tm := (Terms.tm Sym).
Local Notation args := (Terms.args Sym).
Local Notation tms := (Terms.tms Sym).
Local Notation vec := (Vectors.vec Sym).

Context (Sdec : forall s s' : Srt, {s = s'} + {s <> s'}).
Context (inj_lam : forall a b c (w w' : Arr a b c), s_lam w = s_lam w' -> w = w').
Context (inj_app : forall a b c (w w' : Arr a b c), s_app w = s_app w' -> w = w').
Context (view : forall σ (c : Sym σ), fview σ c).
Context (rk : Srt -> nat).
Context (rk_src : forall a b c, Arr a b c -> rk a < rk c).
Context (rk_tgt : forall a b c, Arr a b c -> rk b < rk c).

Local Notation RED := (RED rk).
Local Notation REDs := (REDs rk).
Local Notation REDa := (REDa rk).

(** ** Le lemme d'abstraction *)

Lemma RED_App_Lam {a b c a' b'} (w : Arr a b c) (w' : Arr a' b' c) {Δ} (t : tm (ι a :: Δ) b) :
  SN t -> (forall u0, RED a Δ u0 -> RED b Δ (vsubst t (inst1 u0))) ->
  forall u, RED a' Δ u -> RED b' Δ (App w' (Lam w t) u).
Proof using Sdec inj_lam inj_app rk_src rk_tgt.
  induction 1 as [t _ IHt]. intros Hb u Hu.
  pose proof (RED_SN rk rk_src rk_tgt _ _ _ Hu) as Hsn. revert Hu. induction Hsn as [u _ IHu]. intros Hu.
  apply (RED_neutral Sdec inj_lam inj_app rk rk_src rk_tgt); [apply App_neutral|]. intros r Hr.
  apply (red1_App_inv Sdec inj_app) in Hr.
  destruct Hr as [[t1 [H1 ->]]|[[u1 [H1 ->]]|[t0 [E ->]]]].
  - apply red1_Lam_inv in H1 as [t2 [H2 ->]]. apply IHt; [exact H2| |exact Hu].
    intros u0 Hu0. apply (RED_red rk rk_src rk_tgt _ _ _ _ (Hb u0 Hu0)). apply red1_inst1, H2.
  - apply IHu; [exact H1|exact (RED_red rk rk_src rk_tgt _ _ _ _ Hu H1)].
  - unfold Lam in E. pose proof (f_equal (tm_spec) E) as Es. cbn in Es.
    injection Es as Ea Eb. subst a' b'.
    apply (tsym_inj Sdec (σ := Spec [Spec [ι a] b] c)) in E. destruct E as [Ew E].
    apply inj_lam in Ew. subst w'.
    pose proof (f_equal ahd E) as Et. cbn in Et. subst t0. apply Hb, Hu.
Qed.

(** Substituer la variable liée par elle-même après affaiblissement. *)
Lemma vsubst_upr_wk {Γ a s} (t : tm (ι a :: Γ) s) :
  vsubst (ren_tm t (upr [ι a] (wk [ι a]))) (inst1 (var0 vz)) = t.
Proof.
  rewrite vsubst_ren. rewrite <- (vsubst_vid t) at 2. f_equal.
  apply vec_ext; intros σ x; unfold vget. rewrite aget_vpre. revert σ x.
  refine (var_inv _ _ _); cbn; [reflexivity|]. intros σ y. reflexivity.
Qed.

Lemma RED_var0 a Γ : RED a (ι a :: Γ) (var0 vz).
Proof using Sdec inj_lam inj_app rk_src rk_tgt.
  apply (REDs_nil Sdec inj_lam inj_app rk rk_src rk_tgt).
  exact (REDs_eta Sdec inj_lam inj_app rk rk_src rk_tgt (ι a) (ι a :: Γ) vz).
Qed.

Lemma RED_Lam {a b c} (w : Arr a b c) {Γ} (t : tm (ι a :: Γ) b) :
  (forall Δ (ρ : ren Γ Δ) (u : tm Δ a), RED a Δ u ->
     RED b Δ (vsubst (ren_tm t (upr [ι a] ρ)) (inst1 u))) ->
  RED c Γ (Lam w t).
Proof using Sdec inj_lam inj_app rk_src rk_tgt.
  intros H.
  assert (Ht : SN t).
  { pose proof (H (ι a :: Γ) (wk [ι a]) (var0 vz) (RED_var0 a Γ)) as H0.
    apply (RED_SN rk rk_src rk_tgt b). rewrite <- (vsubst_upr_wk t). exact H0. }
  apply (RED_unfold rk rk_src rk_tgt). split; [apply SN_Lam, Ht|].
  intros a' b' w' Δ ρ u Hu.
  change (ren_tm (Lam w t) ρ) with (Lam w (ren_tm t (upr [ι a] ρ))).
  apply RED_App_Lam; [apply (SN_ren Sdec inj_lam inj_app), Ht| |exact Hu].
  intros u0 Hu0. apply H, Hu0.
Qed.

(** ** Le lemme fondamental *)

Lemma vsubst_tms_wk_vcat Θ {Ξ σ} (u : tms Ξ σ) (A : args Ξ Θ) :
  vsubst_tms (ren_tms u (wk Θ)) (vcat Θ A (vid Ξ)) = u.
Proof.
  unfold vsubst_tms. rewrite subst_tms_ren. rewrite <- (subst_tms_id u) at 2.
  apply subst_tms_ext; intros ρ y. unfold rs_comp, vget, wk, ids.
  rewrite aget_vcat_r, aget_vid. reflexivity.
Qed.

Lemma vcomp_vup_vcat Θ {Γ Ξ} (w : vec Γ Ξ) (A : args Ξ Θ) :
  vcomp (vup Θ w) (vcat Θ A (vid Ξ)) = vcat Θ A w.
Proof.
  apply vec_ext; intros σ x; unfold vget. rewrite aget_vcomp. unfold vup. vcase x.
  - rewrite !aget_vcat_l, aget_etas, vsubst_eta, aget_vcat_l. reflexivity.
  - rewrite !aget_vcat_r. unfold vren; rewrite aget_vmap. apply vsubst_tms_wk_vcat.
Qed.

(** Appliquer (méta) un corps substitué, c'est substituer les arguments. *)
Lemma happ_vsubst_tms {Θ s Γ Δ Ξ} (t : tm (Θ ++ Γ) s) (v : vec Γ Δ) (ρ : ren Δ Ξ) (A : args Ξ Θ) :
  happ (Spec Θ s) (ren_tms (σ := Spec Θ s) (vsubst_tms (σ := Spec Θ s) t v) ρ) A =
  vsubst t (vcat Θ A (vren v ρ)).
Proof.
  rewrite happ_vsubst, ren_vsubst_tms, vsubst_tms_vup. cbn [dom].
  rewrite vsubst_vsubst, vcomp_vup_vcat. reflexivity.
Qed.

Definition REDv {Γ Δ} (v : vec Γ Δ) : Prop := forall σ (x : var Γ σ), REDs σ Δ (aget x v).

Lemma REDv_vcat {Θ Γ Δ Ξ} (A : args Ξ Θ) (v : vec Γ Δ) (ρ : ren Δ Ξ) :
  REDa Θ A -> REDv v -> REDv (vcat Θ A (vren v ρ)).
Proof.
  intros HA Hv σ x. vcase x.
  - rewrite aget_vcat_l. apply REDa_aget, HA.
  - rewrite aget_vcat_r. unfold vren; rewrite aget_vmap. apply REDs_ren, Hv.
Qed.

Lemma fundamental_mut :
  (forall Γ s (t : tm Γ s) Δ (v : vec Γ Δ), REDv v -> RED s Δ (vsubst t v)) /\
  (forall Γ Θ (a : args Γ Θ) Δ (v : vec Γ Δ), REDv v -> REDa Θ (vsubst_args a v)).
Proof using Sdec inj_lam inj_app view rk_src rk_tgt.
  apply tm_args_ind.
  - (* variable *)
    intros Γ [Θ s] x a IHa Δ v Hv.
    change (RED s Δ (happ (Spec Θ s) (aget x v) (vsubst_args a v))).
    pose proof (Hv _ x) as Hx. apply REDs_Spec in Hx.
    specialize (Hx Δ rid _ (IHa Δ v Hv)). rewrite ren_tms_id in Hx. exact Hx.
  - (* symbole *)
    intros Γ σ c a IHa Δ v Hv. rewrite vsubst_tsym. specialize (IHa Δ v Hv).
    revert a IHa. destruct (view σ c) as [a0 b0 c0 w|a0 b0 c0 w|σ c Hl Hp]; intros a IHa.
    + (* lambda *)
      set (A := vsubst_args a v) in *. clearbody A.
      rewrite (args_eta A), (args_nil (atl A)). unfold REDa in IHa; cbn [AllP ahd atl] in IHa. destruct IHa as [HB _].
      change (RED c0 Δ (Lam w (ahd A))). apply RED_Lam. intros Δ' ρ u Hu.
      apply REDs_Spec in HB. specialize (HB Δ' ρ (@acons _ Sym Δ' (ι a0) [] u anil)).
      rewrite happ_vsubst in HB. apply HB.
      unfold REDa; cbn [AllP ahd atl]. split; [|exact I].
      apply (REDs_nil Sdec inj_lam inj_app rk rk_src rk_tgt), Hu.
    + (* app *)
      set (A := vsubst_args a v) in *. clearbody A.
      rewrite (args_eta A), (args_eta (atl A)), (args_nil (atl (atl A))).
      unfold REDa in IHa; cbn [AllP ahd atl] in IHa. destruct IHa as [Hf [Hu _]].
      apply (REDs_nil Sdec inj_lam inj_app rk rk_src rk_tgt) in Hf, Hu.
      change (RED b0 Δ (App w (ahd A) (ahd (atl A)))).
      apply (RED_unfold rk rk_src rk_tgt) in Hf. destruct Hf as [_ Hf].
      specialize (Hf _ _ w Δ rid _ Hu). rewrite ren_id in Hf. exact Hf.
    + (* autre symbole *)
      apply (sneu_RED Sdec inj_lam inj_app rk rk_src rk_tgt). apply (sn_sym (σ := σ)); try assumption.
      apply (REDa_AllSN rk _); [|exact IHa]. intros τ z b.
      apply (REDs_SN Sdec inj_lam inj_app rk rk_src rk_tgt).
  - (* arguments vides *)
    intros Γ Δ v Hv. exact I.
  - (* arguments *)
    intros Γ [Θ s] L t IHt a IHa Δ v Hv. rewrite vsubst_args_acons.
    unfold REDa; cbn [AllP ahd atl]. split; [|apply IHa, Hv].
    apply REDs_Spec. intros Ξ ρ A HA. rewrite happ_vsubst_tms.
    apply IHt. apply REDv_vcat; assumption.
Qed.

Lemma fundamental {Γ Δ s} (t : tm Γ s) (v : vec Γ Δ) : REDv v -> RED s Δ (vsubst t v).
Proof using Sdec inj_lam inj_app view rk_src rk_tgt. apply (proj1 fundamental_mut). Qed.

(** ** Le théorème *)

Theorem strong_normalization {Γ s} (t : tm Γ s) : SN t.
Proof using Sdec inj_lam inj_app view rk_src rk_tgt.
  rewrite <- (vsubst_vid t). apply (RED_SN rk rk_src rk_tgt s). apply fundamental.
  intros σ x. rewrite aget_vid. apply (REDs_eta Sdec inj_lam inj_app rk rk_src rk_tgt).
Qed.

End SN.
