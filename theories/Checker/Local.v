(** * Règles dérivées à prémisses locales

    Une règle dérivée (Θ ; prémisses ; C) dont certaines prémisses étendent
    le contexte, comme la récurrence ([n : N] P(n) ⊢ P(succ n)), se prouve
    en utilisant ses prémisses comme des **règles locales** : une prémisse
    [E] H ⊢ G s'applique à une instance u des variables propres E, les
    variables de Θ restant **fixes**. Le vérificateur [chkL] suit donc,
    dans chaque contexte Γ atteint, l'image θ : Θ → Γ des variables de Θ
    (l'identité au départ, affaiblie sous chaque lieur), et instancie une
    prémisse locale par u ++ θ.

    Correction ([chkL_admissible]) : une règle dont la preuve est acceptée
    est **admissible**. La preuve est relue à une instance v quelconque de
    Θ : chaque usage d'une prémisse locale s'obtient en substituant u dans
    la dérivation de la prémisse instanciée par v, puis en coupant ses
    hypothèses. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From SF.Syntax Require Import Spec Terms Renaming Traversal Eta Composition Vectors.
From SF.Calculus Require Import System.
From SF.Logic Require Import Judgment.
From SF.Extensions Require Import RuleExt.
From SF.Checker Require Import Raw Check.

Section Local.

Context {Srt : Type} (Sym : spec Srt -> Type).
Context (srt_eq_dec : forall a b : Srt, {a = b} + {a <> b}).
Context (RSym : Type) (rspec : RSym -> spec Srt) (rsym_of : forall r, Sym (rspec r)).
Context (rsym_eq_dec : forall a b : RSym, {a = b} + {a <> b}).
Context (renc : forall σ, Sym σ -> RSym).
Context (renc_spec : forall σ (c : Sym σ), rspec (renc σ c) = σ).
Context (renc_sym : forall σ (c : Sym σ),
            eq_rect _ Sym (rsym_of (renc σ c)) _ (renc_spec σ c) = c).
Context (C : system Sym) (P : Srt).
Context (Cert : Type).
Context (cert_check : forall Γ, Cert -> form Sym P Γ -> form Sym P Γ -> bool).
Context (cert_sound : forall Γ c (φ ψ : form Sym P Γ), cert_check Γ c φ ψ = true -> conv C φ ψ).
Context (RName : Type) (rule_of : RName -> option (rrule Srt RSym)).

(** Le contexte du théorème, ses prémisses locales, et les noms qui les
    désignent dans la preuve. *)
Context (Θ : ctx Srt) (locs : list (premise Sym P Θ)) (is_loc : RName -> option nat).

Local Notation ctx := (ctx Srt).
Local Notation form := (form Sym P).
Local Notation vec := (vec Sym).
Local Notation rproof := (rproof RSym Cert RName).
Local Notation rproofs := (rproofs RSym Cert RName).
Local Notation elab_form := (elab_form Sym srt_eq_dec RSym rspec rsym_of P).
Local Notation elab_rule := (elab_rule Sym srt_eq_dec RSym rspec rsym_of P).
Local Notation elab_args := (elab_args Sym srt_eq_dec RSym rspec rsym_of).
Local Notation form_eqb := (form_eqb Sym RSym rsym_eq_dec renc P).
Local Notation R := (Rfam Sym srt_eq_dec RSym rspec rsym_of P RName rule_of).
Local Notation deriv := (deriv C P R).

Fixpoint chkL (Γ : ctx) (θ : vec Θ Γ) (Ξ : list (form Γ)) (φ : form Γ) (π : rproof) {struct π} : bool :=
  match π with
  | pax n => match nth_error Ξ n with Some ψ => form_eqb ψ φ | None => false end
  | pconv c ψr π' =>
      match elab_form Γ ψr with
      | Some ψ => cert_check Γ c ψ φ && chkL Γ θ Ξ ψ π'
      | None => false
      end
  | prule i vr ps =>
      match is_loc i with
      | Some k =>
          match nth_error locs k with
          | Some q =>
              match elab_args Γ (p_ext q) vr with
              | Some u =>
                  form_eqb (vsubst (p_goal q) (vcat (p_ext q) u θ)) φ
                  && chkL_hyps Γ θ Ξ (vsubst_list (p_hyps q) (vcat (p_ext q) u θ)) ps
              | None => false
              end
          | None => false
          end
      | None =>
          match rule_of i with
          | Some r =>
              match elab_rule r with
              | Some d =>
                  match elab_args Γ (d_ctx d) vr with
                  | Some v => form_eqb (vsubst (d_concl d) v) φ
                              && chkL_prems Γ θ Ξ (d_ctx d) v (d_prems d) ps
                  | None => false
                  end
              | None => false
              end
          | None => false
          end
      end
  end
with chkL_prems (Γ : ctx) (θ : vec Θ Γ) (Ξ : list (form Γ)) (Θ' : ctx) (v : vec Θ' Γ)
       (prems : list (premise Sym P Θ')) (ps : rproofs) {struct ps} : bool :=
  match prems, ps with
  | [], pnil => true
  | q :: prems', pcons π ps' =>
      chkL (p_ext q ++ Γ) (vren θ (wk (p_ext q))) (inst_hyps q v Ξ) (inst_goal q v) π
      && chkL_prems Γ θ Ξ Θ' v prems' ps'
  | _, _ => false
  end
with chkL_hyps (Γ : ctx) (θ : vec Θ Γ) (Ξ : list (form Γ)) (hs : list (form Γ)) (ps : rproofs)
       {struct ps} : bool :=
  match hs, ps with
  | [], pnil => true
  | h :: hs', pcons π ps' => chkL Γ θ Ξ h π && chkL_hyps Γ θ Ξ hs' ps'
  | _, _ => false
  end.

(** Les prémisses locales, dérivables à l'instance θ. *)
Definition LocOK Γ (θ : vec Θ Γ) (Ξ : list (form Γ)) : Prop :=
  forall k q, nth_error locs k = Some q -> deriv (p_ext q ++ Γ) (inst_hyps q θ Ξ) (inst_goal q θ).

(** ** Calculs sur les vecteurs *)

Lemma vsubst_args_vcomp' {Γ Θ0} (a : Terms.args Sym Γ Θ0) {Δ} (w : vec Γ Δ) : vsubst_args a w = vcomp a w.
Proof. apply args_ext; intros σ z. unfold vsubst_args. rewrite aget_subst_args, aget_vcomp. reflexivity. Qed.

Lemma vcomp_vren_vup {Γ Γ'} (θ : vec Θ Γ) (E : ctx) (s : vec Γ Γ') :
  vcomp (vren θ (wk E)) (vup E s) = vren (vcomp θ s) (wk E).
Proof.
  apply vec_ext; intros σ x; unfold vget. rewrite aget_vcomp. unfold vren. rewrite !aget_vmap, aget_vcomp.
  apply vsubst_tms_wk.
Qed.

Lemma vren_vup {Γ} (θ : vec Θ Γ) (F E : ctx) :
  vren (vup F θ) (upr F (wk E)) = vup F (vren θ (wk E)).
Proof.
  apply vec_ext; intros σ x; unfold vget, vup. unfold vren at 1. rewrite aget_vmap. vcase x.
  - rewrite !aget_vcat_l, !aget_etas, eta_ren, upr_vl. reflexivity.
  - rewrite !aget_vcat_r. unfold vren. rewrite !aget_vmap, !ren_tms_ren. apply ren_tms_ext.
    intros τ y. unfold rcomp, wk. rewrite upr_vr. reflexivity.
Qed.

Lemma vpre_wk_vcat {Γ'} (E : ctx) (u : vec E Γ') :
  vpre (wk E) (vcat E u (vid Γ')) = vid Γ'.
Proof.
  apply vec_ext; intros σ x; unfold vget. rewrite aget_vpre. unfold wk. rewrite aget_vcat_r. reflexivity.
Qed.

Lemma vcomp_vup_vcat {Γ'} (E : ctx) (θ : vec Θ Γ') (u : vec E Γ') :
  vcomp (vup E θ) (vcat E u (vid Γ')) = vcat E u θ.
Proof.
  apply vec_ext; intros σ x; unfold vget. rewrite aget_vcomp. unfold vup. vcase x.
  - rewrite !aget_vcat_l, aget_etas, vsubst_eta, aget_vcat_l. reflexivity.
  - rewrite !aget_vcat_r. unfold vren. rewrite aget_vmap.
    unfold vsubst_tms. rewrite subst_tms_ren. rewrite <- (subst_tms_id (aget z θ)) at 2.
    apply subst_tms_ext; intros τ y. unfold rs_comp, vget, wk, ids. rewrite aget_vcat_r, aget_vid. reflexivity.
Qed.

Lemma vsubst_wk_vcat {Γ'} (E : ctx) (u : vec E Γ') (χ : form Γ') :
  vsubst (ren_tm χ (wk E)) (vcat E u (vid Γ')) = χ.
Proof. rewrite vsubst_ren, vpre_wk_vcat. apply vsubst_vid. Qed.

(** ** Les prémisses locales passent sous les lieurs *)

Lemma deriv_ren {Γ Ξ φ} : deriv Γ Ξ φ -> forall Δ (ρ : ren Γ Δ),
  deriv Δ (map (fun χ => ren_tm χ ρ) Ξ) (ren_tm φ ρ).
Proof.
  intros H Δ ρ. pose proof (deriv_subst C P R H Δ (vpre ρ (vid Δ))) as H'.
  rewrite <- ren_as_vsubst in H'. replace (map (fun χ => ren_tm χ ρ) Ξ) with (vsubst_list Ξ (vpre ρ (vid Δ)));
    [exact H'|]. unfold vsubst_list; apply map_ext; intros χ; symmetry; apply ren_as_vsubst.
Qed.

Lemma LocOK_wk {Γ} (θ : vec Θ Γ) Ξ (E : ctx) (Ξ2 : list (form (E ++ Γ))) :
  LocOK Γ θ Ξ -> incl (wk_list E Ξ) Ξ2 -> LocOK (E ++ Γ) (vren θ (wk E)) Ξ2.
Proof.
  intros HL Hi k q Hk. pose proof (deriv_ren (HL k q Hk) _ (upr (p_ext q) (wk E))) as D.
  unfold inst_goal in *. rewrite ren_vsubst, vren_vup in D.
  eapply deriv_weaken; [exact D|]. intros χ Hχ. apply in_map_iff in Hχ as [χ0 [<- H0]].
  unfold inst_hyps in *. apply in_app_or in H0 as [H0|H0]; apply in_or_app.
  - left. unfold vsubst_list in *. apply in_map_iff in H0 as [h [<- Hh]].
    rewrite ren_vsubst, vren_vup. apply (in_map (fun χ => vsubst χ _)), Hh.
  - right. unfold wk_list in *. apply in_map_iff in H0 as [χ1 [<- H1]].
    replace (ren_tm (ren_tm χ1 (wk (p_ext q))) (upr (p_ext q) (wk E)))
      with (ren_tm (ren_tm χ1 (wk E)) (wk (p_ext q))).
    + apply (in_map (fun χ => ren_tm χ (wk (p_ext q)))), Hi, (in_map (fun χ => ren_tm χ (wk E))), H1.
    + rewrite !ren_ren. apply ren_ext; intros τ y. unfold rcomp, wk. rewrite upr_vr. reflexivity.
Qed.

(** ** Correction *)

Definition PS {Γ} (θ : vec Θ Γ) (Ξ : list (form Γ)) (φ : form Γ) : Prop :=
  forall Γ' (s : vec Γ Γ') (Ξ' : list (form Γ')),
    (forall ψ, In ψ Ξ -> deriv Γ' Ξ' (vsubst ψ s)) -> LocOK Γ' (vcomp θ s) Ξ' ->
    deriv Γ' Ξ' (vsubst φ s).

Lemma chkL_sound_mut :
  (forall π Γ θ Ξ φ, chkL Γ θ Ξ φ π = true -> PS θ Ξ φ) /\
  (forall ps,
     (forall Γ θ Ξ Θ' v prems, chkL_prems Γ θ Ξ Θ' v prems ps = true ->
        forall q, In q prems -> PS (vren θ (wk (p_ext q))) (inst_hyps q v Ξ) (inst_goal q v)) /\
     (forall Γ θ Ξ hs, chkL_hyps Γ θ Ξ hs ps = true -> forall h, In h hs -> PS θ Ξ h)).
Proof.
  apply rproof_rproofs_ind.
  - intros n Γ θ Ξ φ H Γ' s Ξ' Hh _. simpl in H.
    destruct (nth_error Ξ n) as [ψ|] eqn:E; [|discriminate].
    apply (form_eqb_eq Sym srt_eq_dec RSym rspec rsym_of rsym_eq_dec renc renc_spec renc_sym) in H. subst ψ.
    apply Hh. eapply nth_error_In. exact E.
  - intros c ψr π IH Γ θ Ξ φ H Γ' s Ξ' Hh HL. simpl in H.
    destruct (elab_form Γ ψr) as [ψ|]; [|discriminate].
    apply andb_true_iff in H as [Hc Hp].
    eapply d_conv; [apply conv_subst; [exact (cert_sound Γ c _ _ Hc)|apply arel_refl]|].
    exact (IH _ _ _ _ Hp _ _ _ Hh HL).
  - intros i vr ps IH Γ θ Ξ φ H Γ' s Ξ' Hh HL. simpl in H. destruct IH as [IHp IHh].
    destruct (is_loc i) as [k|].
    + destruct (nth_error locs k) as [q|] eqn:Eq; [|discriminate].
      destruct (elab_args Γ (p_ext q) vr) as [u|]; [|discriminate].
      apply andb_true_iff in H as [Hφ Hp].
      apply (form_eqb_eq Sym srt_eq_dec RSym rspec rsym_of rsym_eq_dec renc renc_spec renc_sym) in Hφ.
      subst φ.
      pose proof (deriv_subst C P R (HL k q Eq) Γ' (vcat (p_ext q) (vcomp u s) (vid Γ'))) as D.
      unfold inst_goal, inst_hyps in D. rewrite vsubst_vsubst, vcomp_vup_vcat, vsubst_list_app in D.
      rewrite vsubst_vsubst, vcomp_vcat, vsubst_args_vcomp'.
      apply (deriv_cut_gen C P R D). intros χ Hχ. apply in_app_or in Hχ as [Hχ|Hχ].
      * unfold vsubst_list in Hχ. rewrite map_map in Hχ. apply in_map_iff in Hχ as [h [<- Hh0]].
        rewrite vsubst_vsubst, vcomp_vup_vcat.
        assert (E : vsubst h (vcat (p_ext q) (vcomp u s) (vcomp θ s))
                    = vsubst (vsubst h (vcat (p_ext q) u θ)) s)
          by (rewrite vsubst_vsubst, vcomp_vcat, vsubst_args_vcomp'; reflexivity).
        rewrite E. apply (IHh _ _ _ _ Hp); [|exact Hh|exact HL].
        apply (in_map (fun χ => vsubst χ _)), Hh0.
      * unfold vsubst_list, wk_list in Hχ. rewrite map_map in Hχ. apply in_map_iff in Hχ as [χ0 [<- H0]].
        rewrite vsubst_wk_vcat. apply d_ax, H0.
    + destruct (rule_of i) as [r|] eqn:Er; [|discriminate].
      destruct (elab_rule r) as [d|] eqn:Ed; [|discriminate].
      destruct (elab_args Γ (d_ctx d) vr) as [v|]; [|discriminate].
      apply andb_true_iff in H as [Hφ Hp].
      apply (form_eqb_eq Sym srt_eq_dec RSym rspec rsym_of rsym_eq_dec renc renc_spec renc_sym) in Hφ.
      subst φ. rewrite vsubst_vsubst.
      apply (d_rule_eq C P R Γ' Ξ' (exist _ d (ex_intro _ i (ex_intro _ r (conj Er Ed)))) d (vcomp v s));
        [reflexivity|].
      intros q Hq. pose proof (IHp _ _ _ _ _ _ Hp q Hq) as IHq.
      specialize (IHq (p_ext q ++ Γ') (vup (p_ext q) s) (inst_hyps q (vcomp v s) Ξ')).
      unfold inst_goal in IHq at 1. rewrite vsubst_vsubst, vup_vcomp in IHq. apply IHq.
      * intros ψ Hψ. unfold inst_hyps in Hψ. apply in_app_or in Hψ as [Hψ|Hψ].
        -- apply d_ax. unfold inst_hyps. apply in_or_app; left. unfold vsubst_list in *.
           apply in_map_iff in Hψ as [h [<- Hh0]]. rewrite vsubst_vsubst, vup_vcomp.
           apply (in_map (fun χ => vsubst χ _)), Hh0.
        -- unfold wk_list in Hψ. apply in_map_iff in Hψ as [χ0 [<- H0]].
           rewrite vsubst_wk. eapply deriv_weaken; [exact (deriv_wk C P R (p_ext q) (Hh χ0 H0))|].
           unfold inst_hyps. apply incl_appr, incl_refl.
      * rewrite vcomp_vren_vup. apply (LocOK_wk _ _ _ _ HL). unfold inst_hyps. apply incl_appr, incl_refl.
  - split.
    + intros Γ θ Ξ Θ' v prems H q Hq. destruct prems; simpl in H; [destruct Hq|discriminate].
    + intros Γ θ Ξ hs H h Hh. destruct hs; simpl in H; [destruct Hh|discriminate].
  - intros π IHπ ps [IHp IHh]. split.
    + intros Γ θ Ξ Θ' v prems H q Hq. destruct prems as [|q' prems']; simpl in H; [discriminate|].
      apply andb_true_iff in H as [H1 H2]. destruct Hq as [<-|Hq]; [exact (IHπ _ _ _ _ H1)|].
      exact (IHp _ _ _ _ _ _ H2 q Hq).
    + intros Γ θ Ξ hs H h Hh. destruct hs as [|h' hs']; simpl in H; [discriminate|].
      apply andb_true_iff in H as [H1 H2]. destruct Hh as [<-|Hh]; [exact (IHπ _ _ _ _ H1)|].
      exact (IHh _ _ _ _ H2 h Hh).
Qed.

(** La règle d'un théorème à prémisses locales. *)
Definition loc_rule (H : list (form Θ)) (G : form Θ) : drule Sym P :=
  {| d_ctx := Θ; d_prems := map (fun h => prem [] h) H ++ locs; d_concl := G |}.

Theorem chkL_admissible (H : list (form Θ)) (G : form Θ) (π : rproof) :
  chkL Θ (vid Θ) H G π = true -> admissible P C R (loc_rule H G).
Proof.
  intros Hc Γ Ξ v Hp. cbn [loc_rule d_ctx d_concl d_prems] in *.
  apply (proj1 chkL_sound_mut π _ _ _ _ Hc Γ v Ξ).
  - intros ψ Hψ. specialize (Hp (prem [] ψ) (in_or_app _ _ _ (or_introl (in_map _ _ _ Hψ)))).
    unfold inst_hyps, inst_goal in Hp; cbn [p_ext p_hyps p_goal prem] in Hp.
    rewrite vup_nil in Hp. unfold vsubst_list in Hp; cbn [map app] in Hp.
    rewrite wk_list_nil in Hp. exact Hp.
  - rewrite vcomp_vid_l. intros k q Hk. apply Hp, in_or_app; right. exact (nth_error_In _ _ Hk).
Qed.

End Local.
