(** * Modèles à valeurs dans un tripos

    Données :
    - un tripos [Tr] au-dessus d'une CCC C quelconque ([Tripos.v]) ;
    - une logique d'ordre (n,p) sur un calcul [CS] ([order_logic]) ;
    - un modèle du calcul dans C, construit par Lawvere–Lambek–Scott à
      partir d'un objet ⟦s⟧ par sorte et d'un morphisme ⟦f⟧ par symbole
      qui valident le calcul ([Hc]) ;
    - un prédicat de vérité T₀ ∈ H(⟦P⟧).

    Une formule φ dans Γ s'interprète alors, à équivalence près, par
    ⟦φ⟧ ≡ (⟦φ⟧ₜ)*(T₀), où ⟦φ⟧ₜ : ⟦Γ⟧ → ⟦P⟧ est l'interprétation du terme
    φ ([interp_stm]).

    Si les symboles logiques sont interprétés de façon **standard**
    relativement à T₀ — hypothèses [Himp], …, [Heq], qui ne portent que sur
    les morphismes ⟦f⟧, pas sur les formules — alors le modèle porte une
    structure d'ordre (n,p) ([tripos_order_structure]) :
    - ⇒, ∧, ∨, ⊤, ⊥ deviennent ceux des fibres ;
    - ∀ₛ et ∃ₛ deviennent les quantificateurs du tripos le long des
      projections ⟦Γ⟧ × ⟦s⟧ → ⟦Γ⟧ ;
    - =ₛ devient l'égalité de Lawvere du tripos, avec paramètres.

    C'est un modèle de la logique intuitionniste d'ordre (n,p)
    ([tripos_lmodel]), et de la logique classique si le tripos est booléen
    ([tripos_corder_sound]). Le théorème de correction prend la forme
    ([tripos_sound]) : si Γ | Ξ ⊢ φ est prouvable, alors
    ⋀_{χ ∈ Ξ} ⟦χ⟧ₜ*(T₀) ≤ ⟦φ⟧ₜ*(T₀) dans H(⟦Γ⟧).

    Avec le prédicat générique (⟦P⟧ = Ω, T₀ = σ), on peut toujours choisir
    ⟦f⟧ standard : c'est ce que fait [Free/TriposFree.v] pour le système
    libre. *)

From Category Require Import Lib Theory.Category Theory.Functor
  Structure.Terminal Structure.Cartesian Structure.Cartesian.Closed.
From Stdlib Require Import List.
Import ListNotations.
From SF.Syntax Require Import Spec Terms Renaming Eta Vectors Syn.
From SF.Calculus Require Import System SynConv.
From SF.Logic Require Import Judgment Propositional.
From SF.Functional Require Import Arrow Graded.
From SF.Quantifiers Require Import Quant Order.
From SF.Models Require Import Semantics LLS Calculus Hyperdoctrine Logic Quantifiers
  Equality Order Tripos CCCGen.

Local Notation ι a := (Spec [] a).

Set Default Proof Using "All".

(** ** Calculs dans [stm] *)

Section StmFacts.
Context {Srt : Type} {Sym : spec Srt -> Type}.
Context (C : Category) {CT : @Terminal C} {CC : @Cartesian C} {CL : @Closed C CC}.
Context (So : Srt -> obj[C]).
Context (Iy : forall σ, Sym σ -> ictx C So (dom σ) ~> So (cod σ)).

Local Notation tm := (Terms.tm Sym).
Local Notation stm := (stm C So Iy).
Local Notation sargs := (sargs C So Iy).
Local Notation stms := (stms C So Iy).
Local Notation penv := (penv C So).
Local Notation ext := (ext C So).
Local Notation env := (env C So).
Local Notation ictx := (ictx C So).
Local Notation ispec := (ispec C So).

Lemma stm_tsym_eq {Γ σ} (c : Sym σ) (a : args Sym Γ (dom σ)) {X} (ρ : env Γ X) :
  stm (tsym c a) ρ = Iy σ c ∘ sargs a ρ.
Proof. reflexivity. Qed.

(** Une métavariable sans argument. *)
Lemma stms_var0 {Γ a} (x : var Γ (ι a)) {X} (ρ : env Γ X) :
  lam C So (σ := ι a) (stm (var0 x) (ext [] ρ)) ≈ ρ _ x.
Proof.
  etransitivity; [|exact (lam_eta C So (σ := ι a) (ρ _ x))].
  apply lam_respects. cbn [var0 Semantics.stm Semantics.sargs].
  change (ext [] ρ (ι a) x) with (ext [] ρ (ι a) (vr [] x)). rewrite ext_vr.
  apply app_respects; [reflexivity|]. apply one_unique.
Qed.

(** La projection Γ × [ι s] → Γ. *)
Lemma sargs_wkv s Γ : sargs (wkv (Sym := Sym) s Γ) (penv (ι s :: Γ)) ≈ exl.
Proof.
  unfold wkv, sexl. rewrite sargs_etas'. etransitivity; [|apply (tuple_proj_comp C So exl)].
  apply tuple_ext. intros σ z. reflexivity.
Qed.

(** Le relèvement sous un lieur [ι s] est [first]. *)
Lemma sargs_vup s {Γ Δ} (v : vec Sym Γ Δ) :
  sargs (vup [ι s] v) (penv (ι s :: Δ)) ≈ first (sargs v (penv Δ)).
Proof.
  apply proj_ext. intros τ x. rewrite proj_sargs. revert τ x.
  refine (var_inv _ _ _); [|intros σ y].
  - change (stms (aget (vl Γ (vz (Γ := []))) (vup [ι s] v)) (penv (ι s :: Δ)) ≈ exr ∘ first (sargs v (penv Δ))).
    unfold vup. rewrite aget_vcat_l, aget_etas, stms_eta. rewrite exr_first. reflexivity.
  - change (stms (aget (vr [ι s] y) (vup [ι s] v)) (penv (ι s :: Δ)) ≈ (proj C So y ∘ exl) ∘ first (sargs v (penv Δ))).
    unfold vup. rewrite aget_vcat_r. unfold vren. rewrite aget_vmap.
    rewrite stms_ren. rewrite <- comp_assoc, exl_first, comp_assoc, proj_sargs.
    rewrite stms_nat. apply stms_ext. intros ρ z. reflexivity.
Qed.

(** La diagonale Γ × [ι s] → Γ × [ι s] × [ι s]. *)
Lemma sargs_vdiag s Γ : sargs (vdiag (Sym := Sym) s Γ) (penv (ι s :: Γ)) ≈ id △ exr.
Proof.
  unfold vdiag. cbn [Semantics.sargs]. rewrite !stms_var0, sargs_wkv.
  apply prod_ext; [apply prod_ext|]; cnorm; reflexivity.
Qed.

(** ⟨t, u⟩ : Γ → Γ × [ι s] × [ι s]. *)
Lemma sargs_vpair s {Γ} (t u : tm Γ s) :
  sargs (vpair (Sym := Sym) s t u) (penv Γ)
  ≈ (id △ lam C So (σ := ι s) (stm t (ext [] (penv Γ)))) △ lam C So (σ := ι s) (stm u (ext [] (penv Γ))).
Proof.
  unfold vpair. cbn [Semantics.sargs]. rewrite sargs_vid_penv. reflexivity.
Qed.

(** ⟦Γ⟧ × ⟦s⟧ ≅ ⟦[ι s] ++ Γ⟧, vu depuis ⟦Γ⟧ × ⟦[ι s]⟧. *)
Lemma sp_from_unit s Γ : sp_from C So [ι s] Γ ∘ (exl △ (one △ exr)) ≈ id.
Proof.
  transitivity (sp_from C So [ι s] Γ ∘ sp_to C So [ι s] Γ); [|exact (sp_from_to C So [ι s] Γ)].
  apply compose_respects; [reflexivity|]. unfold sp_to. apply fork_respects.
  - symmetry. etransitivity; [|apply (tuple_proj_comp C So exl)]. apply tuple_ext. intros σ z. reflexivity.
  - cbn [tuple]. apply fork_respects; [apply one_unique|reflexivity].
Qed.

(** Le corps d'un quantificateur, sous son lieur, puis remis dans Γ × [ι s]. *)
Lemma stm_body s {Γ b} (φ : tm (ι s :: Γ) b) :
  stm φ (ext [ι s] (penv Γ)) ∘ (exl △ (one △ exr)) ≈ stm φ (penv (ι s :: Γ)).
Proof.
  rewrite (stms_ext_penv C So Iy [ι s] φ), <- comp_assoc, sp_from_unit. apply id_right.
Qed.

End StmFacts.

(** ** Le modèle *)

Section TriposModel.
Context {C : Category} {CT : @Terminal C} {CC : @Cartesian C} {CL : @Closed C CC}.
Context (Tr : tripos C).
Context {Srt : Type} {Sym : spec Srt -> Type} {FS : Functional Sym} {G : Graded Sym}.
Context (CS : system Sym) (P : Srt) {n p : bound} {QI : Quantifiers Sym P n p}.
Context {HI : HasImp Sym P} {HA : HasAnd Sym P} {HO : HasOr Sym P} {HT : HasTop Sym P} {HB : HasBot Sym P}.

Local Notation L := (order_logic CS P (n := n) (p := p)).
Local Notation H := (tp_hd Tr).
Local Notation form := (form Sym P).
Local Notation qs := (qsort Sym n p).
Local Notation "p ≤ q" := (ple (h := H) p q) (at level 70).
Local Notation "p ≡ q" := (peq (H := H) p q) (at level 70).

Context (So : Srt -> obj[C]).
Context (Iy : forall σ, Sym σ -> ictx C So (dom σ) ~> So (cod σ)).
Context (Hc : forall Γ s (t u : Terms.tm Sym Γ s),
            conv CS t u -> stm C So Iy t (penv C So Γ) ≈ stm C So Iy u (penv C So Γ)).

Local Notation stm := (stm C So Iy).
Local Notation sargs := (sargs C So Iy).
Local Notation penv := (penv C So).
Local Notation ext := (ext C So).
Local Notation ictx := (ictx C So).
Local Notation ispec := (ispec C So).

Definition tmodel : cmodel (l_calc Sym L) C := lls_model CS C So Iy Hc.
Local Notation M := tmodel.

Context (T0 : pred H (So P)).

(** Le prédicat de vérité au-dessus de ⟦[ι P]⟧ = 1 × ⟦P⟧^1. *)
Definition ttruth : pred H (M [ι P]) := reidx (X := ictx [ι P]) (d1 ∘ exr) T0.

Local Notation "⟦ φ ⟧" := (interp (L := L) M H ttruth φ).

(** L'interprétation d'une formule est la réindexation de T₀ le long de
    l'interprétation du terme. *)
Theorem interp_stm {Γ} (φ : form Γ) : ⟦φ⟧ ≡ reidx (stm φ (penv Γ)) T0.
Proof.
  unfold interp, ttruth. eapply peq_trans; [apply peq_sym, reidx_comp_peq|]. apply reidx_eqv.
  change (fmap[cm_fun M] (hat φ)) with (sargs (hat (S := CS) φ) (penv Γ)).
  unfold hat. rewrite sargs_acons. rewrite <- comp_assoc. etransitivity; [apply compose_respects; [reflexivity|apply exr_fork]|]. apply d1_lam0.
Qed.

(** *** Interprétation standard des symboles logiques *)

Local Notation A k := (ispec (ι (projT1 k))).

Context (Himp : reidx (Iy _ c_imp) T0 ≡ pimp (reidx (X := ictx [ι P; ι P]) (d1 ∘ exr) T0) (reidx (d1 ∘ exr ∘ exl) T0)).
Context (Hand : reidx (Iy _ c_and) T0 ≡ pand (reidx (X := ictx [ι P; ι P]) (d1 ∘ exr) T0) (reidx (d1 ∘ exr ∘ exl) T0)).
Context (Hor : reidx (Iy _ c_or) T0 ≡ por (reidx (X := ictx [ι P; ι P]) (d1 ∘ exr) T0) (reidx (d1 ∘ exr ∘ exl) T0)).
Context (Htop : reidx (Iy _ c_top) T0 ≡ ptop).
Context (Hbot : reidx (Iy _ c_bot) T0 ≡ pbot).
Context (Hall : forall k : qs,
  reidx (Iy _ (Order.q_all (projT1 k) (projT2 k))) T0
  ≡ tp_all Tr (ictx [Spec [ι (projT1 k)] P]) (A k) (reidx (eval ∘ ((exr ∘ exl) △ (one △ exr))) T0)).
Context (Hex : forall k : qs,
  reidx (Iy _ (Order.q_ex (projT1 k) (projT2 k))) T0
  ≡ tp_ex Tr (ictx [Spec [ι (projT1 k)] P]) (A k) (reidx (eval ∘ ((exr ∘ exl) △ (one △ exr))) T0)).
Context (Heq : forall k : qs,
  reidx (Iy _ (Order.q_eq (projT1 k) (projT2 k))) T0
  ≡ reidx (X := ictx [ι (projT1 k); ι (projT1 k)]) (exr △ (exr ∘ exl)) (tp_eq Tr (A k))).

(** *** Les connecteurs *)

Lemma interp_bin (c : Sym (Spec [ι P; ι P] P)) {Γ} (a b : form Γ) :
  ⟦Bin c a b⟧ ≡ reidx (sargs (@acons _ Sym Γ (ι P) _ a (@acons _ Sym Γ (ι P) _ b anil)) (penv Γ))
                       (reidx (Iy _ c) T0).
Proof. eapply peq_trans; [apply interp_stm|]. apply reidx_comp_peq. Qed.

Lemma proj_a {Γ} (a b : form Γ) :
  reidx (sargs (@acons _ Sym Γ (ι P) _ a (@acons _ Sym Γ (ι P) _ b anil)) (penv Γ))
        (reidx (X := ictx [ι P; ι P]) (d1 ∘ exr) T0) ≡ ⟦a⟧.
Proof.
  eapply peq_trans; [apply peq_sym, reidx_comp_peq|]. eapply peq_trans; [|apply peq_sym, interp_stm].
  apply reidx_eqv. rewrite <- comp_assoc.
  etransitivity; [apply compose_respects; [reflexivity|apply exr_fork]|]. apply d1_lam0.
Qed.

Lemma proj_b {Γ} (a b : form Γ) :
  reidx (sargs (@acons _ Sym Γ (ι P) _ a (@acons _ Sym Γ (ι P) _ b anil)) (penv Γ))
        (reidx (X := ictx [ι P; ι P]) (d1 ∘ exr ∘ exl) T0) ≡ ⟦b⟧.
Proof.
  eapply peq_trans; [apply peq_sym, reidx_comp_peq|]. eapply peq_trans; [|apply peq_sym, interp_stm].
  apply reidx_eqv. rewrite <- !comp_assoc.
  etransitivity; [apply compose_respects; [reflexivity|apply compose_respects; [reflexivity|apply exl_fork]]|].
  etransitivity; [apply compose_respects; [reflexivity|apply exr_fork]|]. apply d1_lam0.
Qed.

Lemma tbin_compat (c : Sym (Spec [ι P; ι P] P)) (op : forall X, pred H X -> pred H X -> pred H X)
  (Hpe : forall X (p p' q q' : pred H X), p ≡ p' -> q ≡ q' -> op X p q ≡ op X p' q')
  (Hre : forall X Y (f : X ~> Y) (p q : pred H Y), reidx f (op Y p q) ≡ op X (reidx f p) (reidx f q))
  (Hs : reidx (Iy _ c) T0 ≡ op _ (reidx (X := ictx [ι P; ι P]) (d1 ∘ exr) T0) (reidx (d1 ∘ exr ∘ exl) T0)) :
  bin_compat L C M H ttruth c op.
Proof.
  intros Γ a b. change (⟦Bin c a b⟧ ≡ op _ ⟦a⟧ ⟦b⟧).
  eapply peq_trans; [apply interp_bin|]. eapply peq_trans; [apply reidx_peq, Hs|].
  eapply peq_trans; [apply Hre|]. apply Hpe; [apply proj_a|apply proj_b].
Qed.

Lemma tcst_compat (c : Sym (ι P)) (k : forall X, pred H X)
  (Hre : forall X Y (f : X ~> Y), reidx f (k Y) ≡ k X) (Hs : reidx (Iy _ c) T0 ≡ k _) :
  cst_compat L C M H ttruth c k.
Proof.
  intros Γ. change (⟦Cst (Γ := Γ) c⟧ ≡ k _).
  eapply peq_trans; [apply interp_stm|].
  eapply peq_trans; [apply reidx_comp_peq|]. eapply peq_trans; [apply reidx_peq, Hs|]. apply Hre.
Qed.

Lemma timp_compat : bin_compat L C M H ttruth c_imp (fun X => pimp).
Proof. apply tbin_compat; [intros; apply imp_peq; assumption|intros; apply reidx_imp_peq|exact Himp]. Qed.
Lemma tand_compat : bin_compat L C M H ttruth c_and (fun X => pand).
Proof. apply tbin_compat; [intros; apply and_peq; assumption|intros; apply reidx_and_peq|exact Hand]. Qed.
Lemma tor_compat : bin_compat L C M H ttruth c_or (fun X => por).
Proof. apply tbin_compat; [intros; apply or_peq; assumption|intros; apply reidx_or_peq|exact Hor]. Qed.
Lemma ttop_compat : cst_compat L C M H ttruth c_top (fun X => ptop).
Proof. apply tcst_compat; [intros; apply reidx_top_peq|exact Htop]. Qed.
Lemma tbot_compat : cst_compat L C M H ttruth c_bot (fun X => pbot).
Proof. apply tcst_compat; [intros; apply reidx_bot_peq|exact Hbot]. Qed.

(** *** Quantificateurs et égalité, pour une sorte quantifiable *)

Section Sort.
Variable k : qs.
Local Notation s := (projT1 k).

Lemma pi_exl Γ : fmap[cm_fun M] (wkv (Sym := Sym) s Γ) ≈ exl.
Proof. exact (sargs_wkv C So Iy s Γ). Qed.

Lemma vup_first' {Γ Δ} (v : vec Sym Γ Δ) : fmap[cm_fun M] (vup [ι s] v) ≈ first (fmap[cm_fun M] v).
Proof. exact (sargs_vup C So Iy s v). Qed.

Definition tqstruct : qstruct L C M H s.
Proof.
  refine (@Build_qstruct _ _ L C _ _ _ M H s
            (fun Γ (p0 : pred H (ictx (ι s :: Γ))) => tp_all Tr (ictx Γ) (ispec (ι s)) p0)
            (fun Γ (p0 : pred H (ictx (ι s :: Γ))) => tp_ex Tr (ictx Γ) (ispec (ι s)) p0) _ _ _ _).
  - intros Γ q p0. rewrite <- (tp_all_adj _ Tr). split; intros Hq.
    + eapply ple_trans; [apply reidx_proper; symmetry; apply pi_exl|exact Hq].
    + eapply ple_trans; [apply reidx_proper, pi_exl|exact Hq].
  - intros Γ p0 q. rewrite (tp_ex_adj _ Tr). split; intros Hq.
    + eapply ple_trans; [exact Hq|apply reidx_proper; symmetry; apply pi_exl].
    + eapply ple_trans; [exact Hq|apply reidx_proper, pi_exl].
  - intros Γ Δ v p0. cbn beta.
    eapply peq_trans; [apply (all_bc Tr)|]. apply (all_peq Tr), reidx_eqv. symmetry. apply vup_first'.
  - intros Γ Δ v p0. cbn beta.
    eapply peq_trans; [apply (ex_bc Tr)|]. apply (ex_peq Tr), reidx_eqv. symmetry. apply vup_first'.
Defined.

(** Le corps d'un quantificateur. *)
Lemma quant_body {Γ} (φ : form (ι s :: Γ)) :
  (eval ∘ ((exr ∘ exl) △ (one △ exr))) ∘ first (one △ lam C So (σ := Spec [ι s] P) (stm φ (ext [ι s] (penv Γ))))
  ≈ stm φ (penv (ι s :: Γ)).
Proof.
  rewrite <- stm_body.
  set (F := stm φ (ext [ι s] (penv Γ))).
  change (lam C So (σ := Spec [ι s] P) F) with (curry F).
  transitivity ((eval ∘ first (curry F)) ∘ (exl △ (one △ exr))).
  - rewrite <- !comp_assoc. apply compose_respects; [reflexivity|].
    unfold first. apply prod_ext; [|apply prod_ext]; cnorm; try reflexivity; apply one_unique.
  - rewrite eval_first, uncurry_curry. reflexivity.
Qed.

Lemma tall_compat : @all_compat _ _ L C _ _ _ M H ttruth s tqstruct (qall_inst k).
Proof.
  intros Γ φ. change (⟦@All _ Sym P s (qall_inst k) Γ φ⟧ ≡ tp_all Tr (ictx Γ) (ispec (ι s)) ⟦φ⟧).
  eapply peq_trans; [apply interp_stm|]. 
  eapply peq_trans; [apply reidx_comp_peq|]. eapply peq_trans; [apply reidx_peq, Hall|].
  eapply peq_trans; [apply (all_bc Tr)|]. apply (all_peq Tr).
  eapply peq_trans; [apply peq_sym, reidx_comp_peq|].
  eapply peq_trans; [|apply peq_sym, (interp_stm (Γ := ι s :: Γ))].
  apply reidx_eqv. apply quant_body.
Qed.

Lemma tex_compat : @ex_compat _ _ L C _ _ _ M H ttruth s tqstruct (qex_inst k).
Proof.
  intros Γ φ. change (⟦@Ex _ Sym P s (qex_inst k) Γ φ⟧ ≡ tp_ex Tr (ictx Γ) (ispec (ι s)) ⟦φ⟧).
  eapply peq_trans; [apply interp_stm|]. 
  eapply peq_trans; [apply reidx_comp_peq|]. eapply peq_trans; [apply reidx_peq, Hex|].
  eapply peq_trans; [apply (ex_bc Tr)|]. apply (ex_peq Tr).
  eapply peq_trans; [apply peq_sym, reidx_comp_peq|].
  eapply peq_trans; [|apply peq_sym, (interp_stm (Γ := ι s :: Γ))].
  apply reidx_eqv. apply quant_body.
Qed.

(** L'égalité avec paramètres E(x₁, x₀) au-dessus de ⟦Γ⟧ × ⟦s⟧ × ⟦s⟧. *)
Definition teqstruct : eqstruct L C M H s.
Proof.
  refine (@Build_eqstruct _ _ L C _ _ _ M H s
            (fun Γ => reidx (X := (ictx Γ × ispec (ι s)) × ispec (ι s)) ((exr ∘ exl) △ exr) (tp_eq Tr (ispec (ι s)))) _ _).
  - intros Γ. eapply ple_trans; [apply (eq_refl_param Tr)|]. apply reidx_proper.
    symmetry. exact (sargs_vdiag C So Iy s Γ).
  - intros Γ q Hq. apply (eq_least_param Tr). eapply ple_trans; [exact Hq|]. apply reidx_proper.
    exact (sargs_vdiag C So Iy s Γ).
Defined.

Lemma teq_compat : @eq_compat _ _ L C _ _ _ M H ttruth s teqstruct (qeq_inst k).
Proof.
  intros Γ t u.
  change (⟦@Eq _ Sym P s (qeq_inst k) Γ t u⟧ ≡
          reidx (sargs (vpair (Sym := Sym) s t u) (penv Γ))
                (reidx (X := (ictx Γ × ispec (ι s)) × ispec (ι s)) ((exr ∘ exl) △ exr) (tp_eq Tr (ispec (ι s))))).
  eapply peq_trans; [apply interp_stm|].
  eapply peq_trans; [apply reidx_comp_peq|]. eapply peq_trans; [apply reidx_peq, Heq|].
  eapply peq_trans; [apply peq_sym, reidx_comp_peq|]. eapply peq_trans; [|apply reidx_comp_peq].
  apply reidx_eqv.
  set (Lt := lam C So (σ := ι s) (stm t (ext [] (penv Γ)))).
  set (Lu := lam C So (σ := ι s) (stm u (ext [] (penv Γ)))).
  transitivity ((exr △ (exr ∘ exl)) ∘ ((one △ Lu) △ Lt)); [reflexivity|].
  transitivity (((exr ∘ exl) △ exr) ∘ ((id △ Lt) △ Lu)).
  - apply prod_ext; cnorm; reflexivity.
  - apply compose_respects; [reflexivity|]. symmetry. apply sargs_vpair.
Qed.

End Sort.

(** *** La structure d'ordre (n,p) *)

Definition tripos_order_structure : order_structure L C M H ttruth := {|
  os_imp := timp_compat; os_and := tand_compat; os_or := tor_compat;
  os_top := ttop_compat; os_bot := tbot_compat;
  os_q := tqstruct;
  os_all := tall_compat; os_ex := tex_compat;
  os_e := teqstruct;
  os_eq := teq_compat
|}.

Definition tripos_lmodel : lmodel L C := order_lmodel CS P C M H ttruth tripos_order_structure.

(** Les règles de la logique classique d'ordre (n,p) sont saines dans un
    tripos booléen. *)
Theorem tripos_corder_sound (Hb : tboolean Tr) i :
  mrule_sound M H ttruth (corder_rules (Sym := Sym) (P := P) (n := n) (p := p) i).
Proof. exact (corder_sound L C M H ttruth tripos_order_structure Hb i). Qed.

(** *** Correction *)

Fixpoint tconj {Γ} (Ξ : list (form Γ)) : pred H (ictx Γ) :=
  match Ξ with
  | [] => ptop
  | χ :: Ξ' => pand (reidx (stm χ (penv Γ)) T0) (tconj Ξ')
  end.

Lemma mconj_tconj {Γ} (Ξ : list (form Γ)) : mconj M H ttruth Ξ ≡ tconj Ξ.
Proof.
  induction Ξ as [|χ Ξ IH]; cbn [mconj tconj]; [apply peq_refl|]. apply and_peq; [apply interp_stm|exact IH].
Qed.

(** **Correction** : une preuve de Γ | Ξ ⊢ φ donne ⋀ Ξ ≤ φ dans H(⟦Γ⟧). *)
Theorem tripos_sound Γ Ξ φ :
  provable L Γ Ξ φ -> tconj Ξ ≤ reidx (stm φ (penv Γ)) T0.
Proof.
  intros Hd. pose proof (lmodel_sound tripos_lmodel Γ Ξ φ Hd) as K. cbn in K.
  eapply ple_trans; [apply mconj_tconj|]. eapply ple_trans; [exact K|apply interp_stm].
Qed.

End TriposModel.
