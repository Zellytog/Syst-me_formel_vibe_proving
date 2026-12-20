(** * Tout tripos est un modèle du système libre

    Soit [Tr] un tripos au-dessus d'une CCC C quelconque, de prédicat
    générique σ ∈ H(Ω). Pour une signature (S, K), on se donne :
    - un objet ⟦b⟧ de C pour chaque sorte de base b ∈ S ([B]) ;
    - un morphisme pour chaque constante de K ([Ik]).

    - pour les sortes flèches, un **rétract** de l'exponentielle
      ([arr_retract]) : pour tous objets A, B, un objet W(A, B) et
      lam : B^⟦A⟧₁ → W(A, B), app : W(A, B) → B^⟦A⟧₁ avec app ∘ lam = id,
      où ⟦A⟧₁ = 1 × A^1 est l'objet du contexte à une variable (isomorphe
      à A). C'est une **exponentielle faible** au sens de Hayashi–Martini :
      β est validé, mais ni η ni l'extensionnalité (app n'est pas mono).
      Le cas strict W(A, B) = B^⟦A⟧₁ est [exp_retract].

    On en tire un modèle du système libre d'ordre (n,p) ([Free]) :
    - les sortes : ⟦O⟧ = Ω, ⟦a → b⟧ = W(⟦a⟧, ⟦b⟧) ;
    - λ : la curryfication suivie de lam ; app : app puis l'évaluation ;
    - les connecteurs, ∀ₛ, ∃ₛ et =ₛ : les morphismes caractéristiques
      χ (pour le prédicat générique) des opérations correspondantes du
      tripos. C'est ici que sert le prédicat générique : dans le système
      libre, les connecteurs sont des *constantes du calcul*, qu'il faut
      interpréter par des morphismes de C.

    β est valide ([tf_beta]), et l'interprétation des symboles logiques est
    standard par construction ([Tripos.chi_peq]) : le théorème général
    [TriposModel.tripos_lmodel] s'applique. On obtient un modèle de [Free]
    ([tripos_free_lmodel]), de [FreeC] si le tripos est booléen
    ([tripos_freec_lmodel]), et le théorème de correction
    ([tripos_free_sound]). En particulier pour (ω,ω) : [Free_omega]. *)

From Category Require Import Lib Theory.Category Theory.Functor
  Structure.Terminal Structure.Cartesian Structure.Cartesian.Closed.
From Stdlib Require Import List.
Import ListNotations.
From SF.Syntax Require Import Spec Terms Eta Vectors Syn.
From SF.Calculus Require Import System Rules SynConv.
From SF.Logic Require Import Judgment Propositional.
From SF.Functional Require Import Arrow Graded.
From SF.Quantifiers Require Import Quant Order.
From SF.Models Require Import Semantics LLS Calculus Hyperdoctrine Logic Order Tripos CCCGen TriposModel.
From SF.Free Require Import Free.

Local Notation ι a := (Spec [] a).

Set Default Proof Using "All".

(** ** Rétracts d'exponentielles *)

Record arr_retract {C : Category} {CT : @Terminal C} {CC : @Cartesian C} {CL : @Closed C CC} := {
  r_obj : obj[C] -> obj[C] -> obj[C];
  r_lam : forall A B, B ^ (1 × A ^ 1) ~> r_obj A B;
  r_app : forall A B, r_obj A B ~> B ^ (1 × A ^ 1);
  r_beta : forall A B, r_app A B ∘ r_lam A B ≈ id
}.

Arguments arr_retract C {CT CC CL}.

(** Le cas strict : l'exponentielle elle-même. *)
Definition exp_retract {C : Category} {CT : @Terminal C} {CC : @Cartesian C} {CL : @Closed C CC} :
  arr_retract C := {|
  r_obj := fun A B => B ^ (1 × A ^ 1);
  r_lam := fun A B => id;
  r_app := fun A B => id;
  r_beta := fun A B => id_left id
|}.

Section TriposFree.
Context {C : Category} {CT : @Terminal C} {CC : @Cartesian C} {CL : @Closed C CC}.
Context (Tr : tripos C).
Context (S : Type) (n p : bound) (hO : inb S n p tO = true) (K : spec (srt S n p) -> Type).

Local Notation H := (tp_hd Tr).
Local Notation Om := (tp_Om Tr).
Local Notation sig := (tp_sig Tr).
Local Notation srt := (srt S n p).
Local Notation fsym := (fsym (S := S) (n := n) (p := p) hO K).
Local Notation sO := (sO (S := S) (n := n) (p := p) hO).

Context (B : S -> obj[C]).

(** L'interprétation des sortes flèches. *)
Context (Rt : arr_retract C).

(** Les homsets de C sont propositionnels ([CCCGen.prop_homs]) : c'est ce
    qui permet de valider β par récurrence sur la conversion. *)
Context (Hprop : prop_homs C).

(** ** Les sortes *)

Fixpoint fsem (t : fty S) : obj[C] :=
  match t with
  | tbase b => B b
  | tO => Om
  | tarr a b => r_obj Rt (fsem a) (fsem b)
  end.

Definition So (s : srt) : obj[C] := fsem (proj1_sig s).

Local Notation ictx := (ictx C So).
Local Notation ispec := (ispec C So).

Context (Ik : forall σ, K σ -> ictx (dom σ) ~> So (cod σ)).

(** ** Les symboles *)

Definition lamI {a b c : srt} (w : farr S n p a b c) : ictx [Spec [ι a] b] ~> So c :=
  match w in farr _ _ _ a0 b0 c0 return ictx [Spec [ι a0] b0] ~> So c0 with
  | farr_i _ _ _ a0 b0 h => r_lam Rt _ _ ∘ exr
  end.

Definition appI {a b c : srt} (w : farr S n p a b c) : ictx [ι c; ι a] ~> So b :=
  match w in farr _ _ _ a0 b0 c0 return ictx [ι c0; ι a0] ~> So b0 with
  | farr_i _ _ _ a0 b0 h => eval ∘ ((r_app Rt _ _ ∘ (d1 ∘ exr)) △ exl)
  end.

(** Les deux arguments d'un connecteur binaire, et le corps d'un quantificateur. *)
Definition arg1 : ictx [ι sO; ι sO] ~> Om := d1 ∘ exr.
Definition arg2 : ictx [ι sO; ι sO] ~> Om := d1 ∘ exr ∘ exl.
Definition qbody (s : srt) : ictx [Spec [ι s] sO] × ispec (ι s) ~> Om := eval ∘ ((exr ∘ exl) △ (one △ exr)).

Definition tf_Iy (σ : spec srt) (c : fsym σ) : ictx (dom σ) ~> So (cod σ) :=
  match c in @Free.fsym _ _ _ _ _ σ0 return ictx (dom σ0) ~> So (cod σ0) with
  | f_lam _ _ _ _ _ a b c w => lamI w
  | f_app _ _ _ _ _ a b c w => appI w
  | f_imp _ _ _ _ _ => tp_chi Tr (pimp (reidx arg1 sig) (reidx arg2 sig))
  | f_and _ _ _ _ _ => tp_chi Tr (pand (reidx arg1 sig) (reidx arg2 sig))
  | f_or _ _ _ _ _ => tp_chi Tr (por (reidx arg1 sig) (reidx arg2 sig))
  | f_top _ _ _ _ _ => tp_chi Tr (ptop (X := ictx []))
  | f_bot _ _ _ _ _ => tp_chi Tr (pbot (X := ictx []))
  | f_all _ _ _ _ _ s q => tp_chi Tr (tp_all Tr _ (ispec (ι s)) (reidx (qbody s) sig))
  | f_ex _ _ _ _ _ s q => tp_chi Tr (tp_ex Tr _ (ispec (ι s)) (reidx (qbody s) sig))
  | f_eq _ _ _ _ _ s q => tp_chi Tr (reidx (X := ictx [ι s; ι s]) (exr △ (exr ∘ exl)) (tp_eq Tr (ispec (ι s))))
  | f_const _ _ _ _ _ σ0 k => Ik σ0 k
  end.

Local Notation stm := (stm C So tf_Iy).
Local Notation penv := (penv C So).

(** ** β est valide *)

Lemma beta_core {X A0 B0 W : obj[C]} (rl : B0 ^ (1 × A0 ^ 1) ~> W) (ra : W ~> B0 ^ (1 × A0 ^ 1))
  (Hr : ra ∘ rl ≈ id) (Fv : X ~> B0 ^ (1 × A0 ^ 1)) (U : X ~> A0 ^ 1) (LF : X ~> W ^ 1) :
  d1 ∘ LF ≈ rl ∘ Fv -> (eval ∘ ((ra ∘ (d1 ∘ exr)) △ exl)) ∘ ((one △ U) △ LF) ≈ eval ∘ (Fv △ (one △ U)).
Proof.
  intros E. rewrite <- comp_assoc. apply compose_respects; [reflexivity|].
  apply prod_ext; cnorm; [|reflexivity].
  rewrite E, comp_assoc, Hr. apply id_left.
Qed.

Lemma tf_beta (k : beta_idx (Sym := fsym)) :
  stm (r_lhs (beta_rules k)) (penv (r_ctx (beta_rules k)))
  ≈ stm (r_rhs (beta_rules k)) (penv (r_ctx (beta_rules k))).
Proof.
  destruct k as [a [b [c w]]]. destruct w as [a b h].
  set (ρ := penv (beta_ctx a b)).
  set (body := eta (Sym := fsym) (Spec [ι a] b) (Γ := beta_ctx a b) vz).
  apply (beta_core (r_lam Rt (So a) (So b)) (r_app Rt (So a) (So b)) (r_beta Rt (So a) (So b))).
  etransitivity;
    [exact (d1_lam0 C So tf_Iy (Γ := beta_ctx a b)
              (@Lam _ fsym (free_functional S n p hO K) a b _ (farr_i S n p a b h) _ body) ρ)|].
  etransitivity;
    [exact (symmetry (comp_assoc (r_lam Rt (So a) (So b)) exr (one (x := ictx (beta_ctx a b)) △ stms C So tf_Iy body ρ)))|].
  apply compose_respects; [reflexivity|].
  etransitivity; [exact (exr_fork (one (x := ictx (beta_ctx a b))) (stms C So tf_Iy body ρ))|].
  exact (stms_eta C So tf_Iy (Γ := beta_ctx a b) (σ := Spec [ι a] b) vz ρ).
Qed.

Definition tf_Hc Γ s (t u : Terms.tm fsym Γ s) :
  conv (free_calc S n p hO K) t u -> stm t (penv Γ) ≈ stm u (penv Γ) :=
  ccc_generated C So tf_Iy beta_rules tf_beta Hprop Γ s t u.

(** ** L'interprétation des symboles logiques est standard *)

Local Notation "p ≡ q" := (peq (H := H) p q) (at level 70).

Lemma tf_imp : reidx (tf_Iy _ c_imp) sig ≡ pimp (reidx arg1 sig) (reidx arg2 sig).
Proof. apply (chi_peq Tr). Qed.
Lemma tf_and : reidx (tf_Iy _ c_and) sig ≡ pand (reidx arg1 sig) (reidx arg2 sig).
Proof. apply (chi_peq Tr). Qed.
Lemma tf_or : reidx (tf_Iy _ c_or) sig ≡ por (reidx arg1 sig) (reidx arg2 sig).
Proof. apply (chi_peq Tr). Qed.
Lemma tf_top : reidx (tf_Iy _ c_top) sig ≡ ptop.
Proof. apply (chi_peq Tr). Qed.
Lemma tf_bot : reidx (tf_Iy _ c_bot) sig ≡ pbot.
Proof. apply (chi_peq Tr). Qed.

Lemma tf_all (k : qsort fsym n p) :
  reidx (tf_Iy _ (Order.q_all (projT1 k) (projT2 k))) sig
  ≡ tp_all Tr (ictx [Spec [ι (projT1 k)] sO]) (ispec (ι (projT1 k))) (reidx (qbody (projT1 k)) sig).
Proof. apply (chi_peq Tr). Qed.
Lemma tf_ex (k : qsort fsym n p) :
  reidx (tf_Iy _ (Order.q_ex (projT1 k) (projT2 k))) sig
  ≡ tp_ex Tr (ictx [Spec [ι (projT1 k)] sO]) (ispec (ι (projT1 k))) (reidx (qbody (projT1 k)) sig).
Proof. apply (chi_peq Tr). Qed.
Lemma tf_eq (k : qsort fsym n p) :
  reidx (tf_Iy _ (Order.q_eq (projT1 k) (projT2 k))) sig
  ≡ reidx (X := ictx [ι (projT1 k); ι (projT1 k)]) (exr △ (exr ∘ exl)) (tp_eq Tr (ispec (ι (projT1 k)))).
Proof. apply (chi_peq Tr). Qed.

(** ** Le modèle *)

Definition tripos_free_lmodel : lmodel (Free S n p hO K) C :=
  tripos_lmodel Tr (free_calc S n p hO K) sO So tf_Iy tf_Hc sig
    tf_imp tf_and tf_or tf_top tf_bot tf_all tf_ex tf_eq.

(** La version classique, pour un tripos booléen. *)
Definition tripos_freec_lmodel (Hb : tboolean Tr) : lmodel (FreeC S n p hO K) C :=
  @Build_lmodel _ _ (FreeC S n p hO K) C _ _ _
    (tmodel (free_calc S n p hO K) sO So tf_Iy tf_Hc) H
    (ttruth Tr (free_calc S n p hO K) sO So tf_Iy tf_Hc sig)
    (tripos_corder_sound Tr (free_calc S n p hO K) sO So tf_Iy tf_Hc sig
       tf_imp tf_and tf_or tf_top tf_bot tf_all tf_ex tf_eq Hb).

(** **Correction** : toute preuve dans le système libre est valide dans le
    tripos, pour l'interprétation des termes [stm]. *)
Theorem tripos_free_sound Γ Ξ φ :
  provable (Free S n p hO K) Γ Ξ φ ->
  ple (h := H) (tconj Tr sO So tf_Iy sig Ξ) (reidx (stm φ (penv Γ)) sig).
Proof.
  exact (tripos_sound Tr (free_calc S n p hO K) sO So tf_Iy tf_Hc sig
           tf_imp tf_and tf_or tf_top tf_bot tf_all tf_ex tf_eq Γ Ξ φ).
Qed.

(** Un énoncé clos prouvable est vrai dans le tripos : ⊤ ≤ ⟦φ⟧*(σ) dans H(1). *)
Corollary tripos_free_sound_closed φ :
  provable (Free S n p hO K) [] [] φ -> ple (h := H) ptop (reidx (stm φ (penv [])) sig).
Proof. apply tripos_free_sound. Qed.

End TriposFree.

(** ** Le cas (ω,ω) *)

Definition tripos_free_omega_lmodel {C : Category} {CT : @Terminal C} {CC : @Cartesian C} {CL : @Closed C CC}
  (Tr : tripos C) (S : Type) (K : spec (osrt S) -> Type) (B : S -> obj[C]) (Rt : arr_retract C)
  (Hprop : prop_homs C)
  (Ik : forall σ, K σ -> Semantics.ictx C (So Tr S omega omega B Rt) (dom σ) ~> So Tr S omega omega B Rt (cod σ)) :
  lmodel (Free_omega S K) C :=
  tripos_free_lmodel Tr S omega omega eq_refl K B Rt Hprop Ik.
