(** * La partie fonctionnelle du système libre, dans toute CCC

    Le calcul du système libre ([free_calc] : β seulement) ne fait intervenir
    que λ, app et des constantes ; les connecteurs, ∀, ∃, = sont, au niveau
    du calcul, des constantes comme les autres. Il a donc un modèle dans
    **toute CCC** à homsets propositionnels, dès qu'on se donne :
    - un objet ⟦b⟧ pour chaque sorte de base ([B]) et un objet [O] pour la
      sorte des propositions ;
    - un **rétract d'exponentielle** pour les sortes flèches ([arr_retract]),
      par exemple l'exponentielle elle-même ([exp_retract]) ;
    - un morphisme pour chaque symbole autre que λ et app ([Io]).

    Les sortes flèches sont interprétées automatiquement : ⟦a → b⟧ =
    W(⟦a⟧, ⟦b⟧), λ par curryfication puis lam, app par app puis évaluation,
    et β est valide ([f_beta]) : c'est le modèle du calcul [func_model],
    par Lawvere–Lambek–Scott. Avec [exp_retract], η est valide aussi dans le
    modèle (même s'il n'est pas dans le calcul).

    [TriposFree.v] ajoute la couche logique : O ↦ Ω, et les symboles
    logiques interprétés par les morphismes caractéristiques du tripos. *)

From Category Require Import Lib Theory.Category Theory.Functor
  Structure.Terminal Structure.Cartesian Structure.Cartesian.Closed.
From Stdlib Require Import List.
Import ListNotations.
From SF.Syntax Require Import Spec Terms Eta Vectors Syn.
From SF.Calculus Require Import System Rules SynConv.
From SF.Functional Require Import Arrow Graded.
From SF.Models Require Import Semantics LLS Calculus Tripos CCCGen.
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

Section CCCFree.
Context {C : Category} {CT : @Terminal C} {CC : @Cartesian C} {CL : @Closed C CC}.
Context (S : Type) (n p : bound) (hO : inb S n p tO = true) (K : spec (srt S n p) -> Type).

Local Notation srt := (srt S n p).
Local Notation fsym := (fsym (S := S) (n := n) (p := p) hO K).

Context (B : S -> obj[C]) (O : obj[C]) (Rt : arr_retract C).

(** ** Les sortes *)

Fixpoint fsem (t : fty S) : obj[C] :=
  match t with
  | tbase b => B b
  | tO => O
  | tarr a b => r_obj Rt (fsem a) (fsem b)
  end.

Definition fSo (s : srt) : obj[C] := fsem (proj1_sig s).

Local Notation ictx := (ictx C fSo).
Local Notation ispec := (ispec C fSo).

(** ** λ et app *)

Definition lamI {a b c : srt} (w : farr S n p a b c) : ictx [Spec [ι a] b] ~> fSo c :=
  match w in farr _ _ _ a0 b0 c0 return ictx [Spec [ι a0] b0] ~> fSo c0 with
  | farr_i _ _ _ a0 b0 h => r_lam Rt _ _ ∘ exr
  end.

Definition appI {a b c : srt} (w : farr S n p a b c) : ictx [ι c; ι a] ~> fSo b :=
  match w in farr _ _ _ a0 b0 c0 return ictx [ι c0; ι a0] ~> fSo b0 with
  | farr_i _ _ _ a0 b0 h => eval ∘ ((r_app Rt _ _ ∘ (d1 ∘ exr)) △ exl)
  end.

(** Les autres symboles sont donnés. *)
Context (Io : forall σ, fsym σ -> ictx (dom σ) ~> fSo (cod σ)).

Definition fIy (σ : spec srt) (c : fsym σ) : ictx (dom σ) ~> fSo (cod σ) :=
  match c in @Free.fsym _ _ _ _ _ σ0 return ictx (dom σ0) ~> fSo (cod σ0) with
  | f_lam _ _ _ _ _ a b c w => lamI w
  | f_app _ _ _ _ _ a b c w => appI w
  | c0 => Io _ c0
  end.

Local Notation stm := (stm C fSo fIy).
Local Notation penv := (penv C fSo).

(** ** β est valide *)

Lemma beta_core {X A0 B0 W : obj[C]} (rl : B0 ^ (1 × A0 ^ 1) ~> W) (ra : W ~> B0 ^ (1 × A0 ^ 1))
  (Hr : ra ∘ rl ≈ id) (Fv : X ~> B0 ^ (1 × A0 ^ 1)) (U : X ~> A0 ^ 1) (LF : X ~> W ^ 1) :
  d1 ∘ LF ≈ rl ∘ Fv -> (eval ∘ ((ra ∘ (d1 ∘ exr)) △ exl)) ∘ ((one △ U) △ LF) ≈ eval ∘ (Fv △ (one △ U)).
Proof.
  intros E. rewrite <- comp_assoc. apply compose_respects; [reflexivity|].
  apply prod_ext; cnorm; [|reflexivity].
  rewrite E, comp_assoc, Hr. apply id_left.
Qed.

Lemma f_beta (k : beta_idx (Sym := fsym)) :
  stm (r_lhs (beta_rules k)) (penv (r_ctx (beta_rules k)))
  ≈ stm (r_rhs (beta_rules k)) (penv (r_ctx (beta_rules k))).
Proof.
  destruct k as [a [b [c w]]]. destruct w as [a b h].
  set (ρ := penv (beta_ctx a b)).
  set (body := eta (Sym := fsym) (Spec [ι a] b) (Γ := beta_ctx a b) vz).
  apply (beta_core (r_lam Rt (fSo a) (fSo b)) (r_app Rt (fSo a) (fSo b)) (r_beta Rt (fSo a) (fSo b))).
  etransitivity;
    [exact (d1_lam0 C fSo fIy (Γ := beta_ctx a b)
              (@Lam _ fsym (free_functional S n p hO K) a b _ (farr_i S n p a b h) _ body) ρ)|].
  etransitivity;
    [exact (symmetry (comp_assoc (r_lam Rt (fSo a) (fSo b)) exr (one (x := ictx (beta_ctx a b)) △ stms C fSo fIy body ρ)))|].
  apply compose_respects; [reflexivity|].
  etransitivity; [exact (exr_fork (one (x := ictx (beta_ctx a b))) (stms C fSo fIy body ρ))|].
  exact (stms_eta C fSo fIy (Γ := beta_ctx a b) (σ := Spec [ι a] b) vz ρ).
Qed.

(** Les homsets de C sont propositionnels ([CCCGen.prop_homs]) : c'est ce
    qui permet de valider β par récurrence sur la conversion. *)
Context (Hprop : prop_homs C).

Definition f_Hc Γ s (t u : Terms.tm fsym Γ s) :
  conv (free_calc S n p hO K) t u -> stm t (penv Γ) ≈ stm u (penv Γ) :=
  ccc_generated C fSo fIy beta_rules f_beta Hprop Γ s t u.

(** **Le modèle du calcul** : un morphisme de CCC depuis la catégorie
    syntaxique modulo β (Lawvere–Lambek–Scott). *)
Definition func_model : cmodel (free_calc S n p hO K) C := lls_model (free_calc S n p hO K) C fSo fIy f_Hc.

End CCCFree.
