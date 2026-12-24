(** * Certificats de conversion

    Troisième brique du vérificateur certifié. Les conversions d'une
    théorie brute sont engendrées par une famille de **règles de conversion
    brutes** nommées (un contexte de métavariables et deux membres), données
    par une fonction de recherche [crule_of]. Le système de calcul est le
    système engendré par leurs élaborations ([Csys]).

    Un **certificat** est une dérivation de conversion, vérifiée sur les
    termes bruts :
    - [cc_refl] : les deux termes sont égaux ;
    - [cc_rule nm v dir] : instance de la règle [nm] par le vecteur [v],
      à la racine, dans le sens [dir] ;
    - [cc_sym], [cc_trans m] (par un terme intermédiaire [m]) ;
    - [cc_cong cs] : même tête (variable ou symbole), arguments reliés deux
      à deux, sous leurs lieurs.

    Les positions de réécriture sont implicites dans les nœuds de
    congruence. Correction ([cert_sound]) : un certificat accepté entre les
    effacements de deux formules intrinsèques donne leur conversion dans
    [Csys]. *)

From Stdlib Require Import List Eqdep_dec Bool Arith.
Import ListNotations.
From SF.Syntax Require Import Spec Terms Vectors.
From SF.Calculus Require Import System Rules.
From SF.Logic Require Import Judgment.
From SF.Checker Require Import Raw Check.

(** ** Règles et certificats bruts *)

Section RawConv.

Context {Srt : Type} (RSym : Type) (CName : Type).

Record rcrule := {
  rc_ctx : list (spec Srt);
  rc_lhs : rtm RSym;
  rc_rhs : rtm RSym
}.

Inductive ccert : Type :=
| cc_refl
| cc_rule (nm : CName) (v : rargs RSym) (dir : bool)
| cc_sym (c : ccert)
| cc_trans (m : rtm RSym) (c1 c2 : ccert)
| cc_cong (cs : ccerts)
with ccerts : Type :=
| cc_nil
| cc_cons (c : ccert) (cs : ccerts).

End RawConv.

Arguments rcrule Srt RSym : clear implicits.
Arguments rc_ctx {Srt RSym} r.
Arguments rc_lhs {Srt RSym} r.
Arguments rc_rhs {Srt RSym} r.
Arguments ccert RSym CName : clear implicits.
Arguments ccerts RSym CName : clear implicits.
Arguments cc_refl {RSym CName}.
Arguments cc_rule {RSym CName} nm v dir.
Arguments cc_sym {RSym CName} c.
Arguments cc_trans {RSym CName} m c1 c2.
Arguments cc_cong {RSym CName} cs.
Arguments cc_nil {RSym CName}.
Arguments cc_cons {RSym CName} c cs.

Scheme ccert_ind' := Induction for ccert Sort Prop
  with ccerts_ind' := Induction for ccerts Sort Prop.
Combined Scheme ccert_ccerts_ind from ccert_ind', ccerts_ind'.

(** ** Vérification *)

Section Conv.

Context {Srt : Type} (Sym : spec Srt -> Type).
Context (srt_eq_dec : forall a b : Srt, {a = b} + {a <> b}).
Context (RSym : Type) (rspec : RSym -> spec Srt) (rsym_of : forall r, Sym (rspec r)).
Context (rsym_eq_dec : forall a b : RSym, {a = b} + {a <> b}).
Context (renc : forall σ, Sym σ -> RSym).
Context (renc_spec : forall σ (c : Sym σ), rspec (renc σ c) = σ).
Context (renc_sym : forall σ (c : Sym σ),
            eq_rect _ Sym (rsym_of (renc σ c)) _ (renc_spec σ c) = c).

Context (CName : Type) (crule_of : CName -> option (rcrule Srt RSym)).

Local Notation ctx := (ctx Srt).
Local Notation rtm := (rtm RSym).
Local Notation rargs := (rargs RSym).
Local Notation elab := (elab Sym srt_eq_dec RSym rspec rsym_of).
Local Notation elab_args := (elab_args Sym srt_eq_dec RSym rspec rsym_of).
Local Notation erase := (erase Sym RSym renc).
Local Notation ccert := (ccert RSym CName).
Local Notation ccerts := (ccerts RSym CName).

(** Élaboration à une sorte donnée. *)
Definition elab_at (Γ : ctx) (t : rtm) (s : Srt) : option (tm Sym Γ s) :=
  match elab Γ t with
  | Some (existT _ s' u) =>
      match srt_eq_dec s' s with
      | left e => Some (eq_rect _ (tm Sym Γ) u _ e)
      | right _ => None
      end
  | None => None
  end.

(** Élaboration d'une règle de conversion : la sorte est celle du membre
    gauche. *)
Definition elab_crule (r : rcrule Srt RSym) : option (rule Sym) :=
  match elab (rc_ctx r) (rc_lhs r) with
  | Some (existT _ s L) =>
      match elab_at (rc_ctx r) (rc_rhs r) s with
      | Some R => Some {| r_ctx := rc_ctx r; r_sort := s; r_lhs := L; r_rhs := R |}
      | None => None
      end
  | None => None
  end.

(** La famille des règles de conversion et le système engendré. *)
Definition CIdx : Type :=
  { d : rule Sym | exists nm r, crule_of nm = Some r /\ elab_crule r = Some d }.

Definition CR (x : CIdx) : rule Sym := proj1_sig x.

Definition Csys : system Sym := generated CR.

Definition same_sort (Γ : ctx) (t u : rtm) : bool :=
  match elab Γ t, elab Γ u with
  | Some (existT _ s _), Some (existT _ s' _) => if srt_eq_dec s s' then true else false
  | _, _ => false
  end.

Fixpoint rcc (Γ : ctx) (t u : rtm) (c : ccert) {struct c} : bool :=
  match c with
  | cc_refl => rtm_eqb rsym_eq_dec t u
  | cc_rule nm v dir =>
      match crule_of nm with
      | Some r =>
          match elab_crule r with
          | Some R =>
              match elab_args Γ (r_ctx R) v with
              | Some V =>
                  let l := erase (vsubst (r_lhs R) V) in
                  let r' := erase (vsubst (r_rhs R) V) in
                  if dir then rtm_eqb rsym_eq_dec l t && rtm_eqb rsym_eq_dec r' u
                  else rtm_eqb rsym_eq_dec r' t && rtm_eqb rsym_eq_dec l u
              | None => false
              end
          | None => false
          end
      | None => false
      end
  | cc_sym c' => rcc Γ u t c'
  | cc_trans m c1 c2 => same_sort Γ t m && rcc Γ t m c1 && rcc Γ m u c2
  | cc_cong cs =>
      match t, u with
      | rvar n a, rvar n' a' =>
          Nat.eqb n n' &&
          match lookup Γ n with
          | Some (existT _ σ _) => rcc_args Γ (dom σ) a a' cs
          | None => false
          end
      | rsym f a, rsym f' a' =>
          (if rsym_eq_dec f f' then true else false) && rcc_args Γ (dom (rspec f)) a a' cs
      | _, _ => false
      end
  end
with rcc_args (Γ : ctx) (Θ : list (spec Srt)) (a a' : rargs) (cs : ccerts) {struct cs} : bool :=
  match cs with
  | cc_nil =>
      match Θ, a, a' with
      | [], rnil, rnil => true
      | _, _, _ => false
      end
  | cc_cons c cs' =>
      match Θ, a, a' with
      | σ :: Θ', rcons t a1, rcons t' a1' => rcc (dom σ ++ Γ) t t' c && rcc_args Γ Θ' a1 a1' cs'
      | _, _, _ => false
      end
  end.

Local Ltac inj H := apply (inj_pair2_eq_dec _ srt_eq_dec) in H.

Lemma rcc_sound_mut :
  (forall c Γ t u s (x y : tm Sym Γ s), rcc Γ t u c = true ->
     elab Γ t = Some (existT _ s x) -> elab Γ u = Some (existT _ s y) -> conv Csys x y) /\
  (forall cs Γ Θ a a' (A A' : args Sym Γ Θ), rcc_args Γ Θ a a' cs = true ->
     elab_args Γ Θ a = Some A -> elab_args Γ Θ a' = Some A' -> arel (conv Csys) A A').
Proof.
  apply ccert_ccerts_ind.
  - (* réflexivité *)
    intros Γ t u s x y H Ht Hu. simpl in H. apply rtm_eqb_eq in H. subst u.
    rewrite Ht in Hu. injection Hu as Hu. inj Hu. subst y. apply conv_refl.
  - (* règle *)
    intros nm v dir Γ t u s x y H Ht Hu. simpl in H.
    destruct (crule_of nm) as [r|] eqn:Er; [|discriminate].
    destruct (elab_crule r) as [R|] eqn:ER; [|discriminate].
    destruct (elab_args Γ (r_ctx R) v) as [V|]; [|discriminate].
    assert (HR : conv Csys (vsubst (r_lhs R) V) (vsubst (r_rhs R) V)).
    { apply (generated_rule_eq CR (exist _ R (ex_intro _ nm (ex_intro _ r (conj Er ER)))) R V).
      reflexivity. }
    destruct dir; apply andb_true_iff in H as [H1 H2];
      apply rtm_eqb_eq in H1, H2; subst t u;
      rewrite (elab_erase Sym srt_eq_dec RSym rspec rsym_of renc renc_spec renc_sym) in Ht, Hu;
      injection Ht as Es Ht; injection Hu as _ Hu; subst s; inj Ht; inj Hu; subst x y.
    + exact HR.
    + apply conv_sym. exact HR.
  - (* symétrie *)
    intros c IH Γ t u s x y H Ht Hu. simpl in H. apply conv_sym. eapply IH; eassumption.
  - (* transitivité *)
    intros m c1 IH1 c2 IH2 Γ t u s x y H Ht Hu. simpl in H.
    apply andb_true_iff in H as [H H2]. apply andb_true_iff in H as [H0 H1].
    unfold same_sort in H0. rewrite Ht in H0.
    destruct (elab Γ m) as [[sm M]|] eqn:Em; [|discriminate].
    destruct (srt_eq_dec s sm) as [e|]; [|discriminate]. subst sm.
    eapply conv_trans; [eapply IH1|eapply IH2]; eassumption.
  - (* congruence *)
    intros cs IH Γ t u s x y H Ht Hu. simpl in H.
    destruct t as [n a|f a], u as [n' a'|f' a']; try discriminate.
    + apply andb_true_iff in H as [En H]. apply Nat.eqb_eq in En. subst n'.
      simpl in Ht, Hu. destruct (lookup Γ n) as [[σ z]|]; [|discriminate].
      destruct (elab_args Γ (dom σ) a) as [A|] eqn:EA; [|discriminate].
      destruct (elab_args Γ (dom σ) a') as [A'|] eqn:EA'; [|discriminate].
      injection Ht as Es Ht. subst s. inj Ht. injection Hu as Hu. inj Hu. subst x y.
      apply conv_tvar. eapply IH; eassumption.
    + apply andb_true_iff in H as [Ef H].
      destruct (rsym_eq_dec f f') as [<-|]; [|discriminate].
      simpl in Ht, Hu.
      destruct (elab_args Γ (dom (rspec f)) a) as [A|] eqn:EA; [|discriminate].
      destruct (elab_args Γ (dom (rspec f)) a') as [A'|] eqn:EA'; [|discriminate].
      injection Ht as Es Ht. subst s. inj Ht. injection Hu as Hu. inj Hu. subst x y.
      apply conv_tsym. eapply IH; eassumption.
  - (* arguments vides *)
    intros Γ Θ a a' A A' H _ _. destruct Θ; [exact I|].
    simpl in H. destruct a; discriminate.
  - (* arguments *)
    intros c IHc cs IHcs Γ Θ a a' A A' H HA HA'. simpl in H.
    destruct Θ as [|σ Θ]; [discriminate|].
    destruct a as [|t a1]; [discriminate|]. destruct a' as [|t' a1']; [discriminate|].
    apply andb_true_iff in H as [Hc Hcs].
    simpl in HA, HA'.
    destruct (elab (dom σ ++ Γ) t) as [[s1 u1]|] eqn:E1; [|discriminate].
    destruct (elab_args Γ Θ a1) as [R1|] eqn:ER1; [|discriminate].
    destruct (srt_eq_dec s1 (cod σ)) as [e1|]; [|discriminate].
    destruct (elab (dom σ ++ Γ) t') as [[s2 u2]|] eqn:E2; [|discriminate].
    destruct (elab_args Γ Θ a1') as [R2|] eqn:ER2; [|discriminate].
    destruct (srt_eq_dec s2 (cod σ)) as [e2|]; [|discriminate].
    injection HA as <-. injection HA' as <-. subst s1 s2. simpl. split.
    + eapply IHc; eassumption.
    + eapply IHcs; eassumption.
Qed.

(** L'interface attendue par [Check.v] : un certificat entre les
    effacements de deux termes intrinsèques. *)
Definition conv_check {s} (Γ : ctx) (c : ccert) (x y : tm Sym Γ s) : bool :=
  rcc Γ (erase x) (erase y) c.

Theorem conv_check_sound {s} Γ c (x y : tm Sym Γ s) :
  conv_check Γ c x y = true -> conv Csys x y.
Proof.
  unfold conv_check. intros H.
  eapply (proj1 rcc_sound_mut); [exact H| |];
    apply (elab_erase Sym srt_eq_dec RSym rspec rsym_of renc renc_spec renc_sym).
Qed.

End Conv.
