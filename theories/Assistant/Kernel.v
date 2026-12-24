(** * Le noyau de l'assistant : vérification d'une théorie décrite par tables

    Une théorie est donnée par trois tables : les constantes ([table]), les
    gabarits de conversions ([ctable], qui contient β et, plus tard, les
    règles δ des définitions) et les gabarits de règles de déduction
    ([rtable]). Son système de calcul est le système engendré par les
    conversions ([Csys]) ; ses certificats de conversion sont ceux de
    [Checker/Conv.v].

    Le front-end émet des jugements, des preuves et des certificats sur des
    **gabarits clos** (symboles [tsym] dont les sortes sont écrites sans
    variable) et des noms de règles (nom de gabarit, sortes). Le noyau les
    instancie, puis appelle le vérificateur de [Check.v].

    La correction ([kcheck_sound]) conclut à [kprovable] : « le jugement
    s'élabore, et il est dérivable dans la théorie ». C'est l'énoncé des
    théorèmes dans les fichiers Rocq générés.

    **Règles dérivées** (phase 3). Un théorème Θ | H ⊢ G d'un fichier
    [formal], éventuellement paramétré par des sortes, devient une règle
    (les variables de Θ sont ses métavariables, ses hypothèses des
    prémisses) que les preuves suivantes peuvent appliquer par son nom. Une
    règle dérivée porte sa preuve gabarit, et le noyau ne l'accepte, à
    chaque instance de sortes utilisée, qu'après avoir vérifié la preuve
    instanciée avec les règles plus anciennes ([rules_of]). La règle est
    alors admissible ([thm_rule_admissible]) : une preuve qui utilise des
    règles dérivées se recolle en une dérivation dans la théorie de base
    ([fam_base]), et [kcheck_sound] conclut toujours à [kprovable], dans
    la théorie de départ. Les définitions δ (d'une [theory] comme d'un
    [formal]) ne demandent rien de plus : ce sont des entrées des tables de
    constantes et de conversions. *)

From Stdlib Require Import List String Bool.
Import ListNotations.
From SF.Syntax Require Import Spec Terms.
From SF.Calculus Require Import System.
From SF.Logic Require Import Judgment.
From SF.Extensions Require Import RuleExt.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig.

(** Preuves gabarits : symboles [tsym], noms de règles et de conversions
    gabarits ([tname]), instanciés par les paramètres de sorte. *)
Notation tproof := (Check.rproof tsym (ccert tsym tname) tname).
Notation tproofs := (Check.rproofs tsym (ccert tsym tname) tname).

(** Une règle dérivée : un théorème Θ | H ⊢ G paramétré par des sortes, et
    sa preuve. *)
Record dtemplate : Type := {
  dt_name : string;
  dt_arity : nat;
  dt_guards : list guard;
  dt_ctx : list sspec;          (* métavariables et variables du théorème *)
  dt_hyps : list (rtm tsym);    (* hypothèses : les prémisses de la règle *)
  dt_concl : rtm tsym;
  dt_proof : tproof
}.

(** Les règles dérivées, **la plus récente en tête** : chacune peut utiliser
    celles qui la suivent dans la liste. *)
Definition dtable : Type := list dtemplate.

Section Kernel.

Context (n p : bound) (hO : inb string n p tO = true).
Context (tbl : table) (ct : ctable) (rt : rtable).

Local Notation srt := (srt string n p).
Local Notation Sym := (Sym n p hO tbl).
Local Notation RSym := (RSym n p hO tbl).
Local Notation PO := (sO (S := string) (n := n) (p := p) hO).

(** Le système de calcul de la théorie. *)
Definition KC : system Sym :=
  Csys Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) rname (crule_of n p hO tbl ct).

Definition kcert := ccert RSym rname.

Definition kcert_check (Γ : ctx srt) (c : kcert) (φ ψ : form Sym PO Γ) : bool :=
  conv_check Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) (rsym_eq_dec n p hO tbl)
    (renc n p hO tbl) rname (crule_of n p hO tbl ct) Γ c φ ψ.

Lemma kcert_sound Γ c (φ ψ : form Sym PO Γ) : kcert_check Γ c φ ψ = true -> conv KC φ ψ.
Proof.
  apply (conv_check_sound Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl)
           (rsym_eq_dec n p hO tbl) (renc n p hO tbl) (renc_spec n p hO tbl) (renc_sym n p hO tbl)).
Qed.

Local Notation rproof := (rproof RSym kcert rname).

(** Instanciation d'une preuve gabarit par des sortes. *)
Fixpoint inst_proof (ps : list bty) (π : tproof) : option rproof :=
  match π with
  | pax k => Some (pax k)
  | pconv c ψ π' =>
      match inst_cert n p hO tbl ps c, inst_rtm n p hO tbl ps ψ, inst_proof ps π' with
      | Some c', Some ψ', Some π'' => Some (pconv c' ψ' π'')
      | _, _, _ => None
      end
  | prule i v ps' =>
      match inst_tname ps i, inst_rargs n p hO tbl ps v, inst_proofs ps ps' with
      | Some i', Some v', Some ps'' => Some (prule i' v' ps'')
      | _, _, _ => None
      end
  end
with inst_proofs (ps : list bty) (l : tproofs) : option (Check.rproofs RSym kcert rname) :=
  match l with
  | pnil => Some pnil
  | pcons π l' =>
      match inst_proof ps π, inst_proofs ps l' with
      | Some π', Some l'' => Some (pcons π' l'')
      | _, _ => None
      end
  end.

Local Notation rrule := (rrule srt RSym).
Local Notation elab_forms := (elab_forms Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) PO).
Local Notation elab_form := (elab_form Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) PO).

(** La famille de règles intrinsèque d'une fonction de recherche. *)
Definition Fam (ro : rname -> option rrule) :=
  Rfam Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) PO rname ro.

(** Les règles de déduction de la théorie (sans règle dérivée). *)
Definition KR := Fam (rule_of n p hO tbl rt).

(** Vérification d'un jugement brut avec une fonction de recherche. *)
Definition check_with (ro : rname -> option rrule) (Γ : ctx srt) (Ξ : list (rtm RSym))
  (φ : rtm RSym) (π : rproof) : bool :=
  check_judgment Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl)
    (rsym_eq_dec n p hO tbl) (renc n p hO tbl) PO kcert kcert_check rname ro Γ Ξ φ π.

Lemma check_with_sound ro Γ Ξ φ π :
  check_with ro Γ Ξ φ π = true ->
  exists Ξ' φ', elab_forms Γ Ξ = Some Ξ' /\ elab_form Γ φ = Some φ' /\
                deriv KC PO (Fam ro) Γ Ξ' φ'.
Proof.
  apply (check_judgment_sound Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl)
           (rsym_eq_dec n p hO tbl) (renc n p hO tbl) (renc_spec n p hO tbl)
           (renc_sym n p hO tbl) KC PO kcert kcert_check kcert_sound rname ro).
Qed.

(** Instance d'une règle dérivée aux sortes [ps] : la règle du théorème,
    si sa preuve instanciée est acceptée avec les règles [ro]. *)
Definition derived_inst (ro : rname -> option rrule) (d : dtemplate) (ps : list bty) :
  option rrule :=
  if Nat.eqb (List.length ps) (dt_arity d) && forallb (guard_ok n p ps) (dt_guards d) then
    match inst_specs n p ps (dt_ctx d), inst_rtms n p hO tbl ps (dt_hyps d),
          inst_rtm n p hO tbl ps (dt_concl d), inst_proof ps (dt_proof d) with
    | Some Γ, Some H, Some G, Some π =>
        if check_with ro Γ H G π then Some (thm_rrule Γ H G) else None
    | _, _, _, _ => None
    end
  else None.

(** Les règles de la théorie augmentée des règles dérivées [ds]. *)
Fixpoint rules_of (ds : dtable) : rname -> option rrule :=
  match ds with
  | [] => rule_of n p hO tbl rt
  | d :: ds' => fun x =>
      if String.eqb (fst x) (dt_name d) then derived_inst (rules_of ds') d (snd x)
      else rules_of ds' x
  end.

(** Une règle dérivée acceptée est admissible : on l'élimine. *)
Lemma fam_step d ds Γ Ξ φ :
  deriv KC PO (Fam (rules_of (d :: ds))) Γ Ξ φ -> deriv KC PO (Fam (rules_of ds)) Γ Ξ φ.
Proof.
  apply (deriv_admissible PO KC KC); [intros ? ? ? ? h; exact h|].
  intros [dr [x [r [Ex Er]]]]. unfold Fam at 2, Rfam; cbn [proj1_sig].
  cbn [rules_of] in Ex. destruct (String.eqb (fst x) (dt_name d)).
  - unfold derived_inst in Ex.
    destruct (_ && _); [|discriminate].
    destruct (inst_specs n p (snd x) (dt_ctx d)) as [Γ0|]; [|discriminate].
    destruct (inst_rtms n p hO tbl (snd x) (dt_hyps d)) as [H|]; [|discriminate].
    destruct (inst_rtm n p hO tbl (snd x) (dt_concl d)) as [G|]; [|discriminate].
    destruct (inst_proof (snd x) (dt_proof d)) as [π|]; [|discriminate].
    destruct (check_with (rules_of ds) Γ0 H G π) eqn:Ec; [|discriminate].
    injection Ex as <-.
    apply check_with_sound in Ec as [H' [G' [EH [EG D]]]].
    rewrite (elab_rule_thm Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) PO
               Γ0 H G H' G' EH EG) in Er.
    injection Er as <-. apply thm_rule_admissible, D.
  - exact (admissible_rule PO KC (Fam (rules_of ds))
             (exist _ dr (ex_intro _ x (ex_intro _ r (conj Ex Er))))).
Qed.

Lemma fam_base ds Γ Ξ φ : deriv KC PO (Fam (rules_of ds)) Γ Ξ φ -> deriv KC PO KR Γ Ξ φ.
Proof.
  revert Γ Ξ φ; induction ds as [|d ds IH]; intros Γ Ξ φ D; [exact D|].
  apply IH, (fam_step d ds), D.
Qed.

(** Le jugement (gabarit) Γ | Ξ ⊢ φ est dérivable dans la théorie. *)
Definition kprovable (Γ : ctx srt) (Ξ : list (rtm tsym)) (φ : rtm tsym) : Prop :=
  match inst_rtms n p hO tbl [] Ξ, inst_rtm n p hO tbl [] φ with
  | Some Ξr, Some φr =>
      match elab_forms Γ Ξr, elab_form Γ φr with
      | Some Ξ', Some φ' => deriv KC PO KR Γ Ξ' φ'
      | _, _ => False
      end
  | _, _ => False
  end.

(** Le vérificateur, avec les règles dérivées [ds]. *)
Definition kcheck (ds : dtable) (Γ : ctx srt) (Ξ : list (rtm tsym)) (φ : rtm tsym) (π : tproof) : bool :=
  match inst_rtms n p hO tbl [] Ξ, inst_rtm n p hO tbl [] φ, inst_proof [] π with
  | Some Ξr, Some φr, Some πr => check_with (rules_of ds) Γ Ξr φr πr
  | _, _, _ => false
  end.

Theorem kcheck_sound ds Γ Ξ φ π : kcheck ds Γ Ξ φ π = true -> kprovable Γ Ξ φ.
Proof.
  unfold kcheck, kprovable.
  destruct (inst_rtms n p hO tbl [] Ξ) as [Ξr|]; [|discriminate].
  destruct (inst_rtm n p hO tbl [] φ) as [φr|]; [|discriminate].
  destruct (inst_proof [] π) as [πr|]; [|discriminate].
  intros H. apply check_with_sound in H as [Ξ' [φ' [E1 [E2 D]]]].
  rewrite E1, E2. exact (fam_base ds _ _ _ D).
Qed.

End Kernel.
