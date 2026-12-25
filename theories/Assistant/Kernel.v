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
From SF.Syntax Require Import Spec Terms Vectors.
From SF.Calculus Require Import System.
From SF.Logic Require Import Judgment.
From SF.Extensions Require Import RuleExt.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv Local.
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
  dt_lprems : list (string * tpremise);
                                (* prémisses locales nommées, qui peuvent
                                   étendre le contexte *)
  dt_concl : rtm tsym;
  dt_proof : tproof
}.

(** Une entrée de la table des règles dérivées :

    - [dlazy d] : la preuve est revérifiée à chaque usage, à l'instance de
      sortes utilisée (règles paramétrées par des sortes) ;
    - [dchecked d] : une règle sans paramètre de sorte, **vérifiée une fois
      pour toutes** ; la table porte alors une preuve ([valid]) que sa
      vérification réussit, et le noyau l'utilise sans revérifier. *)
Inductive dentry : Type :=
| dlazy (d : dtemplate)
| dchecked (d : dtemplate).

Coercion dlazy : dtemplate >-> dentry.

Definition dentry_t (e : dentry) : dtemplate :=
  match e with dlazy d | dchecked d => d end.

(** Les règles dérivées, **la plus récente en tête** : chacune peut utiliser
    celles qui la suivent dans la liste. *)
Definition dtable : Type := list dentry.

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

(** Les données d'une instance de règle dérivée aux sortes [ps] : son
    contexte, ses hypothèses, ses prémisses locales, sa conclusion et sa
    preuve instanciés. *)
Definition derived_parts (d : dtemplate) (ps : list bty) :
  option (ctx srt * list (rtm RSym) * list (rpremise srt RSym) * rtm RSym * rproof) :=
  if Nat.eqb (List.length ps) (dt_arity d) && forallb (guard_ok n p ps) (dt_guards d) then
    match inst_specs n p ps (dt_ctx d), inst_rtms n p hO tbl ps (dt_hyps d),
          inst_prems n p hO tbl ps (map snd (dt_lprems d)),
          inst_rtm n p hO tbl ps (dt_concl d), inst_proof ps (dt_proof d) with
    | Some Γ, Some H, Some L, Some G, Some π => Some (Γ, H, L, G, π)
    | _, _, _, _, _ => None
    end
  else None.

(** Les noms des prémisses locales. *)
Fixpoint find_index (nm : string) (l : list string) : option nat :=
  match l with
  | [] => None
  | x :: l' => if String.eqb nm x then Some 0
               else match find_index nm l' with Some k => Some (S k) | None => None end
  end.

Definition loc_of (names : list string) (x : rname) : option nat :=
  match snd x with [] => find_index (fst x) names | _ => None end.

(** La règle brute d'un théorème à prémisses locales. *)
Definition loc_rrule (Γ : ctx srt) (H : list (rtm RSym)) (L : list (rpremise srt RSym)) (G : rtm RSym) :
  rrule :=
  {| rr_ctx := Γ;
     rr_prems := map (fun h => {| rp_ext := []; rp_hyps := []; rp_goal := h |}) H ++ L;
     rr_concl := G |}.

Local Notation elab_prems := (elab_prems Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) PO).

(** Vérification de la preuve d'un théorème à prémisses locales. *)
Definition check_loc (ro : rname -> option rrule) (names : list string) (Γ : ctx srt)
  (H : list (rtm RSym)) (L : list (rpremise srt RSym)) (G : rtm RSym) (π : rproof) : bool :=
  match elab_forms Γ H, elab_prems Γ L, elab_form Γ G with
  | Some H', Some L', Some G' =>
      chkL Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) (rsym_eq_dec n p hO tbl)
        (renc n p hO tbl) PO kcert kcert_check rname ro Γ L' (loc_of names) Γ (vid Γ) H' G' π
  | _, _, _ => false
  end.

(** Instance d'une règle dérivée aux sortes [ps] : la règle du théorème,
    si sa preuve instanciée est acceptée avec les règles [ro]. *)
Definition derived_inst (ro : rname -> option rrule) (d : dtemplate) (ps : list bty) :
  option rrule :=
  match derived_parts d ps with
  | Some (Γ, H, L, G, π) =>
      if check_loc ro (map fst (dt_lprems d)) Γ H L G π then Some (loc_rrule Γ H L G) else None
  | None => None
  end.

(** Instance d'une règle vérifiée une fois pour toutes : sans paramètre de
    sorte, et sans revérifier la preuve. *)
Definition checked_inst (d : dtemplate) (ps : list bty) : option rrule :=
  match ps with
  | [] => match derived_parts d [] with
          | Some (Γ, H, L, G, _) => Some (loc_rrule Γ H L G)
          | None => None
          end
  | _ => None
  end.

(** La vérification d'une règle « vérifiée une fois » avec les règles [ro]. *)
Definition entry_ok (ro : rname -> option rrule) (d : dtemplate) : bool :=
  match derived_inst ro d [] with Some _ => true | None => false end.

(** Les règles de la théorie augmentée des règles dérivées [ds]. *)
Fixpoint rules_of (ds : dtable) : rname -> option rrule :=
  match ds with
  | [] => rule_of n p hO tbl rt
  | e :: ds' => fun x =>
      if String.eqb (fst x) (dt_name (dentry_t e)) then
        match e with
        | dlazy d => derived_inst (rules_of ds') d (snd x)
        | dchecked d => checked_inst d (snd x)
        end
      else rules_of ds' x
  end.

(** La table est valide si chaque règle « vérifiée une fois » l'a été,
    avec les règles plus anciennes. *)
Fixpoint valid (ds : dtable) : Prop :=
  match ds with
  | [] => True
  | dlazy _ :: ds' => valid ds'
  | dchecked d :: ds' => entry_ok (rules_of ds') d = true /\ valid ds'
  end.

(** La validité, calculée : à établir par [vm_compute] dans les fichiers
    générés (en une fois, ou entrée par entrée avec [valid]). *)
Fixpoint valid_b (ds : dtable) : bool :=
  match ds with
  | [] => true
  | dlazy _ :: ds' => valid_b ds'
  | dchecked d :: ds' => entry_ok (rules_of ds') d && valid_b ds'
  end.

Lemma valid_b_valid ds : valid_b ds = true -> valid ds.
Proof.
  induction ds as [|[d|d] ds IH]; cbn; [auto|auto|].
  intros H. apply andb_prop in H as [H1 H2]. auto.
Qed.

Lemma elab_prems_app Θ (l l' : list (rpremise srt RSym)) L L' :
  elab_prems Θ l = Some L -> elab_prems Θ l' = Some L' -> elab_prems Θ (l ++ l') = Some (L ++ L').
Proof.
  revert L; induction l as [|q l IH]; intros L E E'; cbn [app elab_prems] in *.
  - injection E as <-. exact E'.
  - destruct (Check.elab_prem _ _ _ _ _ _ Θ q) as [q'|]; [|discriminate].
    destruct (elab_prems Θ l) as [L0|]; [|discriminate].
    injection E as <-. rewrite (IH L0 eq_refl E'). reflexivity.
Qed.

(** Une instance dont la preuve est acceptée donne une règle admissible. *)
Lemma parts_admissible ro names Γ0 H L G π dr :
  check_loc ro names Γ0 H L G π = true ->
  elab_rule Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) PO (loc_rrule Γ0 H L G) = Some dr ->
  admissible PO KC (Fam ro) dr.
Proof.
  unfold check_loc. intros Ec Er.
  destruct (elab_forms Γ0 H) as [H'|] eqn:EH; [|discriminate].
  destruct (elab_prems Γ0 L) as [L'|] eqn:EL; [|discriminate].
  destruct (elab_form Γ0 G) as [G'|] eqn:EG; [|discriminate].
  unfold loc_rrule, elab_rule in Er; cbn [rr_ctx rr_prems rr_concl] in Er.
  rewrite (elab_prems_app _ _ _ _ _ (elab_prems_thm Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) PO
                                       Γ0 H H' EH) EL), EG in Er.
  injection Er as <-.
  exact (chkL_admissible Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) (rsym_eq_dec n p hO tbl)
           (renc n p hO tbl) (renc_spec n p hO tbl) (renc_sym n p hO tbl) KC PO kcert kcert_check kcert_sound
           rname ro Γ0 L' (loc_of names) H' G' π Ec).
Qed.

(** Une règle dérivée acceptée est admissible : on l'élimine. *)
Lemma fam_step e ds Γ Ξ φ : valid (e :: ds) ->
  deriv KC PO (Fam (rules_of (e :: ds))) Γ Ξ φ -> deriv KC PO (Fam (rules_of ds)) Γ Ξ φ.
Proof.
  intros Hv. apply (deriv_admissible PO KC KC); [intros ? ? ? ? h; exact h|].
  intros [dr [x [r [Ex Er]]]]. unfold Fam at 2, Rfam; cbn [proj1_sig].
  cbn [rules_of] in Ex. destruct (String.eqb (fst x) (dt_name (dentry_t e))).
  - destruct e as [d|d].
    + unfold derived_inst in Ex.
      destruct (derived_parts d (snd x)) as [[[[[Γ0 H] L] G] π]|] eqn:Ep; [|discriminate].
      destruct (check_loc (rules_of ds) (map fst (dt_lprems d)) Γ0 H L G π) eqn:Ec; [|discriminate].
      injection Ex as <-. exact (parts_admissible _ _ _ _ _ _ _ _ Ec Er).
    + destruct Hv as [Hok _]. unfold entry_ok, derived_inst in Hok.
      unfold checked_inst in Ex. destruct (snd x) as [|? ?]; [|discriminate].
      destruct (derived_parts d []) as [[[[[Γ0 H] L] G] π]|] eqn:Ep; [|discriminate].
      destruct (check_loc (rules_of ds) (map fst (dt_lprems d)) Γ0 H L G π) eqn:Ec; [|discriminate].
      injection Ex as <-. exact (parts_admissible _ _ _ _ _ _ _ _ Ec Er).
  - exact (admissible_rule PO KC (Fam (rules_of ds))
             (exist _ dr (ex_intro _ x (ex_intro _ r (conj Ex Er))))).
Qed.

Lemma valid_tail e ds : valid (e :: ds) -> valid ds.
Proof. destruct e; cbn; [auto | intros [_ H]; exact H]. Qed.

Lemma fam_base ds Γ Ξ φ : valid ds ->
  deriv KC PO (Fam (rules_of ds)) Γ Ξ φ -> deriv KC PO KR Γ Ξ φ.
Proof.
  revert Γ Ξ φ; induction ds as [|e ds IH]; intros Γ Ξ φ Hv D; [exact D|].
  apply (IH _ _ _ (valid_tail e ds Hv)), (fam_step e ds _ _ _ Hv), D.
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

Theorem kcheck_sound ds (Hv : valid ds) Γ Ξ φ π : kcheck ds Γ Ξ φ π = true -> kprovable Γ Ξ φ.
Proof.
  unfold kcheck, kprovable.
  destruct (inst_rtms n p hO tbl [] Ξ) as [Ξr|]; [|discriminate].
  destruct (inst_rtm n p hO tbl [] φ) as [φr|]; [|discriminate].
  destruct (inst_proof [] π) as [πr|]; [|discriminate].
  intros H. apply check_with_sound in H as [Ξ' [φ' [E1 [E2 D]]]].
  rewrite E1, E2. exact (fam_base ds _ _ _ Hv D).
Qed.

(** ** Les théorèmes d'une table validée

    Le jugement d'un gabarit clos en sortes, contexte compris : c'est
    l'énoncé des théorèmes des fichiers générés. Une entrée vérifiée une
    fois ([dchecked]) d'une table valide est un théorème de la théorie de
    base : les fichiers générés établissent la validité de la table en une
    fois ([valid_b_valid], [vm_compute]), puis chaque théorème sans calcul. *)

Definition tprovable (G : list sspec) (Ξ : list (rtm tsym)) (φ : rtm tsym) : Prop :=
  match inst_specs n p [] G with Some Γ => kprovable Γ Ξ φ | None => False end.

(** Sans prémisse locale, la preuve acceptée est une dérivation. *)
Lemma check_loc_nil ro names Γ H G π :
  check_loc ro names Γ H [] G π = true ->
  exists H' G', elab_forms Γ H = Some H' /\ elab_form Γ G = Some G' /\ deriv KC PO (Fam ro) Γ H' G'.
Proof.
  unfold check_loc. destruct (elab_forms Γ H) as [H'|]; [|discriminate].
  cbn [elab_prems]. destruct (elab_form Γ G) as [G'|]; [|discriminate].
  intros Ec. exists H', G'. split; [reflexivity|split; [reflexivity|]].
  pose proof (proj1 (chkL_sound_mut Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl)
                      (rsym_eq_dec n p hO tbl) (renc n p hO tbl) (renc_spec n p hO tbl) (renc_sym n p hO tbl)
                      KC PO kcert kcert_check kcert_sound rname ro Γ [] (loc_of names)) _ _ _ _ _ Ec Γ (vid Γ) H')
    as D.
  rewrite vsubst_vid in D. apply D.
  - intros ψ Hψ. rewrite vsubst_vid. apply d_ax, Hψ.
  - intros [|k] q Hk; discriminate.
Qed.

Lemma entry_provable d ds : dt_lprems d = [] -> valid (dchecked d :: ds) ->
  tprovable (dt_ctx d) (dt_hyps d) (dt_concl d).
Proof.
  intros Hl Hv. pose proof (valid_tail _ _ Hv) as Hv'.
  destruct Hv as [Hok _]. unfold entry_ok, derived_inst in Hok.
  destruct (derived_parts d []) as [[[[[Γ0 H] L] G] π]|] eqn:Ep; [|discriminate].
  destruct (check_loc (rules_of ds) (map fst (dt_lprems d)) Γ0 H L G π) eqn:Ec; [|discriminate].
  revert Ep. unfold derived_parts, tprovable, kprovable. rewrite Hl. cbn [map inst_prems].
  destruct (Nat.eqb (List.length (@nil bty)) (dt_arity d) && forallb (guard_ok n p []) (dt_guards d));
    [|discriminate].
  destruct (inst_specs n p [] (dt_ctx d)) as [Γ|]; [|discriminate].
  destruct (inst_rtms n p hO tbl [] (dt_hyps d)) as [Hr|]; [|discriminate].
  destruct (inst_rtm n p hO tbl [] (dt_concl d)) as [Gr|]; [|discriminate].
  destruct (inst_proof [] (dt_proof d)); [|discriminate].
  intros Ep. injection Ep as <- <- <- <- <-.
  apply check_loc_nil in Ec as [Ξ' [φ' [E1 [E2 D]]]].
  rewrite E1, E2. exact (fam_base ds _ _ _ Hv' D).
Qed.

Lemma valid_provable ds k d : valid ds -> nth_error ds k = Some (dchecked d) -> dt_lprems d = [] ->
  tprovable (dt_ctx d) (dt_hyps d) (dt_concl d).
Proof.
  revert k; induction ds as [|e ds IH]; intros [|k] Hv E Hl; cbn in E; try discriminate.
  - injection E as ->. exact (entry_provable d ds Hl Hv).
  - exact (IH k (valid_tail e ds Hv) E Hl).
Qed.

(** ** Contrôles pour le front-end

    Des tests booléens, sans énoncé de correction : le front-end s'en sert
    pour confronter son élaboration à celle du noyau (un énoncé, une règle
    sans paramètre de sorte, une conversion sans paramètre de sorte). *)

Definition kform_ok (G : list sspec) (Hs : list (rtm tsym)) (φ : rtm tsym) : bool :=
  match inst_specs n p [] G, inst_rtms n p hO tbl [] Hs, inst_rtm n p hO tbl [] φ with
  | Some Γ, Some Hr, Some φr =>
      match elab_forms Γ Hr, elab_form Γ φr with
      | Some _, Some _ => true
      | _, _ => false
      end
  | _, _, _ => false
  end.

Definition krule_ok (nm : string) : bool :=
  match rule_of n p hO tbl rt (nm, []) with
  | Some r =>
      match elab_rule Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) PO r with
      | Some _ => true
      | None => false
      end
  | None => false
  end.

Definition kconv_ok (nm : string) : bool :=
  match crule_of n p hO tbl ct (nm, []) with
  | Some r =>
      match elab_crule Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) r with
      | Some _ => true
      | None => false
      end
  | None => false
  end.

End Kernel.
