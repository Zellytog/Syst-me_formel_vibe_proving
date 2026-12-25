(** * Exemple de bout en bout : HA à l'ordre (2,1), écrit à la main

    Ce que le compilateur produira à partir de [assistant/corpus/arith.sig]
    et [ha.theory] : une table de symboles et une table de règles, puis des
    preuves (gabarits clos) vérifiées par [kcheck] sous [vm_compute].
    Les conversions sont β (prélude), les deux règles de [rec] et les δ
    des définitions de la théorie ([add], [mul], [le]) ; les preuves qui en
    ont besoin portent des certificats de conversion. La dernière partie
    reprend [arith_base.formal] : une abréviation locale ([double]), des
    théorèmes devenus règles dérivées, dont une règle paramétrée par une
    sorte ([eq_sym{s}]). *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Syntax Require Import Spec Terms.
From SF.Calculus Require Import System.
From SF.Logic Require Import Judgment.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel.

Local Open Scope string_scope.

(** ** La signature [Arith] *)

Definition N : sexp := sB "N".

Definition arith_table : table := [
  {| sd_name := "zero"; sd_arity := 0; sd_guards := []; sd_spec := sι N |};
  {| sd_name := "succ"; sd_arity := 0; sd_guards := []; sd_spec := SSpec [sι N] N |};
  {| sd_name := "rec"; sd_arity := 1; sd_guards := [gData (sV 0)];
     sd_spec := SSpec [sι (sV 0); SSpec [sι N; sι (sV 0)] (sV 0); sι N] (sV 0) |}
].

Notation v i := (rvar i rnil).
Definition tzero : rtm tsym := rsym (tConst "zero" []) rnil.
Definition tsucc (t : rtm tsym) : rtm tsym := rsym (tConst "succ" []) (rcons t rnil).
Definition trec (s : sexp) (z st m : rtm tsym) : rtm tsym :=
  rsym (tConst "rec" [s]) (rcons z (rcons st (rcons m rnil))).
Definition tlam (a b : sexp) (body : rtm tsym) : rtm tsym := rsym (tLam a b) (rcons body rnil).
Definition tapp (a b : sexp) (f u : rtm tsym) : rtm tsym := rsym (tApp a b) (rcons f (rcons u rnil)).

(** ** Les définitions de la théorie [HA]

    add(m, n) := rec{N}(m, k r. succ(r), n), mul(m, n) := rec{N}(zero,
    k r. add(r, m), n), le(m, n) := ∃k. add(m, k) = n : trois constantes et
    leurs conversions δ. *)

Definition tadd (a b : rtm tsym) : rtm tsym := rsym (tConst "add" []) (rcons a (rcons b rnil)).
Definition tmul (a b : rtm tsym) : rtm tsym := rsym (tConst "mul" []) (rcons a (rcons b rnil)).
Definition tle (a b : rtm tsym) : rtm tsym := rsym (tConst "le" []) (rcons a (rcons b rnil)).

Definition def_decl (nm : string) (D : list sspec) (c : sexp) : sdecl :=
  {| sd_name := nm; sd_arity := 0; sd_guards := []; sd_spec := SSpec D c |}.

Definition delta (nm : string) (D : list sspec) (lhs rhs : rtm tsym) : ctemplate :=
  {| ct_name := nm; ct_arity := 0; ct_guards := []; ct_ctx := D; ct_lhs := lhs; ct_rhs := rhs |}.

Definition NN := [sι N; sι N].

Definition ha_defs : table :=
  [def_decl "add" NN N; def_decl "mul" NN N; def_decl "le" NN sOO].

(** m = 0, n = 1 ; sous k r : m = 2, n = 3 ; sous ∃k : m = 1, n = 2. *)
Definition ha_deltas : ctable := [
  delta "add" NN (tadd (v 0) (v 1)) (trec N (v 0) (tsucc (v 1)) (v 1));
  delta "mul" NN (tmul (v 0) (v 1)) (trec N tzero (tadd (v 1) (v 2)) (v 1));
  delta "le" NN (tle (v 0) (v 1)) (tex N (teq N (tadd (v 1) (v 0)) (v 2)))
].

(** ** Les conversions de [Arith] *)

(** rec_zero{s} : z = 0, st = 1 ; sous n r, st = 3. *)
Definition rec_zero : ctemplate :=
  {| ct_name := "rec_zero"; ct_arity := 1; ct_guards := [gData (sV 0)];
     ct_ctx := [sι (sV 0); SSpec [sι N; sι (sV 0)] (sV 0)];
     ct_lhs := trec (sV 0) (v 0) (rvar 3 (rcons (v 0) (rcons (v 1) rnil))) tzero;
     ct_rhs := v 0 |}.

(** rec_succ{s} : z = 0, st = 1, m = 2 ; sous n r, st = 3. *)
Definition rec_succ : ctemplate :=
  {| ct_name := "rec_succ"; ct_arity := 1; ct_guards := [gData (sV 0)];
     ct_ctx := [sι (sV 0); SSpec [sι N; sι (sV 0)] (sV 0); sι N];
     ct_lhs := trec (sV 0) (v 0) (rvar 3 (rcons (v 0) (rcons (v 1) rnil))) (tsucc (v 2));
     ct_rhs := rvar 1 (rcons (v 2)
                 (rcons (trec (sV 0) (v 0) (rvar 3 (rcons (v 0) (rcons (v 1) rnil))) (v 2)) rnil)) |}.

Definition arith_convs : ctable := (conv_prelude ++ [rec_zero; rec_succ])%list.

(** ** La théorie [HA] *)

Definition ha_rules : rtable := (intuitionistic_prelude ++ [
  rule0 "succ_neq_zero" [] []
        (tall N (timp (teq N (tsucc (v 0)) tzero) tbot));
  rule0 "succ_inj" [] []
        (tall N (tall N (timp (teq N (tsucc (v 1)) (tsucc (v 0))) (teq N (v 1) (v 0)))));
  (* récurrence : P = 0, t = 1 ; sous k, P = 1. *)
  rule0 "induction" [SSpec [sι N] sOO; sι N]
        [prem [] [] (tapp1 0 tzero); prem [sι N] [tapp1 1 (v 0)] (tapp1 1 (tsucc (v 0)))]
        (tapp1 0 (v 1))
])%list.

(** ** L'ordre (2,1) et le noyau *)

Definition n2 : bound := fin 2.
Definition p1 : bound := fin 1.
Definition hO21 : inb string n2 p1 tO = true := eq_refl.

Definition ha_table : table := (arith_table ++ ha_defs)%list.
Definition ha_convs : ctable := (arith_convs ++ ha_deltas)%list.

Definition ha_check := kcheck n2 p1 hO21 ha_table ha_convs ha_rules [].
Definition HA_provable := kprovable n2 p1 hO21 ha_table ha_convs ha_rules.

Notation TP := tproof.

Definition R (nm : string) (ps : list sexp) : tname := (nm, ps).

(** ** Preuves *)

(** ⊢ ∀n. n = n, par ∀I et la réflexivité. *)
Definition refl_stmt : rtm tsym := tall N (teq N (v 0) (v 0)).
Definition refl_proof : TP :=
  prule (R "all_I" [N]) (rcons (teq N (v 0) (v 0)) rnil)
    (pcons (prule (R "eq_refl" [N]) (rcons (v 0) rnil) pnil) pnil).

Theorem refl_all : HA_provable [] [] refl_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 ha_table ha_convs ha_rules [] I) with (π := refl_proof). vm_compute. reflexivity. Qed.

(** La même par récurrence : P(k) := k = k. *)
Definition ind_proof : TP :=
  prule (R "all_I" [N]) (rcons (teq N (v 0) (v 0)) rnil)
    (pcons
       (prule (R "induction" []) (rcons (teq N (v 0) (v 0)) (rcons (v 0) rnil))
          (pcons (prule (R "eq_refl" [N]) (rcons tzero rnil) pnil)
          (pcons (prule (R "eq_refl" [N]) (rcons (tsucc (v 0)) rnil) pnil)
           pnil)))
     pnil).

Theorem refl_all_ind : HA_provable [] [] refl_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 ha_table ha_convs ha_rules [] I) with (π := ind_proof). vm_compute. reflexivity. Qed.

(** ⊢ succ(0) = 0 ⇒ ⊥, par l'axiome et ∀E. *)
Definition sz_stmt : rtm tsym := timp (teq N (tsucc tzero) tzero) tbot.
Definition sz_proof : TP :=
  prule (R "all_E" [N])
    (rcons (timp (teq N (tsucc (v 0)) tzero) tbot) (rcons tzero rnil))
    (pcons (prule (R "succ_neq_zero" []) rnil pnil) pnil).

Theorem succ_zero_neq : HA_provable [] [] sz_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 ha_table ha_convs ha_rules [] I) with (π := sz_proof). vm_compute. reflexivity. Qed.

(** ** Preuves par conversion *)

(** β : ⊢ (λx. succ(x)) 0 = succ(0). On prouve succ(0) = succ(0), puis le
    certificat relie cette formule au but : congruence sur =, β à gauche
    (lu de droite à gauche), réflexivité à droite. *)
Definition beta_stmt : rtm tsym :=
  teq N (tapp N N (tlam N N (tsucc (v 0))) tzero) (tsucc tzero).
Definition beta_proof : TP :=
  pconv (cc_cong (cc_cons (cc_sym (cc_rule (R "beta" [N; N]) (rcons (tsucc (v 0)) (rcons tzero rnil)) true))
                 (cc_cons cc_refl cc_nil)))
        (teq N (tsucc tzero) (tsucc tzero))
        (prule (R "eq_refl" [N]) (rcons (tsucc tzero) rnil) pnil).

Theorem beta_example : HA_provable [] [] beta_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 ha_table ha_convs ha_rules [] I) with (π := beta_proof). vm_compute. reflexivity. Qed.

(** Un pas de rec : ⊢ rec{N}(0, n r. succ(r), 0) = 0. *)
Definition st_succ : rtm tsym := tsucc (v 1).     (* n r. succ(r) *)
Definition rz_stmt : rtm tsym := teq N (trec N tzero st_succ tzero) tzero.
Definition rz_proof : TP :=
  pconv (cc_cong (cc_cons (cc_sym (cc_rule (R "rec_zero" [N]) (rcons tzero (rcons st_succ rnil)) true))
                 (cc_cons cc_refl cc_nil)))
        (teq N tzero tzero)
        (prule (R "eq_refl" [N]) (rcons tzero rnil) pnil).

Theorem rec_zero_example : HA_provable [] [] rz_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 ha_table ha_convs ha_rules [] I) with (π := rz_proof). vm_compute. reflexivity. Qed.

(** Deux pas : ⊢ rec{N}(0, n r. succ(r), succ(0)) = succ(0), par
    rec_succ puis rec_zero sous succ (transitivité par le terme
    intermédiaire succ(rec{N}(0, n r. succ(r), 0))). *)
Definition rs_stmt : rtm tsym := teq N (trec N tzero st_succ (tsucc tzero)) (tsucc tzero).
Definition rs_mid : rtm tsym := tsucc (trec N tzero st_succ tzero).
Definition rs_proof : TP :=
  pconv (cc_cong
           (cc_cons
              (cc_sym (cc_trans rs_mid
                         (cc_rule (R "rec_succ" [N]) (rcons tzero (rcons st_succ (rcons tzero rnil))) true)
                         (cc_cong (cc_cons (cc_rule (R "rec_zero" [N]) (rcons tzero (rcons st_succ rnil)) true)
                                   cc_nil))))
              (cc_cons cc_refl cc_nil)))
        (teq N (tsucc tzero) (tsucc tzero))
        (prule (R "eq_refl" [N]) (rcons (tsucc tzero) rnil) pnil).

Theorem rec_succ_example : HA_provable [] [] rs_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 ha_table ha_convs ha_rules [] I) with (π := rs_proof). vm_compute. reflexivity. Qed.

(** ** Rejets *)

(** Un certificat faux : rec_zero ne s'applique pas à succ(0). *)
Example reject_cert :
  ha_check [] [] (teq N (trec N tzero st_succ (tsucc tzero)) tzero)
    (pconv (cc_cong (cc_cons (cc_sym (cc_rule (R "rec_zero" [N]) (rcons tzero (rcons st_succ rnil)) true))
                    (cc_cons cc_refl cc_nil)))
           (teq N tzero tzero) (prule (R "eq_refl" [N]) (rcons tzero rnil) pnil)) = false.
Proof. vm_compute. reflexivity. Qed.


(** Une preuve qui ne prouve pas l'énoncé. *)
Example reject_wrong : ha_check [] [] (tall N (teq N (v 0) tzero)) refl_proof = false.
Proof. vm_compute. reflexivity. Qed.

(** À l'ordre (2,1), N → O est de bord : ∀ sur N → O n'existe pas, et
    la règle ∀I à cette sorte ne s'instancie pas. *)
Definition NO : sexp := sArr N sOO.
Example reject_order :
  ha_check [] [] (tall NO ttop) (prule (R "all_I" [sArr N sOO]) (rcons ttop rnil)
                                       (pcons (prule (R "top_I" []) rnil pnil) pnil)) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** Le fichier [arith_base.formal]

    Une abréviation locale [double(n) := add(n, n)], vérifiée dans la
    théorie étendue (D5), et des théorèmes qui deviennent des **règles
    dérivées**, la plus récente en tête de [ab_derived]. *)

Definition tdouble (a : rtm tsym) : rtm tsym := rsym (tConst "double" []) (rcons a rnil).

Definition ab_table : table := (ha_table ++ [def_decl "double" [sι N] N])%list.
Definition ab_convs : ctable :=
  (ha_convs ++ [delta "double" [sι N] (tdouble (v 0)) (tadd (v 0) (v 0))])%list.

Definition AB_provable := kprovable n2 p1 hO21 ab_table ab_convs ha_rules.

(** Certificat : add(0, 0) ~ 0 (δ de add, puis rec_zero), et 0 ~ add(0, 0). *)
Definition st_succ' : rtm tsym := tsucc (v 1).
Definition c_add00 : ccert tsym tname :=
  cc_trans (trec N tzero st_succ' tzero)
    (cc_rule (R "add" []) (rcons tzero (rcons tzero rnil)) true)
    (cc_rule (R "rec_zero" [N]) (rcons tzero (rcons st_succ' rnil)) true).

(** *** Une définition de la théorie : ⊢ le(0, 0) *)

Definition le00_proof : TP :=
  pconv (cc_sym (cc_rule (R "le" []) (rcons tzero (rcons tzero rnil)) true))
    (tex N (teq N (tadd tzero (v 0)) tzero))
    (prule (R "ex_I" [N]) (rcons (teq N (tadd tzero (v 0)) tzero) (rcons tzero rnil))
       (pcons (pconv (cc_cong (cc_cons (cc_sym c_add00) (cc_cons cc_refl cc_nil)))
                 (teq N tzero tzero) (prule (R "eq_refl" [N]) (rcons tzero rnil) pnil))
        pnil)).

Theorem le_zero_zero : HA_provable [] [] (tle tzero tzero).
Proof. apply (kcheck_sound n2 p1 hO21 ha_table ha_convs ha_rules [] I) with (π := le00_proof). vm_compute. reflexivity. Qed.

(** *** Une abréviation de [formal] : ⊢ double(0) = 0 *)

Definition double0_proof : TP :=
  pconv (cc_cong (cc_cons
           (cc_sym (cc_trans (tadd tzero tzero)
                      (cc_rule (R "double" []) (rcons tzero rnil) true) c_add00))
           (cc_cons cc_refl cc_nil)))
    (teq N tzero tzero) (prule (R "eq_refl" [N]) (rcons tzero rnil) pnil).

Theorem double_zero : AB_provable [] [] (teq N (tdouble tzero) tzero).
Proof. apply (kcheck_sound n2 p1 hO21 ab_table ab_convs ha_rules [] I) with (π := double0_proof). vm_compute. reflexivity. Qed.

(** *** ⊢ ∀n. add(0, n) = n, par récurrence *)

Definition za_stmt : rtm tsym := tall N (teq N (tadd tzero (v 0)) (v 0)).

(** Pas : dans le contexte [k; n], de ih : add(0, k) = k, on prouve
    succ(add(0, k)) = succ(k) par transport, puis le certificat relie
    succ(add(0, k)) à add(0, succ(k)) : δ, rec_succ, δ en sens inverse sous
    succ. *)
Definition za_step : TP :=
  pconv (cc_cong (cc_cons
           (cc_sym (cc_trans (trec N tzero st_succ' (tsucc (v 0)))
                      (cc_rule (R "add" []) (rcons tzero (rcons (tsucc (v 0)) rnil)) true)
                      (cc_trans (tsucc (trec N tzero st_succ' (v 0)))
                         (cc_rule (R "rec_succ" [N]) (rcons tzero (rcons st_succ' (rcons (v 0) rnil))) true)
                         (cc_cong (cc_cons (cc_sym (cc_rule (R "add" []) (rcons tzero (rcons (v 0) rnil)) true))
                                   cc_nil)))))
           (cc_cons cc_refl cc_nil)))
    (teq N (tsucc (tadd tzero (v 0))) (tsucc (v 0)))
    (prule (R "eq_subst" [N])
       (rcons (teq N (tsucc (tadd tzero (v 1))) (tsucc (v 0)))
          (rcons (tadd tzero (v 0)) (rcons (v 0) rnil)))
       (pcons (pax 0)
          (pcons (prule (R "eq_refl" [N]) (rcons (tsucc (tadd tzero (v 0))) rnil) pnil) pnil))).

Definition za_proof : TP :=
  prule (R "all_I" [N]) (rcons (teq N (tadd tzero (v 0)) (v 0)) rnil)
    (pcons
       (prule (R "induction" []) (rcons (teq N (tadd tzero (v 0)) (v 0)) (rcons (v 0) rnil))
          (pcons (pconv (cc_cong (cc_cons (cc_sym c_add00) (cc_cons cc_refl cc_nil)))
                    (teq N tzero tzero) (prule (R "eq_refl" [N]) (rcons tzero rnil) pnil))
          (pcons za_step pnil)))
     pnil).

Theorem zero_add : AB_provable [] [] za_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 ab_table ab_convs ha_rules [] I) with (π := za_proof). vm_compute. reflexivity. Qed.

(** *** Règles dérivées *)

(** zero_add, théorème clos : une règle sans prémisse. *)
Definition d_zero_add : dtemplate :=
  {| dt_name := "zero_add"; dt_arity := 0; dt_guards := []; dt_ctx := [];
     dt_hyps := []; dt_concl := za_stmt; dt_lprems := []; dt_proof := za_proof |}.

(** succ_cong (a b : N) : a = b ⊢ succ(a) = succ(b). *)
Definition d_succ_cong : dtemplate :=
  {| dt_name := "succ_cong"; dt_arity := 0; dt_guards := []; dt_ctx := NN;
     dt_hyps := [teq N (v 0) (v 1)]; dt_lprems := [];
     dt_concl := teq N (tsucc (v 0)) (tsucc (v 1));
     dt_proof :=
       prule (R "eq_subst" [N])
         (rcons (teq N (tsucc (v 1)) (tsucc (v 0))) (rcons (v 0) (rcons (v 1) rnil)))
         (pcons (pax 0) (pcons (prule (R "eq_refl" [N]) (rcons (tsucc (v 0)) rnil) pnil) pnil)) |}.

(** eq_sym{s} (a b : s) : a = b ⊢ b = a, **paramétrée par une sorte** : la
    preuve est vérifiée à chaque sorte où la règle sert. *)
Definition d_eq_sym : dtemplate :=
  {| dt_name := "eq_sym"; dt_arity := 1; dt_guards := []; dt_ctx := [st; st];
     dt_hyps := [teq (sV 0) (v 0) (v 1)]; dt_lprems := [];
     dt_concl := teq (sV 0) (v 1) (v 0);
     dt_proof :=
       prule (R "eq_subst" [sV 0])
         (rcons (teq (sV 0) (v 0) (v 1)) (rcons (v 0) (rcons (v 1) rnil)))
         (pcons (pax 0) (pcons (prule (R "eq_refl" [sV 0]) (rcons (v 0) rnil) pnil) pnil)) |}.

(** zero_add et succ_cong, sans paramètre de sorte, sont vérifiées une
    fois pour toutes ([dchecked], validité [ab_valid]) ; eq_sym{s} est
    revérifiée à chaque sorte où elle sert ([dlazy]). *)
Definition ab_derived : dtable := [dlazy d_eq_sym; dchecked d_succ_cong; dchecked d_zero_add].

Lemma ab_valid : valid n2 p1 hO21 ab_table ab_convs ha_rules ab_derived.
Proof. cbn [valid]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|exact I]. Qed.

Definition ab_check := kcheck n2 p1 hO21 ab_table ab_convs ha_rules ab_derived.

(** ⊢ ∀n. succ(add(0, n)) = succ(n) : succ_cong appliquée à une instance
    de zero_add. *)
Definition sza_stmt : rtm tsym := tall N (teq N (tsucc (tadd tzero (v 0))) (tsucc (v 0))).
Definition sza_proof : TP :=
  prule (R "all_I" [N]) (rcons (teq N (tsucc (tadd tzero (v 0))) (tsucc (v 0))) rnil)
    (pcons
       (prule (R "succ_cong" []) (rcons (tadd tzero (v 0)) (rcons (v 0) rnil))
          (pcons (prule (R "all_E" [N]) (rcons (teq N (tadd tzero (v 0)) (v 0)) (rcons (v 0) rnil))
                    (pcons (prule (R "zero_add" []) rnil pnil) pnil))
           pnil))
     pnil).

Theorem succ_zero_add : AB_provable [] [] sza_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 ab_table ab_convs ha_rules ab_derived ab_valid) with (π := sza_proof). vm_compute. reflexivity. Qed.

(** ⊢ ∀n. 0 = n ⇒ n = 0 : eq_sym à la sorte N. *)
Definition zs_stmt : rtm tsym := tall N (timp (teq N tzero (v 0)) (teq N (v 0) tzero)).
Definition zs_proof : TP :=
  prule (R "all_I" [N]) (rcons (timp (teq N tzero (v 0)) (teq N (v 0) tzero)) rnil)
    (pcons
       (prule (R "imp_I" []) (rcons (teq N tzero (v 0)) (rcons (teq N (v 0) tzero) rnil))
          (pcons (prule (R "eq_sym" [N]) (rcons tzero (rcons (v 0) rnil)) (pcons (pax 0) pnil)) pnil))
     pnil).

Theorem zero_eq_sym : AB_provable [] [] zs_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 ab_table ab_convs ha_rules ab_derived ab_valid) with (π := zs_proof). vm_compute. reflexivity. Qed.

(** La même à la sorte N → N (quantifiable à l'ordre (2,1)) : f = g ⇒ g = f. *)
Definition NtoN : sexp := sArr N N.
Definition fs_stmt : rtm tsym :=
  tall NtoN (tall NtoN (timp (teq NtoN (v 1) (v 0)) (teq NtoN (v 0) (v 1)))).
Definition fs_proof : TP :=
  prule (R "all_I" [NtoN]) (rcons (tall NtoN (timp (teq NtoN (v 1) (v 0)) (teq NtoN (v 0) (v 1)))) rnil)
    (pcons
       (prule (R "all_I" [NtoN]) (rcons (timp (teq NtoN (v 1) (v 0)) (teq NtoN (v 0) (v 1))) rnil)
          (pcons
             (prule (R "imp_I" []) (rcons (teq NtoN (v 1) (v 0)) (rcons (teq NtoN (v 0) (v 1)) rnil))
                (pcons (prule (R "eq_sym" [NtoN]) (rcons (v 1) (rcons (v 0) rnil)) (pcons (pax 0) pnil))
                 pnil))
           pnil))
     pnil).

Theorem fun_eq_sym : AB_provable [] [] fs_stmt.
Proof. apply (kcheck_sound n2 p1 hO21 ab_table ab_convs ha_rules ab_derived ab_valid) with (π := fs_proof). vm_compute. reflexivity. Qed.

(** *** Rejets *)

Definition ab_ro (ds : dtable) := rules_of n2 p1 hO21 ab_table ab_convs ha_rules ds.

(** eq_sym à la sorte N → O : l'égalité n'y existe pas (N → O est de bord
    à l'ordre (2,1)), l'instance de la règle n'existe pas. *)
Example reject_derived_order :
  derived_inst n2 p1 hO21 ab_table ab_convs (ab_ro [dlazy d_succ_cong; dlazy d_zero_add]) d_eq_sym
    [tarr (tbase "N") tO] = None.
Proof. vm_compute. reflexivity. Qed.

(** Une règle dérivée dont la preuve est fausse n'est jamais disponible :
    « bad (a b : N) : a = b ⊢ a = succ(b) », « prouvée » par eq_refl. On ne
    peut donc pas en tirer ⊢ 0 = 0 ⇒ 0 = succ(0). *)
Definition d_bad : dtemplate :=
  {| dt_name := "bad"; dt_arity := 0; dt_guards := []; dt_ctx := NN;
     dt_hyps := [teq N (v 0) (v 1)]; dt_concl := teq N (v 0) (tsucc (v 1)); dt_lprems := [];
     dt_proof := prule (R "eq_refl" [N]) (rcons (v 0) rnil) pnil |}.

Example reject_bad_rule : derived_inst n2 p1 hO21 ab_table ab_convs (ab_ro []) d_bad [] = None.
Proof. vm_compute. reflexivity. Qed.

Example reject_bad_use :
  kcheck n2 p1 hO21 ab_table ab_convs ha_rules [dlazy d_bad] [] []
    (timp (teq N tzero tzero) (teq N tzero (tsucc tzero)))
    (prule (R "imp_I" []) (rcons (teq N tzero tzero) (rcons (teq N tzero (tsucc tzero)) rnil))
       (pcons (prule (R "bad" []) (rcons tzero (rcons tzero rnil)) (pcons (pax 0) pnil)) pnil)) = false.
Proof. vm_compute. reflexivity. Qed.

(** Une règle dérivée ne voit que les règles plus anciennes : « fwd »,
    placée avant eq_sym (donc plus ancienne), ne peut pas l'utiliser. *)
Definition d_fwd : dtemplate :=
  {| dt_name := "fwd"; dt_arity := 0; dt_guards := []; dt_ctx := NN;
     dt_hyps := [teq N (v 0) (v 1)]; dt_concl := teq N (v 1) (v 0); dt_lprems := [];
     dt_proof := prule (R "eq_sym" [N]) (rcons (v 0) (rcons (v 1) rnil)) (pcons (pax 0) pnil) |}.

Example reject_forward : derived_inst n2 p1 hO21 ab_table ab_convs (ab_ro []) d_fwd [] = None.
Proof. vm_compute. reflexivity. Qed.

Example accept_backward :
  match derived_inst n2 p1 hO21 ab_table ab_convs (ab_ro [dlazy d_eq_sym]) d_fwd [] with
  | Some _ => true | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions zero_add.
Print Assumptions succ_zero_add.
Print Assumptions fun_eq_sym.
