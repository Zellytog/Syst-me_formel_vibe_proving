
type __ = Obj.t

val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option

type ('a, 'b) sum =
| Inl of 'a
| Inr of 'b

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> int

val app : 'a1 list -> 'a1 list -> 'a1 list

type 'a sig0 = 'a
  (* singleton inductive, whose constructor was exist *)

type ('a, 'p) sigT =
| ExistT of 'a * 'p

val projT1 : ('a1, 'a2) sigT -> 'a1

val projT2 : ('a1, 'a2) sigT -> 'a2



val add : int -> int -> int

val eqb : int -> int -> bool

module Nat :
 sig
  val ltb : int -> int -> bool

  val max : int -> int -> int
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val nth_error : 'a1 list -> int -> 'a1 option

val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val find : ('a1 -> bool) -> 'a1 list -> 'a1 option

type 'srt spec =
| Spec of 'srt spec list * 'srt

val dom : 'a1 spec -> 'a1 spec list

val cod : 'a1 spec -> 'a1

type 'srt ctx = 'srt spec list

type 'srt var =
| Vz of 'srt spec list * 'srt spec
| Vs of 'srt ctx * 'srt spec * 'srt spec * 'srt var

val var_inv :
  'a1 spec -> 'a1 spec list -> 'a2 -> ('a1 spec -> 'a1 var -> 'a2) -> 'a1
  spec -> 'a1 var -> 'a2

val vl : 'a1 ctx -> 'a1 spec -> 'a1 spec list -> 'a1 var -> 'a1 var

val vr : 'a1 ctx -> 'a1 ctx -> 'a1 spec -> 'a1 var -> 'a1 var

val vsplit :
  'a1 ctx -> 'a1 spec list -> 'a1 spec -> 'a1 var -> ('a1 var, 'a1 var) sum

type ('srt, 'p) all = __

val all_get : 'a1 ctx -> 'a1 spec -> 'a1 var -> ('a1, 'a2) all -> 'a2

type ('srt, 'sym) tm =
| Tvar of 'srt ctx * 'srt spec * 'srt var * ('srt, 'sym) args
| Tsym of 'srt ctx * 'srt spec * 'sym * ('srt, 'sym) args
and ('srt, 'sym) args =
| Anil of 'srt ctx
| Acons of 'srt spec list * 'srt spec * 'srt spec list * ('srt, 'sym) tm
   * ('srt, 'sym) args

type ('srt, 'sym) tms = ('srt, 'sym) tm

val ahd :
  'a1 ctx -> 'a1 spec -> 'a1 spec list -> ('a1, 'a2) args -> ('a1, 'a2) tms

val atl :
  'a1 ctx -> 'a1 spec -> 'a1 spec list -> ('a1, 'a2) args -> ('a1, 'a2) args

val aget :
  'a1 ctx -> 'a1 ctx -> 'a1 spec -> 'a1 var -> ('a1, 'a2) args -> ('a1, 'a2)
  tms

type 'srt ren = 'srt spec -> 'srt var -> 'srt var

val wk : 'a1 ctx -> 'a1 ctx -> 'a1 ren

val upr : 'a1 ctx -> 'a1 ctx -> 'a1 ctx -> 'a1 ren -> 'a1 ren

val ren_tm :
  'a1 ctx -> 'a1 -> ('a1, 'a2) tm -> 'a1 ctx -> 'a1 ren -> ('a1, 'a2) tm

val ren_tms :
  'a1 ctx -> 'a1 spec -> ('a1, 'a2) tms -> 'a1 ctx -> 'a1 ren -> ('a1, 'a2)
  tms

type ('srt, 'sym) applier =
  'srt ctx -> ('srt, 'sym) tms -> ('srt, 'sym) args -> ('srt, 'sym) tm

type ('srt, 'sym) entry =
  ('srt var, ('srt, 'sym) tms * ('srt, 'sym) applier) sum

type ('srt, 'sym) kit = 'srt spec -> 'srt var -> ('srt, 'sym) entry

val eshift :
  'a1 ctx -> 'a1 ctx -> 'a1 spec -> ('a1, 'a2) entry -> ('a1, 'a2) entry

val kup : 'a1 ctx -> 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) kit -> ('a1, 'a2) kit

val trav :
  'a1 ctx -> 'a1 -> ('a1, 'a2) tm -> 'a1 ctx -> ('a1, 'a2) kit -> ('a1, 'a2)
  tm

val inst_kit :
  'a1 spec list -> 'a1 ctx -> ('a1, 'a2) args -> ('a1, ('a1, 'a2) applier)
  all -> ('a1, 'a2) kit

val happ : 'a1 spec -> ('a1, 'a2) applier

val eta : 'a1 spec -> 'a1 ctx -> 'a1 var -> ('a1, 'a2) tms

val etas :
  'a1 spec list -> 'a1 ctx -> ('a1 spec -> 'a1 var -> 'a1 var) -> ('a1, 'a2)
  args

type ('srt, 'sym) sub = 'srt spec -> 'srt var -> ('srt, 'sym) tms

val sub_kit : 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) sub -> ('a1, 'a2) kit

val subst :
  'a1 ctx -> 'a1 -> ('a1, 'a2) tm -> 'a1 ctx -> ('a1, 'a2) sub -> ('a1, 'a2)
  tm

type 'rSym rtm =
| Rvar of int * 'rSym rargs
| Rsym of 'rSym * 'rSym rargs
and 'rSym rargs =
| Rnil
| Rcons of 'rSym rtm * 'rSym rargs

val lookup : 'a1 ctx -> int -> ('a1 spec, 'a1 var) sigT option

val elab :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 ctx -> 'a3
  rtm -> ('a1, ('a1, 'a2) tm) sigT option

val elab_args :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 ctx -> 'a1
  spec list -> 'a3 rargs -> ('a1, 'a2) args option

val var_idx : 'a1 ctx -> 'a1 spec -> 'a1 var -> int

val erase :
  ('a1 spec -> 'a2 -> 'a3) -> 'a1 ctx -> 'a1 -> ('a1, 'a2) tm -> 'a3 rtm

type ('srt, 'sym) vec = ('srt, 'sym) args

val vget : 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) vec -> ('a1, 'a2) sub

val vmap :
  'a1 ctx -> 'a1 ctx -> ('a1 spec -> ('a1, 'a2) tms -> ('a1, 'a2) tms) -> 'a1
  ctx -> ('a1, 'a2) args -> ('a1, 'a2) args

val vcat :
  'a1 ctx -> 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) args -> ('a1, 'a2) args ->
  ('a1, 'a2) args

val vid : 'a1 ctx -> ('a1, 'a2) vec

val vsubst :
  'a1 ctx -> 'a1 -> ('a1, 'a2) tm -> 'a1 ctx -> ('a1, 'a2) vec -> ('a1, 'a2)
  tm

val vren :
  'a1 ctx -> 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) vec -> 'a1 ren -> ('a1, 'a2) vec

val vup : 'a1 ctx -> 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) vec -> ('a1, 'a2) vec

type ('srt, 'sym) form = ('srt, 'sym) tm

type ('srt, 'sym) premise = { p_ext : 'srt ctx;
                              p_hyps : ('srt, 'sym) form list;
                              p_goal : ('srt, 'sym) form }

type ('srt, 'sym) drule = { d_ctx : 'srt ctx;
                            d_prems : ('srt, 'sym) premise list;
                            d_concl : ('srt, 'sym) form }

val vsubst_list :
  'a1 -> 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) form list -> ('a1, 'a2) vec ->
  ('a1, 'a2) form list

val wk_list :
  'a1 -> 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) form list -> ('a1, 'a2) form list

val inst_goal :
  'a1 -> 'a1 ctx -> ('a1, 'a2) premise -> 'a1 ctx -> ('a1, 'a2) vec -> ('a1,
  'a2) form

val inst_hyps :
  'a1 -> 'a1 ctx -> ('a1, 'a2) premise -> 'a1 ctx -> ('a1, 'a2) vec -> ('a1,
  'a2) form list -> ('a1, 'a2) form list

type ('srt, 'rSym) rpremise = { rp_ext : 'srt spec list;
                                rp_hyps : 'rSym rtm list; rp_goal : 'rSym rtm }

type ('srt, 'rSym) rrule = { rr_ctx : 'srt spec list;
                             rr_prems : ('srt, 'rSym) rpremise list;
                             rr_concl : 'rSym rtm }

type ('rSym, 'cert, 'rName) rproof =
| Pax of int
| Pconv of 'cert * 'rSym rtm * ('rSym, 'cert, 'rName) rproof
| Prule of 'rName * 'rSym rargs * ('rSym, 'cert, 'rName) rproofs
and ('rSym, 'cert, 'rName) rproofs =
| Pnil
| Pcons of ('rSym, 'cert, 'rName) rproof * ('rSym, 'cert, 'rName) rproofs

val rtm_eqb : ('a1 -> 'a1 -> bool) -> 'a1 rtm -> 'a1 rtm -> bool

val elab_form :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 -> 'a1 ctx
  -> 'a3 rtm -> ('a1, 'a2) form option

val elab_forms :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 -> 'a1 ctx
  -> 'a3 rtm list -> ('a1, 'a2) form list option

val elab_prem :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 -> 'a1 ctx
  -> ('a1, 'a3) rpremise -> ('a1, 'a2) premise option

val elab_prems :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 -> 'a1 ctx
  -> ('a1, 'a3) rpremise list -> ('a1, 'a2) premise list option

val elab_rule :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 -> ('a1,
  'a3) rrule -> ('a1, 'a2) drule option

val form_eqb :
  ('a3 -> 'a3 -> bool) -> ('a1 spec -> 'a2 -> 'a3) -> 'a1 -> 'a1 ctx -> ('a1,
  'a2) form -> ('a1, 'a2) form -> bool

val chk :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> ('a3 -> 'a3 ->
  bool) -> ('a1 spec -> 'a2 -> 'a3) -> 'a1 -> ('a1 ctx -> 'a4 -> ('a1, 'a2)
  form -> ('a1, 'a2) form -> bool) -> ('a5 -> ('a1, 'a3) rrule option) -> 'a1
  ctx -> ('a1, 'a2) form list -> ('a1, 'a2) form -> ('a3, 'a4, 'a5) rproof ->
  bool

val check_judgment :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> ('a3 -> 'a3 ->
  bool) -> ('a1 spec -> 'a2 -> 'a3) -> 'a1 -> ('a1 ctx -> 'a4 -> ('a1, 'a2)
  form -> ('a1, 'a2) form -> bool) -> ('a5 -> ('a1, 'a3) rrule option) -> 'a1
  ctx -> 'a3 rtm list -> 'a3 rtm -> ('a3, 'a4, 'a5) rproof -> bool

type ('srt, 'sym) rule = { r_ctx : 'srt ctx; r_sort : 'srt;
                           r_lhs : ('srt, 'sym) tm; r_rhs : ('srt, 'sym) tm }

type ('srt, 'rSym) rcrule = { rc_ctx : 'srt spec list; rc_lhs : 'rSym rtm;
                              rc_rhs : 'rSym rtm }

type ('rSym, 'cName) ccert =
| Cc_refl
| Cc_rule of 'cName * 'rSym rargs * bool
| Cc_sym of ('rSym, 'cName) ccert
| Cc_trans of 'rSym rtm * ('rSym, 'cName) ccert * ('rSym, 'cName) ccert
| Cc_cong of ('rSym, 'cName) ccerts
and ('rSym, 'cName) ccerts =
| Cc_nil
| Cc_cons of ('rSym, 'cName) ccert * ('rSym, 'cName) ccerts

val elab_at :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 ctx -> 'a3
  rtm -> 'a1 -> ('a1, 'a2) tm option

val elab_crule :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> ('a1, 'a3)
  rcrule -> ('a1, 'a2) rule option

val same_sort :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 ctx -> 'a3
  rtm -> 'a3 rtm -> bool

val rcc :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> ('a3 -> 'a3 ->
  bool) -> ('a1 spec -> 'a2 -> 'a3) -> ('a4 -> ('a1, 'a3) rcrule option) ->
  'a1 ctx -> 'a3 rtm -> 'a3 rtm -> ('a3, 'a4) ccert -> bool

val conv_check :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> ('a3 -> 'a3 ->
  bool) -> ('a1 spec -> 'a2 -> 'a3) -> ('a4 -> ('a1, 'a3) rcrule option) ->
  'a1 -> 'a1 ctx -> ('a3, 'a4) ccert -> ('a1, 'a2) tm -> ('a1, 'a2) tm -> bool

type grade = int * int

type bound =
| Fin of int
| Omega

val chi : int -> int

val garr : grade -> grade -> grade

type 's fty =
| Tbase of 's
| TO
| Tarr of 's fty * 's fty

val tgr : 'a1 fty -> grade

val bleb : int -> bound -> bool

val bltb : int -> bound -> bool

val inb : bound -> bound -> 'a1 fty -> bool

type 's srt = 's fty

val qb : bound -> bound -> 'a1 fty -> bool

type 's farr =
| Farr_i of 's srt * 's srt

val sO : bound -> bound -> 'a1 srt

type ('s, 'k) fsym =
| F_lam of 's srt * 's srt * 's srt * 's farr
| F_app of 's srt * 's srt * 's srt * 's farr
| F_imp
| F_and
| F_or
| F_top
| F_bot
| F_all of 's srt
| F_ex of 's srt
| F_eq of 's srt
| F_const of 's srt spec * 'k

val fty_dec : ('a1 -> 'a1 -> bool) -> 'a1 fty -> 'a1 fty -> bool

type bty = string fty

val bty_dec : bty -> bty -> bool

type sexp =
| SV of int
| SB of string
| SOO
| SArr of sexp * sexp

val sinst : bty list -> sexp -> bty option

type sspec =
| SSpec of sspec list * sexp

val s_UU03b9_ : sexp -> sspec

type guard =
| GQuant of sexp
| GData of sexp

val to_srt : bound -> bound -> bty -> string srt option

val inst_spec : bound -> bound -> bty list -> sspec -> string srt spec option

val inst_specs :
  bound -> bound -> bty list -> sspec list -> string srt spec list option

val guard_ok : bound -> bound -> bty list -> guard -> bool

type sdecl = { sd_name : string; sd_arity : int; sd_guards : guard list;
               sd_spec : sspec }

type table = sdecl list

val find_decl : table -> string -> sdecl option

type cname = string * bty list

val cname_dec : cname -> cname -> bool

val kspec : bound -> bound -> table -> cname -> string srt spec option

val sdec : bound -> bound -> string srt -> string srt -> bool

type k = cname

type sym = (string, k) fsym

type rSym = (string srt spec, sym) sigT

type key =
| KLam of bty * bty
| KApp of bty * bty
| KImp
| KAnd
| KOr
| KTop
| KBot
| KAll of bty
| KEx of bty
| KEq of bty
| KConst of cname

val key_dec : key -> key -> bool

val key_of : bound -> bound -> table -> rSym -> key

val rsym_eq_dec : bound -> bound -> table -> rSym -> rSym -> bool

val rspec : bound -> bound -> table -> rSym -> string srt spec

val rsym_of : bound -> bound -> table -> rSym -> sym

val renc : bound -> bound -> table -> string srt spec -> sym -> rSym

type tsym =
| TLam of sexp * sexp
| TApp of sexp * sexp
| TImp
| TAnd
| TOr
| TTop
| TBot
| TAll of sexp
| TEx of sexp
| TEq of sexp
| TConst of string * sexp list

val sinsts : bty list -> sexp list -> bty list option

val to_qsrt : bound -> bound -> bty -> (string srt, __) sigT option

val mk_lam :
  bound -> bound -> table -> string srt -> string srt -> rSym option

val mk_app :
  bound -> bound -> table -> string srt -> string srt -> rSym option

val mk_const : bound -> bound -> table -> cname -> rSym option

val inst_tsym : bound -> bound -> table -> bty list -> tsym -> rSym option

val inst_rtm :
  bound -> bound -> table -> bty list -> tsym rtm -> rSym rtm option

val inst_rargs :
  bound -> bound -> table -> bty list -> tsym rargs -> rSym rargs option

val inst_rtms :
  bound -> bound -> table -> bty list -> tsym rtm list -> rSym rtm list option

type tpremise = { tp_ext : sspec list; tp_hyps : tsym rtm list;
                  tp_goal : tsym rtm }

type rtemplate = { rt_name : string; rt_arity : int; rt_guards : guard list;
                   rt_ctx : sspec list; rt_prems : tpremise list;
                   rt_concl : tsym rtm }

val inst_prem :
  bound -> bound -> table -> bty list -> tpremise -> (string srt, rSym)
  rpremise option

val inst_prems :
  bound -> bound -> table -> bty list -> tpremise list -> (string srt, rSym)
  rpremise list option

val inst_rule :
  bound -> bound -> table -> bty list -> rtemplate -> (string srt, rSym)
  rrule option

type rtable = rtemplate list

type rname = cname

val rule_of :
  bound -> bound -> table -> rtable -> rname -> (string srt, rSym) rrule
  option

type ctemplate = { ct_name : string; ct_arity : int; ct_guards : guard list;
                   ct_ctx : sspec list; ct_lhs : tsym rtm; ct_rhs : tsym rtm }

type ctable = ctemplate list

val inst_crule :
  bound -> bound -> table -> bty list -> ctemplate -> (string srt, rSym)
  rcrule option

val crule_of :
  bound -> bound -> table -> ctable -> rname -> (string srt, rSym) rcrule
  option

type tname = string * sexp list

val inst_tname : bty list -> tname -> rname option

val inst_cert :
  bound -> bound -> table -> bty list -> (tsym, tname) ccert -> (rSym, rname)
  ccert option

val tapp1 : int -> tsym rtm -> tsym rtm

val timp : tsym rtm -> tsym rtm -> tsym rtm

val tand : tsym rtm -> tsym rtm -> tsym rtm

val tor : tsym rtm -> tsym rtm -> tsym rtm

val ttop : tsym rtm

val tbot : tsym rtm

val tall : sexp -> tsym rtm -> tsym rtm

val tex : sexp -> tsym rtm -> tsym rtm

val teq : sexp -> tsym rtm -> tsym rtm -> tsym rtm

val prem : sspec list -> tsym rtm list -> tsym rtm -> tpremise

val rule0 : string -> sspec list -> tpremise list -> tsym rtm -> rtemplate

val rule1 : string -> sspec list -> tpremise list -> tsym rtm -> rtemplate

val oO : sspec

val sP : sspec

val st : sspec

val prop_rules : rtable

val quant_rules : rtable

val em_rule : rtemplate

val beta_conv : ctemplate

val conv_prelude : ctable

val intuitionistic_prelude : rtable

val classical_prelude : rtable

val chkL :
  ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> ('a3 -> 'a3 ->
  bool) -> ('a1 spec -> 'a2 -> 'a3) -> 'a1 -> ('a1 ctx -> 'a4 -> ('a1, 'a2)
  form -> ('a1, 'a2) form -> bool) -> ('a5 -> ('a1, 'a3) rrule option) -> 'a1
  ctx -> ('a1, 'a2) premise list -> ('a5 -> int option) -> 'a1 ctx -> ('a1,
  'a2) vec -> ('a1, 'a2) form list -> ('a1, 'a2) form -> ('a3, 'a4, 'a5)
  rproof -> bool

type dtemplate = { dt_name : string; dt_arity : int; dt_guards : guard list;
                   dt_ctx : sspec list; dt_hyps : tsym rtm list;
                   dt_lprems : (string * tpremise) list; dt_concl : tsym rtm;
                   dt_proof : (tsym, (tsym, tname) ccert, tname) rproof }

type dentry =
| Dlazy of dtemplate
| Dchecked of dtemplate

val dentry_t : dentry -> dtemplate

type dtable = dentry list

type kcert = (rSym, rname) ccert

val kcert_check :
  bound -> bound -> table -> ctable -> string srt ctx -> kcert -> (string
  srt, sym) form -> (string srt, sym) form -> bool

val inst_proof :
  bound -> bound -> table -> bty list -> (tsym, (tsym, tname) ccert, tname)
  rproof -> (rSym, kcert, rname) rproof option

val check_with :
  bound -> bound -> table -> ctable -> (rname -> (string srt, rSym) rrule
  option) -> string srt ctx -> rSym rtm list -> rSym rtm -> (rSym, kcert,
  rname) rproof -> bool

val derived_parts :
  bound -> bound -> table -> dtemplate -> bty list -> ((((string srt
  ctx * rSym rtm list) * (string srt, rSym) rpremise list) * rSym
  rtm) * (rSym, kcert, rname) rproof) option

val find_index : string -> string list -> int option

val loc_of : string list -> rname -> int option

val loc_rrule :
  bound -> bound -> table -> string srt ctx -> rSym rtm list -> (string srt,
  rSym) rpremise list -> rSym rtm -> (string srt, rSym) rrule

val check_loc :
  bound -> bound -> table -> ctable -> (rname -> (string srt, rSym) rrule
  option) -> string list -> string srt ctx -> rSym rtm list -> (string srt,
  rSym) rpremise list -> rSym rtm -> (rSym, kcert, rname) rproof -> bool

val derived_inst :
  bound -> bound -> table -> ctable -> (rname -> (string srt, rSym) rrule
  option) -> dtemplate -> bty list -> (string srt, rSym) rrule option

val checked_inst :
  bound -> bound -> table -> dtemplate -> bty list -> (string srt, rSym)
  rrule option

val entry_ok :
  bound -> bound -> table -> ctable -> (rname -> (string srt, rSym) rrule
  option) -> dtemplate -> bool

val rules_of :
  bound -> bound -> table -> ctable -> rtable -> dtable -> rname -> (string
  srt, rSym) rrule option

val valid_b : bound -> bound -> table -> ctable -> rtable -> dtable -> bool

val kcheck :
  bound -> bound -> table -> ctable -> rtable -> dtable -> string srt ctx ->
  tsym rtm list -> tsym rtm -> (tsym, (tsym, tname) ccert, tname) rproof ->
  bool

val kform_ok :
  bound -> bound -> table -> sspec list -> tsym rtm list -> tsym rtm -> bool

val krule_ok : bound -> bound -> table -> rtable -> string -> bool

val kconv_ok : bound -> bound -> table -> ctable -> string -> bool

val n : sexp

val arith_table : table

val tzero : tsym rtm

val tsucc : tsym rtm -> tsym rtm

val trec : sexp -> tsym rtm -> tsym rtm -> tsym rtm -> tsym rtm

val tlam : sexp -> sexp -> tsym rtm -> tsym rtm

val tapp : sexp -> sexp -> tsym rtm -> tsym rtm -> tsym rtm

val tadd : tsym rtm -> tsym rtm -> tsym rtm

val tmul : tsym rtm -> tsym rtm -> tsym rtm

val tle : tsym rtm -> tsym rtm -> tsym rtm

val def_decl : string -> sspec list -> sexp -> sdecl

val delta : string -> sspec list -> tsym rtm -> tsym rtm -> ctemplate

val nN : sspec list

val ha_defs : table

val ha_deltas : ctable

val rec_zero : ctemplate

val rec_succ : ctemplate

val arith_convs : ctable

val ha_rules : rtable

val n2 : bound

val p1 : bound

val ha_table : table

val ha_convs : ctable

val ha_check :
  string srt ctx -> tsym rtm list -> tsym rtm -> (tsym, (tsym, tname) ccert,
  tname) rproof -> bool

val r : string -> sexp list -> tname

val refl_stmt : tsym rtm

val refl_proof : (tsym, (tsym, tname) ccert, tname) rproof

val ind_proof : (tsym, (tsym, tname) ccert, tname) rproof

val sz_stmt : tsym rtm

val sz_proof : (tsym, (tsym, tname) ccert, tname) rproof

val beta_stmt : tsym rtm

val beta_proof : (tsym, (tsym, tname) ccert, tname) rproof

val st_succ : tsym rtm

val rz_stmt : tsym rtm

val rz_proof : (tsym, (tsym, tname) ccert, tname) rproof

val rs_stmt : tsym rtm

val rs_mid : tsym rtm

val rs_proof : (tsym, (tsym, tname) ccert, tname) rproof

val nO : sexp

val tdouble : tsym rtm -> tsym rtm

val ab_table : table

val ab_convs : ctable

val st_succ' : tsym rtm

val c_add00 : (tsym, tname) ccert

val le00_proof : (tsym, (tsym, tname) ccert, tname) rproof

val double0_proof : (tsym, (tsym, tname) ccert, tname) rproof

val za_stmt : tsym rtm

val za_step : (tsym, (tsym, tname) ccert, tname) rproof

val za_proof : (tsym, (tsym, tname) ccert, tname) rproof

val d_zero_add : dtemplate

val d_succ_cong : dtemplate

val d_eq_sym : dtemplate

val ab_derived : dtable

val ab_check :
  string srt ctx -> tsym rtm list -> tsym rtm -> (tsym, (tsym, tname) ccert,
  tname) rproof -> bool

val sza_stmt : tsym rtm

val sza_proof : (tsym, (tsym, tname) ccert, tname) rproof

val zs_stmt : tsym rtm

val zs_proof : (tsym, (tsym, tname) ccert, tname) rproof

val ntoN : sexp

val fs_stmt : tsym rtm

val fs_proof : (tsym, (tsym, tname) ccert, tname) rproof

val conj_stmt : int -> tsym rtm

val conj_proof : int -> (tsym, (tsym, tname) ccert, tname) rproof

val num : int -> tsym rtm

val rec_cert : int -> (tsym, tname) ccert

val addn_stmt : int -> tsym rtm

val addn_proof : int -> (tsym, (tsym, tname) ccert, tname) rproof

val cname_of : int -> string

val chain_rule : int -> dtemplate

val chain_table : int -> dtable

val chain_table_checked : int -> dtable

val chain_stmt : tsym rtm

val chain_proof : int -> (tsym, (tsym, tname) ccert, tname) rproof

val check_conj : int -> bool

val check_addn : int -> bool

val check_chain : int -> bool

val check_chain_checked : int -> bool

val chain_valid_b : int -> bool

val corpus : ((string * bool) * (unit -> bool)) list
