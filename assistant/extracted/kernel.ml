
type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

(** val option_map : ('a1 -> 'a2) -> 'a1 option -> 'a2 option **)

let option_map f = function
| Some a -> Some (f a)
| None -> None

type ('a, 'b) sum =
| Inl of 'a
| Inr of 'b

(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

(** val snd : ('a1 * 'a2) -> 'a2 **)

let snd = function
| (_, y) -> y

(** val length : 'a1 list -> int **)

let rec length = function
| [] -> 0
| _ :: l' -> Stdlib.Int.succ (length l')

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l m =
  match l with
  | [] -> m
  | a :: l1 -> a :: (app l1 m)

type 'a sig0 = 'a
  (* singleton inductive, whose constructor was exist *)

type ('a, 'p) sigT =
| ExistT of 'a * 'p

(** val projT1 : ('a1, 'a2) sigT -> 'a1 **)

let projT1 = function
| ExistT (a, _) -> a

(** val projT2 : ('a1, 'a2) sigT -> 'a2 **)

let projT2 = function
| ExistT (_, h) -> h



(** val add : int -> int -> int **)

let rec add = (+)

(** val eqb : int -> int -> bool **)

let rec eqb n0 m =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ ->
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> true)
      (fun _ -> false)
      m)
    (fun n' ->
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> false)
      (fun m' -> eqb n' m')
      m)
    n0

module Nat =
 struct
  (** val ltb : int -> int -> bool **)

  let ltb n0 m =
    (<=) (Stdlib.Int.succ n0) m

  (** val max : int -> int -> int **)

  let rec max n0 m =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> m)
      (fun n' ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> n0)
        (fun m' -> Stdlib.Int.succ (max n' m'))
        m)
      n0
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a :: l0 -> (f a) :: (map f l0)

(** val nth_error : 'a1 list -> int -> 'a1 option **)

let rec nth_error l n0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> match l with
              | [] -> None
              | x :: _ -> Some x)
    (fun n1 -> match l with
               | [] -> None
               | _ :: l' -> nth_error l' n1)
    n0

(** val list_eq_dec : ('a1 -> 'a1 -> bool) -> 'a1 list -> 'a1 list -> bool **)

let rec list_eq_dec eq_dec l l' =
  match l with
  | [] -> (match l' with
           | [] -> true
           | _ :: _ -> false)
  | y :: l0 ->
    (match l' with
     | [] -> false
     | a :: l1 -> if eq_dec y a then list_eq_dec eq_dec l0 l1 else false)

(** val forallb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec forallb f = function
| [] -> true
| a :: l0 -> (&&) (f a) (forallb f l0)

(** val find : ('a1 -> bool) -> 'a1 list -> 'a1 option **)

let rec find f = function
| [] -> None
| x :: tl -> if f x then Some x else find f tl

type 'srt spec =
| Spec of 'srt spec list * 'srt

(** val dom : 'a1 spec -> 'a1 spec list **)

let dom = function
| Spec (_UU0398_, _) -> _UU0398_

(** val cod : 'a1 spec -> 'a1 **)

let cod = function
| Spec (_, b) -> b

type 'srt ctx = 'srt spec list

type 'srt var =
| Vz of 'srt spec list * 'srt spec
| Vs of 'srt ctx * 'srt spec * 'srt spec * 'srt var

(** val var_inv :
    'a1 spec -> 'a1 spec list -> 'a2 -> ('a1 spec -> 'a1 var -> 'a2) -> 'a1
    spec -> 'a1 var -> 'a2 **)

let var_inv _ _ pz ps _ = function
| Vz (_, _) -> pz
| Vs (_, _UU03c3_0, _, y) -> ps _UU03c3_0 y

(** val vl : 'a1 ctx -> 'a1 spec -> 'a1 spec list -> 'a1 var -> 'a1 var **)

let rec vl _ _ _UU0393_ = function
| Vz (_UU0393_0, _UU03c3_0) ->
  Vz
    ((let rec app0 l m =
        match l with
        | [] -> m
        | a :: l1 -> a :: (app0 l1 m)
      in app0 _UU0393_0 _UU0393_),
    _UU03c3_0)
| Vs (_UU0393_0, _UU03c3_0, _UU03c4_, z') ->
  Vs ((app _UU0393_0 _UU0393_), _UU03c3_0, _UU03c4_,
    (vl _UU0393_0 _UU03c3_0 _UU0393_ z'))

(** val vr : 'a1 ctx -> 'a1 ctx -> 'a1 spec -> 'a1 var -> 'a1 var **)

let rec vr _UU0398_ _UU0393_ _UU03c3_ y =
  match _UU0398_ with
  | [] -> y
  | _UU03c4_ :: _UU0398_' ->
    Vs ((app _UU0398_' _UU0393_), _UU03c3_, _UU03c4_,
      (vr _UU0398_' _UU0393_ _UU03c3_ y))

(** val vsplit :
    'a1 ctx -> 'a1 spec list -> 'a1 spec -> 'a1 var -> ('a1 var, 'a1 var) sum **)

let rec vsplit _UU0398_ _UU0393_ _UU03c3_ x =
  match _UU0398_ with
  | [] -> Inr x
  | _UU03c4_ :: _UU0398_' ->
    var_inv _UU03c4_ (app _UU0398_' _UU0393_) (Inl (Vz (_UU0398_',
      _UU03c4_))) (fun _UU03c3_' y ->
      match vsplit _UU0398_' _UU0393_ _UU03c3_' y with
      | Inl z -> Inl (Vs (_UU0398_', _UU03c3_', _UU03c4_, z))
      | Inr y' -> Inr y') _UU03c3_ x

type ('srt, 'p) all = __

(** val all_get : 'a1 ctx -> 'a1 spec -> 'a1 var -> ('a1, 'a2) all -> 'a2 **)

let rec all_get _ _ z p =
  match z with
  | Vz (_, _) -> fst (Obj.magic p)
  | Vs (_UU0393_, _UU03c3_0, _, z') ->
    all_get _UU0393_ _UU03c3_0 z' (snd (Obj.magic p))

type ('srt, 'sym) tm =
| Tvar of 'srt ctx * 'srt spec * 'srt var * ('srt, 'sym) args
| Tsym of 'srt ctx * 'srt spec * 'sym * ('srt, 'sym) args
and ('srt, 'sym) args =
| Anil of 'srt ctx
| Acons of 'srt spec list * 'srt spec * 'srt spec list * ('srt, 'sym) tm
   * ('srt, 'sym) args

type ('srt, 'sym) tms = ('srt, 'sym) tm

(** val ahd :
    'a1 ctx -> 'a1 spec -> 'a1 spec list -> ('a1, 'a2) args -> ('a1, 'a2) tms **)

let ahd _ _ _ = function
| Anil _ -> Obj.magic ()
| Acons (_, _, _, t, _) -> t

(** val atl :
    'a1 ctx -> 'a1 spec -> 'a1 spec list -> ('a1, 'a2) args -> ('a1, 'a2) args **)

let atl _ _ _ = function
| Anil _ -> Obj.magic ()
| Acons (_, _, _, _, a') -> a'

(** val aget :
    'a1 ctx -> 'a1 ctx -> 'a1 spec -> 'a1 var -> ('a1, 'a2) args -> ('a1,
    'a2) tms **)

let rec aget _UU0393_ _ _ z a =
  match z with
  | Vz (_UU0393_0, _UU03c3_0) -> ahd _UU0393_ _UU03c3_0 _UU0393_0 a
  | Vs (_UU0393_0, _UU03c3_0, _UU03c4_, z') ->
    aget _UU0393_ _UU0393_0 _UU03c3_0 z' (atl _UU0393_ _UU03c4_ _UU0393_0 a)

type 'srt ren = 'srt spec -> 'srt var -> 'srt var

(** val wk : 'a1 ctx -> 'a1 ctx -> 'a1 ren **)

let wk =
  vr

(** val upr : 'a1 ctx -> 'a1 ctx -> 'a1 ctx -> 'a1 ren -> 'a1 ren **)

let upr _UU039b_ _UU0393_ _UU0394_ _UU03c1_ _UU03c3_ x =
  match vsplit _UU039b_ _UU0393_ _UU03c3_ x with
  | Inl z -> vl _UU039b_ _UU03c3_ _UU0394_ z
  | Inr y -> vr _UU039b_ _UU0394_ _UU03c3_ (_UU03c1_ _UU03c3_ y)

(** val ren_tm :
    'a1 ctx -> 'a1 -> ('a1, 'a2) tm -> 'a1 ctx -> 'a1 ren -> ('a1, 'a2) tm **)

let ren_tm =
  let rec ren_tm0 _ _ t _UU0394_ _UU03c1_ =
    match t with
    | Tvar (_UU0393_0, _UU03c3_, x, a) ->
      Tvar (_UU0394_, _UU03c3_, (_UU03c1_ _UU03c3_ x),
        (ren_args _UU0393_0 (dom _UU03c3_) a _UU0394_ _UU03c1_))
    | Tsym (_UU0393_0, _UU03c3_, c, a) ->
      Tsym (_UU0394_, _UU03c3_, c,
        (ren_args _UU0393_0 (dom _UU03c3_) a _UU0394_ _UU03c1_))
  and ren_args _ _ a _UU0394_ x =
    match a with
    | Anil _ -> Anil _UU0394_
    | Acons (_UU0393_0, _UU03c3_, _UU0398_0, t, a') ->
      Acons (_UU0394_, _UU03c3_, _UU0398_0,
        (ren_tm0 (app (dom _UU03c3_) _UU0393_0) (cod _UU03c3_) t
          (app (dom _UU03c3_) _UU0394_)
          (upr (dom _UU03c3_) _UU0393_0 _UU0394_ x)),
        (ren_args _UU0393_0 _UU0398_0 a' _UU0394_ x))
  in ren_tm0

(** val ren_tms :
    'a1 ctx -> 'a1 spec -> ('a1, 'a2) tms -> 'a1 ctx -> 'a1 ren -> ('a1, 'a2)
    tms **)

let ren_tms _UU0393_ _UU03c3_ u _UU0394_ _UU03c1_ =
  ren_tm (app (dom _UU03c3_) _UU0393_) (cod _UU03c3_) u
    (app (dom _UU03c3_) _UU0394_)
    (upr (dom _UU03c3_) _UU0393_ _UU0394_ _UU03c1_)

type ('srt, 'sym) applier =
  'srt ctx -> ('srt, 'sym) tms -> ('srt, 'sym) args -> ('srt, 'sym) tm

type ('srt, 'sym) entry =
  ('srt var, ('srt, 'sym) tms * ('srt, 'sym) applier) sum

type ('srt, 'sym) kit = 'srt spec -> 'srt var -> ('srt, 'sym) entry

(** val eshift :
    'a1 ctx -> 'a1 ctx -> 'a1 spec -> ('a1, 'a2) entry -> ('a1, 'a2) entry **)

let eshift _UU039b_ _UU0394_ _UU03c3_ = function
| Inl y -> Inl (vr _UU039b_ _UU0394_ _UU03c3_ y)
| Inr p ->
  let (u, f) = p in
  Inr
  ((ren_tms _UU0394_ _UU03c3_ u (app _UU039b_ _UU0394_)
     (wk _UU039b_ _UU0394_)),
  f)

(** val kup :
    'a1 ctx -> 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) kit -> ('a1, 'a2) kit **)

let kup _UU039b_ _UU0393_ _UU0394_ k0 _UU03c3_ x =
  match vsplit _UU039b_ _UU0393_ _UU03c3_ x with
  | Inl z -> Inl (vl _UU039b_ _UU03c3_ _UU0394_ z)
  | Inr y -> eshift _UU039b_ _UU0394_ _UU03c3_ (k0 _UU03c3_ y)

(** val trav :
    'a1 ctx -> 'a1 -> ('a1, 'a2) tm -> 'a1 ctx -> ('a1, 'a2) kit -> ('a1,
    'a2) tm **)

let trav =
  let rec trav0 _ _ t _UU0394_ k0 =
    match t with
    | Tvar (_UU0393_0, _UU03c3_, x, a) ->
      (match k0 _UU03c3_ x with
       | Inl y ->
         Tvar (_UU0394_, _UU03c3_, y,
           (trav_args _UU0393_0 (dom _UU03c3_) a _UU0394_ k0))
       | Inr p ->
         let (u, f) = p in
         f _UU0394_ u (trav_args _UU0393_0 (dom _UU03c3_) a _UU0394_ k0))
    | Tsym (_UU0393_0, _UU03c3_, c, a) ->
      Tsym (_UU0394_, _UU03c3_, c,
        (trav_args _UU0393_0 (dom _UU03c3_) a _UU0394_ k0))
  and trav_args _ _ a _UU0394_ x =
    match a with
    | Anil _ -> Anil _UU0394_
    | Acons (_UU0393_0, _UU03c3_, _UU0398_0, t, a') ->
      Acons (_UU0394_, _UU03c3_, _UU0398_0,
        (trav0 (app (dom _UU03c3_) _UU0393_0) (cod _UU03c3_) t
          (app (dom _UU03c3_) _UU0394_)
          (kup (dom _UU03c3_) _UU0393_0 _UU0394_ x)),
        (trav_args _UU0393_0 _UU0398_0 a' _UU0394_ x))
  in trav0

(** val inst_kit :
    'a1 spec list -> 'a1 ctx -> ('a1, 'a2) args -> ('a1, ('a1, 'a2) applier)
    all -> ('a1, 'a2) kit **)

let inst_kit _UU0398_ _UU039e_ a fs _UU03c3_ x =
  match vsplit _UU0398_ _UU039e_ _UU03c3_ x with
  | Inl z ->
    Inr ((aget _UU039e_ _UU0398_ _UU03c3_ z a),
      (all_get _UU0398_ _UU03c3_ z fs))
  | Inr y -> Inl y

(** val happ : 'a1 spec -> ('a1, 'a2) applier **)

let rec happ _UU03c3_ _UU039e_ u a =
  let Spec (_UU0398_, b) = _UU03c3_ in
  trav (app (dom (Spec (_UU0398_, b))) _UU039e_) (cod (Spec (_UU0398_, b))) u
    _UU039e_
    (inst_kit _UU0398_ _UU039e_ a
      (let rec go = function
       | [] -> Obj.magic ()
       | _UU03c4_ :: _UU0398_1 -> Obj.magic ((happ _UU03c4_), (go _UU0398_1))
       in go _UU0398_))

(** val eta : 'a1 spec -> 'a1 ctx -> 'a1 var -> ('a1, 'a2) tms **)

let rec eta _UU03c3_ _UU0393_ x =
  let Spec (_UU0398_, b) = _UU03c3_ in
  Tvar ((app _UU0398_ _UU0393_), (Spec (_UU0398_, b)),
  (vr _UU0398_ _UU0393_ (Spec (_UU0398_, b)) x),
  (let rec go _UU0398_0 _UU039e_ x0 =
     match _UU0398_0 with
     | [] -> Anil _UU039e_
     | _UU03c1_ :: _UU0398_1 ->
       Acons (_UU039e_, _UU03c1_, _UU0398_1,
         (eta _UU03c1_ _UU039e_ (x0 _UU03c1_ (Vz (_UU0398_1, _UU03c1_)))),
         (go _UU0398_1 _UU039e_ (fun _UU03c1_' y ->
           x0 _UU03c1_' (Vs (_UU0398_1, _UU03c1_', _UU03c1_, y)))))
   in go _UU0398_ (app _UU0398_ _UU0393_) (fun _UU03c1_ z ->
        vl _UU0398_ _UU03c1_ _UU0393_ z)))

(** val etas :
    'a1 spec list -> 'a1 ctx -> ('a1 spec -> 'a1 var -> 'a1 var) -> ('a1,
    'a2) args **)

let rec etas _UU0398_ _UU039e_ x =
  match _UU0398_ with
  | [] -> Anil _UU039e_
  | _UU03c1_ :: _UU0398_1 ->
    Acons (_UU039e_, _UU03c1_, _UU0398_1,
      (eta _UU03c1_ _UU039e_ (x _UU03c1_ (Vz (_UU0398_1, _UU03c1_)))),
      (etas _UU0398_1 _UU039e_ (fun _UU03c1_' y ->
        x _UU03c1_' (Vs (_UU0398_1, _UU03c1_', _UU03c1_, y)))))

type ('srt, 'sym) sub = 'srt spec -> 'srt var -> ('srt, 'sym) tms

(** val sub_kit : 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) sub -> ('a1, 'a2) kit **)

let sub_kit _ _ _UU03c4_ _UU03c3_ x =
  Inr ((_UU03c4_ _UU03c3_ x), (happ _UU03c3_))

(** val subst :
    'a1 ctx -> 'a1 -> ('a1, 'a2) tm -> 'a1 ctx -> ('a1, 'a2) sub -> ('a1,
    'a2) tm **)

let subst _UU0393_ s t _UU0394_ _UU03c4_ =
  trav _UU0393_ s t _UU0394_ (sub_kit _UU0393_ _UU0394_ _UU03c4_)

type 'rSym rtm =
| Rvar of int * 'rSym rargs
| Rsym of 'rSym * 'rSym rargs
and 'rSym rargs =
| Rnil
| Rcons of 'rSym rtm * 'rSym rargs

(** val lookup : 'a1 ctx -> int -> ('a1 spec, 'a1 var) sigT option **)

let rec lookup _UU0393_ n0 =
  match _UU0393_ with
  | [] -> None
  | _UU03c4_ :: _UU0393_' ->
    ((fun fO fS n -> if n=0 then fO () else fS (n-1))
       (fun _ -> Some (ExistT (_UU03c4_, (Vz (_UU0393_',
       _UU03c4_)))))
       (fun n' ->
       match lookup _UU0393_' n' with
       | Some s ->
         let ExistT (_UU03c3_, x) = s in
         Some (ExistT (_UU03c3_, (Vs (_UU0393_', _UU03c3_, _UU03c4_, x))))
       | None -> None)
       n0)

(** val elab :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 ctx ->
    'a3 rtm -> ('a1, ('a1, 'a2) tm) sigT option **)

let elab srt_eq_dec rspec0 rsym_of0 =
  let rec elab0 _UU0393_ = function
  | Rvar (n0, a) ->
    (match lookup _UU0393_ n0 with
     | Some s ->
       let ExistT (_UU03c3_, x) = s in
       (match elab_args0 _UU0393_ (dom _UU03c3_) a with
        | Some a' ->
          Some (ExistT ((cod _UU03c3_), (Tvar (_UU0393_, _UU03c3_, x, a'))))
        | None -> None)
     | None -> None)
  | Rsym (f, a) ->
    (match elab_args0 _UU0393_ (dom (rspec0 f)) a with
     | Some a' ->
       Some (ExistT ((cod (rspec0 f)), (Tsym (_UU0393_, (rspec0 f),
         (rsym_of0 f), a'))))
     | None -> None)
  and elab_args0 _UU0393_ _UU0398_ a =
    match _UU0398_ with
    | [] -> (match a with
             | Rnil -> Some (Anil _UU0393_)
             | Rcons (_, _) -> None)
    | _UU03c3_ :: _UU0398_' ->
      (match a with
       | Rnil -> None
       | Rcons (t, a') ->
         (match elab0 (app (dom _UU03c3_) _UU0393_) t with
          | Some s0 ->
            let ExistT (s, u) = s0 in
            (match elab_args0 _UU0393_ _UU0398_' a' with
             | Some r0 ->
               if srt_eq_dec s (cod _UU03c3_)
               then Some (Acons (_UU0393_, _UU03c3_, _UU0398_', u, r0))
               else None
             | None -> None)
          | None -> None))
  in elab0

(** val elab_args :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 ctx ->
    'a1 spec list -> 'a3 rargs -> ('a1, 'a2) args option **)

let elab_args srt_eq_dec rspec0 rsym_of0 =
  let rec elab0 _UU0393_ = function
  | Rvar (n0, a) ->
    (match lookup _UU0393_ n0 with
     | Some s ->
       let ExistT (_UU03c3_, x) = s in
       (match elab_args0 _UU0393_ (dom _UU03c3_) a with
        | Some a' ->
          Some (ExistT ((cod _UU03c3_), (Tvar (_UU0393_, _UU03c3_, x, a'))))
        | None -> None)
     | None -> None)
  | Rsym (f, a) ->
    (match elab_args0 _UU0393_ (dom (rspec0 f)) a with
     | Some a' ->
       Some (ExistT ((cod (rspec0 f)), (Tsym (_UU0393_, (rspec0 f),
         (rsym_of0 f), a'))))
     | None -> None)
  and elab_args0 _UU0393_ _UU0398_ a =
    match _UU0398_ with
    | [] -> (match a with
             | Rnil -> Some (Anil _UU0393_)
             | Rcons (_, _) -> None)
    | _UU03c3_ :: _UU0398_' ->
      (match a with
       | Rnil -> None
       | Rcons (t, a') ->
         (match elab0 (app (dom _UU03c3_) _UU0393_) t with
          | Some s0 ->
            let ExistT (s, u) = s0 in
            (match elab_args0 _UU0393_ _UU0398_' a' with
             | Some r0 ->
               if srt_eq_dec s (cod _UU03c3_)
               then Some (Acons (_UU0393_, _UU03c3_, _UU0398_', u, r0))
               else None
             | None -> None)
          | None -> None))
  in elab_args0

(** val var_idx : 'a1 ctx -> 'a1 spec -> 'a1 var -> int **)

let rec var_idx _ _ = function
| Vz (_, _) -> 0
| Vs (_UU0393_0, _UU03c3_0, _, y) ->
  Stdlib.Int.succ (var_idx _UU0393_0 _UU03c3_0 y)

(** val erase :
    ('a1 spec -> 'a2 -> 'a3) -> 'a1 ctx -> 'a1 -> ('a1, 'a2) tm -> 'a3 rtm **)

let erase renc0 =
  let rec erase0 _ _ = function
  | Tvar (_UU0393_0, _UU03c3_, x, a) ->
    Rvar ((var_idx _UU0393_0 _UU03c3_ x),
      (erase_args _UU0393_0 (dom _UU03c3_) a))
  | Tsym (_UU0393_0, _UU03c3_, c, a) ->
    Rsym ((renc0 _UU03c3_ c), (erase_args _UU0393_0 (dom _UU03c3_) a))
  and erase_args _ _ = function
  | Anil _ -> Rnil
  | Acons (_UU0393_0, _UU03c3_, _UU0398_0, t, a') ->
    Rcons ((erase0 (app (dom _UU03c3_) _UU0393_0) (cod _UU03c3_) t),
      (erase_args _UU0393_0 _UU0398_0 a'))
  in erase0

type ('srt, 'sym) vec = ('srt, 'sym) args

(** val vget : 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) vec -> ('a1, 'a2) sub **)

let vget _UU0393_ _UU0394_ v _UU03c3_ x =
  aget _UU0394_ _UU0393_ _UU03c3_ x v

(** val vmap :
    'a1 ctx -> 'a1 ctx -> ('a1 spec -> ('a1, 'a2) tms -> ('a1, 'a2) tms) ->
    'a1 ctx -> ('a1, 'a2) args -> ('a1, 'a2) args **)

let rec vmap _UU0394_ _UU039e_ f _UU0393_ x =
  match _UU0393_ with
  | [] -> Anil _UU039e_
  | _UU03c3_ :: _UU0393_' ->
    Acons (_UU039e_, _UU03c3_, _UU0393_',
      (f _UU03c3_ (ahd _UU0394_ _UU03c3_ _UU0393_' x)),
      (vmap _UU0394_ _UU039e_ f _UU0393_' (atl _UU0394_ _UU03c3_ _UU0393_' x)))

(** val vcat :
    'a1 ctx -> 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) args -> ('a1, 'a2) args ->
    ('a1, 'a2) args **)

let rec vcat _UU039e_ _UU0398_ _UU0393_ x b =
  match _UU0398_ with
  | [] -> b
  | _UU03c3_ :: _UU0398_' ->
    Acons (_UU039e_, _UU03c3_, (app _UU0398_' _UU0393_),
      (ahd _UU039e_ _UU03c3_ _UU0398_' x),
      (vcat _UU039e_ _UU0398_' _UU0393_ (atl _UU039e_ _UU03c3_ _UU0398_' x) b))

(** val vid : 'a1 ctx -> ('a1, 'a2) vec **)

let vid _UU0393_ =
  etas _UU0393_ _UU0393_ (fun _ z -> z)

(** val vsubst :
    'a1 ctx -> 'a1 -> ('a1, 'a2) tm -> 'a1 ctx -> ('a1, 'a2) vec -> ('a1,
    'a2) tm **)

let vsubst _UU0393_ s t _UU0394_ v =
  subst _UU0393_ s t _UU0394_ (vget _UU0393_ _UU0394_ v)

(** val vren :
    'a1 ctx -> 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) vec -> 'a1 ren -> ('a1, 'a2)
    vec **)

let vren _UU0393_ _UU0394_ _UU039e_ v _UU03be_ =
  vmap _UU0394_ _UU039e_ (fun _UU03c3_ u ->
    ren_tms _UU0394_ _UU03c3_ u _UU039e_ _UU03be_) _UU0393_ v

(** val vup :
    'a1 ctx -> 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) vec -> ('a1, 'a2) vec **)

let vup _UU039b_ _UU0393_ _UU0394_ v =
  vcat (app _UU039b_ _UU0394_) _UU039b_ _UU0393_
    (etas _UU039b_ (app _UU039b_ _UU0394_) (fun _UU03c1_ z ->
      vl _UU039b_ _UU03c1_ _UU0394_ z))
    (vren _UU0393_ _UU0394_ (app _UU039b_ _UU0394_) v (wk _UU039b_ _UU0394_))

type ('srt, 'sym) form = ('srt, 'sym) tm

type ('srt, 'sym) premise = { p_ext : 'srt ctx;
                              p_hyps : ('srt, 'sym) form list;
                              p_goal : ('srt, 'sym) form }

type ('srt, 'sym) drule = { d_ctx : 'srt ctx;
                            d_prems : ('srt, 'sym) premise list;
                            d_concl : ('srt, 'sym) form }

(** val vsubst_list :
    'a1 -> 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) form list -> ('a1, 'a2) vec ->
    ('a1, 'a2) form list **)

let vsubst_list p _UU0393_ _UU0394_ l w =
  map (fun _UU03c7_ -> vsubst _UU0393_ p _UU03c7_ _UU0394_ w) l

(** val wk_list :
    'a1 -> 'a1 ctx -> 'a1 ctx -> ('a1, 'a2) form list -> ('a1, 'a2) form list **)

let wk_list p _UU039b_ _UU0393_ l =
  map (fun _UU03c7_ ->
    ren_tm _UU0393_ p _UU03c7_ (app _UU039b_ _UU0393_) (wk _UU039b_ _UU0393_))
    l

(** val inst_goal :
    'a1 -> 'a1 ctx -> ('a1, 'a2) premise -> 'a1 ctx -> ('a1, 'a2) vec ->
    ('a1, 'a2) form **)

let inst_goal p _UU0398_ p0 _UU0393_ v =
  vsubst (app p0.p_ext _UU0398_) p p0.p_goal (app p0.p_ext _UU0393_)
    (vup p0.p_ext _UU0398_ _UU0393_ v)

(** val inst_hyps :
    'a1 -> 'a1 ctx -> ('a1, 'a2) premise -> 'a1 ctx -> ('a1, 'a2) vec ->
    ('a1, 'a2) form list -> ('a1, 'a2) form list **)

let inst_hyps p _UU0398_ p0 _UU0393_ v _UU039e_ =
  app
    (vsubst_list p (app p0.p_ext _UU0398_) (app p0.p_ext _UU0393_) p0.p_hyps
      (vup p0.p_ext _UU0398_ _UU0393_ v))
    (wk_list p p0.p_ext _UU0393_ _UU039e_)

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

(** val rtm_eqb : ('a1 -> 'a1 -> bool) -> 'a1 rtm -> 'a1 rtm -> bool **)

let rtm_eqb rsym_eq_dec0 =
  let rec rtm_eqb0 t u =
    match t with
    | Rvar (n0, a) ->
      (match u with
       | Rvar (m, b) -> (&&) (eqb n0 m) (rargs_eqb a b)
       | Rsym (_, _) -> false)
    | Rsym (f, a) ->
      (match u with
       | Rvar (_, _) -> false
       | Rsym (g, b) ->
         (&&) (if rsym_eq_dec0 f g then true else false) (rargs_eqb a b))
  and rargs_eqb a b =
    match a with
    | Rnil -> (match b with
               | Rnil -> true
               | Rcons (_, _) -> false)
    | Rcons (t, a') ->
      (match b with
       | Rnil -> false
       | Rcons (u, b') -> (&&) (rtm_eqb0 t u) (rargs_eqb a' b'))
  in rtm_eqb0

(** val elab_form :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 -> 'a1
    ctx -> 'a3 rtm -> ('a1, 'a2) form option **)

let elab_form srt_eq_dec rspec0 rsym_of0 p _UU0393_ t =
  match elab srt_eq_dec rspec0 rsym_of0 _UU0393_ t with
  | Some s0 ->
    let ExistT (s, u) = s0 in if srt_eq_dec s p then Some u else None
  | None -> None

(** val elab_forms :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 -> 'a1
    ctx -> 'a3 rtm list -> ('a1, 'a2) form list option **)

let rec elab_forms srt_eq_dec rspec0 rsym_of0 p _UU0393_ = function
| [] -> Some []
| t :: l' ->
  (match elab_form srt_eq_dec rspec0 rsym_of0 p _UU0393_ t with
   | Some _UU03c6_ ->
     (match elab_forms srt_eq_dec rspec0 rsym_of0 p _UU0393_ l' with
      | Some l0 -> Some (_UU03c6_ :: l0)
      | None -> None)
   | None -> None)

(** val elab_prem :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 -> 'a1
    ctx -> ('a1, 'a3) rpremise -> ('a1, 'a2) premise option **)

let elab_prem srt_eq_dec rspec0 rsym_of0 p _UU0398_ p0 =
  match elab_forms srt_eq_dec rspec0 rsym_of0 p (app p0.rp_ext _UU0398_)
          p0.rp_hyps with
  | Some hs ->
    (match elab_form srt_eq_dec rspec0 rsym_of0 p (app p0.rp_ext _UU0398_)
             p0.rp_goal with
     | Some g -> Some { p_ext = p0.rp_ext; p_hyps = hs; p_goal = g }
     | None -> None)
  | None -> None

(** val elab_prems :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 -> 'a1
    ctx -> ('a1, 'a3) rpremise list -> ('a1, 'a2) premise list option **)

let rec elab_prems srt_eq_dec rspec0 rsym_of0 p _UU0398_ = function
| [] -> Some []
| p0 :: l' ->
  (match elab_prem srt_eq_dec rspec0 rsym_of0 p _UU0398_ p0 with
   | Some q ->
     (match elab_prems srt_eq_dec rspec0 rsym_of0 p _UU0398_ l' with
      | Some l0 -> Some (q :: l0)
      | None -> None)
   | None -> None)

(** val elab_rule :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 -> ('a1,
    'a3) rrule -> ('a1, 'a2) drule option **)

let elab_rule srt_eq_dec rspec0 rsym_of0 p r0 =
  match elab_prems srt_eq_dec rspec0 rsym_of0 p r0.rr_ctx r0.rr_prems with
  | Some ps ->
    (match elab_form srt_eq_dec rspec0 rsym_of0 p r0.rr_ctx r0.rr_concl with
     | Some c -> Some { d_ctx = r0.rr_ctx; d_prems = ps; d_concl = c }
     | None -> None)
  | None -> None

(** val form_eqb :
    ('a3 -> 'a3 -> bool) -> ('a1 spec -> 'a2 -> 'a3) -> 'a1 -> 'a1 ctx ->
    ('a1, 'a2) form -> ('a1, 'a2) form -> bool **)

let form_eqb rsym_eq_dec0 renc0 p _UU0393_ _UU03c6_ _UU03c8_ =
  rtm_eqb rsym_eq_dec0 (erase renc0 _UU0393_ p _UU03c6_)
    (erase renc0 _UU0393_ p _UU03c8_)

(** val chk :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> ('a3 -> 'a3
    -> bool) -> ('a1 spec -> 'a2 -> 'a3) -> 'a1 -> ('a1 ctx -> 'a4 -> ('a1,
    'a2) form -> ('a1, 'a2) form -> bool) -> ('a5 -> ('a1, 'a3) rrule option)
    -> 'a1 ctx -> ('a1, 'a2) form list -> ('a1, 'a2) form -> ('a3, 'a4, 'a5)
    rproof -> bool **)

let chk srt_eq_dec rspec0 rsym_of0 rsym_eq_dec0 renc0 p cert_check rule_of0 =
  let rec chk0 _UU0393_ _UU039e_ _UU03c6_ = function
  | Pax n0 ->
    (match nth_error _UU039e_ n0 with
     | Some _UU03c8_ ->
       form_eqb rsym_eq_dec0 renc0 p _UU0393_ _UU03c8_ _UU03c6_
     | None -> false)
  | Pconv (c, _UU03c8_r, _UU03c0_') ->
    (match elab_form srt_eq_dec rspec0 rsym_of0 p _UU0393_ _UU03c8_r with
     | Some _UU03c8_ ->
       (&&) (cert_check _UU0393_ c _UU03c8_ _UU03c6_)
         (chk0 _UU0393_ _UU039e_ _UU03c8_ _UU03c0_')
     | None -> false)
  | Prule (i, vr0, ps) ->
    (match rule_of0 i with
     | Some r0 ->
       (match elab_rule srt_eq_dec rspec0 rsym_of0 p r0 with
        | Some d ->
          (match elab_args srt_eq_dec rspec0 rsym_of0 _UU0393_ d.d_ctx vr0 with
           | Some v ->
             (&&)
               (form_eqb rsym_eq_dec0 renc0 p _UU0393_
                 (vsubst d.d_ctx p d.d_concl _UU0393_ v) _UU03c6_)
               (chk_prems _UU0393_ _UU039e_ d.d_ctx v d.d_prems ps)
           | None -> false)
        | None -> false)
     | None -> false)
  and chk_prems _UU0393_ _UU039e_ _UU0398_ v prems ps =
    match prems with
    | [] -> (match ps with
             | Pnil -> true
             | Pcons (_, _) -> false)
    | p0 :: prems' ->
      (match ps with
       | Pnil -> false
       | Pcons (_UU03c0_, ps') ->
         (&&)
           (chk0 (app p0.p_ext _UU0393_)
             (inst_hyps p _UU0398_ p0 _UU0393_ v _UU039e_)
             (inst_goal p _UU0398_ p0 _UU0393_ v) _UU03c0_)
           (chk_prems _UU0393_ _UU039e_ _UU0398_ v prems' ps'))
  in chk0

(** val check_judgment :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> ('a3 -> 'a3
    -> bool) -> ('a1 spec -> 'a2 -> 'a3) -> 'a1 -> ('a1 ctx -> 'a4 -> ('a1,
    'a2) form -> ('a1, 'a2) form -> bool) -> ('a5 -> ('a1, 'a3) rrule option)
    -> 'a1 ctx -> 'a3 rtm list -> 'a3 rtm -> ('a3, 'a4, 'a5) rproof -> bool **)

let check_judgment srt_eq_dec rspec0 rsym_of0 rsym_eq_dec0 renc0 p cert_check rule_of0 _UU0393_ _UU039e_r _UU03c6_r _UU03c0_ =
  match elab_forms srt_eq_dec rspec0 rsym_of0 p _UU0393_ _UU039e_r with
  | Some _UU039e_ ->
    (match elab_form srt_eq_dec rspec0 rsym_of0 p _UU0393_ _UU03c6_r with
     | Some _UU03c6_ ->
       chk srt_eq_dec rspec0 rsym_of0 rsym_eq_dec0 renc0 p cert_check
         rule_of0 _UU0393_ _UU039e_ _UU03c6_ _UU03c0_
     | None -> false)
  | None -> false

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

(** val elab_at :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 ctx ->
    'a3 rtm -> 'a1 -> ('a1, 'a2) tm option **)

let elab_at srt_eq_dec rspec0 rsym_of0 _UU0393_ t s =
  match elab srt_eq_dec rspec0 rsym_of0 _UU0393_ t with
  | Some s0 ->
    let ExistT (s', u) = s0 in if srt_eq_dec s' s then Some u else None
  | None -> None

(** val elab_crule :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> ('a1, 'a3)
    rcrule -> ('a1, 'a2) rule option **)

let elab_crule srt_eq_dec rspec0 rsym_of0 r0 =
  match elab srt_eq_dec rspec0 rsym_of0 r0.rc_ctx r0.rc_lhs with
  | Some s0 ->
    let ExistT (s, l) = s0 in
    (match elab_at srt_eq_dec rspec0 rsym_of0 r0.rc_ctx r0.rc_rhs s with
     | Some r1 ->
       Some { r_ctx = r0.rc_ctx; r_sort = s; r_lhs = l; r_rhs = r1 }
     | None -> None)
  | None -> None

(** val same_sort :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> 'a1 ctx ->
    'a3 rtm -> 'a3 rtm -> bool **)

let same_sort srt_eq_dec rspec0 rsym_of0 _UU0393_ t u =
  match elab srt_eq_dec rspec0 rsym_of0 _UU0393_ t with
  | Some s0 ->
    let ExistT (s, _) = s0 in
    (match elab srt_eq_dec rspec0 rsym_of0 _UU0393_ u with
     | Some s1 ->
       let ExistT (s', _) = s1 in if srt_eq_dec s s' then true else false
     | None -> false)
  | None -> false

(** val rcc :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> ('a3 -> 'a3
    -> bool) -> ('a1 spec -> 'a2 -> 'a3) -> ('a4 -> ('a1, 'a3) rcrule option)
    -> 'a1 ctx -> 'a3 rtm -> 'a3 rtm -> ('a3, 'a4) ccert -> bool **)

let rcc srt_eq_dec rspec0 rsym_of0 rsym_eq_dec0 renc0 crule_of0 =
  let rec rcc0 _UU0393_ t u = function
  | Cc_refl -> rtm_eqb rsym_eq_dec0 t u
  | Cc_rule (nm, v, dir) ->
    (match crule_of0 nm with
     | Some r0 ->
       (match elab_crule srt_eq_dec rspec0 rsym_of0 r0 with
        | Some r1 ->
          (match elab_args srt_eq_dec rspec0 rsym_of0 _UU0393_ r1.r_ctx v with
           | Some v0 ->
             let l =
               erase renc0 _UU0393_ r1.r_sort
                 (vsubst r1.r_ctx r1.r_sort r1.r_lhs _UU0393_ v0)
             in
             let r' =
               erase renc0 _UU0393_ r1.r_sort
                 (vsubst r1.r_ctx r1.r_sort r1.r_rhs _UU0393_ v0)
             in
             if dir
             then (&&) (rtm_eqb rsym_eq_dec0 l t) (rtm_eqb rsym_eq_dec0 r' u)
             else (&&) (rtm_eqb rsym_eq_dec0 r' t) (rtm_eqb rsym_eq_dec0 l u)
           | None -> false)
        | None -> false)
     | None -> false)
  | Cc_sym c' -> rcc0 _UU0393_ u t c'
  | Cc_trans (m, c1, c2) ->
    (&&)
      ((&&) (same_sort srt_eq_dec rspec0 rsym_of0 _UU0393_ t m)
        (rcc0 _UU0393_ t m c1))
      (rcc0 _UU0393_ m u c2)
  | Cc_cong cs ->
    (match t with
     | Rvar (n0, a) ->
       (match u with
        | Rvar (n', a') ->
          (&&) ((=) n0 n')
            (match lookup _UU0393_ n0 with
             | Some s ->
               let ExistT (_UU03c3_, _) = s in
               rcc_args _UU0393_ (dom _UU03c3_) a a' cs
             | None -> false)
        | Rsym (_, _) -> false)
     | Rsym (f, a) ->
       (match u with
        | Rvar (_, _) -> false
        | Rsym (f', a') ->
          (&&) (if rsym_eq_dec0 f f' then true else false)
            (rcc_args _UU0393_ (dom (rspec0 f)) a a' cs)))
  and rcc_args _UU0393_ _UU0398_ a a' = function
  | Cc_nil ->
    (match _UU0398_ with
     | [] ->
       (match a with
        | Rnil -> (match a' with
                   | Rnil -> true
                   | Rcons (_, _) -> false)
        | Rcons (_, _) -> false)
     | _ :: _ -> false)
  | Cc_cons (c, cs') ->
    (match _UU0398_ with
     | [] -> false
     | _UU03c3_ :: _UU0398_' ->
       (match a with
        | Rnil -> false
        | Rcons (t, a1) ->
          (match a' with
           | Rnil -> false
           | Rcons (t', a1') ->
             (&&) (rcc0 (app (dom _UU03c3_) _UU0393_) t t' c)
               (rcc_args _UU0393_ _UU0398_' a1 a1' cs'))))
  in rcc0

(** val conv_check :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> ('a3 -> 'a3
    -> bool) -> ('a1 spec -> 'a2 -> 'a3) -> ('a4 -> ('a1, 'a3) rcrule option)
    -> 'a1 -> 'a1 ctx -> ('a3, 'a4) ccert -> ('a1, 'a2) tm -> ('a1, 'a2) tm
    -> bool **)

let conv_check srt_eq_dec rspec0 rsym_of0 rsym_eq_dec0 renc0 crule_of0 s _UU0393_ c x y =
  rcc srt_eq_dec rspec0 rsym_of0 rsym_eq_dec0 renc0 crule_of0 _UU0393_
    (erase renc0 _UU0393_ s x) (erase renc0 _UU0393_ s y) c

type grade = int * int

type bound =
| Fin of int
| Omega

(** val chi : int -> int **)

let chi q =
  if (=) q 0 then 0 else Stdlib.Int.succ 0

(** val garr : grade -> grade -> grade **)

let garr g g' =
  ((Nat.max (Stdlib.Int.succ (fst g)) (fst g')),
    (Nat.max (add (snd g) (chi (snd g))) (snd g')))

type 's fty =
| Tbase of 's
| TO
| Tarr of 's fty * 's fty

(** val tgr : 'a1 fty -> grade **)

let rec tgr = function
| Tbase _ -> (0, 0)
| TO -> (0, (Stdlib.Int.succ 0))
| Tarr (a, b) -> garr (tgr a) (tgr b)

(** val bleb : int -> bound -> bool **)

let bleb m = function
| Fin k0 -> (<=) m k0
| Omega -> true

(** val bltb : int -> bound -> bool **)

let bltb m = function
| Fin k0 -> Nat.ltb m k0
| Omega -> true

(** val inb : bound -> bound -> 'a1 fty -> bool **)

let inb n0 p t =
  (&&) (bleb (fst (tgr t)) n0) (bleb (snd (tgr t)) p)

type 's srt = 's fty

(** val qb : bound -> bound -> 'a1 fty -> bool **)

let qb n0 p t =
  (&&) (bltb (fst (tgr t)) n0) (bltb (snd (tgr t)) p)

type 's farr =
| Farr_i of 's srt * 's srt

(** val sO : bound -> bound -> 'a1 srt **)

let sO _ _ =
  TO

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

(** val fty_dec : ('a1 -> 'a1 -> bool) -> 'a1 fty -> 'a1 fty -> bool **)

let rec fty_dec sdec_S x y =
  match x with
  | Tbase s -> (match y with
                | Tbase s0 -> sdec_S s s0
                | _ -> false)
  | TO -> (match y with
           | TO -> true
           | _ -> false)
  | Tarr (a, b) ->
    (match y with
     | Tarr (a0, b0) ->
       if fty_dec sdec_S a a0 then fty_dec sdec_S b b0 else false
     | _ -> false)

type bty = string fty

(** val bty_dec : bty -> bty -> bool **)

let bty_dec =
  fty_dec (=)

type sexp =
| SV of int
| SB of string
| SOO
| SArr of sexp * sexp

(** val sinst : bty list -> sexp -> bty option **)

let rec sinst ps = function
| SV i -> nth_error ps i
| SB b -> Some (Tbase b)
| SOO -> Some TO
| SArr (a, b) ->
  (match sinst ps a with
   | Some a' ->
     (match sinst ps b with
      | Some b' -> Some (Tarr (a', b'))
      | None -> None)
   | None -> None)

type sspec =
| SSpec of sspec list * sexp

(** val s_UU03b9_ : sexp -> sspec **)

let s_UU03b9_ e =
  SSpec ([], e)

type guard =
| GQuant of sexp
| GData of sexp

(** val to_srt : bound -> bound -> bty -> string srt option **)

let to_srt n0 p t =
  if inb n0 p t then Some t else None

(** val inst_spec :
    bound -> bound -> bty list -> sspec -> string srt spec option **)

let rec inst_spec n0 p ps = function
| SSpec (d, c) ->
  (match let rec go = function
         | [] -> Some []
         | _UU03c4_ :: l' ->
           (match inst_spec n0 p ps _UU03c4_ with
            | Some _UU03c4_' ->
              (match go l' with
               | Some l'' -> Some (_UU03c4_' :: l'')
               | None -> None)
            | None -> None)
         in go d with
   | Some d' ->
     (match option_map (fun x -> x)
              (match sinst ps c with
               | Some c' -> to_srt n0 p c'
               | None -> None) with
      | Some c' -> Some (Spec (d', c'))
      | None -> None)
   | None -> None)

(** val inst_specs :
    bound -> bound -> bty list -> sspec list -> string srt spec list option **)

let rec inst_specs n0 p ps = function
| [] -> Some []
| _UU03c4_ :: l' ->
  (match inst_spec n0 p ps _UU03c4_ with
   | Some _UU03c4_' ->
     (match inst_specs n0 p ps l' with
      | Some l'' -> Some (_UU03c4_' :: l'')
      | None -> None)
   | None -> None)

(** val guard_ok : bound -> bound -> bty list -> guard -> bool **)

let guard_ok n0 p ps = function
| GQuant e ->
  (match sinst ps e with
   | Some t -> (&&) (qb n0 p t) (inb n0 p t)
   | None -> false)
| GData e ->
  (match sinst ps e with
   | Some t -> (=) (snd (tgr t)) 0
   | None -> false)

type sdecl = { sd_name : string; sd_arity : int; sd_guards : guard list;
               sd_spec : sspec }

type table = sdecl list

(** val find_decl : table -> string -> sdecl option **)

let find_decl tbl nm =
  find (fun d -> (=) d.sd_name nm) tbl

type cname = string * bty list

(** val cname_dec : cname -> cname -> bool **)

let cname_dec a b =
  let (a0, b0) = a in
  let (s, l) = b in if (=) a0 s then list_eq_dec bty_dec b0 l else false

(** val kspec : bound -> bound -> table -> cname -> string srt spec option **)

let kspec n0 p tbl r0 =
  match find_decl tbl (fst r0) with
  | Some d ->
    if (&&) ((=) (length (snd r0)) d.sd_arity)
         (forallb (guard_ok n0 p (snd r0)) d.sd_guards)
    then inst_spec n0 p (snd r0) d.sd_spec
    else None
  | None -> None

(** val sdec : bound -> bound -> string srt -> string srt -> bool **)

let sdec _ _ =
  bty_dec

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

(** val key_dec : key -> key -> bool **)

let key_dec a b =
  match a with
  | KLam (a0, b0) ->
    (match b with
     | KLam (a1, b1) -> if bty_dec a0 a1 then bty_dec b0 b1 else false
     | _ -> false)
  | KApp (a0, b0) ->
    (match b with
     | KApp (a1, b1) -> if bty_dec a0 a1 then bty_dec b0 b1 else false
     | _ -> false)
  | KImp -> (match b with
             | KImp -> true
             | _ -> false)
  | KAnd -> (match b with
             | KAnd -> true
             | _ -> false)
  | KOr -> (match b with
            | KOr -> true
            | _ -> false)
  | KTop -> (match b with
             | KTop -> true
             | _ -> false)
  | KBot -> (match b with
             | KBot -> true
             | _ -> false)
  | KAll s -> (match b with
               | KAll s0 -> bty_dec s s0
               | _ -> false)
  | KEx s -> (match b with
              | KEx s0 -> bty_dec s s0
              | _ -> false)
  | KEq s -> (match b with
              | KEq s0 -> bty_dec s s0
              | _ -> false)
  | KConst r0 -> (match b with
                  | KConst r1 -> cname_dec r0 r1
                  | _ -> false)

(** val key_of : bound -> bound -> table -> rSym -> key **)

let key_of _ _ _ x =
  match projT2 x with
  | F_lam (a, b, _, _) -> KLam (a, b)
  | F_app (a, b, _, _) -> KApp (a, b)
  | F_imp -> KImp
  | F_and -> KAnd
  | F_or -> KOr
  | F_top -> KTop
  | F_bot -> KBot
  | F_all s -> KAll s
  | F_ex s -> KEx s
  | F_eq s -> KEq s
  | F_const (_, k0) -> KConst k0

(** val rsym_eq_dec : bound -> bound -> table -> rSym -> rSym -> bool **)

let rsym_eq_dec n0 p tbl x y =
  key_dec (key_of n0 p tbl x) (key_of n0 p tbl y)

(** val rspec : bound -> bound -> table -> rSym -> string srt spec **)

let rspec _ _ _ =
  projT1

(** val rsym_of : bound -> bound -> table -> rSym -> sym **)

let rsym_of _ _ _ =
  projT2

(** val renc : bound -> bound -> table -> string srt spec -> sym -> rSym **)

let renc _ _ _ _UU03c3_ c =
  ExistT (_UU03c3_, c)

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

(** val sinsts : bty list -> sexp list -> bty list option **)

let rec sinsts ps = function
| [] -> Some []
| e :: l' ->
  (match sinst ps e with
   | Some t ->
     (match sinsts ps l' with
      | Some l0 -> Some (t :: l0)
      | None -> None)
   | None -> None)

(** val to_qsrt : bound -> bound -> bty -> (string srt, __) sigT option **)

let to_qsrt n0 p t =
  match to_srt n0 p t with
  | Some s -> if qb n0 p s then Some (ExistT (s, __)) else None
  | None -> None

(** val mk_lam :
    bound -> bound -> table -> string srt -> string srt -> rSym option **)

let mk_lam n0 p _ a b =
  if inb n0 p (Tarr (a, b))
  then Some (ExistT ((Spec (((Spec (((Spec ([], a)) :: []), b)) :: []), (Tarr
         (a, b)))), (F_lam (a, b, (Tarr (a, b)), (Farr_i (a, b))))))
  else None

(** val mk_app :
    bound -> bound -> table -> string srt -> string srt -> rSym option **)

let mk_app n0 p _ a b =
  if inb n0 p (Tarr (a, b))
  then Some (ExistT ((Spec (((Spec ([], (Tarr (a, b)))) :: ((Spec ([],
         a)) :: [])), b)), (F_app (a, b, (Tarr (a, b)), (Farr_i (a, b))))))
  else None

(** val mk_const : bound -> bound -> table -> cname -> rSym option **)

let mk_const n0 p tbl r0 =
  match kspec n0 p tbl r0 with
  | Some _UU03c3_ -> Some (ExistT (_UU03c3_, (F_const (_UU03c3_, r0))))
  | None -> None

(** val inst_tsym :
    bound -> bound -> table -> bty list -> tsym -> rSym option **)

let inst_tsym n0 p tbl ps = function
| TLam (a, b) ->
  (match sinst ps a with
   | Some a' ->
     (match sinst ps b with
      | Some b' ->
        (match to_srt n0 p a' with
         | Some sa ->
           (match to_srt n0 p b' with
            | Some sb -> mk_lam n0 p tbl sa sb
            | None -> None)
         | None -> None)
      | None -> None)
   | None -> None)
| TApp (a, b) ->
  (match sinst ps a with
   | Some a' ->
     (match sinst ps b with
      | Some b' ->
        (match to_srt n0 p a' with
         | Some sa ->
           (match to_srt n0 p b' with
            | Some sb -> mk_app n0 p tbl sa sb
            | None -> None)
         | None -> None)
      | None -> None)
   | None -> None)
| TImp ->
  Some (ExistT ((Spec (((Spec ([], (sO n0 p))) :: ((Spec ([],
    (sO n0 p))) :: [])), (sO n0 p))), F_imp))
| TAnd ->
  Some (ExistT ((Spec (((Spec ([], (sO n0 p))) :: ((Spec ([],
    (sO n0 p))) :: [])), (sO n0 p))), F_and))
| TOr ->
  Some (ExistT ((Spec (((Spec ([], (sO n0 p))) :: ((Spec ([],
    (sO n0 p))) :: [])), (sO n0 p))), F_or))
| TTop -> Some (ExistT ((Spec ([], (sO n0 p))), F_top))
| TBot -> Some (ExistT ((Spec ([], (sO n0 p))), F_bot))
| TAll e ->
  (match sinst ps e with
   | Some t ->
     (match to_qsrt n0 p t with
      | Some s0 ->
        let ExistT (s, _) = s0 in
        Some (ExistT ((Spec (((Spec (((Spec ([], s)) :: []),
        (sO n0 p))) :: []), (sO n0 p))), (F_all s)))
      | None -> None)
   | None -> None)
| TEx e ->
  (match sinst ps e with
   | Some t ->
     (match to_qsrt n0 p t with
      | Some s0 ->
        let ExistT (s, _) = s0 in
        Some (ExistT ((Spec (((Spec (((Spec ([], s)) :: []),
        (sO n0 p))) :: []), (sO n0 p))), (F_ex s)))
      | None -> None)
   | None -> None)
| TEq e ->
  (match sinst ps e with
   | Some t ->
     (match to_qsrt n0 p t with
      | Some s0 ->
        let ExistT (s, _) = s0 in
        Some (ExistT ((Spec (((Spec ([], s)) :: ((Spec ([], s)) :: [])),
        (sO n0 p))), (F_eq s)))
      | None -> None)
   | None -> None)
| TConst (nm, l) ->
  (match sinsts ps l with
   | Some ts -> mk_const n0 p tbl (nm, ts)
   | None -> None)

(** val inst_rtm :
    bound -> bound -> table -> bty list -> tsym rtm -> rSym rtm option **)

let inst_rtm n0 p tbl =
  let rec inst_rtm0 ps = function
  | Rvar (i, a) -> option_map (fun x -> Rvar (i, x)) (inst_rargs0 ps a)
  | Rsym (c, a) ->
    (match inst_tsym n0 p tbl ps c with
     | Some c' ->
       (match inst_rargs0 ps a with
        | Some a' -> Some (Rsym (c', a'))
        | None -> None)
     | None -> None)
  and inst_rargs0 ps = function
  | Rnil -> Some Rnil
  | Rcons (t, a') ->
    (match inst_rtm0 ps t with
     | Some t' ->
       (match inst_rargs0 ps a' with
        | Some a'' -> Some (Rcons (t', a''))
        | None -> None)
     | None -> None)
  in inst_rtm0

(** val inst_rargs :
    bound -> bound -> table -> bty list -> tsym rargs -> rSym rargs option **)

let inst_rargs n0 p tbl =
  let rec inst_rtm0 ps = function
  | Rvar (i, a) -> option_map (fun x -> Rvar (i, x)) (inst_rargs0 ps a)
  | Rsym (c, a) ->
    (match inst_tsym n0 p tbl ps c with
     | Some c' ->
       (match inst_rargs0 ps a with
        | Some a' -> Some (Rsym (c', a'))
        | None -> None)
     | None -> None)
  and inst_rargs0 ps = function
  | Rnil -> Some Rnil
  | Rcons (t, a') ->
    (match inst_rtm0 ps t with
     | Some t' ->
       (match inst_rargs0 ps a' with
        | Some a'' -> Some (Rcons (t', a''))
        | None -> None)
     | None -> None)
  in inst_rargs0

(** val inst_rtms :
    bound -> bound -> table -> bty list -> tsym rtm list -> rSym rtm list
    option **)

let rec inst_rtms n0 p tbl ps = function
| [] -> Some []
| t :: l' ->
  (match inst_rtm n0 p tbl ps t with
   | Some t' ->
     (match inst_rtms n0 p tbl ps l' with
      | Some l0 -> Some (t' :: l0)
      | None -> None)
   | None -> None)

type tpremise = { tp_ext : sspec list; tp_hyps : tsym rtm list;
                  tp_goal : tsym rtm }

type rtemplate = { rt_name : string; rt_arity : int; rt_guards : guard list;
                   rt_ctx : sspec list; rt_prems : tpremise list;
                   rt_concl : tsym rtm }

(** val inst_prem :
    bound -> bound -> table -> bty list -> tpremise -> (string srt, rSym)
    rpremise option **)

let inst_prem n0 p tbl ps q =
  match inst_specs n0 p ps q.tp_ext with
  | Some e ->
    (match inst_rtms n0 p tbl ps q.tp_hyps with
     | Some h ->
       (match inst_rtm n0 p tbl ps q.tp_goal with
        | Some g -> Some { rp_ext = e; rp_hyps = h; rp_goal = g }
        | None -> None)
     | None -> None)
  | None -> None

(** val inst_prems :
    bound -> bound -> table -> bty list -> tpremise list -> (string srt,
    rSym) rpremise list option **)

let rec inst_prems n0 p tbl ps = function
| [] -> Some []
| q :: l' ->
  (match inst_prem n0 p tbl ps q with
   | Some q' ->
     (match inst_prems n0 p tbl ps l' with
      | Some l0 -> Some (q' :: l0)
      | None -> None)
   | None -> None)

(** val inst_rule :
    bound -> bound -> table -> bty list -> rtemplate -> (string srt, rSym)
    rrule option **)

let inst_rule n0 p tbl ps r0 =
  if (&&) ((=) (length ps) r0.rt_arity)
       (forallb (guard_ok n0 p ps) r0.rt_guards)
  then (match inst_specs n0 p ps r0.rt_ctx with
        | Some c ->
          (match inst_prems n0 p tbl ps r0.rt_prems with
           | Some p0 ->
             (match inst_rtm n0 p tbl ps r0.rt_concl with
              | Some g -> Some { rr_ctx = c; rr_prems = p0; rr_concl = g }
              | None -> None)
           | None -> None)
        | None -> None)
  else None

type rtable = rtemplate list

type rname = cname

(** val rule_of :
    bound -> bound -> table -> rtable -> rname -> (string srt, rSym) rrule
    option **)

let rule_of n0 p tbl rt x =
  match find (fun r0 -> (=) r0.rt_name (fst x)) rt with
  | Some r0 -> inst_rule n0 p tbl (snd x) r0
  | None -> None

type ctemplate = { ct_name : string; ct_arity : int; ct_guards : guard list;
                   ct_ctx : sspec list; ct_lhs : tsym rtm; ct_rhs : tsym rtm }

type ctable = ctemplate list

(** val inst_crule :
    bound -> bound -> table -> bty list -> ctemplate -> (string srt, rSym)
    rcrule option **)

let inst_crule n0 p tbl ps r0 =
  if (&&) ((=) (length ps) r0.ct_arity)
       (forallb (guard_ok n0 p ps) r0.ct_guards)
  then (match inst_specs n0 p ps r0.ct_ctx with
        | Some c ->
          (match inst_rtm n0 p tbl ps r0.ct_lhs with
           | Some l ->
             (match inst_rtm n0 p tbl ps r0.ct_rhs with
              | Some r1 -> Some { rc_ctx = c; rc_lhs = l; rc_rhs = r1 }
              | None -> None)
           | None -> None)
        | None -> None)
  else None

(** val crule_of :
    bound -> bound -> table -> ctable -> rname -> (string srt, rSym) rcrule
    option **)

let crule_of n0 p tbl ct x =
  match find (fun r0 -> (=) r0.ct_name (fst x)) ct with
  | Some r0 -> inst_crule n0 p tbl (snd x) r0
  | None -> None

type tname = string * sexp list

(** val inst_tname : bty list -> tname -> rname option **)

let inst_tname ps x =
  option_map (fun x0 -> ((fst x), x0)) (sinsts ps (snd x))

(** val inst_cert :
    bound -> bound -> table -> bty list -> (tsym, tname) ccert -> (rSym,
    rname) ccert option **)

let inst_cert n0 p tbl =
  let rec inst_cert0 ps = function
  | Cc_refl -> Some Cc_refl
  | Cc_rule (nm, v, dir) ->
    (match inst_tname ps nm with
     | Some nm' ->
       (match inst_rargs n0 p tbl ps v with
        | Some v' -> Some (Cc_rule (nm', v', dir))
        | None -> None)
     | None -> None)
  | Cc_sym c' -> option_map (fun x -> Cc_sym x) (inst_cert0 ps c')
  | Cc_trans (m, c1, c2) ->
    (match inst_rtm n0 p tbl ps m with
     | Some m' ->
       (match inst_cert0 ps c1 with
        | Some c1' ->
          (match inst_cert0 ps c2 with
           | Some c2' -> Some (Cc_trans (m', c1', c2'))
           | None -> None)
        | None -> None)
     | None -> None)
  | Cc_cong cs -> option_map (fun x -> Cc_cong x) (inst_certs ps cs)
  and inst_certs ps = function
  | Cc_nil -> Some Cc_nil
  | Cc_cons (c, cs') ->
    (match inst_cert0 ps c with
     | Some c' ->
       (match inst_certs ps cs' with
        | Some cs'' -> Some (Cc_cons (c', cs''))
        | None -> None)
     | None -> None)
  in inst_cert0

(** val tapp1 : int -> tsym rtm -> tsym rtm **)

let tapp1 f x =
  Rvar (f, (Rcons (x, Rnil)))

(** val timp : tsym rtm -> tsym rtm -> tsym rtm **)

let timp a b =
  Rsym (TImp, (Rcons (a, (Rcons (b, Rnil)))))

(** val tand : tsym rtm -> tsym rtm -> tsym rtm **)

let tand a b =
  Rsym (TAnd, (Rcons (a, (Rcons (b, Rnil)))))

(** val tor : tsym rtm -> tsym rtm -> tsym rtm **)

let tor a b =
  Rsym (TOr, (Rcons (a, (Rcons (b, Rnil)))))

(** val ttop : tsym rtm **)

let ttop =
  Rsym (TTop, Rnil)

(** val tbot : tsym rtm **)

let tbot =
  Rsym (TBot, Rnil)

(** val tall : sexp -> tsym rtm -> tsym rtm **)

let tall s body =
  Rsym ((TAll s), (Rcons (body, Rnil)))

(** val tex : sexp -> tsym rtm -> tsym rtm **)

let tex s body =
  Rsym ((TEx s), (Rcons (body, Rnil)))

(** val teq : sexp -> tsym rtm -> tsym rtm -> tsym rtm **)

let teq s a b =
  Rsym ((TEq s), (Rcons (a, (Rcons (b, Rnil)))))

(** val prem : sspec list -> tsym rtm list -> tsym rtm -> tpremise **)

let prem e h g =
  { tp_ext = e; tp_hyps = h; tp_goal = g }

(** val rule0 :
    string -> sspec list -> tpremise list -> tsym rtm -> rtemplate **)

let rule0 nm c p g =
  { rt_name = nm; rt_arity = 0; rt_guards = []; rt_ctx = c; rt_prems = p;
    rt_concl = g }

(** val rule1 :
    string -> sspec list -> tpremise list -> tsym rtm -> rtemplate **)

let rule1 nm c p g =
  { rt_name = nm; rt_arity = (Stdlib.Int.succ 0); rt_guards = []; rt_ctx = c;
    rt_prems = p; rt_concl = g }

(** val oO : sspec **)

let oO =
  s_UU03b9_ SOO

(** val sP : sspec **)

let sP =
  SSpec (((s_UU03b9_ (SV 0)) :: []), SOO)

(** val st : sspec **)

let st =
  s_UU03b9_ (SV 0)

(** val prop_rules : rtable **)

let prop_rules =
  (rule0 "imp_I" (oO :: (oO :: []))
    ((prem [] ((Rvar (0, Rnil)) :: []) (Rvar ((Stdlib.Int.succ 0), Rnil))) :: [])
    (timp (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil)))) :: ((rule0
                                                                    "imp_E"
                                                                    (oO :: (oO :: []))
                                                                    ((prem []
                                                                    []
                                                                    (timp
                                                                    (Rvar (0,
                                                                    Rnil))
                                                                    (Rvar
                                                                    ((Stdlib.Int.succ
                                                                    0),
                                                                    Rnil)))) :: (
                                                                    (prem []
                                                                    [] (Rvar
                                                                    (0,
                                                                    Rnil))) :: []))
                                                                    (Rvar
                                                                    ((Stdlib.Int.succ
                                                                    0),
                                                                    Rnil))) :: (
    (rule0 "and_I" (oO :: (oO :: []))
      ((prem [] [] (Rvar (0, Rnil))) :: ((prem [] [] (Rvar ((Stdlib.Int.succ
                                           0), Rnil))) :: []))
      (tand (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil)))) :: (
    (rule0 "and_E1" (oO :: (oO :: []))
      ((prem [] [] (tand (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil)))) :: [])
      (Rvar (0, Rnil))) :: ((rule0 "and_E2" (oO :: (oO :: []))
                              ((prem [] []
                                 (tand (Rvar (0, Rnil)) (Rvar
                                   ((Stdlib.Int.succ 0), Rnil)))) :: [])
                              (Rvar ((Stdlib.Int.succ 0), Rnil))) :: (
    (rule0 "or_I1" (oO :: (oO :: [])) ((prem [] [] (Rvar (0, Rnil))) :: [])
      (tor (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil)))) :: (
    (rule0 "or_I2" (oO :: (oO :: []))
      ((prem [] [] (Rvar ((Stdlib.Int.succ 0), Rnil))) :: [])
      (tor (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil)))) :: (
    (rule0 "or_E" (oO :: (oO :: (oO :: [])))
      ((prem [] [] (tor (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil)))) :: (
      (prem [] ((Rvar (0, Rnil)) :: []) (Rvar ((Stdlib.Int.succ
        (Stdlib.Int.succ 0)), Rnil))) :: ((prem [] ((Rvar ((Stdlib.Int.succ
                                            0), Rnil)) :: []) (Rvar
                                            ((Stdlib.Int.succ
                                            (Stdlib.Int.succ 0)), Rnil))) :: [])))
      (Rvar ((Stdlib.Int.succ (Stdlib.Int.succ 0)), Rnil))) :: ((rule0
                                                                  "top_I" []
                                                                  [] ttop) :: (
    (rule0 "bot_E" (oO :: []) ((prem [] [] tbot) :: []) (Rvar (0, Rnil))) :: [])))))))))

(** val quant_rules : rtable **)

let quant_rules =
  (rule1 "all_I" (sP :: [])
    ((prem (st :: []) [] (tapp1 (Stdlib.Int.succ 0) (Rvar (0, Rnil)))) :: [])
    (tall (SV 0) (tapp1 (Stdlib.Int.succ 0) (Rvar (0, Rnil))))) :: ((rule1
                                                                    "all_E"
                                                                    (sP :: (st :: []))
                                                                    ((prem []
                                                                    []
                                                                    (tall (SV
                                                                    0)
                                                                    (tapp1
                                                                    (Stdlib.Int.succ
                                                                    0) (Rvar
                                                                    (0,
                                                                    Rnil))))) :: [])
                                                                    (tapp1 0
                                                                    (Rvar
                                                                    ((Stdlib.Int.succ
                                                                    0),
                                                                    Rnil)))) :: (
    (rule1 "ex_I" (sP :: (st :: []))
      ((prem [] [] (tapp1 0 (Rvar ((Stdlib.Int.succ 0), Rnil)))) :: [])
      (tex (SV 0) (tapp1 (Stdlib.Int.succ 0) (Rvar (0, Rnil))))) :: (
    (rule1 "ex_E" (sP :: (oO :: []))
      ((prem [] [] (tex (SV 0) (tapp1 (Stdlib.Int.succ 0) (Rvar (0, Rnil))))) :: (
      (prem (st :: []) ((tapp1 (Stdlib.Int.succ 0) (Rvar (0, Rnil))) :: [])
        (Rvar ((Stdlib.Int.succ (Stdlib.Int.succ 0)), Rnil))) :: []))
      (Rvar ((Stdlib.Int.succ 0), Rnil))) :: ((rule1 "eq_refl" (st :: []) []
                                                (teq (SV 0) (Rvar (0, Rnil))
                                                  (Rvar (0, Rnil)))) :: (
    (rule1 "eq_subst" (sP :: (st :: (st :: [])))
      ((prem [] []
         (teq (SV 0) (Rvar ((Stdlib.Int.succ 0), Rnil)) (Rvar
           ((Stdlib.Int.succ (Stdlib.Int.succ 0)), Rnil)))) :: ((prem [] []
                                                                  (tapp1 0
                                                                    (Rvar
                                                                    ((Stdlib.Int.succ
                                                                    0),
                                                                    Rnil)))) :: []))
      (tapp1 0 (Rvar ((Stdlib.Int.succ (Stdlib.Int.succ 0)), Rnil)))) :: [])))))

(** val em_rule : rtemplate **)

let em_rule =
  rule0 "em" (oO :: []) [] (tor (Rvar (0, Rnil)) (timp (Rvar (0, Rnil)) tbot))

(** val beta_conv : ctemplate **)

let beta_conv =
  { ct_name = "beta"; ct_arity = (Stdlib.Int.succ (Stdlib.Int.succ 0));
    ct_guards = []; ct_ctx = ((SSpec (((s_UU03b9_ (SV 0)) :: []), (SV
    (Stdlib.Int.succ 0)))) :: ((s_UU03b9_ (SV 0)) :: [])); ct_lhs = (Rsym
    ((TApp ((SV 0), (SV (Stdlib.Int.succ 0)))), (Rcons ((Rsym ((TLam ((SV 0),
    (SV (Stdlib.Int.succ 0)))), (Rcons ((Rvar ((Stdlib.Int.succ 0), (Rcons
    ((Rvar (0, Rnil)), Rnil)))), Rnil)))), (Rcons ((Rvar ((Stdlib.Int.succ
    0), Rnil)), Rnil)))))); ct_rhs = (Rvar (0, (Rcons ((Rvar
    ((Stdlib.Int.succ 0), Rnil)), Rnil)))) }

(** val conv_prelude : ctable **)

let conv_prelude =
  beta_conv :: []

(** val intuitionistic_prelude : rtable **)

let intuitionistic_prelude =
  app prop_rules quant_rules

(** val classical_prelude : rtable **)

let classical_prelude =
  app intuitionistic_prelude (em_rule :: [])

(** val chkL :
    ('a1 -> 'a1 -> bool) -> ('a3 -> 'a1 spec) -> ('a3 -> 'a2) -> ('a3 -> 'a3
    -> bool) -> ('a1 spec -> 'a2 -> 'a3) -> 'a1 -> ('a1 ctx -> 'a4 -> ('a1,
    'a2) form -> ('a1, 'a2) form -> bool) -> ('a5 -> ('a1, 'a3) rrule option)
    -> 'a1 ctx -> ('a1, 'a2) premise list -> ('a5 -> int option) -> 'a1 ctx
    -> ('a1, 'a2) vec -> ('a1, 'a2) form list -> ('a1, 'a2) form -> ('a3,
    'a4, 'a5) rproof -> bool **)

let chkL srt_eq_dec rspec0 rsym_of0 rsym_eq_dec0 renc0 p cert_check rule_of0 _UU0398_ locs is_loc =
  let rec chkL0 _UU0393_ _UU03b8_ _UU039e_ _UU03c6_ = function
  | Pax n0 ->
    (match nth_error _UU039e_ n0 with
     | Some _UU03c8_ ->
       form_eqb rsym_eq_dec0 renc0 p _UU0393_ _UU03c8_ _UU03c6_
     | None -> false)
  | Pconv (c, _UU03c8_r, _UU03c0_') ->
    (match elab_form srt_eq_dec rspec0 rsym_of0 p _UU0393_ _UU03c8_r with
     | Some _UU03c8_ ->
       (&&) (cert_check _UU0393_ c _UU03c8_ _UU03c6_)
         (chkL0 _UU0393_ _UU03b8_ _UU039e_ _UU03c8_ _UU03c0_')
     | None -> false)
  | Prule (i, vr0, ps) ->
    (match is_loc i with
     | Some k0 ->
       (match nth_error locs k0 with
        | Some q ->
          (match elab_args srt_eq_dec rspec0 rsym_of0 _UU0393_ q.p_ext vr0 with
           | Some u ->
             (&&)
               (form_eqb rsym_eq_dec0 renc0 p _UU0393_
                 (vsubst (app q.p_ext _UU0398_) p q.p_goal _UU0393_
                   (vcat _UU0393_ q.p_ext _UU0398_ u _UU03b8_))
                 _UU03c6_)
               (chkL_hyps _UU0393_ _UU03b8_ _UU039e_
                 (vsubst_list p (app q.p_ext _UU0398_) _UU0393_ q.p_hyps
                   (vcat _UU0393_ q.p_ext _UU0398_ u _UU03b8_))
                 ps)
           | None -> false)
        | None -> false)
     | None ->
       (match rule_of0 i with
        | Some r0 ->
          (match elab_rule srt_eq_dec rspec0 rsym_of0 p r0 with
           | Some d ->
             (match elab_args srt_eq_dec rspec0 rsym_of0 _UU0393_ d.d_ctx vr0 with
              | Some v ->
                (&&)
                  (form_eqb rsym_eq_dec0 renc0 p _UU0393_
                    (vsubst d.d_ctx p d.d_concl _UU0393_ v) _UU03c6_)
                  (chkL_prems _UU0393_ _UU03b8_ _UU039e_ d.d_ctx v d.d_prems
                    ps)
              | None -> false)
           | None -> false)
        | None -> false))
  and chkL_prems _UU0393_ _UU03b8_ _UU039e_ _UU0398_' v prems ps =
    match prems with
    | [] -> (match ps with
             | Pnil -> true
             | Pcons (_, _) -> false)
    | q :: prems' ->
      (match ps with
       | Pnil -> false
       | Pcons (_UU03c0_, ps') ->
         (&&)
           (chkL0 (app q.p_ext _UU0393_)
             (vren _UU0398_ _UU0393_ (app q.p_ext _UU0393_) _UU03b8_
               (wk q.p_ext _UU0393_))
             (inst_hyps p _UU0398_' q _UU0393_ v _UU039e_)
             (inst_goal p _UU0398_' q _UU0393_ v) _UU03c0_)
           (chkL_prems _UU0393_ _UU03b8_ _UU039e_ _UU0398_' v prems' ps'))
  and chkL_hyps _UU0393_ _UU03b8_ _UU039e_ hs ps =
    match hs with
    | [] -> (match ps with
             | Pnil -> true
             | Pcons (_, _) -> false)
    | h :: hs' ->
      (match ps with
       | Pnil -> false
       | Pcons (_UU03c0_, ps') ->
         (&&) (chkL0 _UU0393_ _UU03b8_ _UU039e_ h _UU03c0_)
           (chkL_hyps _UU0393_ _UU03b8_ _UU039e_ hs' ps'))
  in chkL0

type dtemplate = { dt_name : string; dt_arity : int; dt_guards : guard list;
                   dt_ctx : sspec list; dt_hyps : tsym rtm list;
                   dt_lprems : (string * tpremise) list; dt_concl : tsym rtm;
                   dt_proof : (tsym, (tsym, tname) ccert, tname) rproof }

type dentry =
| Dlazy of dtemplate
| Dchecked of dtemplate

(** val dentry_t : dentry -> dtemplate **)

let dentry_t = function
| Dlazy d -> d
| Dchecked d -> d

type dtable = dentry list

type kcert = (rSym, rname) ccert

(** val kcert_check :
    bound -> bound -> table -> ctable -> string srt ctx -> kcert -> (string
    srt, sym) form -> (string srt, sym) form -> bool **)

let kcert_check n0 p tbl ct _UU0393_ c _UU03c6_ _UU03c8_ =
  conv_check (sdec n0 p) (rspec n0 p tbl) (rsym_of n0 p tbl)
    (rsym_eq_dec n0 p tbl) (renc n0 p tbl) (crule_of n0 p tbl ct) (sO n0 p)
    _UU0393_ c _UU03c6_ _UU03c8_

(** val inst_proof :
    bound -> bound -> table -> bty list -> (tsym, (tsym, tname) ccert, tname)
    rproof -> (rSym, kcert, rname) rproof option **)

let inst_proof n0 p tbl =
  let rec inst_proof0 ps = function
  | Pax k0 -> Some (Pax k0)
  | Pconv (c, _UU03c8_, _UU03c0_') ->
    (match inst_cert n0 p tbl ps c with
     | Some c' ->
       (match inst_rtm n0 p tbl ps _UU03c8_ with
        | Some _UU03c8_' ->
          (match inst_proof0 ps _UU03c0_' with
           | Some _UU03c0_'' -> Some (Pconv (c', _UU03c8_', _UU03c0_''))
           | None -> None)
        | None -> None)
     | None -> None)
  | Prule (i, v, ps') ->
    (match inst_tname ps i with
     | Some i' ->
       (match inst_rargs n0 p tbl ps v with
        | Some v' ->
          (match inst_proofs ps ps' with
           | Some ps'' -> Some (Prule (i', v', ps''))
           | None -> None)
        | None -> None)
     | None -> None)
  and inst_proofs ps = function
  | Pnil -> Some Pnil
  | Pcons (_UU03c0_, l') ->
    (match inst_proof0 ps _UU03c0_ with
     | Some _UU03c0_' ->
       (match inst_proofs ps l' with
        | Some l'' -> Some (Pcons (_UU03c0_', l''))
        | None -> None)
     | None -> None)
  in inst_proof0

(** val check_with :
    bound -> bound -> table -> ctable -> (rname -> (string srt, rSym) rrule
    option) -> string srt ctx -> rSym rtm list -> rSym rtm -> (rSym, kcert,
    rname) rproof -> bool **)

let check_with n0 p tbl ct ro _UU0393_ _UU039e_ _UU03c6_ _UU03c0_ =
  check_judgment (sdec n0 p) (rspec n0 p tbl) (rsym_of n0 p tbl)
    (rsym_eq_dec n0 p tbl) (renc n0 p tbl) (sO n0 p)
    (kcert_check n0 p tbl ct) ro _UU0393_ _UU039e_ _UU03c6_ _UU03c0_

(** val derived_parts :
    bound -> bound -> table -> dtemplate -> bty list -> ((((string srt
    ctx * rSym rtm list) * (string srt, rSym) rpremise list) * rSym
    rtm) * (rSym, kcert, rname) rproof) option **)

let derived_parts n0 p tbl d ps =
  if (&&) (eqb (length ps) d.dt_arity)
       (forallb (guard_ok n0 p ps) d.dt_guards)
  then (match inst_specs n0 p ps d.dt_ctx with
        | Some _UU0393_ ->
          (match inst_rtms n0 p tbl ps d.dt_hyps with
           | Some h ->
             (match inst_prems n0 p tbl ps (map snd d.dt_lprems) with
              | Some l ->
                (match inst_rtm n0 p tbl ps d.dt_concl with
                 | Some g ->
                   (match inst_proof n0 p tbl ps d.dt_proof with
                    | Some _UU03c0_ ->
                      Some ((((_UU0393_, h), l), g), _UU03c0_)
                    | None -> None)
                 | None -> None)
              | None -> None)
           | None -> None)
        | None -> None)
  else None

(** val find_index : string -> string list -> int option **)

let rec find_index nm = function
| [] -> None
| x :: l' ->
  if (=) nm x
  then Some 0
  else (match find_index nm l' with
        | Some k0 -> Some (Stdlib.Int.succ k0)
        | None -> None)

(** val loc_of : string list -> rname -> int option **)

let loc_of names x =
  match snd x with
  | [] -> find_index (fst x) names
  | _ :: _ -> None

(** val loc_rrule :
    bound -> bound -> table -> string srt ctx -> rSym rtm list -> (string
    srt, rSym) rpremise list -> rSym rtm -> (string srt, rSym) rrule **)

let loc_rrule _ _ _ _UU0393_ h l g =
  { rr_ctx = _UU0393_; rr_prems =
    (app (map (fun h0 -> { rp_ext = []; rp_hyps = []; rp_goal = h0 }) h) l);
    rr_concl = g }

(** val check_loc :
    bound -> bound -> table -> ctable -> (rname -> (string srt, rSym) rrule
    option) -> string list -> string srt ctx -> rSym rtm list -> (string srt,
    rSym) rpremise list -> rSym rtm -> (rSym, kcert, rname) rproof -> bool **)

let check_loc n0 p tbl ct ro names _UU0393_ h l g _UU03c0_ =
  match elab_forms (sdec n0 p) (rspec n0 p tbl) (rsym_of n0 p tbl) (sO n0 p)
          _UU0393_ h with
  | Some h' ->
    (match elab_prems (sdec n0 p) (rspec n0 p tbl) (rsym_of n0 p tbl)
             (sO n0 p) _UU0393_ l with
     | Some l' ->
       (match elab_form (sdec n0 p) (rspec n0 p tbl) (rsym_of n0 p tbl)
                (sO n0 p) _UU0393_ g with
        | Some g' ->
          chkL (sdec n0 p) (rspec n0 p tbl) (rsym_of n0 p tbl)
            (rsym_eq_dec n0 p tbl) (renc n0 p tbl) (sO n0 p)
            (kcert_check n0 p tbl ct) ro _UU0393_ l' (loc_of names) _UU0393_
            (vid _UU0393_) h' g' _UU03c0_
        | None -> false)
     | None -> false)
  | None -> false

(** val derived_inst :
    bound -> bound -> table -> ctable -> (rname -> (string srt, rSym) rrule
    option) -> dtemplate -> bty list -> (string srt, rSym) rrule option **)

let derived_inst n0 p tbl ct ro d ps =
  match derived_parts n0 p tbl d ps with
  | Some p0 ->
    let (p2, _UU03c0_) = p0 in
    let (p3, g) = p2 in
    let (p4, l) = p3 in
    let (_UU0393_, h) = p4 in
    if check_loc n0 p tbl ct ro (map fst d.dt_lprems) _UU0393_ h l g _UU03c0_
    then Some (loc_rrule n0 p tbl _UU0393_ h l g)
    else None
  | None -> None

(** val checked_inst :
    bound -> bound -> table -> dtemplate -> bty list -> (string srt, rSym)
    rrule option **)

let checked_inst n0 p tbl d = function
| [] ->
  (match derived_parts n0 p tbl d [] with
   | Some p0 ->
     let (p2, _) = p0 in
     let (p3, g) = p2 in
     let (p4, l) = p3 in
     let (_UU0393_, h) = p4 in Some (loc_rrule n0 p tbl _UU0393_ h l g)
   | None -> None)
| _ :: _ -> None

(** val entry_ok :
    bound -> bound -> table -> ctable -> (rname -> (string srt, rSym) rrule
    option) -> dtemplate -> bool **)

let entry_ok n0 p tbl ct ro d =
  match derived_inst n0 p tbl ct ro d [] with
  | Some _ -> true
  | None -> false

(** val rules_of :
    bound -> bound -> table -> ctable -> rtable -> dtable -> rname -> (string
    srt, rSym) rrule option **)

let rec rules_of n0 p tbl ct rt = function
| [] -> rule_of n0 p tbl rt
| e :: ds' ->
  (fun x ->
    if (=) (fst x) (dentry_t e).dt_name
    then (match e with
          | Dlazy d ->
            derived_inst n0 p tbl ct (rules_of n0 p tbl ct rt ds') d (snd x)
          | Dchecked d -> checked_inst n0 p tbl d (snd x))
    else rules_of n0 p tbl ct rt ds' x)

(** val valid_b :
    bound -> bound -> table -> ctable -> rtable -> dtable -> bool **)

let rec valid_b n0 p tbl ct rt = function
| [] -> true
| d0 :: ds' ->
  (match d0 with
   | Dlazy _ -> valid_b n0 p tbl ct rt ds'
   | Dchecked d ->
     (&&) (entry_ok n0 p tbl ct (rules_of n0 p tbl ct rt ds') d)
       (valid_b n0 p tbl ct rt ds'))

(** val kcheck :
    bound -> bound -> table -> ctable -> rtable -> dtable -> string srt ctx
    -> tsym rtm list -> tsym rtm -> (tsym, (tsym, tname) ccert, tname) rproof
    -> bool **)

let kcheck n0 p tbl ct rt ds _UU0393_ _UU039e_ _UU03c6_ _UU03c0_ =
  match inst_rtms n0 p tbl [] _UU039e_ with
  | Some _UU039e_r ->
    (match inst_rtm n0 p tbl [] _UU03c6_ with
     | Some _UU03c6_r ->
       (match inst_proof n0 p tbl [] _UU03c0_ with
        | Some _UU03c0_r ->
          check_with n0 p tbl ct (rules_of n0 p tbl ct rt ds) _UU0393_
            _UU039e_r _UU03c6_r _UU03c0_r
        | None -> false)
     | None -> false)
  | None -> false

(** val kform_ok :
    bound -> bound -> table -> sspec list -> tsym rtm list -> tsym rtm -> bool **)

let kform_ok n0 p tbl g hs _UU03c6_ =
  match inst_specs n0 p [] g with
  | Some _UU0393_ ->
    (match inst_rtms n0 p tbl [] hs with
     | Some hr ->
       (match inst_rtm n0 p tbl [] _UU03c6_ with
        | Some _UU03c6_r ->
          (match elab_forms (sdec n0 p) (rspec n0 p tbl) (rsym_of n0 p tbl)
                   (sO n0 p) _UU0393_ hr with
           | Some _ ->
             (match elab_form (sdec n0 p) (rspec n0 p tbl) (rsym_of n0 p tbl)
                      (sO n0 p) _UU0393_ _UU03c6_r with
              | Some _ -> true
              | None -> false)
           | None -> false)
        | None -> false)
     | None -> false)
  | None -> false

(** val krule_ok : bound -> bound -> table -> rtable -> string -> bool **)

let krule_ok n0 p tbl rt nm =
  match rule_of n0 p tbl rt (nm, []) with
  | Some r0 ->
    (match elab_rule (sdec n0 p) (rspec n0 p tbl) (rsym_of n0 p tbl)
             (sO n0 p) r0 with
     | Some _ -> true
     | None -> false)
  | None -> false

(** val kconv_ok : bound -> bound -> table -> ctable -> string -> bool **)

let kconv_ok n0 p tbl ct nm =
  match crule_of n0 p tbl ct (nm, []) with
  | Some r0 ->
    (match elab_crule (sdec n0 p) (rspec n0 p tbl) (rsym_of n0 p tbl) r0 with
     | Some _ -> true
     | None -> false)
  | None -> false

(** val n : sexp **)

let n =
  SB "N"

(** val arith_table : table **)

let arith_table =
  { sd_name = "zero"; sd_arity = 0; sd_guards = []; sd_spec =
    (s_UU03b9_ n) } :: ({ sd_name = "succ"; sd_arity = 0; sd_guards = [];
    sd_spec = (SSpec (((s_UU03b9_ n) :: []), n)) } :: ({ sd_name = "rec";
    sd_arity = (Stdlib.Int.succ 0); sd_guards = ((GData (SV 0)) :: []);
    sd_spec = (SSpec (((s_UU03b9_ (SV 0)) :: ((SSpec
    (((s_UU03b9_ n) :: ((s_UU03b9_ (SV 0)) :: [])), (SV
    0))) :: ((s_UU03b9_ n) :: []))), (SV 0))) } :: []))

(** val tzero : tsym rtm **)

let tzero =
  Rsym ((TConst ("zero", [])), Rnil)

(** val tsucc : tsym rtm -> tsym rtm **)

let tsucc t =
  Rsym ((TConst ("succ", [])), (Rcons (t, Rnil)))

(** val trec : sexp -> tsym rtm -> tsym rtm -> tsym rtm -> tsym rtm **)

let trec s z st0 m =
  Rsym ((TConst ("rec", (s :: []))), (Rcons (z, (Rcons (st0, (Rcons (m,
    Rnil)))))))

(** val tlam : sexp -> sexp -> tsym rtm -> tsym rtm **)

let tlam a b body =
  Rsym ((TLam (a, b)), (Rcons (body, Rnil)))

(** val tapp : sexp -> sexp -> tsym rtm -> tsym rtm -> tsym rtm **)

let tapp a b f u =
  Rsym ((TApp (a, b)), (Rcons (f, (Rcons (u, Rnil)))))

(** val tadd : tsym rtm -> tsym rtm -> tsym rtm **)

let tadd a b =
  Rsym ((TConst ("add", [])), (Rcons (a, (Rcons (b, Rnil)))))

(** val tmul : tsym rtm -> tsym rtm -> tsym rtm **)

let tmul a b =
  Rsym ((TConst ("mul", [])), (Rcons (a, (Rcons (b, Rnil)))))

(** val tle : tsym rtm -> tsym rtm -> tsym rtm **)

let tle a b =
  Rsym ((TConst ("le", [])), (Rcons (a, (Rcons (b, Rnil)))))

(** val def_decl : string -> sspec list -> sexp -> sdecl **)

let def_decl nm d c =
  { sd_name = nm; sd_arity = 0; sd_guards = []; sd_spec = (SSpec (d, c)) }

(** val delta : string -> sspec list -> tsym rtm -> tsym rtm -> ctemplate **)

let delta nm d lhs rhs =
  { ct_name = nm; ct_arity = 0; ct_guards = []; ct_ctx = d; ct_lhs = lhs;
    ct_rhs = rhs }

(** val nN : sspec list **)

let nN =
  (s_UU03b9_ n) :: ((s_UU03b9_ n) :: [])

(** val ha_defs : table **)

let ha_defs =
  (def_decl "add" nN n) :: ((def_decl "mul" nN n) :: ((def_decl "le" nN SOO) :: []))

(** val ha_deltas : ctable **)

let ha_deltas =
  (delta "add" nN (tadd (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil)))
    (trec n (Rvar (0, Rnil)) (tsucc (Rvar ((Stdlib.Int.succ 0), Rnil))) (Rvar
      ((Stdlib.Int.succ 0), Rnil)))) :: ((delta "mul" nN
                                           (tmul (Rvar (0, Rnil)) (Rvar
                                             ((Stdlib.Int.succ 0), Rnil)))
                                           (trec n tzero
                                             (tadd (Rvar ((Stdlib.Int.succ
                                               0), Rnil)) (Rvar
                                               ((Stdlib.Int.succ
                                               (Stdlib.Int.succ 0)), Rnil)))
                                             (Rvar ((Stdlib.Int.succ 0),
                                             Rnil)))) :: ((delta "le" nN
                                                            (tle (Rvar (0,
                                                              Rnil)) (Rvar
                                                              ((Stdlib.Int.succ
                                                              0), Rnil)))
                                                            (tex n
                                                              (teq n
                                                                (tadd (Rvar
                                                                  ((Stdlib.Int.succ
                                                                  0), Rnil))
                                                                  (Rvar (0,
                                                                  Rnil)))
                                                                (Rvar
                                                                ((Stdlib.Int.succ
                                                                (Stdlib.Int.succ
                                                                0)), Rnil))))) :: []))

(** val rec_zero : ctemplate **)

let rec_zero =
  { ct_name = "rec_zero"; ct_arity = (Stdlib.Int.succ 0); ct_guards = ((GData
    (SV 0)) :: []); ct_ctx = ((s_UU03b9_ (SV 0)) :: ((SSpec
    (((s_UU03b9_ n) :: ((s_UU03b9_ (SV 0)) :: [])), (SV 0))) :: []));
    ct_lhs =
    (trec (SV 0) (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0))), (Rcons ((Rvar (0, Rnil)), (Rcons ((Rvar
      ((Stdlib.Int.succ 0), Rnil)), Rnil)))))) tzero);
    ct_rhs = (Rvar (0, Rnil)) }

(** val rec_succ : ctemplate **)

let rec_succ =
  { ct_name = "rec_succ"; ct_arity = (Stdlib.Int.succ 0); ct_guards = ((GData
    (SV 0)) :: []); ct_ctx = ((s_UU03b9_ (SV 0)) :: ((SSpec
    (((s_UU03b9_ n) :: ((s_UU03b9_ (SV 0)) :: [])), (SV
    0))) :: ((s_UU03b9_ n) :: []))); ct_lhs =
    (trec (SV 0) (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ (Stdlib.Int.succ
      (Stdlib.Int.succ 0))), (Rcons ((Rvar (0, Rnil)), (Rcons ((Rvar
      ((Stdlib.Int.succ 0), Rnil)), Rnil))))))
      (tsucc (Rvar ((Stdlib.Int.succ (Stdlib.Int.succ 0)), Rnil))));
    ct_rhs = (Rvar ((Stdlib.Int.succ 0), (Rcons ((Rvar ((Stdlib.Int.succ
    (Stdlib.Int.succ 0)), Rnil)), (Rcons
    ((trec (SV 0) (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ (Stdlib.Int.succ
       (Stdlib.Int.succ 0))), (Rcons ((Rvar (0, Rnil)), (Rcons ((Rvar
       ((Stdlib.Int.succ 0), Rnil)), Rnil)))))) (Rvar ((Stdlib.Int.succ
       (Stdlib.Int.succ 0)), Rnil))),
    Rnil)))))) }

(** val arith_convs : ctable **)

let arith_convs =
  app conv_prelude (rec_zero :: (rec_succ :: []))

(** val ha_rules : rtable **)

let ha_rules =
  app intuitionistic_prelude
    ((rule0 "succ_neq_zero" [] []
       (tall n (timp (teq n (tsucc (Rvar (0, Rnil))) tzero) tbot))) :: (
    (rule0 "succ_inj" [] []
      (tall n
        (tall n
          (timp
            (teq n (tsucc (Rvar ((Stdlib.Int.succ 0), Rnil)))
              (tsucc (Rvar (0, Rnil))))
            (teq n (Rvar ((Stdlib.Int.succ 0), Rnil)) (Rvar (0, Rnil))))))) :: (
    (rule0 "induction" ((SSpec (((s_UU03b9_ n) :: []),
      SOO)) :: ((s_UU03b9_ n) :: []))
      ((prem [] [] (tapp1 0 tzero)) :: ((prem ((s_UU03b9_ n) :: [])
                                          ((tapp1 (Stdlib.Int.succ 0) (Rvar
                                             (0, Rnil))) :: [])
                                          (tapp1 (Stdlib.Int.succ 0)
                                            (tsucc (Rvar (0, Rnil))))) :: []))
      (tapp1 0 (Rvar ((Stdlib.Int.succ 0), Rnil)))) :: [])))

(** val n2 : bound **)

let n2 =
  Fin (Stdlib.Int.succ (Stdlib.Int.succ 0))

(** val p1 : bound **)

let p1 =
  Fin (Stdlib.Int.succ 0)

(** val ha_table : table **)

let ha_table =
  app arith_table ha_defs

(** val ha_convs : ctable **)

let ha_convs =
  app arith_convs ha_deltas

(** val ha_check :
    string srt ctx -> tsym rtm list -> tsym rtm -> (tsym, (tsym, tname)
    ccert, tname) rproof -> bool **)

let ha_check =
  kcheck n2 p1 ha_table ha_convs ha_rules []

(** val r : string -> sexp list -> tname **)

let r nm ps =
  (nm, ps)

(** val refl_stmt : tsym rtm **)

let refl_stmt =
  tall n (teq n (Rvar (0, Rnil)) (Rvar (0, Rnil)))

(** val refl_proof : (tsym, (tsym, tname) ccert, tname) rproof **)

let refl_proof =
  Prule ((r "all_I" (n :: [])), (Rcons
    ((teq n (Rvar (0, Rnil)) (Rvar (0, Rnil))), Rnil)), (Pcons ((Prule
    ((r "eq_refl" (n :: [])), (Rcons ((Rvar (0, Rnil)), Rnil)), Pnil)),
    Pnil)))

(** val ind_proof : (tsym, (tsym, tname) ccert, tname) rproof **)

let ind_proof =
  Prule ((r "all_I" (n :: [])), (Rcons
    ((teq n (Rvar (0, Rnil)) (Rvar (0, Rnil))), Rnil)), (Pcons ((Prule
    ((r "induction" []), (Rcons ((teq n (Rvar (0, Rnil)) (Rvar (0, Rnil))),
    (Rcons ((Rvar (0, Rnil)), Rnil)))), (Pcons ((Prule
    ((r "eq_refl" (n :: [])), (Rcons (tzero, Rnil)), Pnil)), (Pcons ((Prule
    ((r "eq_refl" (n :: [])), (Rcons ((tsucc (Rvar (0, Rnil))), Rnil)),
    Pnil)), Pnil)))))), Pnil)))

(** val sz_stmt : tsym rtm **)

let sz_stmt =
  timp (teq n (tsucc tzero) tzero) tbot

(** val sz_proof : (tsym, (tsym, tname) ccert, tname) rproof **)

let sz_proof =
  Prule ((r "all_E" (n :: [])), (Rcons
    ((timp (teq n (tsucc (Rvar (0, Rnil))) tzero) tbot), (Rcons (tzero,
    Rnil)))), (Pcons ((Prule ((r "succ_neq_zero" []), Rnil, Pnil)), Pnil)))

(** val beta_stmt : tsym rtm **)

let beta_stmt =
  teq n (tapp n n (tlam n n (tsucc (Rvar (0, Rnil)))) tzero) (tsucc tzero)

(** val beta_proof : (tsym, (tsym, tname) ccert, tname) rproof **)

let beta_proof =
  Pconv ((Cc_cong (Cc_cons ((Cc_sym (Cc_rule ((r "beta" (n :: (n :: []))),
    (Rcons ((tsucc (Rvar (0, Rnil))), (Rcons (tzero, Rnil)))), true))),
    (Cc_cons (Cc_refl, Cc_nil))))), (teq n (tsucc tzero) (tsucc tzero)),
    (Prule ((r "eq_refl" (n :: [])), (Rcons ((tsucc tzero), Rnil)), Pnil)))

(** val st_succ : tsym rtm **)

let st_succ =
  tsucc (Rvar ((Stdlib.Int.succ 0), Rnil))

(** val rz_stmt : tsym rtm **)

let rz_stmt =
  teq n (trec n tzero st_succ tzero) tzero

(** val rz_proof : (tsym, (tsym, tname) ccert, tname) rproof **)

let rz_proof =
  Pconv ((Cc_cong (Cc_cons ((Cc_sym (Cc_rule ((r "rec_zero" (n :: [])),
    (Rcons (tzero, (Rcons (st_succ, Rnil)))), true))), (Cc_cons (Cc_refl,
    Cc_nil))))), (teq n tzero tzero), (Prule ((r "eq_refl" (n :: [])), (Rcons
    (tzero, Rnil)), Pnil)))

(** val rs_stmt : tsym rtm **)

let rs_stmt =
  teq n (trec n tzero st_succ (tsucc tzero)) (tsucc tzero)

(** val rs_mid : tsym rtm **)

let rs_mid =
  tsucc (trec n tzero st_succ tzero)

(** val rs_proof : (tsym, (tsym, tname) ccert, tname) rproof **)

let rs_proof =
  Pconv ((Cc_cong (Cc_cons ((Cc_sym (Cc_trans (rs_mid, (Cc_rule
    ((r "rec_succ" (n :: [])), (Rcons (tzero, (Rcons (st_succ, (Rcons (tzero,
    Rnil)))))), true)), (Cc_cong (Cc_cons ((Cc_rule
    ((r "rec_zero" (n :: [])), (Rcons (tzero, (Rcons (st_succ, Rnil)))),
    true)), Cc_nil)))))), (Cc_cons (Cc_refl, Cc_nil))))),
    (teq n (tsucc tzero) (tsucc tzero)), (Prule ((r "eq_refl" (n :: [])),
    (Rcons ((tsucc tzero), Rnil)), Pnil)))

(** val nO : sexp **)

let nO =
  SArr (n, SOO)

(** val tdouble : tsym rtm -> tsym rtm **)

let tdouble a =
  Rsym ((TConst ("double", [])), (Rcons (a, Rnil)))

(** val ab_table : table **)

let ab_table =
  app ha_table ((def_decl "double" ((s_UU03b9_ n) :: []) n) :: [])

(** val ab_convs : ctable **)

let ab_convs =
  app ha_convs
    ((delta "double" ((s_UU03b9_ n) :: []) (tdouble (Rvar (0, Rnil)))
       (tadd (Rvar (0, Rnil)) (Rvar (0, Rnil)))) :: [])

(** val st_succ' : tsym rtm **)

let st_succ' =
  tsucc (Rvar ((Stdlib.Int.succ 0), Rnil))

(** val c_add00 : (tsym, tname) ccert **)

let c_add00 =
  Cc_trans ((trec n tzero st_succ' tzero), (Cc_rule ((r "add" []), (Rcons
    (tzero, (Rcons (tzero, Rnil)))), true)), (Cc_rule
    ((r "rec_zero" (n :: [])), (Rcons (tzero, (Rcons (st_succ', Rnil)))),
    true)))

(** val le00_proof : (tsym, (tsym, tname) ccert, tname) rproof **)

let le00_proof =
  Pconv ((Cc_sym (Cc_rule ((r "le" []), (Rcons (tzero, (Rcons (tzero,
    Rnil)))), true))), (tex n (teq n (tadd tzero (Rvar (0, Rnil))) tzero)),
    (Prule ((r "ex_I" (n :: [])), (Rcons
    ((teq n (tadd tzero (Rvar (0, Rnil))) tzero), (Rcons (tzero, Rnil)))),
    (Pcons ((Pconv ((Cc_cong (Cc_cons ((Cc_sym c_add00), (Cc_cons (Cc_refl,
    Cc_nil))))), (teq n tzero tzero), (Prule ((r "eq_refl" (n :: [])), (Rcons
    (tzero, Rnil)), Pnil)))), Pnil)))))

(** val double0_proof : (tsym, (tsym, tname) ccert, tname) rproof **)

let double0_proof =
  Pconv ((Cc_cong (Cc_cons ((Cc_sym (Cc_trans ((tadd tzero tzero), (Cc_rule
    ((r "double" []), (Rcons (tzero, Rnil)), true)), c_add00))), (Cc_cons
    (Cc_refl, Cc_nil))))), (teq n tzero tzero), (Prule
    ((r "eq_refl" (n :: [])), (Rcons (tzero, Rnil)), Pnil)))

(** val za_stmt : tsym rtm **)

let za_stmt =
  tall n (teq n (tadd tzero (Rvar (0, Rnil))) (Rvar (0, Rnil)))

(** val za_step : (tsym, (tsym, tname) ccert, tname) rproof **)

let za_step =
  Pconv ((Cc_cong (Cc_cons ((Cc_sym (Cc_trans
    ((trec n tzero st_succ' (tsucc (Rvar (0, Rnil)))), (Cc_rule
    ((r "add" []), (Rcons (tzero, (Rcons ((tsucc (Rvar (0, Rnil))), Rnil)))),
    true)), (Cc_trans ((tsucc (trec n tzero st_succ' (Rvar (0, Rnil)))),
    (Cc_rule ((r "rec_succ" (n :: [])), (Rcons (tzero, (Rcons (st_succ',
    (Rcons ((Rvar (0, Rnil)), Rnil)))))), true)), (Cc_cong (Cc_cons ((Cc_sym
    (Cc_rule ((r "add" []), (Rcons (tzero, (Rcons ((Rvar (0, Rnil)),
    Rnil)))), true))), Cc_nil)))))))), (Cc_cons (Cc_refl, Cc_nil))))),
    (teq n (tsucc (tadd tzero (Rvar (0, Rnil)))) (tsucc (Rvar (0, Rnil)))),
    (Prule ((r "eq_subst" (n :: [])), (Rcons
    ((teq n (tsucc (tadd tzero (Rvar ((Stdlib.Int.succ 0), Rnil))))
       (tsucc (Rvar (0, Rnil)))),
    (Rcons ((tadd tzero (Rvar (0, Rnil))), (Rcons ((Rvar (0, Rnil)),
    Rnil)))))), (Pcons ((Pax 0), (Pcons ((Prule ((r "eq_refl" (n :: [])),
    (Rcons ((tsucc (tadd tzero (Rvar (0, Rnil)))), Rnil)), Pnil)), Pnil)))))))

(** val za_proof : (tsym, (tsym, tname) ccert, tname) rproof **)

let za_proof =
  Prule ((r "all_I" (n :: [])), (Rcons
    ((teq n (tadd tzero (Rvar (0, Rnil))) (Rvar (0, Rnil))), Rnil)), (Pcons
    ((Prule ((r "induction" []), (Rcons
    ((teq n (tadd tzero (Rvar (0, Rnil))) (Rvar (0, Rnil))), (Rcons ((Rvar
    (0, Rnil)), Rnil)))), (Pcons ((Pconv ((Cc_cong (Cc_cons ((Cc_sym
    c_add00), (Cc_cons (Cc_refl, Cc_nil))))), (teq n tzero tzero), (Prule
    ((r "eq_refl" (n :: [])), (Rcons (tzero, Rnil)), Pnil)))), (Pcons
    (za_step, Pnil)))))), Pnil)))

(** val d_zero_add : dtemplate **)

let d_zero_add =
  { dt_name = "zero_add"; dt_arity = 0; dt_guards = []; dt_ctx = [];
    dt_hyps = []; dt_lprems = []; dt_concl = za_stmt; dt_proof = za_proof }

(** val d_succ_cong : dtemplate **)

let d_succ_cong =
  { dt_name = "succ_cong"; dt_arity = 0; dt_guards = []; dt_ctx = nN;
    dt_hyps =
    ((teq n (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil))) :: []);
    dt_lprems = []; dt_concl =
    (teq n (tsucc (Rvar (0, Rnil)))
      (tsucc (Rvar ((Stdlib.Int.succ 0), Rnil))));
    dt_proof = (Prule ((r "eq_subst" (n :: [])), (Rcons
    ((teq n (tsucc (Rvar ((Stdlib.Int.succ 0), Rnil)))
       (tsucc (Rvar (0, Rnil)))),
    (Rcons ((Rvar (0, Rnil)), (Rcons ((Rvar ((Stdlib.Int.succ 0), Rnil)),
    Rnil)))))), (Pcons ((Pax 0), (Pcons ((Prule ((r "eq_refl" (n :: [])),
    (Rcons ((tsucc (Rvar (0, Rnil))), Rnil)), Pnil)), Pnil)))))) }

(** val d_eq_sym : dtemplate **)

let d_eq_sym =
  { dt_name = "eq_sym"; dt_arity = (Stdlib.Int.succ 0); dt_guards = [];
    dt_ctx = (st :: (st :: [])); dt_hyps =
    ((teq (SV 0) (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil))) :: []);
    dt_lprems = []; dt_concl =
    (teq (SV 0) (Rvar ((Stdlib.Int.succ 0), Rnil)) (Rvar (0, Rnil)));
    dt_proof = (Prule ((r "eq_subst" ((SV 0) :: [])), (Rcons
    ((teq (SV 0) (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil))), (Rcons
    ((Rvar (0, Rnil)), (Rcons ((Rvar ((Stdlib.Int.succ 0), Rnil)),
    Rnil)))))), (Pcons ((Pax 0), (Pcons ((Prule
    ((r "eq_refl" ((SV 0) :: [])), (Rcons ((Rvar (0, Rnil)), Rnil)), Pnil)),
    Pnil)))))) }

(** val ab_derived : dtable **)

let ab_derived =
  (Dlazy d_eq_sym) :: ((Dchecked d_succ_cong) :: ((Dchecked
    d_zero_add) :: []))

(** val ab_check :
    string srt ctx -> tsym rtm list -> tsym rtm -> (tsym, (tsym, tname)
    ccert, tname) rproof -> bool **)

let ab_check =
  kcheck n2 p1 ab_table ab_convs ha_rules ab_derived

(** val sza_stmt : tsym rtm **)

let sza_stmt =
  tall n
    (teq n (tsucc (tadd tzero (Rvar (0, Rnil)))) (tsucc (Rvar (0, Rnil))))

(** val sza_proof : (tsym, (tsym, tname) ccert, tname) rproof **)

let sza_proof =
  Prule ((r "all_I" (n :: [])), (Rcons
    ((teq n (tsucc (tadd tzero (Rvar (0, Rnil)))) (tsucc (Rvar (0, Rnil)))),
    Rnil)), (Pcons ((Prule ((r "succ_cong" []), (Rcons
    ((tadd tzero (Rvar (0, Rnil))), (Rcons ((Rvar (0, Rnil)), Rnil)))),
    (Pcons ((Prule ((r "all_E" (n :: [])), (Rcons
    ((teq n (tadd tzero (Rvar (0, Rnil))) (Rvar (0, Rnil))), (Rcons ((Rvar
    (0, Rnil)), Rnil)))), (Pcons ((Prule ((r "zero_add" []), Rnil, Pnil)),
    Pnil)))), Pnil)))), Pnil)))

(** val zs_stmt : tsym rtm **)

let zs_stmt =
  tall n (timp (teq n tzero (Rvar (0, Rnil))) (teq n (Rvar (0, Rnil)) tzero))

(** val zs_proof : (tsym, (tsym, tname) ccert, tname) rproof **)

let zs_proof =
  Prule ((r "all_I" (n :: [])), (Rcons
    ((timp (teq n tzero (Rvar (0, Rnil))) (teq n (Rvar (0, Rnil)) tzero)),
    Rnil)), (Pcons ((Prule ((r "imp_I" []), (Rcons
    ((teq n tzero (Rvar (0, Rnil))), (Rcons ((teq n (Rvar (0, Rnil)) tzero),
    Rnil)))), (Pcons ((Prule ((r "eq_sym" (n :: [])), (Rcons (tzero, (Rcons
    ((Rvar (0, Rnil)), Rnil)))), (Pcons ((Pax 0), Pnil)))), Pnil)))), Pnil)))

(** val ntoN : sexp **)

let ntoN =
  SArr (n, n)

(** val fs_stmt : tsym rtm **)

let fs_stmt =
  tall ntoN
    (tall ntoN
      (timp (teq ntoN (Rvar ((Stdlib.Int.succ 0), Rnil)) (Rvar (0, Rnil)))
        (teq ntoN (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil)))))

(** val fs_proof : (tsym, (tsym, tname) ccert, tname) rproof **)

let fs_proof =
  Prule ((r "all_I" (ntoN :: [])), (Rcons
    ((tall ntoN
       (timp (teq ntoN (Rvar ((Stdlib.Int.succ 0), Rnil)) (Rvar (0, Rnil)))
         (teq ntoN (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil))))),
    Rnil)), (Pcons ((Prule ((r "all_I" (ntoN :: [])), (Rcons
    ((timp (teq ntoN (Rvar ((Stdlib.Int.succ 0), Rnil)) (Rvar (0, Rnil)))
       (teq ntoN (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil)))),
    Rnil)), (Pcons ((Prule ((r "imp_I" []), (Rcons
    ((teq ntoN (Rvar ((Stdlib.Int.succ 0), Rnil)) (Rvar (0, Rnil))), (Rcons
    ((teq ntoN (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil))),
    Rnil)))), (Pcons ((Prule ((r "eq_sym" (ntoN :: [])), (Rcons ((Rvar
    ((Stdlib.Int.succ 0), Rnil)), (Rcons ((Rvar (0, Rnil)), Rnil)))), (Pcons
    ((Pax 0), Pnil)))), Pnil)))), Pnil)))), Pnil)))

(** val conj_stmt : int -> tsym rtm **)

let rec conj_stmt n0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> ttop)
    (fun k0 -> tand ttop (conj_stmt k0))
    n0

(** val conj_proof : int -> (tsym, (tsym, tname) ccert, tname) rproof **)

let rec conj_proof n0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> Prule ((r "top_I" []), Rnil, Pnil))
    (fun k0 -> Prule ((r "and_I" []), (Rcons (ttop, (Rcons ((conj_stmt k0),
    Rnil)))), (Pcons ((Prule ((r "top_I" []), Rnil, Pnil)), (Pcons
    ((conj_proof k0), Pnil))))))
    n0

(** val num : int -> tsym rtm **)

let rec num n0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> tzero)
    (fun k0 -> tsucc (num k0))
    n0

(** val rec_cert : int -> (tsym, tname) ccert **)

let rec rec_cert k0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> Cc_rule ((r "rec_zero" (n :: [])), (Rcons (tzero, (Rcons
    (st_succ, Rnil)))), true))
    (fun j -> Cc_trans ((tsucc (trec n tzero st_succ (num j))), (Cc_rule
    ((r "rec_succ" (n :: [])), (Rcons (tzero, (Rcons (st_succ, (Rcons
    ((num j), Rnil)))))), true)), (Cc_cong (Cc_cons ((rec_cert j),
    Cc_nil)))))
    k0

(** val addn_stmt : int -> tsym rtm **)

let addn_stmt n0 =
  teq n (tadd tzero (num n0)) (num n0)

(** val addn_proof : int -> (tsym, (tsym, tname) ccert, tname) rproof **)

let addn_proof n0 =
  Pconv ((Cc_cong (Cc_cons ((Cc_sym (Cc_trans
    ((trec n tzero st_succ (num n0)), (Cc_rule ((r "add" []), (Rcons (tzero,
    (Rcons ((num n0), Rnil)))), true)), (rec_cert n0)))), (Cc_cons (Cc_refl,
    Cc_nil))))), (teq n (num n0) (num n0)), (Prule ((r "eq_refl" (n :: [])),
    (Rcons ((num n0), Rnil)), Pnil)))

(** val cname_of : int -> string **)

let rec cname_of j =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> "c")
    (fun i -> (^) "c" (cname_of i))
    j

(** val chain_rule : int -> dtemplate **)

let chain_rule j =
  { dt_name = (cname_of j); dt_arity = 0; dt_guards = []; dt_ctx = nN;
    dt_hyps =
    ((teq n (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil))) :: []);
    dt_lprems = []; dt_concl =
    (teq n (Rvar (0, Rnil)) (Rvar ((Stdlib.Int.succ 0), Rnil))); dt_proof =
    ((fun fO fS n -> if n=0 then fO () else fS (n-1))
       (fun _ -> Pax 0)
       (fun i -> Prule ((r (cname_of i) []), (Rcons ((Rvar (0, Rnil)), (Rcons
       ((Rvar ((Stdlib.Int.succ 0), Rnil)), Rnil)))), (Pcons ((Prule
       ((r (cname_of i) []), (Rcons ((Rvar (0, Rnil)), (Rcons ((Rvar
       ((Stdlib.Int.succ 0), Rnil)), Rnil)))), (Pcons ((Pax 0), Pnil)))),
       Pnil))))
       j) }

(** val chain_table : int -> dtable **)

let rec chain_table k0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> (Dlazy (chain_rule 0)) :: [])
    (fun j -> (Dlazy (chain_rule (Stdlib.Int.succ j))) :: (chain_table j))
    k0

(** val chain_table_checked : int -> dtable **)

let rec chain_table_checked k0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> (Dchecked (chain_rule 0)) :: [])
    (fun j -> (Dchecked
    (chain_rule (Stdlib.Int.succ j))) :: (chain_table_checked j))
    k0

(** val chain_stmt : tsym rtm **)

let chain_stmt =
  timp (teq n tzero tzero) (teq n tzero tzero)

(** val chain_proof : int -> (tsym, (tsym, tname) ccert, tname) rproof **)

let chain_proof k0 =
  Prule ((r "imp_I" []), (Rcons ((teq n tzero tzero), (Rcons
    ((teq n tzero tzero), Rnil)))), (Pcons ((Prule ((r (cname_of k0) []),
    (Rcons (tzero, (Rcons (tzero, Rnil)))), (Pcons ((Pax 0), Pnil)))), Pnil)))

(** val check_conj : int -> bool **)

let check_conj n0 =
  ha_check [] [] (conj_stmt n0) (conj_proof n0)

(** val check_addn : int -> bool **)

let check_addn n0 =
  ha_check [] [] (addn_stmt n0) (addn_proof n0)

(** val check_chain : int -> bool **)

let check_chain k0 =
  kcheck n2 p1 ha_table ha_convs ha_rules (chain_table k0) [] [] chain_stmt
    (chain_proof k0)

(** val check_chain_checked : int -> bool **)

let check_chain_checked k0 =
  kcheck n2 p1 ha_table ha_convs ha_rules (chain_table_checked k0) [] []
    chain_stmt (chain_proof k0)

(** val chain_valid_b : int -> bool **)

let chain_valid_b k0 =
  valid_b n2 p1 ha_table ha_convs ha_rules (chain_table_checked k0)

(** val corpus : ((string * bool) * (unit -> bool)) list **)

let corpus =
  (("refl_all", true), (fun _ ->
    ha_check [] [] refl_stmt refl_proof)) :: ((("refl_all_ind", true),
    (fun _ -> ha_check [] [] refl_stmt ind_proof)) :: ((("succ_zero_neq",
    true), (fun _ -> ha_check [] [] sz_stmt sz_proof)) :: ((("beta_example",
    true), (fun _ ->
    ha_check [] [] beta_stmt beta_proof)) :: ((("rec_zero_example", true),
    (fun _ -> ha_check [] [] rz_stmt rz_proof)) :: ((("rec_succ_example",
    true), (fun _ -> ha_check [] [] rs_stmt rs_proof)) :: ((("le_zero_zero",
    true), (fun _ ->
    ha_check [] [] (tle tzero tzero) le00_proof)) :: ((("double_zero", true),
    (fun _ ->
    kcheck n2 p1 ab_table ab_convs ha_rules [] [] []
      (teq n (tdouble tzero) tzero) double0_proof)) :: ((("zero_add",
    true), (fun _ -> ab_check [] [] za_stmt za_proof)) :: ((("succ_zero_add",
    true), (fun _ -> ab_check [] [] sza_stmt sza_proof)) :: ((("zero_eq_sym",
    true), (fun _ -> ab_check [] [] zs_stmt zs_proof)) :: ((("fun_eq_sym",
    true), (fun _ -> ab_check [] [] fs_stmt fs_proof)) :: ((("reject_wrong",
    false), (fun _ ->
    ha_check [] [] (tall n (teq n (Rvar (0, Rnil)) tzero)) refl_proof)) :: ((("reject_order",
    false), (fun _ ->
    ha_check [] [] (tall nO ttop) (Prule
      ((r "all_I" ((SArr (n, SOO)) :: [])), (Rcons (ttop, Rnil)), (Pcons
      ((Prule ((r "top_I" []), Rnil, Pnil)), Pnil)))))) :: [])))))))))))))
