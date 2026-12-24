(* Arithmétique : zéro, successeur et récurseur aux sortes de données. *)
sig Arith

sort N

symbol zero : N
symbol succ : [N] -> N
symbol rec{s} : [s, [N, s] -> s, N] -> s   where data s

conv rec_zero{s} (z : s) (st : [N, s] -> s) :
  rec{s}(z, n r. st(n, r), zero) ~> z
  where data s

conv rec_succ{s} (z : s) (st : [N, s] -> s) (m : N) :
  rec{s}(z, n r. st(n, r), succ(m)) ~> st(m, rec{s}(z, n r. st(n, r), m))
  where data s
