(* Extension de signature : le prédécesseur, donné par des conversions. *)
sig ArithPred extends Arith

symbol pred : [N] -> N

conv pred_zero : pred(zero) ~> zero
conv pred_succ (m : N) : pred(succ(m)) ~> m
