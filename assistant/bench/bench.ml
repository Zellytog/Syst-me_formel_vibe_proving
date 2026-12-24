(* Mesures du vérificateur extrait (phase 4) : le corpus de
   theories/Assistant/Examples.v et les familles de Bench.v. *)

open Sfkernel.Kernel

(* Temps moyen d'un appel, en répétant pendant au moins [budget] secondes. *)
let time ?(budget = 0.2) f =
  let t0 = Unix.gettimeofday () in
  let r = f () in
  let t1 = Unix.gettimeofday () in
  let first = t1 -. t0 in
  if first >= budget then (r, first)
  else begin
    let n = max 1 (int_of_float (budget /. max first 1e-6)) in
    let t0 = Unix.gettimeofday () in
    for _ = 1 to n do ignore (f ()) done;
    (r, (Unix.gettimeofday () -. t0) /. float n)
  end

let pp_time t =
  if t < 1e-3 then Printf.sprintf "%7.1f µs" (t *. 1e6)
  else if t < 1. then Printf.sprintf "%7.2f ms" (t *. 1e3)
  else Printf.sprintf "%7.2f s " t

let ok = ref true

let report name expected (r, t) =
  if r <> expected then ok := false;
  Printf.printf "  %-26s %-6s %s%s\n" name (if r then "accepté" else "rejeté")
    (pp_time t) (if r = expected then "" else "   <-- INATTENDU")

let () =
  let sizes l = match Sys.argv with
    | [| _; "quick" |] -> [List.hd l]
    | _ -> l in
  print_endline "Corpus (Examples.v)";
  List.iter (fun ((name, expected), f) -> report name expected (time f)) corpus;
  print_endline "Conjonctions : ⊢ ⊤ ∧ (⊤ ∧ … ⊤)";
  List.iter (fun n -> report (Printf.sprintf "n = %d" n) true (time (fun () -> check_conj n)))
    (sizes [10; 100; 1000; 3000]);
  print_endline "Conversion : ⊢ add(0, succⁿ(0)) = succⁿ(0)";
  List.iter (fun n -> report (Printf.sprintf "n = %d" n) true (time (fun () -> check_addn n)))
    (sizes [10; 100; 1000; 3000]);
  print_endline "Chaîne de règles dérivées (coût 2^k)";
  List.iter (fun k -> report (Printf.sprintf "k = %d" k) true (time (fun () -> check_chain k)))
    (sizes [4; 8; 12; 16]);
  print_endline "La même chaîne, règles vérifiées une fois (validité de la table, puis preuve)";
  List.iter (fun k ->
      report (Printf.sprintf "k = %d, validité" k) true (time (fun () -> chain_valid_b k));
      report (Printf.sprintf "k = %d, preuve" k) true (time (fun () -> check_chain_checked k)))
    (sizes [16; 100; 1000]);
  if not !ok then (prerr_endline "Résultat inattendu."; exit 1)
