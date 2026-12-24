(* Positions dans les fichiers sources et erreurs localisées. *)

type t = { file : string; line : int; col : int }

let dummy = { file = ""; line = 0; col = 0 }

exception Error of t * string

let error loc fmt = Printf.ksprintf (fun s -> raise (Error (loc, s))) fmt

let to_string l =
  if l.file = "" then "" else Printf.sprintf "%s:%d:%d" l.file l.line l.col
