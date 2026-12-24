(* Mesures de vm_compute dans Rocq sur les familles de Bench.v.
   Lancer par assistant/bench/run.sh (depuis la racine du dépôt, après make). *)
From SF.Assistant Require Import Kernel Examples Bench.

Example conj_100 : check_conj 100 = true. Proof. Time vm_compute. reflexivity. Time Qed.
Example conj_1000 : check_conj 1000 = true. Proof. Time vm_compute. reflexivity. Time Qed.
Example addn_100 : check_addn 100 = true. Proof. Time vm_compute. reflexivity. Time Qed.
Example addn_1000 : check_addn 1000 = true. Proof. Time vm_compute. reflexivity. Time Qed.
Example chain_8 : check_chain 8 = true. Proof. Time vm_compute. reflexivity. Time Qed.
Example chain_12 : check_chain 12 = true. Proof. Time vm_compute. reflexivity. Time Qed.
Example chain_16' : check_chain 16 = true. Proof. Time vm_compute. reflexivity. Time Qed.
Example chain_valid_100 : chain_valid_b 100 = true. Proof. Time vm_compute. reflexivity. Time Qed.
Example chain_checked_100 : check_chain_checked 100 = true. Proof. Time vm_compute. reflexivity. Time Qed.
