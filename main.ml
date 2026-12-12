(* main.ml — driver for the extracted interval-lock-table checker.
 *
 * The scenario itself (the tables, the grant/deny outcomes and the 21
 * boolean checks) is computed by the Coq-extracted code in checker.ml;
 * this driver only prints the trace and fails (exit 1) if any check
 * did not pass. *)

open Checker

let string_of_mode = function
  | Shared -> "Shared"
  | Exclusive -> "Exclusive"

let string_of_entry e =
  Printf.sprintf "client %d  [%d, %d)  %s"
    e.en_client e.en_lo e.en_hi (string_of_mode e.en_mode)

let print_table name t =
  Printf.printf "%s\n" name;
  if t = [] then Printf.printf "    (empty)\n"
  else List.iter (fun e -> Printf.printf "    %s\n" (string_of_entry e)) t

let print_outcome label = function
  | Some _ -> Printf.printf "%-58s GRANTED\n" label
  | None   -> Printf.printf "%-58s DENIED\n" label

(* Descriptions of the 21 checks, in the same order as [checks]
   in IntervalLocks.v. *)
let descriptions =
  [ "client 1 is granted Shared [0,100) on the empty table"
  ; "table afterwards is exactly [client 1, [0,100), Shared]"
  ; "release of [30,60) splits the lock into [0,30) and [60,100)"
  ; "client 2 requesting Exclusive [40,70) is DENIED"
  ; "client 1 still holds byte 0   (in [0,30))"
  ; "client 1 still holds byte 29  (in [0,30))"
  ; "client 1 still holds byte 60  (in [60,100))"
  ; "client 1 still holds byte 99  (in [60,100))"
  ; "client 1 no longer holds byte 30 (released middle)"
  ; "client 1 no longer holds byte 59 (released middle)"
  ; "client 3 is granted Shared [60,80) (shared+shared coexist)"
  ; "client 1 upgrading [60,100) to Exclusive is DENIED"
  ; "denied upgrade leaves the whole table unchanged"
  ; "client 1 still holds byte 60 after the denied upgrade"
  ; "client 1 still holds byte 99 after the denied upgrade"
  ; "client 1 still holds byte 60 as a SHARED lock"
  ; "client 1 still holds byte 99 as a SHARED lock"
  ; "client 1 upgrading [0,30) to Exclusive is GRANTED (sole holder)"
  ; "client 1 now holds byte 0  as an EXCLUSIVE lock"
  ; "client 1 now holds byte 29 as an EXCLUSIVE lock"
  ; "client 2 requesting Shared [0,30) is DENIED (now exclusive)"
  ]

let () =
  Printf.printf "=== Interval lock table: boundary scenario ===\n\n";
  print_table "t1: client 1 locks [0,100) Shared:" sc_t1;
  print_table "t2: client 1 releases [30,60) (lock splits):" sc_t2;
  print_outcome "client 2 requests Exclusive [40,70):" sc_denied;
  print_table "t3: client 3 locks [60,80) Shared:" sc_t3;
  print_outcome "client 1 upgrades [60,100) to Exclusive:" sc_upg_denied;
  print_table "table after the denied upgrade (must equal t3):" sc_after;
  print_outcome "client 1 upgrades [0,30) to Exclusive:" sc_upg_ok;
  print_table "t4: after the successful upgrade:" sc_t4;
  Printf.printf "\n=== %d boolean checks (computed by extracted code) ===\n\n"
    (List.length checks);
  List.iteri
    (fun i b ->
       let desc =
         try List.nth descriptions i
         with _ -> Printf.sprintf "check #%d" (i + 1)
       in
       Printf.printf "check %2d  [%s]  %s\n" (i + 1)
         (if b then "PASS" else "FAIL") desc)
    checks;
  Printf.printf "\nscenario_ok = %b\n" scenario_ok;
  if not scenario_ok then begin
    prerr_endline "SCENARIO FAILED";
    exit 1
  end;
  print_endline "ALL CHECKS PASSED"
