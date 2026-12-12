
val negb : bool -> bool

val fst : ('a1 * 'a2) -> 'a1

val snd : ('a1 * 'a2) -> 'a2

val length : 'a1 list -> int

val app : 'a1 list -> 'a1 list -> 'a1 list

module Nat :
 sig
  val ltb : int -> int -> bool
 end

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list

val existsb : ('a1 -> bool) -> 'a1 list -> bool

val forallb : ('a1 -> bool) -> 'a1 list -> bool

val combine : 'a1 list -> 'a2 list -> ('a1 * 'a2) list

type client = int

type mode =
| Shared
| Exclusive

val mode_eqb : mode -> mode -> bool

type entry = { en_client : client; en_lo : int; en_hi : int; en_mode : mode }

type table = entry list

val overlap : int -> int -> int -> int -> bool

val en_overlap : entry -> entry -> bool

val blocks : entry -> entry -> bool

val can_lock : table -> client -> int -> int -> mode -> bool

val lock : table -> client -> int -> int -> mode -> table option

val matches : client -> int -> int -> entry -> bool

val sole_holder : table -> client -> int -> int -> bool

val set_exclusive : entry -> entry

val upgrade : table -> client -> int -> int -> table option

val req_upgrade : table -> client -> int -> int -> table

val subtract : int -> int -> entry -> entry list

val release : table -> client -> int -> int -> table

val holdsb : table -> client -> int -> bool

val holds_modeb : table -> client -> int -> mode -> bool

val sc_t1 : table

val sc_t2 : table

val sc_denied : table option

val sc_t3 : table

val sc_upg_denied : table option

val sc_after : table

val sc_upg_ok : table option

val sc_t4 : table

val lock_eqb : entry -> entry -> bool

val table_eqb : table -> table -> bool

val checks : bool list

val scenario_ok : bool
