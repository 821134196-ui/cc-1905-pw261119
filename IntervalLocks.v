(** * IntervalLocks: a formally verified interval lock table.

    Multiple clients acquire shared or exclusive locks on byte ranges
    [lo, hi).  A client holding a shared lock may upgrade it to an
    exclusive lock in place, and a client may release only a middle
    part of a lock, splitting the original interval into a left and a
    right piece.

    Proved properties:

    - SAFETY: at any moment, no two distinct clients hold conflicting
      locks on the same byte position (every reachable table is
      well-formed: [safety]).

    - RELEASE LOCALITY: releasing [lo, hi) removes exactly that
      sub-range of the client's own locks and nothing else
      ([release_self], [release_other], [release_keeps_other_entries],
      [release_only_removes_client]).

    - UPGRADE ATOMICITY: a denied upgrade leaves the table — and in
      particular the original shared lock — completely untouched
      ([upgrade_denied_unchanged], [upgrade_denied_holds_shared]).

    The file ends with an executable boundary scenario that is checked
    both by Coq itself ([scenario_checks_pass], by [vm_compute]) and by
    the extracted OCaml checker (see [main.ml]). *)

Require Import List Arith Bool Lia.
Import ListNotations.

(* ================================================================= *)
(** ** Basic types *)
(* ================================================================= *)

(** Clients are identified by natural numbers. *)
Definition client := nat.

Inductive mode : Type := Shared | Exclusive.

Definition mode_eqb (m1 m2 : mode) : bool :=
  match m1, m2 with
  | Shared, Shared => true
  | Exclusive, Exclusive => true
  | _, _ => false
  end.

Lemma mode_eqb_eq : forall m1 m2, mode_eqb m1 m2 = true <-> m1 = m2.
Proof. intros [] []; simpl; intuition congruence. Qed.

(** A lock table entry: client [en_client] holds a lock of mode
    [en_mode] on the half-open byte range [en_lo, en_hi). *)
Record entry := mkEntry {
  en_client : client;
  en_lo : nat;
  en_hi : nat;
  en_mode : mode
}.

(** The lock table is simply the list of granted entries. *)
Definition table := list entry.

(* ================================================================= *)
(** ** Operations *)
(* ================================================================= *)

(** Half-open interval overlap test. *)
Definition overlap (lo1 hi1 lo2 hi2 : nat) : bool :=
  (lo1 <? hi2) && (lo2 <? hi1).

Definition en_overlap (e1 e2 : entry) : bool :=
  overlap e1.(en_lo) e1.(en_hi) e2.(en_lo) e2.(en_hi).

(** Would granting request [req] conflict with existing entry [e]?
    Entries of the same client never conflict with each other;
    otherwise an overlap conflicts unless both locks are shared. *)
Definition blocks (req e : entry) : bool :=
  negb (Nat.eqb req.(en_client) e.(en_client))
  && en_overlap req e
  && negb (mode_eqb req.(en_mode) Shared && mode_eqb e.(en_mode) Shared).

Definition can_lock (t : table) (c : client) (lo hi : nat) (m : mode) : bool :=
  (lo <? hi) && forallb (fun e => negb (blocks (mkEntry c lo hi m) e)) t.

(** Acquire a fresh lock.  [None] means the request is denied and the
    caller keeps the original table. *)
Definition lock (t : table) (c : client) (lo hi : nat) (m : mode)
  : option table :=
  if can_lock t c lo hi m then Some (mkEntry c lo hi m :: t) else None.

(** Does [e] match client [c]'s shared lock on exactly [lo, hi)? *)
Definition matches (c : client) (lo hi : nat) (e : entry) : bool :=
  Nat.eqb c e.(en_client)
  && (lo =? e.(en_lo))
  && (hi =? e.(en_hi))
  && mode_eqb e.(en_mode) Shared.

(** Is [c] the only client holding anything on [lo, hi)? *)
Definition sole_holder (t : table) (c : client) (lo hi : nat) : bool :=
  forallb (fun e => Nat.eqb c e.(en_client)
                    || negb (overlap lo hi e.(en_lo) e.(en_hi))) t.

Definition set_exclusive (e : entry) : entry :=
  mkEntry e.(en_client) e.(en_lo) e.(en_hi) Exclusive.

(** In-place upgrade of [c]'s shared lock on [lo, hi) to exclusive.
    Succeeds only if [c] holds exactly that shared lock and no other
    client holds anything overlapping [lo, hi).  [None] = denied. *)
Definition upgrade (t : table) (c : client) (lo hi : nat) : option table :=
  if existsb (matches c lo hi) t && sole_holder t c lo hi
  then Some (map (fun e => if matches c lo hi e then set_exclusive e else e) t)
  else None.

(** Total version of [upgrade]: a denied request returns the original
    table unchanged. *)
Definition req_upgrade (t : table) (c : client) (lo hi : nat) : table :=
  match upgrade t c lo hi with
  | Some t' => t'
  | None => t
  end.

(** The parts of [e] outside [lo, hi): at most a left and a right
    piece.  This is where a lock gets split in two. *)
Definition subtract (lo hi : nat) (e : entry) : list entry :=
  (if e.(en_lo) <? lo
   then [mkEntry e.(en_client) e.(en_lo) (min e.(en_hi) lo) e.(en_mode)]
   else [])
  ++
  (if hi <? e.(en_hi)
   then [mkEntry e.(en_client) (max e.(en_lo) hi) e.(en_hi) e.(en_mode)]
   else []).

(** Release client [c]'s locks on [lo, hi).  Only [c]'s own entries
    are touched; each may shrink, split in two, or disappear. *)
Definition release (t : table) (c : client) (lo hi : nat) : table :=
  if lo <? hi
  then flat_map (fun e => if Nat.eqb c e.(en_client)
                          then subtract lo hi e
                          else [e]) t
  else t.

(* ================================================================= *)
(** ** Semantics: who holds what *)
(* ================================================================= *)

Definition covers (e : entry) (x : nat) : Prop :=
  e.(en_lo) <= x < e.(en_hi).

(** Client [c] holds byte [x]. *)
Definition holds (t : table) (c : client) (x : nat) : Prop :=
  exists e, In e t /\ e.(en_client) = c /\ covers e x.

(** Client [c] holds byte [x] with a lock of mode [m]. *)
Definition holds_mode (t : table) (c : client) (x : nat) (m : mode) : Prop :=
  exists e, In e t /\ e.(en_client) = c /\ covers e x /\ e.(en_mode) = m.

(* ================================================================= *)
(** ** The well-formedness invariant *)
(* ================================================================= *)

(** Every entry is a non-empty interval. *)
Definition valid (t : table) : Prop :=
  forall e, In e t -> e.(en_lo) < e.(en_hi).

(** No two distinct clients hold conflicting locks: whenever two
    entries of different clients overlap, both are shared. *)
Definition noconflict (t : table) : Prop :=
  forall e1 e2, In e1 t -> In e2 t ->
    e1.(en_client) <> e2.(en_client) ->
    e1.(en_lo) < e2.(en_hi) -> e2.(en_lo) < e1.(en_hi) ->
    e1.(en_mode) = Shared /\ e2.(en_mode) = Shared.

Definition wf (t : table) : Prop := valid t /\ noconflict t.

(* ================================================================= *)
(** ** Boolean helper lemmas *)
(* ================================================================= *)

Lemma overlap_true : forall lo1 hi1 lo2 hi2,
  overlap lo1 hi1 lo2 hi2 = true <-> lo1 < hi2 /\ lo2 < hi1.
Proof.
  intros. unfold overlap. rewrite andb_true_iff, !Nat.ltb_lt. tauto.
Qed.

Lemma overlap_false : forall lo1 hi1 lo2 hi2,
  overlap lo1 hi1 lo2 hi2 = false <-> hi2 <= lo1 \/ hi1 <= lo2.
Proof.
  intros. unfold overlap. rewrite andb_false_iff, !Nat.ltb_ge. tauto.
Qed.

Lemma matches_spec : forall c lo hi e,
  matches c lo hi e = true <->
  e.(en_client) = c /\ e.(en_lo) = lo /\ e.(en_hi) = hi /\ e.(en_mode) = Shared.
Proof.
  intros c lo hi e. unfold matches.
  rewrite !andb_true_iff, !Nat.eqb_eq, mode_eqb_eq.
  intuition congruence.
Qed.

Lemma sole_holder_spec : forall t c lo hi,
  sole_holder t c lo hi = true <->
  (forall e, In e t -> e.(en_client) = c \/ e.(en_hi) <= lo \/ hi <= e.(en_lo)).
Proof.
  intros t c lo hi. unfold sole_holder. rewrite forallb_forall. split.
  - intros H e Hin. specialize (H e Hin).
    apply orb_true_iff in H as [H|H].
    + apply Nat.eqb_eq in H. left. symmetry. exact H.
    + apply negb_true_iff in H. apply overlap_false in H.
      destruct H as [H|H]; [right; left|right; right]; exact H.
  - intros H e Hin. specialize (H e Hin).
    apply orb_true_iff. destruct H as [H|[H|H]].
    + left. apply Nat.eqb_eq. symmetry. exact H.
    + right. apply negb_true_iff, overlap_false. left. exact H.
    + right. apply negb_true_iff, overlap_false. right. exact H.
Qed.

Lemma existsb_false_iff : forall (A : Type) (f : A -> bool) (l : list A),
  existsb f l = false <-> (forall x, In x l -> f x = false).
Proof.
  intros A f l. split.
  - intros H x Hin. destruct (f x) eqn:E; [|reflexivity].
    exfalso. assert (existsb f l = true) by (apply existsb_exists; eauto).
    congruence.
  - intros H. destruct (existsb f l) eqn:E; [|reflexivity].
    apply existsb_exists in E as [x [Hin Hfx]].
    specialize (H x Hin). congruence.
Qed.

Lemma forallb_false_iff : forall (A : Type) (f : A -> bool) (l : list A),
  forallb f l = false <-> (exists x, In x l /\ f x = false).
Proof.
  intros A f l. induction l as [|a l IH]; simpl.
  - split; [discriminate|]. intros [x [[] _]].
  - rewrite andb_false_iff, IH. split.
    + intros [H|[x [Hin Hx]]].
      * exists a. auto.
      * exists x. auto.
    + intros [x [[->|Hin] Hx]].
      * left. exact Hx.
      * right. exists x. auto.
Qed.

(** A non-blocking entry pair with different clients that overlaps
    must be shared/shared. *)
Lemma not_blocks_shared : forall req e,
  blocks req e = false ->
  req.(en_client) <> e.(en_client) ->
  en_overlap req e = true ->
  req.(en_mode) = Shared /\ e.(en_mode) = Shared.
Proof.
  intros req e Hb Hc Hov. unfold blocks in Hb.
  apply andb_false_iff in Hb as [Hb|Hb].
  - apply andb_false_iff in Hb as [Hb|Hb].
    + apply negb_false_iff in Hb. apply Nat.eqb_eq in Hb. congruence.
    + congruence.
  - apply negb_false_iff in Hb. apply andb_prop in Hb as [Hb1 Hb2].
    apply mode_eqb_eq in Hb1. apply mode_eqb_eq in Hb2. auto.
Qed.

(* ================================================================= *)
(** ** [lock] preserves well-formedness *)
(* ================================================================= *)

Theorem lock_preserves_wf : forall t c lo hi m t',
  wf t -> lock t c lo hi m = Some t' -> wf t'.
Proof.
  intros t c lo hi m t' [Hval Hnc] Hlock.
  unfold lock in Hlock. destruct (can_lock t c lo hi m) eqn:E; [|discriminate].
  injection Hlock as Hlock. subst t'.
  unfold can_lock in E. apply andb_prop in E as [Hlh Hfb].
  apply Nat.ltb_lt in Hlh. rewrite forallb_forall in Hfb.
  set (e0 := mkEntry c lo hi m).
  assert (Hblocks : forall e, In e t -> blocks e0 e = false).
  { intros e Hin. specialize (Hfb e Hin). apply negb_true_iff in Hfb. exact Hfb. }
  split.
  - intros e [He|Hin].
    + subst e. unfold e0; simpl. exact Hlh.
    + apply Hval. exact Hin.
  - intros e1 e2 [He1|Hin1] [He2|Hin2] Hc Hov1 Hov2; subst.
    + exfalso. apply Hc. reflexivity.
    + apply (not_blocks_shared e0 e2).
      * apply Hblocks. exact Hin2.
      * exact Hc.
      * unfold en_overlap, overlap, e0; simpl.
        apply andb_true_iff. split; apply Nat.ltb_lt; assumption.
    + assert (Hshared : e0.(en_mode) = Shared /\ e1.(en_mode) = Shared).
      { apply (not_blocks_shared e0 e1).
        - apply Hblocks. exact Hin1.
        - congruence.
        - unfold en_overlap, overlap, e0; simpl.
          apply andb_true_iff. split; apply Nat.ltb_lt; assumption. }
      destruct Hshared as [A B]. split; assumption.
    + apply Hnc; assumption.
Qed.

(** Characterization of a successful [lock]. *)
Theorem lock_some : forall t c lo hi m t',
  lock t c lo hi m = Some t' ->
  t' = mkEntry c lo hi m :: t
  /\ lo < hi
  /\ (forall e, In e t -> blocks (mkEntry c lo hi m) e = false).
Proof.
  intros t c lo hi m t' H. unfold lock in H.
  destruct (can_lock t c lo hi m) eqn:E; [|discriminate].
  injection H as H. subst t'.
  unfold can_lock in E. apply andb_prop in E as [E1 E2].
  apply Nat.ltb_lt in E1. rewrite forallb_forall in E2.
  split; [|split]; auto.
  intros e Hin. specialize (E2 e Hin). apply negb_true_iff in E2. exact E2.
Qed.

(** A lock request is denied exactly when the range is empty or some
    existing entry blocks it. *)
Theorem lock_none_iff : forall t c lo hi m,
  lock t c lo hi m = None <->
  hi <= lo \/ (exists e, In e t /\ blocks (mkEntry c lo hi m) e = true).
Proof.
  intros t c lo hi m. unfold lock, can_lock.
  destruct ((lo <? hi) && forallb (fun e => negb (blocks (mkEntry c lo hi m) e)) t) eqn:G.
  - apply andb_prop in G as [G1 G2].
    apply Nat.ltb_lt in G1. rewrite forallb_forall in G2.
    split; [intros H; discriminate|].
    intros [H|[e [Hin Hb]]].
    + lia.
    + specialize (G2 e Hin). rewrite Hb in G2. simpl in G2. discriminate.
  - split.
    + intros _. apply andb_false_iff in G as [G|G].
      * left. apply Nat.ltb_ge. exact G.
      * right. apply (proj1 (forallb_false_iff _ _ _)) in G as [e [Hin Hf]].
        apply negb_false_iff in Hf. exists e. auto.
    + intros _. reflexivity.
Qed.

(** Effect of a successful [lock] on who holds what. *)
Theorem lock_holds_mode : forall t c lo hi m t' c' x m',
  lock t c lo hi m = Some t' ->
  (holds_mode t' c' x m'
   <-> (c' = c /\ lo <= x < hi /\ m' = m) \/ holds_mode t c' x m').
Proof.
  intros t c lo hi m t' c' x m' H.
  apply lock_some in H as [-> _].
  split.
  - intros [e [[He|Hin] [Hc [Hcov Hm]]]].
    + subst e. left. unfold covers in *. simpl in *. intuition congruence.
    + right. exists e. auto.
  - intros [[Hc [Hcov Hm]]|[e [Hin [Hc [Hcov Hm]]]]].
    + subst c'. subst m'. exists (mkEntry c lo hi m).
      split; [|split; [|split]].
      * left. reflexivity.
      * reflexivity.
      * exact Hcov.
      * reflexivity.
    + exists e. split; [|split; [|split]].
      * right. exact Hin.
      * exact Hc.
      * exact Hcov.
      * exact Hm.
Qed.

Lemma holds_mode_exists : forall t c x,
  holds t c x <-> (exists m, holds_mode t c x m).
Proof.
  intros t c x. split.
  - intros [e [Hin [Hc Hcov]]]. exists e.(en_mode). exists e. auto.
  - intros [m [e [Hin [Hc [Hcov _]]]]]. exists e. auto.
Qed.

Theorem lock_holds : forall t c lo hi m t' c' x,
  lock t c lo hi m = Some t' ->
  (holds t' c' x <-> (c' = c /\ lo <= x < hi) \/ holds t c' x).
Proof.
  intros t c lo hi m t' c' x H. rewrite !holds_mode_exists. split.
  - intros [m' Hm'].
    destruct (proj1 (lock_holds_mode _ _ _ _ _ _ _ _ _ H) Hm')
      as [[Hc [Hcov _]]|H'].
    + left. auto.
    + right. exists m'. exact H'.
  - intros [[Hc Hcov]|[m' Hm']].
    + exists m. apply (proj2 (lock_holds_mode _ _ _ _ _ _ _ _ _ H)).
      left. auto.
    + exists m'. apply (proj2 (lock_holds_mode _ _ _ _ _ _ _ _ _ H)).
      right. exact Hm'.
Qed.

(* ================================================================= *)
(** ** [upgrade] preserves well-formedness *)
(* ================================================================= *)

Lemma upgrade_is_some : forall t c lo hi t',
  upgrade t c lo hi = Some t' ->
  (exists em, In em t /\ em.(en_client) = c /\ em.(en_lo) = lo
              /\ em.(en_hi) = hi /\ em.(en_mode) = Shared)
  /\ (forall e, In e t -> e.(en_client) = c \/ e.(en_hi) <= lo \/ hi <= e.(en_lo))
  /\ t' = map (fun e => if matches c lo hi e then set_exclusive e else e) t.
Proof.
  intros t c lo hi t' H. unfold upgrade in H.
  destruct (existsb (matches c lo hi) t && sole_holder t c lo hi) eqn:G;
    [|discriminate].
  apply andb_prop in G as [G1 G2].
  injection H as H. subst t'.
  apply existsb_exists in G1 as [em [Hin Hm]].
  apply matches_spec in Hm. destruct Hm as [Hc [Hlo [Hhi Hmode]]].
  rewrite sole_holder_spec in G2.
  split; [|split].
  - exists em. auto.
  - exact G2.
  - reflexivity.
Qed.

Theorem upgrade_preserves_wf : forall t c lo hi t',
  wf t -> upgrade t c lo hi = Some t' -> wf t'.
Proof.
  intros t c lo hi t' [Hval Hnc] Hup.
  apply upgrade_is_some in Hup as [_ [Hsole ->]].
  set (f := fun e : entry => if matches c lo hi e then set_exclusive e else e).
  assert (Hf_client : forall e, (f e).(en_client) = e.(en_client))
    by (intros e; unfold f; destruct (matches c lo hi e); reflexivity).
  assert (Hf_lo : forall e, (f e).(en_lo) = e.(en_lo))
    by (intros e; unfold f; destruct (matches c lo hi e); reflexivity).
  assert (Hf_hi : forall e, (f e).(en_hi) = e.(en_hi))
    by (intros e; unfold f; destruct (matches c lo hi e); reflexivity).
  assert (Hf_mode : forall e1 e2, In e1 t -> In e2 t ->
             e1.(en_client) <> e2.(en_client) ->
             e1.(en_lo) < e2.(en_hi) -> e2.(en_lo) < e1.(en_hi) ->
             e1.(en_mode) = Shared -> (f e1).(en_mode) = Shared).
  { intros e1 e2 Hin1 Hin2 Hc Ho1 Ho2 Hm.
    unfold f. destruct (matches c lo hi e1) eqn:Ema; [|exact Hm].
    apply matches_spec in Ema as [Hc1 [Hlo1 [Hhi1 _]]].
    specialize (Hsole e2 Hin2) as [H2|[H2|H2]]; [|exfalso; lia|exfalso; lia].
    exfalso. apply Hc. congruence. }
  split.
  - intros e' Hin. apply in_map_iff in Hin as [e [He Hin]].
    subst e'. rewrite Hf_lo, Hf_hi. apply Hval. exact Hin.
  - intros e1' e2' H1 H2 Hc Hov1 Hov2.
    apply in_map_iff in H1 as [e1 [He1 H1]]. subst e1'.
    apply in_map_iff in H2 as [e2 [He2 H2]]. subst e2'.
    rewrite !Hf_client in Hc.
    rewrite !Hf_lo, !Hf_hi in Hov1. rewrite !Hf_lo, !Hf_hi in Hov2.
    destruct (Hnc e1 e2 H1 H2 Hc Hov1 Hov2) as [Hm1 Hm2].
    split.
    + apply (Hf_mode e1 e2); auto.
    + apply (Hf_mode e2 e1); auto.
Qed.

(** An upgrade never changes who holds which byte — only the mode of
    the upgraded entry changes. *)
Theorem upgrade_coverage : forall t c lo hi t' c' x,
  upgrade t c lo hi = Some t' ->
  (holds t' c' x <-> holds t c' x).
Proof.
  intros t c lo hi t' c' x Hup.
  apply upgrade_is_some in Hup as [_ [_ ->]].
  unfold holds.
  set (f := fun e : entry => if matches c lo hi e then set_exclusive e else e).
  assert (Hf : forall e, (f e).(en_client) = e.(en_client)
                         /\ (f e).(en_lo) = e.(en_lo)
                         /\ (f e).(en_hi) = e.(en_hi))
    by (intros e; unfold f; destruct (matches c lo hi e); simpl; auto).
  split.
  - intros [e' [Hin [Hc Hcov]]].
    apply in_map_iff in Hin as [e [He Hin]]. subst e'.
    destruct (Hf e) as [Hc' [Hlo' Hhi']].
    exists e. split; [exact Hin|]. split.
    + congruence.
    + unfold covers in *. lia.
  - intros [e [Hin [Hc Hcov]]].
    exists (f e). split; [|split].
    + apply in_map. exact Hin.
    + destruct (Hf e) as [Hc' _]. congruence.
    + destruct (Hf e) as [_ [Hlo' Hhi']]. unfold covers in *. lia.
Qed.

(** A successful upgrade really grants exclusivity on [lo, hi). *)
Theorem upgrade_exclusive : forall t c lo hi t' x,
  upgrade t c lo hi = Some t' ->
  lo <= x < hi ->
  holds_mode t' c x Exclusive.
Proof.
  intros t c lo hi t' x Hup Hx.
  apply upgrade_is_some in Hup as [[em [Hin [Hc [Hlo [Hhi Hm]]]]] [_ ->]].
  assert (Ema : matches c lo hi em = true) by (apply matches_spec; auto).
  exists (set_exclusive em). split; [|split; [|split]].
  - apply in_map_iff. exists em. split; [|exact Hin]. rewrite Ema. reflexivity.
  - simpl. exact Hc.
  - unfold covers; simpl. lia.
  - reflexivity.
Qed.

(** ** Upgrade denial: the original shared lock is fully preserved *)

(** A denied upgrade returns the identical table. *)
Theorem upgrade_denied_unchanged : forall t c lo hi,
  upgrade t c lo hi = None -> req_upgrade t c lo hi = t.
Proof.
  intros t c lo hi H. unfold req_upgrade. rewrite H. reflexivity.
Qed.

(** Hence a denied upgrade changes nothing about who holds what. *)
Corollary upgrade_denied_preserves : forall t c lo hi c' x m,
  upgrade t c lo hi = None ->
  (holds_mode (req_upgrade t c lo hi) c' x m <-> holds_mode t c' x m).
Proof.
  intros t c lo hi c' x m H.
  rewrite (upgrade_denied_unchanged _ _ _ _ H). tauto.
Qed.

(** In particular the shared lock that failed to upgrade is still
    there, as a shared lock, on every byte of [lo, hi). *)
Corollary upgrade_denied_holds_shared : forall t c lo hi x,
  upgrade t c lo hi = None ->
  In (mkEntry c lo hi Shared) t ->
  lo <= x < hi ->
  holds_mode (req_upgrade t c lo hi) c x Shared.
Proof.
  intros t c lo hi x H Ht Hx.
  rewrite (upgrade_denied_unchanged _ _ _ _ H).
  exists (mkEntry c lo hi Shared). simpl. auto.
Qed.

(** An upgrade is denied exactly when there is no matching shared lock
    or another client overlaps the range. *)
Theorem upgrade_none_iff : forall t c lo hi,
  upgrade t c lo hi = None <->
  (forall e, In e t -> matches c lo hi e = false)
  \/ (exists e, In e t /\ e.(en_client) <> c
      /\ overlap lo hi e.(en_lo) e.(en_hi) = true).
Proof.
  intros t c lo hi. unfold upgrade.
  destruct (existsb (matches c lo hi) t && sole_holder t c lo hi) eqn:G.
  - apply andb_prop in G as [G1 G2].
    apply existsb_exists in G1 as [em [Hin Hm]].
    rewrite sole_holder_spec in G2.
    split; [intros H; discriminate|].
    intros [Hnone|[e [Hin' [Hc Hov]]]].
    + specialize (Hnone em Hin). congruence.
    + apply overlap_true in Hov as [Ho1 Ho2].
      specialize (G2 e Hin') as [H2|[H2|H2]].
      * congruence.
      * exfalso. lia.
      * exfalso. lia.
  - split.
    + intros _. apply andb_false_iff in G as [G|G].
      * left. apply (proj1 (existsb_false_iff _ _ _)). exact G.
      * right. apply (proj1 (forallb_false_iff _ _ _)) in G as [e [Hin Hf]].
        apply orb_false_iff in Hf as [Hf1 Hf2].
        apply Nat.eqb_neq in Hf1. apply negb_false_iff in Hf2.
        exists e. split; [exact Hin|]. split; congruence.
    + intros _. reflexivity.
Qed.

(* ================================================================= *)
(** ** [release]: structural lemmas *)
(* ================================================================= *)

(** Everything [subtract] produces is a sub-interval of the original
    entry, with the same client and mode. *)
Lemma subtract_in : forall lo hi e e',
  In e' (subtract lo hi e) ->
  e'.(en_client) = e.(en_client)
  /\ e'.(en_mode) = e.(en_mode)
  /\ e.(en_lo) <= e'.(en_lo)
  /\ e'.(en_hi) <= e.(en_hi)
  /\ (e.(en_lo) < e.(en_hi) -> e'.(en_lo) < e'.(en_hi)).
Proof.
  intros lo hi e e' Hin. unfold subtract in Hin.
  apply in_app_or in Hin. destruct Hin as [Hin|Hin].
  - destruct (e.(en_lo) <? lo) eqn:E1; simpl in Hin; [|destruct Hin].
    destruct Hin as [<-|[]]. apply Nat.ltb_lt in E1.
    repeat split; simpl; auto; lia.
  - destruct (hi <? e.(en_hi)) eqn:E2; simpl in Hin; [|destruct Hin].
    destruct Hin as [<-|[]]. apply Nat.ltb_lt in E2.
    repeat split; simpl; auto; lia.
Qed.

(** Every piece produced by [subtract] lies outside [lo, hi). *)
Lemma subtract_piece_outside : forall lo hi e e' x,
  In e' (subtract lo hi e) -> covers e' x -> ~ (lo <= x < hi).
Proof.
  intros lo hi e e' x Hin Hcov [Hlo Hhi].
  unfold subtract in Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
  - destruct (e.(en_lo) <? lo) eqn:E1; simpl in Hin; [|destruct Hin].
    destruct Hin as [<-|[]]. apply Nat.ltb_lt in E1.
    unfold covers in Hcov; simpl in Hcov. lia.
  - destruct (hi <? e.(en_hi)) eqn:E2; simpl in Hin; [|destruct Hin].
    destruct Hin as [<-|[]]. apply Nat.ltb_lt in E2.
    unfold covers in Hcov; simpl in Hcov. lia.
Qed.

(** The pieces of [subtract] cover exactly the original interval minus
    [lo, hi). *)
Lemma subtract_cover : forall lo hi e x,
  lo < hi ->
  (exists e', In e' (subtract lo hi e) /\ covers e' x)
  <-> (covers e x /\ ~ (lo <= x < hi)).
Proof.
  intros lo hi e x Hlh. split.
  - intros [e' [Hin Hcov]].
    pose proof Hin as Hin_keep.
    apply subtract_in in Hin as [Hcl [Hm [Hlo [Hhi Hval]]]].
    split.
    + unfold covers in *. lia.
    + eapply subtract_piece_outside; eauto.
  - intros [Hcov Hout].
    assert (x < lo \/ hi <= x) as [H|H] by lia.
    + assert (E1 : e.(en_lo) <? lo = true)
        by (apply Nat.ltb_lt; unfold covers in Hcov; lia).
      exists (mkEntry e.(en_client) e.(en_lo) (min e.(en_hi) lo) e.(en_mode)).
      split.
      * unfold subtract. rewrite E1. apply in_or_app. left. simpl. auto.
      * unfold covers in *; simpl in *. lia.
    + assert (E2 : hi <? e.(en_hi) = true)
        by (apply Nat.ltb_lt; unfold covers in Hcov; lia).
      exists (mkEntry e.(en_client) (max e.(en_lo) hi) e.(en_hi) e.(en_mode)).
      split.
      * unfold subtract. rewrite E2. apply in_or_app. right. simpl. auto.
      * unfold covers in *; simpl in *. lia.
Qed.

(** Membership in a released table, in terms of the original table. *)
Lemma release_in_lt : forall t c lo hi e',
  lo < hi ->
  In e' (release t c lo hi) ->
  exists e, In e t /\
    ((e.(en_client) = c /\ In e' (subtract lo hi e))
     \/ (e.(en_client) <> c /\ e' = e)).
Proof.
  intros t c lo hi e' Hlt Hin. unfold release in Hin.
  destruct (lo <? hi) eqn:E; [|apply Nat.ltb_ge in E; lia].
  apply in_flat_map in Hin as [e [Hin Hf]].
  exists e. split; [exact Hin|].
  destruct (Nat.eqb c e.(en_client)) eqn:Ec.
  - apply Nat.eqb_eq in Ec. left. split; [congruence|exact Hf].
  - apply Nat.eqb_neq in Ec. right. split; [congruence|].
    simpl in Hf. destruct Hf as [Hf|[]]. symmetry. exact Hf.
Qed.

Lemma release_in_rev : forall t c lo hi e e',
  lo < hi ->
  In e t ->
  (e.(en_client) = c /\ In e' (subtract lo hi e))
  \/ (e.(en_client) <> c /\ e' = e) ->
  In e' (release t c lo hi).
Proof.
  intros t c lo hi e e' Hlt Hin Hdis. unfold release.
  destruct (lo <? hi) eqn:E; [|apply Nat.ltb_ge in E; lia].
  apply in_flat_map. exists e. split; [exact Hin|].
  destruct (Nat.eqb c e.(en_client)) eqn:Ec.
  - apply Nat.eqb_eq in Ec.
    destruct Hdis as [[_ Hsub]|[Hne _]]; [|congruence]. exact Hsub.
  - apply Nat.eqb_neq in Ec.
    destruct Hdis as [[Hec _]|[_ Heq]]; [congruence|].
    subst e'. simpl. left. reflexivity.
Qed.

(** Every entry of a released table comes from an original entry whose
    client and mode it shares and whose interval it is contained in. *)
Lemma release_parent : forall t c lo hi e',
  lo < hi ->
  In e' (release t c lo hi) ->
  exists e, In e t
    /\ e'.(en_client) = e.(en_client)
    /\ e'.(en_mode) = e.(en_mode)
    /\ e.(en_lo) <= e'.(en_lo)
    /\ e'.(en_hi) <= e.(en_hi)
    /\ (e.(en_lo) < e.(en_hi) -> e'.(en_lo) < e'.(en_hi)).
Proof.
  intros t c lo hi e' Hlt Hin.
  apply release_in_lt in Hin; [|exact Hlt].
  destruct Hin as [e [Hin [[Hec Hsub]|[Hec Heq]]]].
  - apply subtract_in in Hsub as [Hcl [Hm [Hlo [Hhi Hval]]]].
    exists e. intuition.
  - subst e'. exists e. repeat split; auto; lia.
Qed.

(* ================================================================= *)
(** ** [release] preserves well-formedness *)
(* ================================================================= *)

Theorem release_preserves_wf : forall t c lo hi,
  wf t -> wf (release t c lo hi).
Proof.
  intros t c lo hi [Hval Hnc].
  destruct (lt_dec lo hi) as [E|E].
  2: { assert (Hrel : release t c lo hi = t).
       { unfold release. destruct (lo <? hi) eqn:Eg.
         - apply Nat.ltb_lt in Eg. lia.
         - reflexivity. }
       rewrite Hrel. split; assumption. }
  split.
  - intros e' Hin.
    apply (release_parent _ _ _ _ _ E) in Hin as [e [Hin [_ [_ [_ [_ Hv]]]]]].
    apply Hv, Hval. exact Hin.
  - intros e1' e2' H1 H2 Hc Hov1 Hov2.
    apply (release_parent _ _ _ _ _ E) in H1
      as [e1 [Hin1 [Hcl1 [Hm1 [Hlo1 [Hhi1 _]]]]]].
    apply (release_parent _ _ _ _ _ E) in H2
      as [e2 [Hin2 [Hcl2 [Hm2 [Hlo2 [Hhi2 _]]]]]].
    assert (Hc' : e1.(en_client) <> e2.(en_client)) by congruence.
    assert (Ho1 : e1.(en_lo) < e2.(en_hi)) by lia.
    assert (Ho2 : e2.(en_lo) < e1.(en_hi)) by lia.
    destruct (Hnc e1 e2 Hin1 Hin2 Hc' Ho1 Ho2) as [A B].
    split; congruence.
Qed.

(** Releasing an empty range changes nothing. *)
Lemma release_empty_range : forall t c lo hi,
  ~ lo < hi -> release t c lo hi = t.
Proof.
  intros t c lo hi H. unfold release.
  destruct (lo <? hi) eqn:E; [|reflexivity].
  apply Nat.ltb_lt in E. lia.
Qed.

(* ================================================================= *)
(** ** Release locality: only the specified sub-range is removed *)
(* ================================================================= *)

(** The main characterization: after [release t c lo hi], client [c']
    holds byte [x] with mode [m] iff it held it before and — for
    client [c] itself — [x] lies outside the released range. *)
Theorem release_holds_mode : forall t c lo hi c' x m,
  holds_mode (release t c lo hi) c' x m
  <-> holds_mode t c' x m /\ (c' <> c \/ ~ (lo <= x < hi)).
Proof.
  intros t c lo hi c' x m.
  destruct (lt_dec lo hi) as [E|E].
  2: { rewrite (release_empty_range _ _ _ _ E). split.
       - intros H. split; [exact H|]. right. lia.
       - intros [H _]. exact H. }
  split.
  - intros [e' [Hin [Hcl [Hcov Hm]]]].
    apply release_in_lt in Hin; [|exact E].
    destruct Hin as [e [Hine [[Hec Hsub]|[Hec Heq]]]].
    + pose proof Hsub as Hsub_keep.
      apply subtract_in in Hsub as [Hcl' [Hm' [Hlo' [Hhi' Hval']]]].
      assert (Houte : covers e x) by (unfold covers in *; lia).
      assert (Hnin : ~ (lo <= x < hi)) by (eapply subtract_piece_outside; eauto).
      split.
      * exists e. split; [exact Hine|]. split; [congruence|].
        split; [exact Houte|congruence].
      * right. exact Hnin.
    + subst e'. split.
      * exists e. auto.
      * left. congruence.
  - intros [[e [Hine [Hcl [Hcov Hm]]]] Hdis].
    destruct (Nat.eq_dec e.(en_client) c) as [Hec|Hec].
    + destruct Hdis as [Hne|Hnin]; [congruence|].
      destruct (proj2 (subtract_cover lo hi e x E) (conj Hcov Hnin))
        as [e' [Hsub Hcov']].
      pose proof Hsub as Hsub_keep.
      apply subtract_in in Hsub as [Hcl' [Hm' _]].
      exists e'. split; [|split; [|split]].
      * apply (release_in_rev _ _ _ _ _ _ E Hine). left. auto.
      * congruence.
      * exact Hcov'.
      * congruence.
    + exists e. split; [|split; [|split]]; auto.
      apply (release_in_rev _ _ _ _ _ _ E Hine). right. auto.
Qed.

(** Releasing [lo, hi) removes exactly that sub-range of the client's
    own holdings — no more, no less. *)
Corollary release_self : forall t c lo hi x,
  holds (release t c lo hi) c x <-> holds t c x /\ ~ (lo <= x < hi).
Proof.
  intros t c lo hi x. rewrite !holds_mode_exists. split.
  - intros [m Hm].
    destruct (proj1 (release_holds_mode _ _ _ _ _ _ _) Hm) as [Hm2 Hdis].
    destruct Hdis as [Hne|Hnin]; [congruence|].
    split; [exists m; exact Hm2|exact Hnin].
  - intros [[m Hm] Hnin]. exists m.
    apply (proj2 (release_holds_mode _ _ _ _ _ _ _)).
    split; [exact Hm|right; exact Hnin].
Qed.

(** Other clients are completely unaffected by a release. *)
Corollary release_other : forall t c lo hi c' x,
  c' <> c -> (holds (release t c lo hi) c' x <-> holds t c' x).
Proof.
  intros t c lo hi c' x Hne. rewrite !holds_mode_exists. split.
  - intros [m Hm].
    destruct (proj1 (release_holds_mode _ _ _ _ _ _ _) Hm) as [Hm2 _].
    exists m. exact Hm2.
  - intros [m Hm]. exists m.
    apply (proj2 (release_holds_mode _ _ _ _ _ _ _)).
    split; [exact Hm|left; exact Hne].
Qed.

(** Entries of other clients are kept verbatim... *)
Theorem release_keeps_other_entries : forall t c lo hi e,
  In e t -> e.(en_client) <> c -> In e (release t c lo hi).
Proof.
  intros t c lo hi e Hin Hne. unfold release.
  destruct (lo <? hi) eqn:E; [|exact Hin].
  apply in_flat_map. exists e. split; [exact Hin|].
  destruct (Nat.eqb c e.(en_client)) eqn:Ec.
  - apply Nat.eqb_eq in Ec. congruence.
  - simpl. left. reflexivity.
Qed.

(** ...and no entry of another client appears out of nowhere. *)
Theorem release_only_removes_client : forall t c lo hi e',
  In e' (release t c lo hi) -> e'.(en_client) <> c -> In e' t.
Proof.
  intros t c lo hi e' Hin Hne. unfold release in Hin.
  destruct (lo <? hi) eqn:E; [|exact Hin].
  apply in_flat_map in Hin as [e [Hin Hf]].
  destruct (Nat.eqb c e.(en_client)) eqn:Ec.
  - apply Nat.eqb_eq in Ec.
    apply subtract_in in Hf as [Hcl _]. exfalso. apply Hne. congruence.
  - simpl in Hf. destruct Hf as [->|[]]. exact Hin.
Qed.

(** Even for the releasing client, release only ever produces
    sub-intervals of its original entries (shrink or split) — it never
    creates anything new. *)
Theorem release_entries_sub : forall t c lo hi e',
  In e' (release t c lo hi) ->
  exists e, In e t /\ e'.(en_client) = e.(en_client) /\ e'.(en_mode) = e.(en_mode)
            /\ e.(en_lo) <= e'.(en_lo) /\ e'.(en_hi) <= e.(en_hi).
Proof.
  intros t c lo hi e' Hin.
  destruct (lt_dec lo hi) as [E|E].
  2: { rewrite (release_empty_range _ _ _ _ E) in Hin.
       exists e'. split; [exact Hin|]. repeat split; auto; lia. }
  apply (release_parent _ _ _ _ _ E) in Hin
    as [e [Hin [Hcl [Hm [Hlo [Hhi _]]]]]].
  exists e. auto.
Qed.

(* ================================================================= *)
(** ** Reachability and the safety theorem *)
(* ================================================================= *)

(** One atomic operation of the lock table. *)
Inductive step : table -> table -> Prop :=
  | step_lock : forall t t' c lo hi m,
      lock t c lo hi m = Some t' -> step t t'
  | step_upgrade : forall t t' c lo hi,
      upgrade t c lo hi = Some t' -> step t t'
  | step_release : forall t c lo hi,
      step t (release t c lo hi).

(** Tables reachable from the empty table by any sequence of
    operations. *)
Inductive reachable : table -> Prop :=
  | reachable_nil : reachable []
  | reachable_trans : forall t t', reachable t -> step t t' -> reachable t'.

Lemma wf_nil : wf [].
Proof.
  split.
  - intros e H. destruct H.
  - intros e1 e2 H1 H2. destruct H1.
Qed.

Theorem step_preserves_wf : forall t t', wf t -> step t t' -> wf t'.
Proof.
  intros t t' Hwf Hstep. destruct Hstep.
  - eapply lock_preserves_wf; eauto.
  - eapply upgrade_preserves_wf; eauto.
  - apply release_preserves_wf; auto.
Qed.

(** Well-formedness is an invariant: every reachable table is wf. *)
Theorem reachable_wf : forall t, reachable t -> wf t.
Proof.
  intros t H. induction H.
  - apply wf_nil.
  - eapply step_preserves_wf; eauto.
Qed.

(** In a well-formed table, two distinct clients can never hold
    conflicting locks on the same byte: if both hold byte [x], both
    locks are shared. *)
Theorem no_conflict : forall t c1 c2 x m1 m2,
  noconflict t ->
  holds_mode t c1 x m1 ->
  holds_mode t c2 x m2 ->
  c1 <> c2 ->
  m1 = Shared /\ m2 = Shared.
Proof.
  intros t c1 c2 x m1 m2 Hnc
         [e1 [H1 [Hc1 [Hcov1 Hm1]]]] [e2 [H2 [Hc2 [Hcov2 Hm2]]]] Hc.
  assert (Hshared : e1.(en_mode) = Shared /\ e2.(en_mode) = Shared).
  { apply Hnc; auto.
    - congruence.
    - unfold covers in *. lia.
    - unfold covers in *. lia. }
  destruct Hshared as [A B]. split; congruence.
Qed.

(** ** The headline safety theorem:
    at ANY time (in ANY reachable table), no two distinct clients hold
    conflicting locks on the same byte position. *)
Theorem safety : forall t c1 c2 x m1 m2,
  reachable t ->
  holds_mode t c1 x m1 ->
  holds_mode t c2 x m2 ->
  c1 <> c2 ->
  m1 = Shared /\ m2 = Shared.
Proof.
  intros t c1 c2 x m1 m2 Hr H1 H2 Hc.
  apply reachable_wf in Hr as [_ Hnc].
  eapply no_conflict; eauto.
Qed.

(* ================================================================= *)
(** ** Executable membership tests and their specifications *)
(* ================================================================= *)

Definition holdsb (t : table) (c : client) (x : nat) : bool :=
  existsb (fun e => Nat.eqb c e.(en_client)
                    && (e.(en_lo) <=? x) && (x <? e.(en_hi))) t.

Lemma holdsb_spec : forall t c x, holdsb t c x = true <-> holds t c x.
Proof.
  intros t c x. unfold holdsb, holds. rewrite existsb_exists. split.
  - intros [e [Hin H]].
    apply andb_prop in H as [H Hhi]. apply andb_prop in H as [Hc Hlo].
    apply Nat.eqb_eq in Hc. apply Nat.leb_le in Hlo. apply Nat.ltb_lt in Hhi.
    exists e. unfold covers. auto.
  - intros [e [Hin [Hc [Hlo Hhi]]]].
    exists e. split; [exact Hin|].
    apply andb_true_iff. split; [|apply Nat.ltb_lt; exact Hhi].
    apply andb_true_iff. split; [apply Nat.eqb_eq; symmetry; exact Hc|].
    apply Nat.leb_le. exact Hlo.
Qed.

Definition holds_modeb (t : table) (c : client) (x : nat) (m : mode) : bool :=
  existsb (fun e => Nat.eqb c e.(en_client)
                    && (e.(en_lo) <=? x) && (x <? e.(en_hi))
                    && mode_eqb e.(en_mode) m) t.

Lemma holds_modeb_spec : forall t c x m,
  holds_modeb t c x m = true <-> holds_mode t c x m.
Proof.
  intros t c x m. unfold holds_modeb, holds_mode. rewrite existsb_exists. split.
  - intros [e [Hin H]].
    apply andb_prop in H as [H Hm]. apply andb_prop in H as [H Hhi].
    apply andb_prop in H as [Hc Hlo].
    apply Nat.eqb_eq in Hc. apply Nat.leb_le in Hlo.
    apply Nat.ltb_lt in Hhi. apply mode_eqb_eq in Hm.
    exists e. unfold covers. auto.
  - intros [e [Hin [Hc [[Hlo Hhi] Hm]]]].
    exists e. split; [exact Hin|].
    apply andb_true_iff. split; [|apply mode_eqb_eq; exact Hm].
    apply andb_true_iff. split; [|apply Nat.ltb_lt; exact Hhi].
    apply andb_true_iff. split; [apply Nat.eqb_eq; symmetry; exact Hc|].
    apply Nat.leb_le. exact Hlo.
Qed.

(* ================================================================= *)
(** ** The boundary scenario (executable checker) *)
(* ================================================================= *)

(** Step 1: client 1 takes a shared lock on [0, 100). *)
Definition sc_t1 : table :=
  match lock [] 1 0 100 Shared with Some t => t | None => [] end.

(** Step 2: client 1 releases the middle part [30, 60); the lock
    splits into a left and a right piece. *)
Definition sc_t2 : table := release sc_t1 1 30 60.

(** Step 3: client 2 requests an exclusive lock on [40, 70); it
    overlaps client 1's [60, 100) on [60, 70), so it must be denied. *)
Definition sc_denied : option table := lock sc_t2 2 40 70 Exclusive.

(** Step 4 (upgrade denial): client 3 takes a shared lock on [60, 80),
    which is compatible with client 1's shared lock on [60, 100). *)
Definition sc_t3 : table :=
  match lock sc_t2 3 60 80 Shared with Some t => t | None => [] end.

(** Step 5: client 1 tries to upgrade [60, 100) to exclusive; client 3
    also holds shared locks there, so the upgrade must be denied and
    the table — including client 1's shared lock — kept intact. *)
Definition sc_upg_denied : option table := upgrade sc_t3 1 60 100.
Definition sc_after : table := req_upgrade sc_t3 1 60 100.

(** Step 6 (upgrade success): client 1 is the sole holder on [0, 30),
    so upgrading that piece to exclusive is granted. *)
Definition sc_upg_ok : option table := upgrade sc_t2 1 0 30.
Definition sc_t4 : table :=
  match sc_upg_ok with Some t => t | None => [] end.

(** *** The scenario, as proved facts *)

Lemma sc_lock1_granted :
  lock [] 1 0 100 Shared = Some [mkEntry 1 0 100 Shared].
Proof. reflexivity. Qed.

Lemma sc_split :
  sc_t2 = [mkEntry 1 0 30 Shared; mkEntry 1 60 100 Shared].
Proof. reflexivity. Qed.

Lemma sc_exclusive_denied : sc_denied = None.
Proof. reflexivity. Qed.

Lemma sc_left_valid_0 : holds sc_t2 1 0.
Proof. apply (proj1 (holdsb_spec _ _ _)). reflexivity. Qed.

Lemma sc_left_valid_29 : holds sc_t2 1 29.
Proof. apply (proj1 (holdsb_spec _ _ _)). reflexivity. Qed.

Lemma sc_right_valid_60 : holds sc_t2 1 60.
Proof. apply (proj1 (holdsb_spec _ _ _)). reflexivity. Qed.

Lemma sc_right_valid_99 : holds sc_t2 1 99.
Proof. apply (proj1 (holdsb_spec _ _ _)). reflexivity. Qed.

Lemma sc_middle_gone_30 : ~ holds sc_t2 1 30.
Proof. intros H. apply holdsb_spec in H. discriminate. Qed.

Lemma sc_middle_gone_59 : ~ holds sc_t2 1 59.
Proof. intros H. apply holdsb_spec in H. discriminate. Qed.

Lemma sc_shared_shared_granted :
  lock sc_t2 3 60 80 Shared = Some (mkEntry 3 60 80 Shared :: sc_t2).
Proof. reflexivity. Qed.

Lemma sc_upgrade_denied : sc_upg_denied = None.
Proof. reflexivity. Qed.

Lemma sc_upgrade_keeps_table : sc_after = sc_t3.
Proof. reflexivity. Qed.

Lemma sc_shared_lock_intact : In (mkEntry 1 60 100 Shared) sc_after.
Proof. simpl. auto. Qed.

Lemma sc_shared_lock_intact_mode : holds_mode sc_after 1 60 Shared.
Proof. apply (proj1 (holds_modeb_spec _ _ _ _)). reflexivity. Qed.

Lemma sc_upgrade_ok_granted :
  sc_upg_ok = Some [mkEntry 1 0 30 Exclusive; mkEntry 1 60 100 Shared].
Proof. reflexivity. Qed.

Lemma sc_shared_after_upgrade_denied : lock sc_t4 2 0 30 Shared = None.
Proof. reflexivity. Qed.

(** *** The same scenario as a list of boolean checks, for extraction *)

Definition lock_eqb (e1 e2 : entry) : bool :=
  Nat.eqb e1.(en_client) e2.(en_client)
  && (e1.(en_lo) =? e2.(en_lo))
  && (e1.(en_hi) =? e2.(en_hi))
  && mode_eqb e1.(en_mode) e2.(en_mode).

Definition table_eqb (t1 t2 : table) : bool :=
  (length t1 =? length t2)
  && forallb (fun p => lock_eqb (fst p) (snd p)) (combine t1 t2).

Definition checks : list bool :=
  [ (*  1 *) match lock [] 1 0 100 Shared with Some _ => true | None => false end
    (*  2 *) ; table_eqb sc_t1 [mkEntry 1 0 100 Shared]
    (*  3 *) ; table_eqb sc_t2 [mkEntry 1 0 30 Shared; mkEntry 1 60 100 Shared]
    (*  4 *) ; match sc_denied with None => true | Some _ => false end
    (*  5 *) ; holdsb sc_t2 1 0
    (*  6 *) ; holdsb sc_t2 1 29
    (*  7 *) ; holdsb sc_t2 1 60
    (*  8 *) ; holdsb sc_t2 1 99
    (*  9 *) ; negb (holdsb sc_t2 1 30)
    (* 10 *) ; negb (holdsb sc_t2 1 59)
    (* 11 *) ; match lock sc_t2 3 60 80 Shared with Some _ => true | None => false end
    (* 12 *) ; match sc_upg_denied with None => true | Some _ => false end
    (* 13 *) ; table_eqb sc_after sc_t3
    (* 14 *) ; holdsb sc_after 1 60
    (* 15 *) ; holdsb sc_after 1 99
    (* 16 *) ; holds_modeb sc_after 1 60 Shared
    (* 17 *) ; holds_modeb sc_after 1 99 Shared
    (* 18 *) ; match sc_upg_ok with Some _ => true | None => false end
    (* 19 *) ; holds_modeb sc_t4 1 0 Exclusive
    (* 20 *) ; holds_modeb sc_t4 1 29 Exclusive
    (* 21 *) ; match lock sc_t4 2 0 30 Shared with None => true | Some _ => false end
  ].

Definition scenario_ok : bool := forallb (fun b : bool => b) checks.

(** Coq itself verifies all 21 checks. *)
Lemma scenario_checks_pass : scenario_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================= *)
(** ** Extraction to OCaml *)
(* ================================================================= *)

Require Import Extraction.
Require Import ExtrOcamlBasic ExtrOcamlNatInt.

Extraction "checker.ml"
  lock upgrade req_upgrade release subtract
  holdsb holds_modeb lock_eqb table_eqb
  sc_t1 sc_t2 sc_denied sc_t3 sc_upg_denied sc_after sc_upg_ok sc_t4
  checks scenario_ok.
