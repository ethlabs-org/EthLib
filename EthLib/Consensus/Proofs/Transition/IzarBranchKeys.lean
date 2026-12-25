module

public import EthLib.Consensus.Proofs.Transition.LateRegistrations
public import EthLib.Consensus.Proofs.Transition.Chain

/-!
# Proofs: from Izar, branches register validators in one order

From Izar a new validator comes only from the queue of late registrations.

The queue is served in order, so a queued registration already has its index and its key.

So a late registration gets one index and one key on every branch that has it.

`registrationOrder_prefix_of_chainSteps` and `lateRegistration_index_eq` prove it.

Take two branches from a common state at Izar, one of them without a finalized epoch since then.

Every index that both registries hold then names one key.

`validatorKeys_prefix_or_prefix_of_izarBranches` proves it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The order of registration -/

/-- The key of the validator that a queued deposit creates from Izar. -/
def pendingKey (deposit : PendingDeposit) : BLSPubkey :=
  requestPubkey (requestXmssPubkey deposit.pubkey.bytes)

/-- The keys of the registry, then those of the queued deposits up to the first unready one.

With every deposit ready, position `i` holds the key that validator `i` has or will have. -/
def registrationOrder (ready : PendingDeposit → Bool) (pq : .pq ≤ fork)
    (state : BeaconState preset fork) : List BLSPubkey :=
  validatorKeys state ++ ((state.pendingDeposits
    (Nat.le_trans (by decide) pq)).data.toList.takeWhile ready).map pendingKey

/-- The registry is the start of the order. -/
theorem validatorKeys_prefix_registrationOrder {ready : PendingDeposit → Bool} {pq : .pq ≤ fork}
    {state : BeaconState preset fork} : validatorKeys state <+: registrationOrder ready pq state :=
  List.prefix_append _ _

/-- Fewer ready deposits give the start of the full order. -/
theorem registrationOrder_prefix_all {ready : PendingDeposit → Bool} {pq : .pq ≤ fork}
    {state : BeaconState preset fork} :
    registrationOrder ready pq state <+: registrationOrder (fun _ => true) pq state := by
  unfold registrationOrder
  have all (l : List PendingDeposit) : l.takeWhile (fun _ => true) = l :=
    by induction l <;> simp_all
  rw [all]
  exact (List.prefix_append_right_inj _).mpr ((List.takeWhile_prefix ready).map pendingKey)

theorem QueueKept.registrationOrder_eq {ready : PendingDeposit → Bool} {pq : .pq ≤ fork}
    {state after : BeaconState preset fork} (kept : QueueKept state after) :
    registrationOrder ready pq after = registrationOrder ready pq state := by
  unfold registrationOrder
  rw [kept.validatorKeys_eq, kept.load.2]

/-- What a step from Izar does to the order: it adds at most registrations of the slot of the state.
-/
structure OrderGrows (ready : PendingDeposit → Bool) (pq : .pq ≤ fork)
    (state after : BeaconState preset fork) : Prop where
  grows : registrationOrder ready pq state <+: registrationOrder ready pq after
  /-- With no deposit of this slot ready, the order stays. -/
  same : (∀ deposit : PendingDeposit, deposit.slot = state.slot → ready deposit = false) →
    registrationOrder ready pq after = registrationOrder ready pq state

theorem OrderGrows.of_eq {ready : PendingDeposit → Bool} {pq : .pq ≤ fork}
    {state after : BeaconState preset fork}
    (same : registrationOrder ready pq after = registrationOrder ready pq state) :
    OrderGrows ready pq state after :=
  ⟨same ▸ List.prefix_refl _, fun _ => same⟩

/-- A longer queue has the same ready start, or its new deposits follow that start. -/
private theorem takeWhile_append_prefix {α : Type} (p : α → Bool) (xs ys : List α) :
    xs.takeWhile p <+: (xs ++ ys).takeWhile p ∧
      ((∀ y ∈ ys, p y = false) → (xs ++ ys).takeWhile p = xs.takeWhile p) := by
  induction xs with
  | nil =>
    refine ⟨List.nil_prefix, fun none => ?_⟩
    cases ys with
    | nil => rfl
    | cons y ys => simp [none y List.mem_cons_self]
  | cons x xs ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    split
    · exact ⟨(List.prefix_cons_inj x).mpr ih.1, fun none => congrArg _ (ih.2 none)⟩
    · exact ⟨List.prefix_refl _, fun _ => rfl⟩

/-- A late registration joins the end of the order. -/
theorem LateRegistration.orderGrows {ready : PendingDeposit → Bool} {pq : .pq ≤ fork}
    {request : ValidatorPQRegistrationRequest} {state after : BeaconState preset fork}
    (run : LateRegistration state pq request after) : OrderGrows ready pq state after := by
  have keys : validatorKeys after = validatorKeys state := by
    unfold validatorKeys
    rw [run.validators_eq]
  obtain ⟨_, _, pending, eq, -, -, queue⟩ := run.after_eq
  have data := (congrArg (fun s : BeaconState preset fork =>
    (s.pendingDeposits (Nat.le_trans (by decide) pq)).data) eq).trans queue
  have longer := takeWhile_append_prefix ready
    (state.pendingDeposits (Nat.le_trans (by decide) pq)).data.toList
    [lateRegistrationDeposit request
      (state.validators.data[run.position]'run.position.isLt).executionAddress run.balance
      state.slot]
  refine ⟨?_, fun idle => ?_⟩
  · unfold registrationOrder
    rw [keys, data, Array.toList_push]
    exact (List.prefix_append_right_inj _).mpr (longer.1.map pendingKey)
  · unfold registrationOrder
    rw [keys, data, Array.toList_push, longer.2 (by
      intro d member
      rw [List.mem_singleton.mp member]
      exact idle _ rfl)]

/-- The pending deposits of an epoch move the start of the queue to the registry, in order.

Every deposit up to the finalized slot must count as ready. -/
theorem processPendingDepositsIzar_order {ready : PendingDeposit → Bool} {pq : .pq ≤ fork}
    {electra : .pectra ≤ fork} {state after : BeaconState preset fork}
    (computed : processPendingDepositsIzar state electra = .ok after)
    (finalized : ∀ deposit : PendingDeposit, deposit.slot.toNat ≤
      state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat →
        ready deposit = true) :
    registrationOrder ready pq after = registrationOrder ready pq state := by
  obtain ⟨slot, start, registry, queue⟩ := processPendingDepositsIzar_registry computed
  have split := readyPendingDeposits_append (state := state) (electra := electra)
    (finalizedSlot := slot)
  have served : ∀ d ∈ readyPendingDeposits state electra slot, ready d = true := by
    intro d member
    refine finalized d ?_
    have le := UInt64.le_iff_toNat_le.mp (slot_le_of_mem_readyPendingDeposits member)
    rwa [(Uint64.mulChecked_ok_iff.mp start).2] at le
  have keys : validatorKeys after = validatorKeys state ++
      (readyPendingDeposits state electra slot).map pendingKey := by
    simp only [validatorKeys, registry, Array.toList_append, List.map_append, List.map_map]
    rfl
  unfold registrationOrder
  rw [keys, queue, ← split, List.takeWhile_append_of_pos served, List.map_append,
    List.append_assoc]

/-! ## Chains -/

/-- What a chain from Izar keeps from a state `x` to a later state. -/
structure OrderReached (ready : PendingDeposit → Bool) (x : ForkedBeaconState preset)
    (pq : .pq ≤ x.fork) (last : ForkedBeaconState preset) : Prop where
  late : .pq ≤ last.fork
  slot : x.state.slot.toNat ≤ last.state.slot.toNat
  grows : registrationOrder ready pq x.state <+: registrationOrder ready late last.state
  /-- The order stays when no deposit from the slot of `x` on is ready. -/
  same : (∀ deposit : PendingDeposit, x.state.slot.toNat ≤ deposit.slot.toNat →
      ready deposit = false) →
    registrationOrder ready late last.state = registrationOrder ready pq x.state

/-- **From Izar a chain only extends the order of registration.**

Every deposit up to the finalized slot of the last state must count as ready. -/
theorem orderReached_of_chainSteps {ready : PendingDeposit → Bool}
    {x last : ForkedBeaconState preset}
    -- Steps of a chain lead from `x` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x last)
    -- The state `x` holds the invariant and is at Izar or later.
    (invariant : Invariant x.state) (pq : .pq ≤ x.fork) :
    -- The state `last` holds the invariant.
    Invariant last.state ∧
      -- If each deposit up to the finalized slot of `last` is ready, it extends the order of `x`.
      ((∀ deposit : PendingDeposit, deposit.slot.toNat ≤
        last.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat →
          ready deposit = true) → OrderReached ready x pq last) := by
  induction steps with
  | refl => exact ⟨invariant, fun _ =>
      ⟨pq, Nat.le_refl _, List.prefix_refl _, fun _ => rfl⟩⟩
  | @tail middle last _ step more =>
    obtain ⟨holds, reached⟩ := more
    cases step with
    | slot computed =>
      obtain ⟨afterHolds, forward⟩ := advanceSlotAcross_invariant holds computed
      refine ⟨afterHolds, fun finalized => ?_⟩
      have before := reached fun deposit bound => finalized deposit
        (bound.trans (Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp forward)))
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      -- From Izar no upgrade is due.
      rw [processUpgrades] at upgraded
      split at upgraded
      · obtain ⟨_, stepOk, -⟩ := bind_ok_iff.mp upgraded
        exact absurd (fork_lt_pq_of_upgradeNext stepOk) (Nat.not_lt_of_le before.late)
      cases upgraded
      have order : registrationOrder ready before.late advanced =
          registrationOrder ready before.late middle.state :=
        advanceSlot_of_pq before.late
          (fun s t => registrationOrder ready before.late t = registrationOrder ready before.late s)
          (fun one two => two.trans one) (fun kept => kept.registrationOrder_eq)
          (fun same ok => processPendingDepositsIzar_order ok (by rw [same]; exact finalized))
          (fun _ _ => rfl) advancedOk
      have moved := advanceSlot_slot advancedOk
      exact ⟨before.late, by dsimp only; have := before.slot; omega, order ▸ before.grows,
        fun idle => order.trans (before.same idle)⟩
    | @block fork state after engine signed validateResult computed =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
      have blockOk := run.processedOk
      have frame := frame_processBlock blockOk
      refine ⟨frame.invariant holds, fun finalized => ?_⟩
      have before := reached (by simpa only [frame.finalized] using finalized)
      -- Each late registration of the block has the slot of the state.
      have kept := processBlock_of_pq before.late
        (fun s t => t.slot = s.slot ∧ OrderGrows ready before.late s t)
        (fun one two => ⟨two.1.trans one.1, one.2.grows.trans two.2.grows, fun idle =>
          (two.2.same fun d same => idle d (same.trans one.1)).trans (one.2.same idle)⟩)
        (fun kept => ⟨kept.slot, .of_eq kept.registrationOrder_eq⟩)
        (fun run => ⟨run.frame.slot, run.orderGrows⟩) blockOk
      refine ⟨before.late, ?_, before.grows.trans kept.2.grows,
        fun idle => (kept.2.same fun deposit same => ?_).trans (before.same idle)⟩
      · simpa only [kept.1] using before.slot
      · exact idle deposit (by rw [same]; exact before.slot)

/-- A position of the order names the key of the validator there, once the registry reaches it. -/
theorem pubkey_eq_of_registrationOrder_prefix {ready : PendingDeposit → Bool}
    {last : ForkedBeaconState preset} (pq : .pq ≤ last.fork) {order : List BLSPubkey}
    (reached : order <+: registrationOrder ready pq last.state) {i : Nat} {key : BLSPubkey}
    (named : order[i]? = some key) {v : Validator}
    (found : last.state.validators.data[i]? = some v) : v.pubkey = key := by
  obtain ⟨rest, split⟩ := reached
  have atOrder : (registrationOrder ready pq last.state)[i]? = some key := by
    rw [← split, List.getElem?_append_left (List.getElem?_eq_some_iff.mp named).1]
    exact named
  have atRegistry : (validatorKeys last.state)[i]? = some v.pubkey := by
    simp [validatorKeys, found]
  unfold registrationOrder at atOrder
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atRegistry).1, atRegistry] at atOrder
  exact Option.some.inj atOrder

/-- **A late registration gets the same index and the same key on every branch that has it.**

Take a state at Izar whose queue holds a late registration at position `n`.

On every chain from that state its validator has index `size + n`, whenever an epoch creates it.

Here `size` is the size of the registry at that state. -/
theorem lateRegistration_index_eq {x last : ForkedBeaconState preset}
    -- Steps of a chain lead from the state with the registration to any later state.
    (steps : Relation.ReflTransGen (ChainStep config checks) x last)
    -- The state `x` holds the invariant and is at Izar or later.
    (invariant : Invariant x.state) (pq : .pq ≤ x.fork) {n : Nat} {deposit : PendingDeposit}
    -- The queue holds the registration at position `n`.
    (queued : (x.state.pendingDeposits (Nat.le_trans (by decide) pq)).data[n]? = some deposit)
    {v : Validator}
    -- The later state has a validator at the index.
    (found : last.state.validators.data[x.state.validators.data.size + n]? = some v) :
    -- The validator has the key of the queued registration.
    v.pubkey = pendingKey deposit := by
  have reached := (orderReached_of_chainSteps (ready := fun _ => true) steps invariant pq).2
    fun _ _ => rfl
  refine pubkey_eq_of_registrationOrder_prefix reached.late reached.grows ?_ found
  have all (l : List PendingDeposit) : l.takeWhile (fun _ => true) = l := by
    induction l <;> simp_all
  have size : (validatorKeys x.state).length = x.state.validators.data.size := by
    simp [validatorKeys]
  unfold registrationOrder
  rw [all, List.getElem?_append_right (by omega), size, Nat.add_sub_cancel_left]
  simp [queued]

/-- **Two branches from a common state at Izar register validators in one order.**

The right branch has finalized no epoch that starts at or after the slot of the common state.

The left branch may have finalized anything. -/
theorem validatorKeys_prefix_or_prefix_of_izarBranches {x left right : ForkedBeaconState preset}
    -- Steps of a chain lead from `x` to `left` and to `right`.
    (toLeft : Relation.ReflTransGen (ChainStep config checks) x left)
    (toRight : Relation.ReflTransGen (ChainStep config checks) x right)
    -- The state `x` holds the invariant and is at Izar or later.
    (invariant : Invariant x.state) (pq : .pq ≤ x.fork)
    -- The right branch has finalized no epoch that starts at or after the slot of `x`.
    (shared : right.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat <
      x.state.slot.toNat) :
    -- The keys of the left registry are a prefix of those of the right one.
    validatorKeys left.state <+: validatorKeys right.state ∨
      -- Or the keys of the right registry are a prefix of those of the left one.
      validatorKeys right.state <+: validatorKeys left.state := by
  -- On the left every deposit counts as ready, so the order at `x` only grows.
  have onLeft := (orderReached_of_chainSteps (ready := fun _ => true) toLeft invariant pq).2
    fun _ _ => rfl
  -- On the right only a deposit up to the finalized slot is ready, so none of the branch itself.
  let ready : PendingDeposit → Bool := fun deposit => decide (deposit.slot.toNat ≤
    right.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
  have onRight := (orderReached_of_chainSteps (ready := ready) toRight invariant pq).2
    fun _ bound => decide_eq_true bound
  have fixed := onRight.same fun _ late => decide_eq_false (by omega)
  have registered :
      validatorKeys right.state <+: registrationOrder ready onRight.late right.state :=
    validatorKeys_prefix_registrationOrder
  rw [fixed] at registered
  exact List.prefix_or_prefix_of_prefix validatorKeys_prefix_registrationOrder
    (registered.trans (registrationOrder_prefix_all.trans onLeft.grows))

end EthLib.Consensus
