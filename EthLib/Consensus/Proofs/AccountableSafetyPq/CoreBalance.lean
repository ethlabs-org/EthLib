module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.DriftBoundPq
public import EthLib.Consensus.Proofs.StakeFall.Window

/-!
# The core balance law from PQ (pq-orbit-swarm task 381)

It bounds the balance part of a tail's drift, `coreBalanceDrift`, at any depth.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Where a key's least held price is reached -/

/-- A key's least held price along a tail is its price at a state of the tail that holds it.

The tail splits there into a run to that state and a run from it. -/
theorem minWeight_attained {x : ForkedBeaconState preset} :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y) {k : BLSPubkey} {w : Nat},
      minWeight tail k = some w →
      ∃ (m : ForkedBeaconState preset) (pre : Run config checks x m)
        (post : Run config checks m y),
        pre.append post = tail ∧ k ∈ heldRefKeys m.state ∧ effectiveWeight m.state k = w
  | _, .nil, k, w, eq => by
    classical
    simp only [minWeight] at eq
    split at eq
    · rename_i held
      exact ⟨x, .nil, .nil, rfl, held, Option.some.inj eq⟩
    · cases eq
  | y, .snoc pre step, k, w, eq => by
    classical
    simp only [minWeight] at eq
    split at eq
    · rename_i held
      -- The end holds the key: the least price is its price there, or an earlier least price.
      cases earlier : minWeight pre k with
      | none =>
        simp only [earlier, Option.map_none, Option.getD_none, Option.some.injEq] at eq
        exact ⟨y, pre.snoc step, .nil, rfl, held, eq⟩
      | some v =>
        simp only [earlier, Option.map_some, Option.getD_some, Option.some.injEq] at eq
        by_cases le : v ≤ effectiveWeight y.state k
        · rw [Nat.min_eq_left le] at eq
          subst eq
          obtain ⟨m, first, rest, split, heldAt, price⟩ := minWeight_attained pre earlier
          exact ⟨m, first, rest.snoc step, by rw [← split]; rfl, heldAt, price⟩
        · rw [Nat.min_eq_right (Nat.le_of_not_le le)] at eq
          exact ⟨y, pre.snoc step, .nil, rfl, held, eq⟩
    · -- The end does not hold the key: the least price is an earlier one.
      obtain ⟨m, first, rest, split, heldAt, price⟩ := minWeight_attained pre eq
      exact ⟨m, first, rest.snoc step, by rw [← split]; rfl, heldAt, price⟩

/-! ## A key's price is its position's -/

/-- From PQ, with distinct keys at `x`, a key of `x` is priced at its position at each later state.

The registry keeps each position's key, and its keys stay distinct, along a run from PQ. -/
theorem effectiveWeight_eq_effectiveAt_of_run {x s : ForkedBeaconState preset}
    (pq : .pq ≤ x.fork) (run : Run config checks x s) (unique : PubkeysDistinct x.state)
    {i : Nat} {v : Validator} (found : x.state.validators.data[i]? = some v) :
    effectiveWeight s.state v.pubkey = effectiveAt s i := by
  obtain ⟨kept, distinct⟩ :=
    validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps (.of_pq_le pq)
  obtain ⟨w, located, key⟩ := validators_getElem?_of_validatorKeys_prefix kept found
  rw [← key, effectiveWeight_of_member (distinct unique)
    (by simpa using Array.mem_of_getElem? located)]
  simp [effectiveAt, located]

/-! ## A held key is active at the epoch of its core -/

/-- From PQ, a key of the core of an epoch is active at that epoch, with distinct keys.

The attesting sets must be well formed, as a run keeps them. -/
theorem active_of_mem_keysAt_voters {fork : Fork} {s : BeaconState preset fork}
    (pq : .pq ≤ fork) (active : AttestingSetsActive s) (unique : PubkeysDistinct s)
    {epoch : Epoch} {v : Validator} (listed : v ∈ s.validators.data.toList)
    (member : v.pubkey ∈ keysAt s (justificationVoters s epoch)) :
    isActiveValidator v epoch = true := by
  classical
  unfold justificationVoters at member
  simp only [pq, ↓reduceDIte] at member
  split at member
  · rename_i attesters read
    simp only [keysAt, List.mem_toFinset, List.mem_filterMap, Option.map_eq_some_iff] at member
    obtain ⟨j, inCore, w, found, key⟩ := member
    have inMembers : j ∈ attesters.members := by
      unfold AttestingSet.members
      exact (List.mergeSort_perm _ _).symm.subset (List.mem_append_left _ inCore)
    have wActive := active pq epoch attesters read j inMembers w found
    -- Distinct keys make the core's record the record `v`.
    have wListed : w ∈ s.validators.data.toList := by
      simpa using Array.mem_of_getElem? found
    have same : w = v := List.inj_on_of_nodup_map unique wListed listed key
    exact same ▸ wActive
  · simp [keysAt] at member

/-! ## The first state of the last epoch of a tail -/

/-- A tail that ends in a later epoch than it starts enters that epoch by a slot.

It splits at that slot: a run to the slot's input, the slot, and a run in the last epoch. -/
theorem _root_.EthLib.Consensus.Run.lastEpochEntry {x : ForkedBeaconState preset} :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
      getCurrentEpoch x.state < getCurrentEpoch y.state →
      ∃ (m R : ForkedBeaconState preset) (pre : Run config checks x m)
        (ok : advanceSlotAcross config checks m = .ok R) (post : Run config checks R y),
        (pre.snoc (.slot ok)).append post = tail ∧
          getCurrentEpoch m.state < getCurrentEpoch R.state ∧
          getCurrentEpoch R.state = getCurrentEpoch y.state
  | _, .nil, later => absurd later (Nat.lt_irrefl _)
  | y, .snoc (middle := middle) pre step, later => by
    have stepLe := currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps
    by_cases crossing : getCurrentEpoch middle.state < getCurrentEpoch y.state
    · -- The last step crosses: it is the slot that enters the last epoch.
      obtain ⟨ok, rfl⟩ := step.eq_slot_of_crossing crossing
      exact ⟨middle, y, pre, ok, .nil, rfl, crossing, rfl⟩
    · -- The last step stays in the last epoch, which the tail before it already entered.
      have same : getCurrentEpoch middle.state = getCurrentEpoch y.state :=
        UInt64.le_antisymm stepLe (UInt64.not_lt.mp crossing)
      obtain ⟨m, R, first, ok, rest, split, entered, epochR⟩ :=
        Run.lastEpochEntry pre (same ▸ later)
      exact ⟨m, R, first, ok, rest.snoc step, by rw [← split]; rfl, entered,
        epochR.trans same⟩

/-! ## A fall from a state inside an epoch -/

/-- `StakeFall.window_fall_charged` from a start inside an epoch, with its deficit `d`.

The start need not be within its bands.

Its effective balance may exceed the balance and the downward band by `d`.

That happens after a payment earlier in its epoch, and the fall then takes `d` more. -/
theorem window_fall_charged_of_deficit {g R y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (seg : Run config checks R y) (pq : .pq ≤ R.fork)
    (caps : CapOrder preset) {i d : Nat}
    -- At `R` the effective balance is at most the balance, the downward band and `d`.
    (atR : effectiveAt R i ≤ actualBalanceAt R i + preset.downwardBand + d)
    (atY : Hysteresis y.state) (within : y.state.RegistryWithinLimit)
    {high : Nat} (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : seg.balanceEvents high = .ok events)
    (inside : i < R.state.validators.data.size)
    -- At `y` it cannot withdraw in full; if it is slashed there, it also exits after the epoch.
    (unwithdrawn : (∀ w, y.state.validators.data[i]? = some w →
      getCurrentEpoch y.state < w.withdrawableEpoch ∧
        (w.slashed = true → getCurrentEpoch y.state < w.exitEpoch))) :
    effectiveAt R i ≤ effectiveAt y i + StakeFall.penalties i events +
      StakeFall.partials i events + StakeFall.windowTerm preset + d := by
  have floor := StakeFall.run_floor_of_withdrawable genesis history seg .nil pq caps within inside
    unwithdrawn (Nat.le_refl _) cover replayed
  rw [StakeFall.charged_eq] at floor
  have matchedY := ((history.append seg).invariant genesis.invariant).balancesMatch
  have capR := StakeFall.effectiveAt_le_capAt genesis history caps i
  have mono := StakeFall.capAt_mono seg caps i
  have capY := StakeFall.effectiveAt_le_capAt genesis (history.append seg) caps i
  unfold StakeFall.windowTerm
  by_cases below : effectiveAt y i < StakeFall.capAt y i
  · have up := StakeFall.actualBalanceAt_le_of_hysteresis atY matchedY below
    omega
  · omega

/-! ## The fall of a position from the start of a tail to a later state -/

/-- From PQ, a position falls from `x` to a later state `m` by at most its charged events.

The events are those of the run from `x` to the first state `R` of the epoch of `m`.

That run is a prefix of the run to `m`.

The fall is at most the position's penalties and partial withdrawals there.

It also takes the window term and the deficit `d` at `x`.

The position must be in the registry and unable to withdraw at `R`, within the registry limit.

When `m` is in the epoch of `x`, the run is empty: effective balances do not change in an epoch.
-/
theorem position_fall {g x m : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x m) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand) {i d : Nat}
    (atX : effectiveAt x i ≤ actualBalanceAt x i + preset.downwardBand + d)
    (inside : i < x.state.validators.data.size)
    {high : Nat} (cover : (getCurrentEpoch m.state).toNat ≤ high + 1)
    -- At the first state of the epoch of `m`, the position is present and cannot withdraw.
    (entry : ∀ {R : ForkedBeaconState preset}, Run config checks x R → Run config checks R m →
      getCurrentEpoch R.state = getCurrentEpoch m.state →
      i < R.state.validators.data.size ∧ (∀ w, R.state.validators.data[i]? = some w →
        getCurrentEpoch R.state < w.withdrawableEpoch ∧
          (w.slashed = true → getCurrentEpoch R.state < w.exitEpoch)) ∧
        R.state.RegistryWithinLimit) :
    ∃ (R : ForkedBeaconState preset) (seg : Run config checks x R) (post : Run config checks R m)
      (events : List (BalanceEvent preset)),
      seg.append post = pre ∧ seg.balanceEvents high = .ok events ∧
        effectiveAt x i ≤ effectiveAt m i + StakeFall.penalties i events +
          StakeFall.partials i events + StakeFall.windowTerm preset + d := by
  by_cases later : getCurrentEpoch x.state < getCurrentEpoch m.state
  · obtain ⟨m', R, first, ok, post, split, entered, epochR⟩ := pre.lastEpochEntry later
    obtain ⟨events, replayed, -⟩ := history.balanceEvents_bounded (first.snoc (.slot ok))
      genesis high
    have pqM : .pq ≤ m'.fork := Nat.le_trans pq (fork_le_of_chainSteps first.chainSteps)
    have atR := StakeFall.hysteresis_of_pq_boundary ok pqM bands entered
    obtain ⟨insideR, unwithdrawnR, withinR⟩ := entry (first.snoc (.slot ok)) post epochR
    have fall := window_fall_charged_of_deficit genesis history (first.snoc (.slot ok)) pq caps
      atX atR withinR (by rw [epochR]; exact cover) replayed inside unwithdrawnR
    have kept := post.effectiveKept_of_same_epoch epochR.symm i insideR
    refine ⟨R, first.snoc (.slot ok), post, events, split, replayed, ?_⟩
    rw [kept]
    exact fall
  · have same : getCurrentEpoch m.state = getCurrentEpoch x.state :=
      UInt64.le_antisymm (UInt64.not_lt.mp later) (currentEpoch_le_of_chainSteps pre.chainSteps)
    have kept := pre.effectiveKept_of_same_epoch same i inside
    refine ⟨x, .nil, pre, [], Run.nil_append pre, rfl, ?_⟩
    rw [kept]
    simp only [StakeFall.penalties, StakeFall.partials, List.map_nil, List.sum_nil]
    have eta : effectiveAt (⟨x.fork, x.state⟩ : ForkedBeaconState preset) i = effectiveAt x i :=
      rfl
    omega

/-! ## The fall of a key to its least held price -/

/-- From PQ, a key of `x` falls to its least held price by at most its charged events.

The events are the tail's, replayed to epoch `high + 1`.

The fall also takes the window term and the deficit `d` at `x`.

The key must be present and unable to withdraw at that `R`, within the registry limit. -/
theorem key_fall {g x u : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (unique : PubkeysDistinct x.state) {i : Nat} {v : Validator}
    (found : x.state.validators.data[i]? = some v) {w d : Nat}
    (least : minWeight tail v.pubkey = some w)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (atX : effectiveAt x i ≤ actualBalanceAt x i + preset.downwardBand + d)
    -- At the first state of the epoch of a state that holds the key, it cannot withdraw.
    (entry : ∀ {R m : ForkedBeaconState preset}, Run config checks x R → Run config checks R m →
      Run config checks m u → getCurrentEpoch R.state = getCurrentEpoch m.state →
      v.pubkey ∈ heldRefKeys m.state →
      i < R.state.validators.data.size ∧ (∀ w, R.state.validators.data[i]? = some w →
        getCurrentEpoch R.state < w.withdrawableEpoch ∧
          (w.slashed = true → getCurrentEpoch R.state < w.exitEpoch)) ∧
        R.state.RegistryWithinLimit) :
    effectiveWeight x.state v.pubkey ≤ w + StakeFall.penalties i events +
      StakeFall.partials i events + StakeFall.windowTerm preset + d := by
  obtain ⟨m, pre, rest, split, held, price⟩ := minWeight_attained tail least
  have inside : i < x.state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have coverM : (getCurrentEpoch m.state).toNat ≤ high + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)) cover
  obtain ⟨R, seg, post, before, splitM, segReplayed, fall⟩ := position_fall genesis history pre pq
    caps bands atX inside coverM (fun first second same => entry first second rest same held)
  -- The prefix's events are a prefix of the tail's.
  have whole : seg.append (post.append rest) = tail := by
    rw [Run.append_assoc, splitM, split]
  obtain ⟨before', beforeOk, initial⟩ :=
    Run.balanceEvents_prefix seg (post.append rest) high events (by rw [whole]; exact replayed)
  rw [segReplayed, Except.ok.injEq] at beforeOk
  subst beforeOk
  obtain ⟨later, rfl⟩ := initial
  have atX' :=
    effectiveWeight_eq_effectiveAt_of_run pq (Run.nil : Run config checks x x) unique found
  have atM := effectiveWeight_eq_effectiveAt_of_run pq pre unique found
  rw [atX', ← price, atM]
  simp only [StakeFall.penalties, StakeFall.partials, List.map_append, List.sum_append] at fall ⊢
  omega

end EthLib.Consensus.DirectSafety
