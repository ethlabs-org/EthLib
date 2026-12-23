module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.DriftBoundPq
public import EthLib.Consensus.Proofs.StakeFall.Window
import EthLib.Consensus.Proofs.Transition.FfgSlackActive
import EthLib.Consensus.Proofs.Transition.RegistryKept
import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Ceiling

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
    validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps
      (.of_izar_le (Nat.le_trans (by decide) pq))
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
      exact Base.mem_mergeSort.mpr (List.mem_append_left _ inCore)
    have wActive := active pq epoch attesters read j inMembers w found
    -- Distinct keys make the core's record the record `v`.
    have wListed : w ∈ s.validators.data.toList := by
      simpa using Array.mem_of_getElem? found
    have same : w = v := List.inj_on_of_nodup_map unique wListed listed key
    exact same ▸ wActive
  · simp [keysAt] at member

/-- From PQ, a held key is active at an epoch no earlier than the one before the state's. -/
theorem active_late_of_held {fork : Fork} {s : BeaconState preset fork} (pq : .pq ≤ fork)
    (active : AttestingSetsActive s) (unique : PubkeysDistinct s)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {v : Validator}
    (listed : v ∈ s.validators.data.toList) (held : v.pubkey ∈ heldRefKeys s) :
    ∃ e : Epoch, isActiveValidator v e = true ∧ (getCurrentEpoch s).toNat ≤ e.toNat + 1 := by
  classical
  simp only [heldRefKeys, recentRefKeys, nextRefKeys, justificationKeys, Finset.mem_union,
    Finset.mem_filter] at held
  rcases held with ⟨(current | previous), -⟩ | ⟨next, -⟩
  · exact ⟨_, active_of_mem_keysAt_voters pq active unique listed current, by omega⟩
  · refine ⟨_, active_of_mem_keysAt_voters pq active unique listed previous, ?_⟩
    -- The previous epoch is the current one less one, or zero.
    unfold getPreviousEpoch Uint64.saturatingSub
    split
    · rename_i above
      have := UInt64.lt_iff_toNat_lt.mp above
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)]
      simp only [UInt64.toNat_one]
      omega
    · rename_i notAbove
      have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp notAbove)
      simp only [UInt64.toNat_one, UInt64.toNat_zero] at this ⊢
      omega
  · exact ⟨_, active_of_mem_keysAt_voters pq active unique listed next, by
      have succ := getCurrentEpoch_succ_lt_farFuture twoSlots s
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      omega⟩

/-- From genesis, no held key has the exit that the upgrade to Izar assigns, `IZAR_FORK_EPOCH`.

Its current and next cores are active past that epoch.

A PQ state is at the PQ fork epoch or later, and that epoch is at least the Izar one.

The previous core can hold it only in the fork epoch, where the upgrade left that core empty. -/
theorem not_held_of_exit_fork {g m : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (run : Run config checks g m)
    (pq : .pq ≤ m.fork) (active : AttestingSetsActive m.state) (unique : PubkeysDistinct m.state)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {v : Validator}
    (listed : v ∈ m.state.validators.data.toList) (held : v.pubkey ∈ heldRefKeys m.state)
    (atFork : v.exitEpoch = config.IZAR_FORK_EPOCH) : False := by
  classical
  have late := UInt64.le_iff_toNat_le.mp (run.pqForkEpoch_le genesis pq)
  have order := UInt64.le_iff_toNat_le.mp (run.izarForkEpoch_le_pq genesis pq)
  have exitOf : ∀ e, isActiveValidator v e = true → e.toNat < config.IZAR_FORK_EPOCH.toNat :=
    fun e h => by
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [← atFork]; exact UInt64.lt_iff_toNat_lt.mp h.2
  simp only [heldRefKeys, recentRefKeys, nextRefKeys, justificationKeys, Finset.mem_union,
    Finset.mem_filter] at held
  rcases held with ⟨(current | previous), -⟩ | ⟨next, -⟩
  · have := exitOf _ (active_of_mem_keysAt_voters pq active unique listed current)
    omega
  · have early := exitOf _ (active_of_mem_keysAt_voters pq active unique listed previous)
    -- The previous epoch is the fork epoch less one, so the state is in the fork epoch.
    have previousNat : (getPreviousEpoch m.state).toNat =
        (getCurrentEpoch m.state).toNat - 1 := by
      unfold getPreviousEpoch Uint64.saturatingSub
      split
      · rename_i above
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)]
        simp
      · rename_i notAbove
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp notAbove)
        simp only [UInt64.toNat_one, UInt64.toNat_zero] at this ⊢
        omega
    have positive : 0 < config.IZAR_FORK_EPOCH.toNat := by omega
    have atEpoch : (getCurrentEpoch m.state).toNat = config.IZAR_FORK_EPOCH.toNat := by omega
    have previousEq : getPreviousEpoch m.state = config.IZAR_FORK_EPOCH - 1 :=
      UInt64.toNat_inj.mp (by
        rw [previousNat, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
        simp only [UInt64.toNat_one]
        omega)
    -- The upgrade left the core of that epoch empty, so no key is in it.
    unfold justificationVoters at previous
    simp only [pq, ↓reduceDIte] at previous
    split at previous
    · rename_i attesters read
      rw [previousEq] at read
      have empty := run.previousSet_empty_of_genesis genesis positive pq (by omega) read
      subst empty
      simp [AttestingSet.empty, keysAt] at previous
    · simp [keysAt] at previous
  · have := exitOf _ (active_of_mem_keysAt_voters pq active unique listed next)
    have succ := getCurrentEpoch_succ_lt_farFuture twoSlots m.state
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)] at this
    omega

/-- From PQ, an unslashed key held at `m` cannot withdraw at the first state `R` of its epoch.

The run starts at genesis.

Its exit waits the withdrawal delay, of at least one epoch; the upgrade's exit is never held. -/
theorem unwithdrawn_of_held {g R m : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (seg : Run config checks R m) (pq : .pq ≤ R.fork)
    (same : getCurrentEpoch R.state = getCurrentEpoch m.state)
    (fits : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (unique : PubkeysDistinct m.state) {i : Nat} {v : Validator}
    (found : m.state.validators.data[i]? = some v) (held : v.pubkey ∈ heldRefKeys m.state) :
    ∀ w, R.state.validators.data[i]? = some w →
      getCurrentEpoch R.state < w.withdrawableEpoch ∧
        (w.slashed = true → getCurrentEpoch R.state < w.exitEpoch) := by
  classical
  intro w foundR
  have reach : Run config checks g m := history.append seg
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps seg.chainSteps)
  have sets := Run.attestingSetsWellFormed lookahead reach
    (.of_lt (by rw [genesis.phase0]; decide) _)
  have listed : v ∈ m.state.validators.data.toList := by
    simpa using Array.mem_of_getElem? found
  -- A held key is unslashed.
  have unslashedV : v.slashed = false := by
    cases flag : v.slashed
    · rfl
    · exfalso
      have slashedAt : SlashedAt m.state v.pubkey := ⟨v, listed, rfl, flag⟩
      simp only [heldRefKeys, recentRefKeys, nextRefKeys, Finset.mem_union,
        Finset.mem_filter] at held
      rcases held with inside | inside
      · exact inside.2 slashedAt
      · exact inside.2 slashedAt
  obtain ⟨e, activeE, lateE⟩ := active_late_of_held pqM sets.active unique twoSlots listed held
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeE
  have exitLate := UInt64.lt_iff_toNat_lt.mp activeE.2
  have activationE := UInt64.le_iff_toNat_le.mp activeE.1
  have exitBound := v.exitEpoch.toNat_lt
  -- The record at `R` is the record at `m`, up to an exit set later in the epoch.
  have kept := seg.registryKept_of_sides (.inr (Nat.le_trans (by decide) pq))
  obtain ⟨later, laterFound, life⟩ := kept.life.validators i w foundR
  have sameRecord : later = v := Option.some.inj (laterFound.symm.trans found)
  subst sameRecord
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have farR : getCurrentEpoch R.state < FAR_FUTURE_EPOCH :=
    UInt64.lt_iff_toNat_lt.mpr (by
      have ne := getCurrentEpoch_ne_farFuture twoSlots R.state
      have small := (getCurrentEpoch R.state).toNat_lt
      have neNat : (getCurrentEpoch R.state).toNat ≠ 2 ^ 64 - 1 := fun eq =>
        ne (UInt64.toNat_inj.mp (eq.trans far.symm))
      omega)
  have orderedR := (history.invariant genesis.invariant).exitsOrdered w
    (Array.mem_of_getElem? foundR)
  refine ⟨?_, fun flag => ?_⟩
  · by_cases wFar : w.exitEpoch = FAR_FUTURE_EPOCH
    · rw [wFar] at orderedR
      exact UInt64.lt_of_lt_of_le farR orderedR
    · have exitEq := life.exitEpoch wFar
      obtain ⟨-, moved⟩ := kept.withdrawable i w later foundR laterFound wFar
      have wdEq : later.withdrawableEpoch = w.withdrawableEpoch :=
        moved.resolve_left (by rw [unslashedV]; decide)
      rw [← wdEq, same]
      rcases reach.withdrawable_eq_exit_delay genesis fits i later found unslashedV with
        ⟨laterFar, -⟩ | delayed | ⟨-, unqueued⟩
      · exact absurd (exitEq ▸ laterFar) wFar
      · exact UInt64.lt_iff_toNat_lt.mpr (by omega)
      · rcases unqueued with activationFar | atFork | before
        · -- An activation at the far future is never reached.
          have := congrArg UInt64.toNat activationFar
          omega
        · exact (not_held_of_exit_fork genesis reach pqM sets.active unique twoSlots listed held
            atFork).elim
        · -- An exit before entry is never active.
          have := UInt64.lt_iff_toNat_lt.mp before.1
          omega
  · -- A slash at `R` persists to `m`, where the key is unslashed.
    obtain ⟨w', read', marked⟩ := kept.slashed i w foundR flag
    rw [found, Option.some.injEq] at read'
    subst read'
    rw [unslashedV] at marked
    cases marked

/-! ## The step into PQ -/

/-- A run that starts before PQ and ends at PQ or later enters PQ by one step.

It splits there: a run before PQ, the step into PQ, and a run from PQ. -/
theorem _root_.EthLib.Consensus.Run.firstPqEntry {g : ForkedBeaconState preset} :
    ∀ {z : ForkedBeaconState preset} (run : Run config checks g z), g.fork < .pq →
      .pq ≤ z.fork →
      ∃ (x p : ForkedBeaconState preset) (pre : Run config checks g x)
        (step : Step config checks x p) (post : Run config checks p z),
        (pre.snoc step).append post = run ∧ x.fork < .pq ∧ .pq ≤ p.fork
  | _, .nil, before, late => absurd late (Nat.not_le_of_lt before)
  | z, .snoc (middle := middle) pre step, before, late => by
    by_cases crossed : .pq ≤ middle.fork
    · obtain ⟨x, p, first, into, rest, split, beforeX, lateP⟩ :=
        Run.firstPqEntry pre before crossed
      exact ⟨x, p, first, into, rest.snoc step, by rw [← split]; rfl, beforeX, lateP⟩
    · exact ⟨middle, z, pre, step, .nil, rfl, Nat.lt_of_not_le crossed, late⟩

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

/-- `key_fall` on a run from genesis, from the premises of the core balance law alone.

A held, unslashed key cannot withdraw at the first state of its epoch (`unwithdrawn_of_held`).

The registry stays within its limit up to `horizon` (`AnchorRegistryRoom`). -/
theorem key_fall_of_run {g x u : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (fits : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (unique : PubkeysDistinct x.state) {horizon : Epoch}
    (room : AnchorRegistryRoom preset x.state horizon)
    (inHorizon : getCurrentEpoch u.state ≤ horizon) {i : Nat} {v : Validator}
    (found : x.state.validators.data[i]? = some v) {w d : Nat}
    (least : minWeight tail v.pubkey = some w)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (atX : effectiveAt x i ≤ actualBalanceAt x i + preset.downwardBand + d) :
    effectiveWeight x.state v.pubkey ≤ w + StakeFall.penalties i events +
      StakeFall.partials i events + StakeFall.windowTerm preset + d := by
  refine key_fall genesis history tail pq caps bands unique found least cover replayed atX
    fun {R m} first second rest same held => ?_
  have pqR : .pq ≤ R.fork := Nat.le_trans pq (fork_le_of_chainSteps first.chainSteps)
  -- The key stays at its position, and keys stay distinct.
  obtain ⟨kept, distinct⟩ := validatorKeys_prefix_and_distinct_of_chainSteps
    (first.append second).chainSteps (.of_izar_le (Nat.le_trans (by decide) pq))
  obtain ⟨vm, foundM, key⟩ := validators_getElem?_of_validatorKeys_prefix kept found
  have inside : i < x.state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  refine ⟨Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps first.chainSteps),
    unwithdrawn_of_held genesis (history.append first) second pqR same fits withdrawDelay
      twoSlots lookahead (distinct unique) foundM (key ▸ held), ?_⟩
  -- From PQ the fork stays, so the registry grows by at most the deposits of each epoch.
  have forkLe : R.fork ≤ x.fork := by
    have atR := pqR
    revert atR pq
    cases R.fork <;> cases x.fork <;> decide
  have size := (run_validators_size_le_of_gloas (Nat.le_trans (by decide) pq) first forkLe).2
  have reachU := currentEpoch_le_of_chainSteps (second.append rest).chainSteps
  have epochs := UInt64.le_iff_toNat_le.mp (UInt64.le_trans reachU inHorizon)
  have more : preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
      ((getCurrentEpoch R.state).toNat - (getCurrentEpoch x.state).toNat) ≤
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        (horizon.toNat - (getCurrentEpoch x.state).toNat) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold AnchorRegistryRoom at room
  show R.state.validators.data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat
  omega

/-! ## The rise of a position from a state to a later one -/

/-- `StakeFall.window_rise` and `window_rise_at_cap` together, from a start with a surplus `d`.

The start need not be within its bands.

Its balance may exceed the effective balance and the upward band by `d`.

Below its cap the rise is at most its credits, the window term and `d`.

At its cap the rise is at most the rise of its cap. -/
theorem window_rise_of_surplus {g R y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (seg : Run config checks R y) (pq : .pq ≤ R.fork)
    (caps : CapOrder preset) {i d : Nat}
    (atR : effectiveAt R i < StakeFall.capAt R i →
      actualBalanceAt R i ≤ effectiveAt R i + preset.upwardBand + d)
    (atY : Hysteresis y.state) {high : Nat} (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : seg.balanceEvents high = .ok events) :
    effectiveAt y i ≤ effectiveAt R i + StakeFall.credits i events + StakeFall.windowTerm preset +
      d + (StakeFall.capAt y i - StakeFall.capAt R i) := by
  by_cases below : effectiveAt R i < StakeFall.capAt R i
  · have ledger := StakeFall.run_level seg pq cover replayed i
    have matchedY := ((history.append seg).invariant genesis.invariant).balancesMatch
    have down := StakeFall.effectiveAt_le_of_hysteresis atY matchedY i
    have up := atR below
    unfold StakeFall.windowTerm
    omega
  · have capped := StakeFall.window_rise_at_cap genesis history seg caps (Nat.le_of_not_lt below)
    omega

/-- Two credits sums: the events of the middle of three runs credit at most those of all three. -/
theorem credits_middle_le {g a b c d : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g a) (first : Run config checks a b)
    (middle : Run config checks b c) (last : Run config checks c d) {high : Nat}
    {events inner : List (BalanceEvent preset)}
    (replayed : (first.append (middle.append last)).balanceEvents high = .ok events)
    (innerOk : middle.balanceEvents high = .ok inner) (i : Nat) :
    StakeFall.credits i inner ≤ StakeFall.credits i events := by
  obtain ⟨one, oneOk, -⟩ := history.balanceEvents_bounded first genesis high
  obtain ⟨three, threeOk, -⟩ :=
    (history.append (first.append middle)).balanceEvents_bounded last genesis high
  have two := Apriori.Internal.balanceEvents_append middle last high innerOk threeOk
  have whole := Apriori.Internal.balanceEvents_append first (middle.append last) high oneOk two
  rw [replayed, Except.ok.injEq] at whole
  subst whole
  simp only [StakeFall.credits_append]
  omega

/-- From PQ, the registry does not grow within an epoch: validators join only at its boundary. -/
theorem size_le_of_same_epoch {a b : ForkedBeaconState preset} (run : Run config checks a b)
    (pq : .pq ≤ a.fork) (same : getCurrentEpoch b.state = getCurrentEpoch a.state) :
    b.state.validators.data.size ≤ a.state.validators.data.size := by
  have pqB : .pq ≤ b.fork := Nat.le_trans pq (fork_le_of_chainSteps run.chainSteps)
  have forkLe : b.fork ≤ a.fork := by
    revert pq pqB
    cases a.fork <;> cases b.fork <;> decide
  have size := (run_validators_size_le_of_gloas (Nat.le_trans (by decide) pq) run forkLe).2
  rw [same, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at size
  exact size

/-- From PQ, a position rises from a state `m` of the tail to its end `u` by at most its charges.

They are its credits in the tail's replay, the window term and its opening surplus at `x`.

At its cap the rise of its cap over the tail takes their place. -/
theorem position_rise {g x m u : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x m) (rest : Run config checks m u)
    (pq : .pq ≤ x.fork) (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    {i : Nat} (insideM : i < m.state.validators.data.size)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events) :
    effectiveAt u i ≤ effectiveAt m i + StakeFall.credits i events + StakeFall.windowTerm preset +
      openingSurplusAt x i + (StakeFall.capAt u i - StakeFall.capAt x i) := by
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  by_cases laterU : getCurrentEpoch m.state < getCurrentEpoch u.state
  swap
  · -- In one epoch the effective balance stays.
    have same : getCurrentEpoch u.state = getCurrentEpoch m.state :=
      UInt64.le_antisymm (UInt64.not_lt.mp laterU) (currentEpoch_le_of_chainSteps rest.chainSteps)
    have kept : effectiveAt u i = effectiveAt m i := rest.effectiveKept_of_same_epoch same i insideM
    omega
  -- The tail enters the epoch of `u` at `Ru`, where the bands hold.
  obtain ⟨u', Ru, r1, okU, r2, splitR, enteredU, epochRu⟩ := rest.lastEpochEntry laterU
  have pqU' : .pq ≤ u'.fork := Nat.le_trans pqM (fork_le_of_chainSteps r1.chainSteps)
  have atY := StakeFall.hysteresis_of_pq_boundary okU pqU' bands enteredU
  have insideRu : i < Ru.state.validators.data.size :=
    Nat.lt_of_lt_of_le insideM (registryGrows_of_chainSteps (r1.snoc (.slot okU)).chainSteps)
  have keptU : effectiveAt u i = effectiveAt Ru i :=
    r2.effectiveKept_of_same_epoch epochRu.symm i insideRu
  have coverRu : (getCurrentEpoch Ru.state).toNat ≤ high + 1 := by rw [epochRu]; exact cover
  have capU := StakeFall.capAt_mono r2 caps i
  by_cases laterM : getCurrentEpoch x.state < getCurrentEpoch m.state
  · -- The epoch of `m` starts at `Rm` inside the tail, where the bands hold.
    obtain ⟨m', Rm, p1, okM, p2, splitP, enteredM, epochRm⟩ := pre.lastEpochEntry laterM
    have pqM' : .pq ≤ m'.fork := Nat.le_trans pq (fork_le_of_chainSteps p1.chainSteps)
    have pqRm : .pq ≤ Rm.fork :=
      Nat.le_trans pq (fork_le_of_chainSteps (p1.snoc (.slot okM)).chainSteps)
    have atR := StakeFall.hysteresis_of_pq_boundary okM pqM' bands enteredM
    have reachRm := history.append (p1.snoc (.slot okM))
    have matchedRm := (reachRm.invariant genesis.invariant).balancesMatch
    have insideRm : i < Rm.state.validators.data.size :=
      Nat.lt_of_lt_of_le insideM (size_le_of_same_epoch p2 pqRm epochRm.symm)
    have keptM : effectiveAt m i = effectiveAt Rm i :=
      p2.effectiveKept_of_same_epoch epochRm.symm i insideRm
    let seg := p2.append (r1.snoc (.slot okU))
    obtain ⟨inner, innerOk, -⟩ := reachRm.balanceEvents_bounded seg genesis high
    have rise := window_rise_of_surplus genesis reachRm seg pqRm caps (i := i) (d := 0)
      (fun below => by
        have := StakeFall.actualBalanceAt_le_of_hysteresis atR matchedRm below
        omega) atY coverRu innerOk
    have whole : (p1.snoc (.slot okM)).append (seg.append r2) = pre.append rest := by
      simp only [seg, ← Run.append_assoc]
      rw [Run.append_assoc (p1.snoc (.slot okM)) p2, splitP, splitR]
    have credits := credits_middle_le genesis history (p1.snoc (.slot okM)) seg r2
      (by rw [whole]; exact replayed) innerOk i
    have capM := StakeFall.capAt_mono (p1.snoc (.slot okM)) caps i
    omega
  · -- `m` is in the epoch of `x`, so the rise starts at `x` with its surplus.
    have sameM : getCurrentEpoch m.state = getCurrentEpoch x.state :=
      UInt64.le_antisymm (UInt64.not_lt.mp laterM) (currentEpoch_le_of_chainSteps pre.chainSteps)
    have inside : i < x.state.validators.data.size :=
      Nat.lt_of_lt_of_le insideM (size_le_of_same_epoch pre pq sameM)
    have keptM : effectiveAt m i = effectiveAt x i := pre.effectiveKept_of_same_epoch sameM i inside
    let seg := pre.append (r1.snoc (.slot okU))
    obtain ⟨inner, innerOk, -⟩ := history.balanceEvents_bounded seg genesis high
    have rise := window_rise_of_surplus genesis history seg pq caps (i := i)
      (d := openingSurplusAt x i) (fun below => by
        unfold openingSurplusAt
        split
        · omega
        · contradiction) atY coverRu innerOk
    have whole : (Run.nil : Run config checks x x).append (seg.append r2) = pre.append rest := by
      rw [Run.nil_append]
      simp only [seg, ← Run.append_assoc]
      rw [splitR]
    have credits := credits_middle_le genesis history .nil seg r2
      (by rw [whole]; exact replayed) innerOk i
    omega

/-! ## The falls of the reference keys -/

/-- A key of the registry is held at its first position. -/
theorem keyPosition_spec {fork : Fork} {s : BeaconState preset fork} {k : BLSPubkey}
    (present : ∃ v ∈ s.validators.data.toList, v.pubkey = k) :
    ∃ v, s.validators.data[keyPosition s k]? = some v ∧ v.pubkey = k := by
  have exists' : ∃ v ∈ s.validators.data.toList, (v.pubkey == k) = true := by
    obtain ⟨v, member, key⟩ := present
    exact ⟨v, member, by simp [key]⟩
  have read := List.findIdx_getElem?_eq_getElem_of_exists exists'
  have holds := List.findIdx_getElem (w := List.findIdx_lt_length_of_exists exists')
  refine ⟨_, ?_, by simpa using holds⟩
  rw [← Array.getElem?_toList]
  exact read

/-- Within its bands, as at the first state of an epoch, a state has no opening deficit. -/
theorem openingDeficit_eq_zero_of_epochStart {x : ForkedBeaconState preset}
    (atStart : Hysteresis x.state) (matched : BalancesMatch x.state) : openingDeficit x = 0 :=
  Finset.sum_eq_zero fun k _ => by
    have down := StakeFall.effectiveAt_le_of_hysteresis atStart matched (keyPosition x.state k)
    unfold openingDeficitAt
    omega

/-- Before Izar a state within its hysteresis bands has no opening surplus.

At Izar on mainnet, take a balance of 4100 ETH and an effective balance and cap of 4096 ETH.

The position lies within the bands but contributes 2.75 ETH of surplus. -/
theorem openingSurplus_eq_zero_of_epochStart {x : ForkedBeaconState preset}
    (beforeIzar : x.fork < .izar)
    (atStart : Hysteresis x.state) (matched : BalancesMatch x.state) : openingSurplus x = 0 := by
  unfold openingSurplus StakeFall.registrySurplus
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [openingSurplusAt, show ¬ .izar ≤ x.fork from Nat.not_le_of_lt beforeIzar, ite_false]
  split
  · rename_i below
    have up := StakeFall.actualBalanceAt_le_of_hysteresis atStart matched below
    omega
  · rfl

/-- The unslashed FFG voters of a state are among the keys its cores hold. -/
theorem refKeys_subset_heldRefKeys {fork : Fork} (s : BeaconState preset fork) :
    refKeys s ⊆ heldRefKeys s := by
  classical
  intro k member
  simp only [refKeys, Finset.mem_filter] at member
  exact recentRefKeys_subset_heldRefKeys s (by
    simp only [recentRefKeys, Finset.mem_filter, Finset.mem_union]
    exact ⟨.inl member.1, member.2⟩)

/-- From PQ, one reference key of `x` falls to its least held price by at most its charges.

It pays its penalties and partial withdrawals in the tail's replay, at its first position.

It also pays the window term and its opening deficit at `x`. -/
theorem refKey_fall_le {g x u : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (fits : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (unique : PubkeysDistinct x.state) {horizon : Epoch}
    (room : AnchorRegistryRoom preset x.state horizon)
    (inHorizon : getCurrentEpoch u.state ≤ horizon)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    {k : BLSPubkey} (member : k ∈ refKeys x.state) :
    effectiveWeight x.state k - (minWeight tail k).getD 0 ≤
      StakeFall.penalties (keyPosition x.state k) events +
        StakeFall.partials (keyPosition x.state k) events + StakeFall.windowTerm preset +
          openingDeficitAt x (keyPosition x.state k) := by
  classical
  -- The key is a voter of `x`, so the registry holds it.
  have present : ∃ v ∈ x.state.validators.data.toList, v.pubkey = k := by
    simp only [refKeys, justificationKeys, keysAt, Finset.mem_filter, List.mem_toFinset,
      List.mem_filterMap, Option.map_eq_some_iff] at member
    obtain ⟨⟨j, -, v, found, key⟩, -⟩ := member
    exact ⟨v, by simpa using Array.mem_of_getElem? found, key⟩
  obtain ⟨v, found, key⟩ := keyPosition_spec present
  obtain ⟨w, least, -⟩ := minWeight_le_start tail (refKeys_subset_heldRefKeys _ member)
  have fall := key_fall_of_run genesis history tail pq caps bands fits withdrawDelay twoSlots
    lookahead unique room inHorizon found (key ▸ least) cover replayed
    (d := openingDeficitAt x (keyPosition x.state k)) (by unfold openingDeficitAt; omega)
  rw [key] at fall
  rw [least, Option.getD_some]
  omega


/-- From PQ, the reference keys of `x` fall to their least held prices by at most their charges.

Each key is charged at its first position.

It pays its penalties and partial withdrawals in the tail's replay.

It also pays the window term and its opening deficit at `x`. -/
theorem refKeys_fall_le {g x u : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (fits : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (unique : PubkeysDistinct x.state) {horizon : Epoch}
    (room : AnchorRegistryRoom preset x.state horizon)
    (inHorizon : getCurrentEpoch u.state ≤ horizon)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    ∑ k ∈ refKeys x.state, (effectiveWeight x.state k - (minWeight tail k).getD 0) ≤
      ∑ k ∈ refKeys x.state, (StakeFall.penalties (keyPosition x.state k) events +
        StakeFall.partials (keyPosition x.state k) events + StakeFall.windowTerm preset +
          openingDeficitAt x (keyPosition x.state k)) := by
  exact Finset.sum_le_sum fun k member => refKey_fall_le genesis history tail pq caps bands fits
    withdrawDelay twoSlots lookahead unique room inHorizon cover replayed member

/-! ## The rises of the held keys at the end -/

/-- With distinct keys, a key's first position is the one position that holds it. -/
theorem keyPosition_eq {fork : Fork} {s : BeaconState preset fork} (unique : PubkeysDistinct s)
    {j : Nat} {v : Validator} (found : s.validators.data[j]? = some v) :
    keyPosition s v.pubkey = j := by
  have listed : v ∈ s.validators.data.toList := by simpa using Array.mem_of_getElem? found
  obtain ⟨w, read, key⟩ := keyPosition_spec ⟨v, listed, rfl⟩
  have distinct : (s.validators.data.toList.map (·.pubkey)).Nodup := unique
  rw [← Array.getElem?_toList] at read found
  obtain ⟨insideF, readEq⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨insideJ, foundEq⟩ := List.getElem?_eq_some_iff.mp found
  have mappedF : (s.validators.data.toList.map (·.pubkey))[keyPosition s v.pubkey]'(by
      simpa using insideF) = v.pubkey := by simp [readEq, key]
  have mappedJ : (s.validators.data.toList.map (·.pubkey))[j]'(by simpa using insideJ) =
      v.pubkey := by simp [foundEq]
  exact (List.Nodup.getElem_inj_iff distinct).mp (mappedF.trans mappedJ.symm)

/-- A key that a state's cores hold is a key of its registry. -/
theorem present_of_held {fork : Fork} {s : BeaconState preset fork} {k : BLSPubkey}
    (held : k ∈ heldRefKeys s) :
    ∃ (j : Nat) (v : Validator), s.validators.data[j]? = some v ∧ v.pubkey = k := by
  classical
  have ofKeys : ∀ indices : List ValidatorIndex, k ∈ keysAt s indices →
      ∃ (j : Nat) (v : Validator), s.validators.data[j]? = some v ∧ v.pubkey = k :=
    fun indices member => by
    simp only [keysAt, List.mem_toFinset, List.mem_filterMap, Option.map_eq_some_iff] at member
    obtain ⟨index, -, v, found, key⟩ := member
    exact ⟨_, v, found, key⟩
  simp only [heldRefKeys, recentRefKeys, nextRefKeys, justificationKeys, Finset.mem_union,
    Finset.mem_filter] at held
  rcases held with ⟨(current | previous), -⟩ | ⟨next, -⟩
  · exact ofKeys _ current
  · exact ofKeys _ previous
  · exact ofKeys _ next

/-- A key that the end of a tail holds has a least held price. -/
theorem minWeight_isSome_of_held_end {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) {k : BLSPubkey} (held : k ∈ heldRefKeys y.state) :
    ∃ w, minWeight tail k = some w := by
  cases tail with
  | nil => exact ⟨effectiveWeight x.state k, by simp [minWeight, held]⟩
  | snoc pre step =>
    exact ⟨((minWeight pre k).map (min · (effectiveWeight y.state k))).getD
      (effectiveWeight y.state k), by simp only [minWeight, held, ite_true]⟩

/-- From PQ, a key held at the end `u` rises from its least held price by at most its charges.

Each is charged at its first position at `u`.

It pays its credits in the tail's replay, the window term and its opening surplus at `x`.

It also pays the rise of its cap over the tail, at most its effective balance at `u`. -/
theorem key_rise {g x u : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (unique : PubkeysDistinct x.state) {k : BLSPubkey} (held : k ∈ heldRefKeys u.state)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    effectiveWeight u.state k - (minWeight tail k).getD 0 ≤
      StakeFall.credits (keyPosition u.state k) events + StakeFall.windowTerm preset +
        openingSurplusAt x (keyPosition u.state k) +
          min (StakeFall.capAt u (keyPosition u.state k) -
            StakeFall.capAt x (keyPosition u.state k)) (effectiveAt u (keyPosition u.state k)) := by
  obtain ⟨w, least⟩ := minWeight_isSome_of_held_end tail held
  obtain ⟨m, pre, rest, split, heldM, price⟩ := minWeight_attained tail least
  obtain ⟨j, v, foundM, key⟩ := present_of_held heldM
  subst key
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have uniqueM :=
    (validatorKeys_prefix_and_distinct_of_chainSteps pre.chainSteps
      (.of_izar_le (Nat.le_trans (by decide) pq))).2 unique
  obtain ⟨keptU, distinctU⟩ :=
    validatorKeys_prefix_and_distinct_of_chainSteps rest.chainSteps
      (.of_izar_le (Nat.le_trans (by decide) pqM))
  obtain ⟨vu, foundU, keyU⟩ := validators_getElem?_of_validatorKeys_prefix keptU foundM
  have position : keyPosition u.state v.pubkey = j := by
    rw [← keyU]; exact keyPosition_eq (distinctU uniqueM) foundU
  rw [position, least, Option.getD_some]
  have atU := effectiveWeight_eq_effectiveAt_of_run pqM rest uniqueM foundM
  have atM :=
    effectiveWeight_eq_effectiveAt_of_run pqM (Run.nil : Run config checks m m) uniqueM foundM
  have insideM : j < m.state.validators.data.size := (Array.getElem?_eq_some_iff.mp foundM).1
  have rise := position_rise genesis history pre rest pq caps bands insideM cover
    (by rw [split]; exact replayed)
  rw [atU, ← price, atM]
  omega

/-- From PQ, any set of keys held at the end rises from their least held prices by their charges.

It applies to the recent voters at `u` and to its boundary keys.

Those are the rise sums of `coreBalanceDrift`. -/
theorem heldKeys_rise_le {g x u : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (unique : PubkeysDistinct x.state) (S : Finset BLSPubkey) (sub : S ⊆ heldRefKeys u.state)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    ∑ k ∈ S, (effectiveWeight u.state k - (minWeight tail k).getD 0) ≤
      ∑ k ∈ S, (StakeFall.credits (keyPosition u.state k) events + StakeFall.windowTerm preset +
        openingSurplusAt x (keyPosition u.state k) +
          min (StakeFall.capAt u (keyPosition u.state k) -
            StakeFall.capAt x (keyPosition u.state k)) (effectiveAt u (keyPosition u.state k))) :=
  Finset.sum_le_sum fun _ member =>
    key_rise genesis history tail pq caps bands unique (sub member) cover replayed

/-! ## The core balance law -/

/-- **The core balance law, observed form** (pq-orbit-swarm task 381).

On every prefix of a tail from PQ, the balance drift is at most the budget observed at `x`.

It also takes the balance charges the tail observes, at the weights of `coreBalanceDrift`. -/
theorem coreBalanceLaw :
    CoreBalanceLaw (preset := preset) (config := config) (checks := checks)
      coreBalanceBudget := by
  intro g x u shared tail high genesis caps ring bands delays withdrawDelay twoSlots horizon room
    inHorizon possessed keys upgraded within
  classical
  have pq : .pq ≤ x.fork := upgraded
  have unique := shared.pubkeysDistinct_of_keys genesis possessed keys
  obtain ⟨events, replayed, -⟩ := shared.balanceEvents_bounded tail genesis high
  have tailEv : tailEvents tail high = events := by
    simp [tailEvents, replayed, Except.toOption]
  have inH : getCurrentEpoch u.state ≤ horizon := UInt64.le_iff_toNat_le.mpr (by omega)
  have falls := refKeys_fall_le genesis shared tail pq caps bands delays withdrawDelay twoSlots
    ring.seedRoom unique room inH within replayed
  have recent := heldKeys_rise_le genesis shared tail pq caps bands unique (recentRefKeys u.state)
    (recentRefKeys_subset_heldRefKeys _) within replayed
  have boundary := heldKeys_rise_le genesis shared tail pq caps bands unique
    (recentRefKeys u.state \ refKeys u.state)
    (Finset.sdiff_subset.trans (recentRefKeys_subset_heldRefKeys _)) within replayed
  have filtered : ∑ k ∈ (refKeys x.state).filter (¬ SlashedAt u.state ·),
      (effectiveWeight x.state k - (minWeight tail k).getD 0) ≤
      ∑ k ∈ refKeys x.state, (effectiveWeight x.state k - (minWeight tail k).getD 0) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have fallSplit : ∑ k ∈ refKeys x.state, (StakeFall.penalties (keyPosition x.state k) events +
        StakeFall.partials (keyPosition x.state k) events + StakeFall.windowTerm preset +
          openingDeficitAt x (keyPosition x.state k)) =
      fallChargesAt x events + StakeFall.windowTerm preset * (refKeys x.state).card +
        openingDeficit x := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, fallChargesAt,
      openingDeficit]
    ring
  unfold coreBalanceDrift coreBalanceBudget balanceChargesAt riseChargesAt
  rw [tailEv]
  omega

end EthLib.Consensus.DirectSafety
