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

The registry keeps each position's key along a run from PQ.

Its keys stay distinct when those of the queued deposits at `x` count too. -/
theorem effectiveWeight_eq_effectiveAt_of_run {x s : ForkedBeaconState preset}
    (pq : .pq ≤ x.fork) (run : Run config checks x s) (unique : KeysDistinct pq x.state)
    {i : Nat} {v : Validator} (found : x.state.validators.data[i]? = some v) :
    effectiveWeight s.state v.pubkey = effectiveAt s i := by
  obtain ⟨kept, -⟩ :=
    validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps
      (.of_izar_le (Nat.le_trans (by decide) pq))
  obtain ⟨w, located, key⟩ := validators_getElem?_of_validatorKeys_prefix kept found
  rw [← key, effectiveWeight_of_member (unique.chainSteps run.chainSteps).registry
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

/-- From PQ, an unslashed key held at `m` cannot withdraw at the first state `R` of its epoch.

The run starts at genesis.

Its exit waits the withdrawal delay, of at least one epoch. -/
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
      have delayed := reach.exit_withdrawable_delay_all genesis fits i later found (exitEq ▸ wFar)
      exact UInt64.lt_iff_toNat_lt.mpr (by omega)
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

/-- In the epoch of the upgrade to Izar, a run from genesis reads the epoch before as empty.

The upgrade writes that attesting set empty, and no step of the epoch changes it. -/
theorem previousSet_of_upgradeEpoch {g a : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (run : Run config checks g a)
    (pq : .pq ≤ a.fork) (atFork : getCurrentEpoch a.state = config.IZAR_FORK_EPOCH)
    {attesters : AttestingSet preset}
    (read : getAttestingSet a.state pq (getCurrentEpoch a.state - 1) = .ok attesters) :
    attesters = .empty (getCurrentEpoch a.state - 1) := by
  induction run with
  | nil =>
    rw [genesis.phase0] at pq
    exact absurd pq (by decide)
  | @snoc middle last pre step ih =>
    by_cases late : .pq ≤ middle.fork
    · -- The step stays in the epoch, so it keeps every attesting set.
      have same : getCurrentEpoch last.state = getCurrentEpoch middle.state :=
        UInt64.le_antisymm
          (atFork ▸ pre.izarForkEpoch_le_of_genesis genesis late)
          step.chainStep.currentEpoch_le
      rw [(Run.nil.snoc step).setsKept_of_same_epoch same late pq, same] at read
      rw [same]
      exact ih late (same.symm.trans atFork) read
    · cases step with
      | block engine signed due computed => exact absurd pq late
      | slot computed =>
        obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp computed
        exact processUpgrades_previousSet upgraded (Nat.lt_of_not_le late) pq read

/-- From PQ, no late registration can take a validator whose key a later state `m` holds.

An unslashed holder of a derived key exits by the upgrade epoch.

A held key is active in the epoch of `m`, the next or the previous one.

In the upgrade epoch the previous attesting set is empty, so it holds no key. -/
theorem unclaimable_of_held {g x m : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `x` and on to `m`, and `x` is at Izar or later.
    (history : Run config checks g x) (seg : Run config checks x m) (pq : .pq ≤ x.fork)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The longest seed lookahead exceeds the least one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- No two validators of `m` have the same key.
    (unique : PubkeysDistinct m.state)
    -- The registrations of the run to `x` are held by the owners of their keys.
    (possessed : history.RegistrationsPossessed) {i : Nat}
    -- The validator at position `i` of `x` is `v`.
    {v vm : Validator} (found : x.state.validators.data[i]? = some v)
    -- At `m` it is `vm`, and a core that `m` holds has its key.
    (foundM : m.state.validators.data[i]? = some vm) (held : vm.pubkey ∈ heldRefKeys m.state) :
    -- No late registration can take the balance of `v`.
    Unclaimable v := by
  classical
  intro clean derived
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps seg.chainSteps)
  have sets := Run.attestingSetsWellFormed lookahead (history.append seg)
    (.of_lt (by rw [genesis.phase0]; decide) _)
  have reached := UInt64.le_iff_toNat_le.mp (UInt64.le_trans
    (history.izarForkEpoch_le_of_genesis genesis pq)
    (currentEpoch_le_of_chainSteps seg.chainSteps))
  -- The validator has exited by the upgrade epoch, so it is active at no later epoch.
  have gone : ∀ e, isActiveValidator vm e = true → e.toNat < config.IZAR_FORK_EPOCH.toNat := by
    intro e active
    refine Nat.lt_of_not_le fun late => ?_
    exact (history.derivedKeysExitedBy_of_genesis genesis possessed pq).unclaimable_of_active
      (seg.registryLifecycle_of_pq (Nat.le_trans (by decide) pq))
      (UInt64.le_iff_toNat_le.mpr late)
      (isActiveAt_eq_true_iff.mpr ⟨vm, foundM, active⟩) found clean derived
  have listed : vm ∈ m.state.validators.data.toList := by
    simpa using Array.mem_of_getElem? foundM
  simp only [heldRefKeys, recentRefKeys, nextRefKeys, justificationKeys, Finset.mem_union,
    Finset.mem_filter] at held
  rcases held with ⟨(current | previous), -⟩ | ⟨next, -⟩
  · have := gone _ (active_of_mem_keysAt_voters pqM sets.active unique listed current)
    omega
  · have early := gone _ (active_of_mem_keysAt_voters pqM sets.active unique listed previous)
    have before := getPreviousEpoch_toNat m.state
    -- So `m` is in the upgrade epoch, where the previous set is empty.
    have atFork : getCurrentEpoch m.state = config.IZAR_FORK_EPOCH :=
      UInt64.toNat_inj.mp (by omega)
    have same : getPreviousEpoch m.state = getCurrentEpoch m.state - 1 := by
      apply UInt64.toNat_inj.mp
      rw [before, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      rfl
    unfold justificationVoters at previous
    simp only [pqM, ↓reduceDIte] at previous
    split at previous
    · rename_i attesters read
      rw [same] at read
      have empty := previousSet_of_upgradeEpoch genesis (history.append seg) pqM atFork read
      rw [empty] at previous
      simp [keysAt, AttestingSet.empty] at previous
    · simp [keysAt] at previous
  · have := gone _ (active_of_mem_keysAt_voters pqM sets.active unique listed next)
    have succ := getCurrentEpoch_succ_lt_farFuture twoSlots m.state
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)] at this
    omega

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
        (w.slashed = true → getCurrentEpoch y.state < w.exitEpoch)))
    -- No late registration can take its balance.
    (underived : ∀ v, R.state.validators.data[i]? = some v → Unclaimable v) :
    effectiveAt R i ≤ effectiveAt y i + StakeFall.penalties i events +
      StakeFall.partials i events + StakeFall.windowTerm preset + d +
        StakeFall.openingSweepExcessAt R i := by
  have floor := StakeFall.run_floor_of_withdrawable genesis history seg .nil pq caps within inside
    unwithdrawn underived (Nat.le_refl _) cover replayed
  rw [StakeFall.charged_eq] at floor
  have matchedY := ((history.append seg).invariant genesis.invariant).balancesMatch
  have opening := StakeFall.opening_floor (s := R) (i := i)
    (show .izar ≤ R.fork from Nat.le_trans (by decide) pq) (d := preset.downwardBand + d)
    (by omega)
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
    --
    -- At `x` no late registration can take its balance.
    (entry : ∀ {R : ForkedBeaconState preset}, Run config checks x R → Run config checks R m →
      getCurrentEpoch R.state = getCurrentEpoch m.state →
      i < R.state.validators.data.size ∧ (∀ w, R.state.validators.data[i]? = some w →
        getCurrentEpoch R.state < w.withdrawableEpoch ∧
          (w.slashed = true → getCurrentEpoch R.state < w.exitEpoch)) ∧
        R.state.RegistryWithinLimit ∧
        ∀ v, x.state.validators.data[i]? = some v → Unclaimable v) :
    ∃ (R : ForkedBeaconState preset) (seg : Run config checks x R) (post : Run config checks R m)
      (events : List (BalanceEvent preset)),
      seg.append post = pre ∧ seg.balanceEvents high = .ok events ∧
        effectiveAt x i ≤ effectiveAt m i + StakeFall.penalties i events +
          StakeFall.partials i events + StakeFall.windowTerm preset + d +
        StakeFall.openingSweepExcessAt x i := by
  by_cases later : getCurrentEpoch x.state < getCurrentEpoch m.state
  · obtain ⟨m', R, first, ok, post, split, entered, epochR⟩ := pre.lastEpochEntry later
    obtain ⟨events, replayed, -⟩ := history.balanceEvents_bounded (first.snoc (.slot ok))
      genesis high
    have pqM : .pq ≤ m'.fork := Nat.le_trans pq (fork_le_of_chainSteps first.chainSteps)
    have atR := StakeFall.hysteresis_of_pq_boundary ok pqM bands entered
    obtain ⟨insideR, unwithdrawnR, withinR, underived⟩ := entry (first.snoc (.slot ok)) post epochR
    have fall := window_fall_charged_of_deficit genesis history (first.snoc (.slot ok)) pq caps
      atX atR withinR (by rw [epochR]; exact cover) replayed inside unwithdrawnR
      underived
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
    (unique : KeysDistinct pq x.state) {i : Nat} {v : Validator}
    (found : x.state.validators.data[i]? = some v) {w d : Nat}
    (least : minWeight tail v.pubkey = some w)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (atX : effectiveAt x i ≤ actualBalanceAt x i + preset.downwardBand + d)
    -- At the first state of the epoch of a state that holds the key, it cannot withdraw.
    --
    -- At `x` no late registration can take its balance.
    (entry : ∀ {R m : ForkedBeaconState preset}, Run config checks x R → Run config checks R m →
      Run config checks m u → getCurrentEpoch R.state = getCurrentEpoch m.state →
      v.pubkey ∈ heldRefKeys m.state →
      i < R.state.validators.data.size ∧ (∀ w, R.state.validators.data[i]? = some w →
        getCurrentEpoch R.state < w.withdrawableEpoch ∧
          (w.slashed = true → getCurrentEpoch R.state < w.exitEpoch)) ∧
        R.state.RegistryWithinLimit ∧
        ∀ v, x.state.validators.data[i]? = some v → Unclaimable v) :
    effectiveWeight x.state v.pubkey ≤ w + StakeFall.penalties i events +
      StakeFall.partials i events + StakeFall.windowTerm preset + d +
        StakeFall.openingSweepExcessAt x i := by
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

The registry stays within its limit up to `horizon` (`AnchorRegistryRoom`).

Every holder of a derived key had exited before the epoch of `x`.

So no late registration takes the balance of a held key (`unclaimable_of_held`). -/
theorem key_fall_of_run {g x u : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `x` and a tail from `x` to `u`, and `x` is at Izar or later.
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    -- The preset orders its caps, and the increment is positive and within the upward band.
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawal delays fit the upgrade.
    (fits : config.UpgradeDelayFits)
    -- The withdrawal delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The longest seed lookahead exceeds the least one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The keys of `x` and of its deposit queue are distinct.
    (unique : KeysDistinct pq x.state)
    -- The registrations of the run to `x` are held by the owners of their keys.
    (possessed : history.RegistrationsPossessed)
    {horizon : Epoch}
    -- The registry of `x` leaves room up to the horizon.
    (room : AnchorRegistryRoom preset x.state horizon)
    -- The current epoch of `u` is at most the horizon.
    (inHorizon : getCurrentEpoch u.state ≤ horizon) {i : Nat} {v : Validator}
    -- The validator at position `i` of `x` is `v`.
    (found : x.state.validators.data[i]? = some v) {w d : Nat}
    -- The least weight of the key of `v` where the tail holds it is `w`.
    (least : minWeight tail v.pubkey = some w)
    -- The current epoch of `u` is at most `high + 1`.
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    -- The tail replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- At `x` the effective balance at `i` exceeds the balance by at most the downward band and `d`.
    (atX : effectiveAt x i ≤ actualBalanceAt x i + preset.downwardBand + d) :
    -- The effective weight of the key at `x` is at most `w` plus the charges below.
    effectiveWeight x.state v.pubkey ≤ w + StakeFall.penalties i events +
      -- They are the penalties and partials at `i`, the window term, `d` and the sweep excess.
      StakeFall.partials i events + StakeFall.windowTerm preset + d +
        StakeFall.openingSweepExcessAt x i := by
  refine key_fall genesis history tail pq caps bands unique found least cover replayed atX
    fun {R m} first second rest same held => ?_
  have pqR : .pq ≤ R.fork := Nat.le_trans pq (fork_le_of_chainSteps first.chainSteps)
  -- The key stays at its position, and keys stay distinct.
  obtain ⟨kept, -⟩ := validatorKeys_prefix_and_distinct_of_chainSteps
    (first.append second).chainSteps (.of_izar_le (Nat.le_trans (by decide) pq))
  obtain ⟨vm, foundM, key⟩ := validators_getElem?_of_validatorKeys_prefix kept found
  have inside : i < x.state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have uniqueM := (unique.chainSteps (first.append second).chainSteps).registry
  refine ⟨Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps first.chainSteps),
    unwithdrawn_of_held genesis (history.append first) second pqR same fits withdrawDelay
      twoSlots lookahead uniqueM foundM (key ▸ held), ?_, fun w atR => ?_⟩
  swap
  · obtain rfl := Option.some.inj (atR.symm.trans found)
    exact unclaimable_of_held genesis history (first.append second) pq twoSlots lookahead uniqueM
      possessed atR foundM (key ▸ held)
  -- From PQ the fork stays, so the registry grows by at most the deposits of each epoch.
  have forkLe : R.fork ≤ x.fork := by
    have atR := pqR
    clear unique
    revert atR pq
    cases R.fork <;> cases x.fork <;> decide
  have size := (run_validators_size_le_of_gloas (Nat.le_trans (by decide) pq) first forkLe).2
  have reachU := currentEpoch_le_of_chainSteps (second.append rest).chainSteps
  have epochs := UInt64.le_iff_toNat_le.mp (UInt64.le_trans reachU inHorizon)
  have more : maxPendingDepositsPerEpoch preset *
      ((getCurrentEpoch R.state).toNat - (getCurrentEpoch x.state).toNat) ≤
      maxPendingDepositsPerEpoch preset *
        (horizon.toNat - (getCurrentEpoch x.state).toNat) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold AnchorRegistryRoom at room
  show R.state.validators.data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat
  omega

/-! ## The rise of a position from a state to a later one -/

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

A position absent at `x` starts with zero balance, so its credits cover its later balance. -/
theorem position_rise {g x m u : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x m) (rest : Run config checks m u)
    (pq : .pq ≤ x.fork) (_caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    {i : Nat} (insideM : i < m.state.validators.data.size)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events) :
    effectiveAt u i ≤ effectiveAt m i + StakeFall.credits i events + StakeFall.windowTerm preset +
      openingSurplusAt x i := by
  obtain ⟨first, one, -⟩ := history.balanceEvents_bounded pre genesis high
  obtain ⟨last, two, -⟩ := (history.append pre).balanceEvents_bounded rest genesis high
  have both := Apriori.Internal.balanceEvents_append pre rest high one two
  rw [replayed, Except.ok.injEq] at both
  subst events
  have rise := StakeFall.run_rise pre rest pq (history.invariant genesis.invariant).balancesMatch
    bands cover one two insideM
  unfold StakeFall.windowTerm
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

It also pays the window term and its opening deficit and sweep excess at `x`. -/
theorem refKey_fall_le {g x u : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `x` and a tail from `x` to `u`, and `x` is at Izar or later.
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    -- The preset orders its caps, and the increment is positive and within the upward band.
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawal delays fit the upgrade.
    (fits : config.UpgradeDelayFits)
    -- The withdrawal delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The longest seed lookahead exceeds the least one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The keys of `x` and of its deposit queue are distinct.
    (unique : KeysDistinct pq x.state)
    -- The registrations of the run to `x` are held by the owners of their keys.
    (possessed : history.RegistrationsPossessed)
    {horizon : Epoch}
    -- The registry of `x` leaves room up to the horizon.
    (room : AnchorRegistryRoom preset x.state horizon)
    -- The current epoch of `u` is at most the horizon.
    (inHorizon : getCurrentEpoch u.state ≤ horizon)
    -- The current epoch of `u` is at most `high + 1`.
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    -- The tail replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The key `k` is a reference key of `x`.
    {k : BLSPubkey} (member : k ∈ refKeys x.state) :
    -- The fall of `k` to its least held weight is at most the charges at its first position.
    effectiveWeight x.state k - (minWeight tail k).getD 0 ≤
      -- They are its penalties and partials, the window term, its deficit and its sweep excess.
      StakeFall.penalties (keyPosition x.state k) events +
        StakeFall.partials (keyPosition x.state k) events + StakeFall.windowTerm preset +
          openingDeficitAt x (keyPosition x.state k) +
          StakeFall.openingSweepExcessAt x (keyPosition x.state k) := by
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
    lookahead unique possessed room inHorizon found (key ▸ least) cover replayed
    (d := openingDeficitAt x (keyPosition x.state k)) (by unfold openingDeficitAt; omega)
  rw [key] at fall
  rw [least, Option.getD_some]
  omega

/-- From PQ, the reference keys of `x` fall to their least held prices by at most their charges.

Each key is charged at its first position.

It pays its penalties and partial withdrawals in the tail's replay.

It also pays the window term and its opening deficit and sweep excess at `x`. -/
theorem refKeys_fall_le {g x u : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `x` and a tail from `x` to `u`, and `x` is at Izar or later.
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    -- The preset orders its caps, and the increment is positive and within the upward band.
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawal delays fit the upgrade.
    (fits : config.UpgradeDelayFits)
    -- The withdrawal delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The longest seed lookahead exceeds the least one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The keys of `x` and of its deposit queue are distinct.
    (unique : KeysDistinct pq x.state)
    -- The registrations of the run to `x` are held by the owners of their keys.
    (possessed : history.RegistrationsPossessed)
    {horizon : Epoch}
    -- The registry of `x` leaves room up to the horizon.
    (room : AnchorRegistryRoom preset x.state horizon)
    -- The current epoch of `u` is at most the horizon.
    (inHorizon : getCurrentEpoch u.state ≤ horizon)
    -- The current epoch of `u` is at most `high + 1`.
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    -- The tail replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- The falls of the reference keys of `x` sum to at most the sum of their charges.
    ∑ k ∈ refKeys x.state, (effectiveWeight x.state k - (minWeight tail k).getD 0) ≤
      -- Each pays its penalties and partials, the window term, its deficit and its sweep excess.
      ∑ k ∈ refKeys x.state, (StakeFall.penalties (keyPosition x.state k) events +
        StakeFall.partials (keyPosition x.state k) events + StakeFall.windowTerm preset +
          openingDeficitAt x (keyPosition x.state k) +
          StakeFall.openingSweepExcessAt x (keyPosition x.state k)) := by
  exact Finset.sum_le_sum fun k member => refKey_fall_le genesis history tail pq caps bands fits
    withdrawDelay twoSlots lookahead unique possessed room inHorizon cover replayed member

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

The opening surplus already covers recovery after a threshold change. -/
theorem key_rise {g x u : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `x` and a tail from `x` to `u`, and `x` is at Izar or later.
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    -- The preset orders its caps, and the increment is positive and within the upward band.
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The keys of `x` and of its deposit queue are distinct, and a core held at `u` has `k`.
    (unique : KeysDistinct pq x.state) {k : BLSPubkey} (held : k ∈ heldRefKeys u.state)
    -- The current epoch of `u` is at most `high + 1`.
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    -- The tail replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- The rise of `k` from its least held weight is at most its charges at its position at `u`.
    effectiveWeight u.state k - (minWeight tail k).getD 0 ≤
      -- They are its credits, the window term and its opening surplus at `x`.
      StakeFall.credits (keyPosition u.state k) events + StakeFall.windowTerm preset +
        openingSurplusAt x (keyPosition u.state k) := by
  obtain ⟨w, least⟩ := minWeight_isSome_of_held_end tail held
  obtain ⟨m, pre, rest, split, heldM, price⟩ := minWeight_attained tail least
  obtain ⟨j, v, foundM, key⟩ := present_of_held heldM
  subst key
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have uniqueM := unique.chainSteps pre.chainSteps
  obtain ⟨keptU, -⟩ :=
    validatorKeys_prefix_and_distinct_of_chainSteps rest.chainSteps
      (.of_izar_le (Nat.le_trans (by decide) pqM))
  obtain ⟨vu, foundU, keyU⟩ := validators_getElem?_of_validatorKeys_prefix keptU foundM
  have position : keyPosition u.state v.pubkey = j := by
    rw [← keyU]; exact keyPosition_eq (uniqueM.chainSteps rest.chainSteps).registry foundU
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
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `x` and a tail from `x` to `u`, and `x` is at Izar or later.
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    -- The preset orders its caps, and the increment is positive and within the upward band.
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The keys of `x` and of its deposit queue are distinct, and the cores held at `u` hold `S`.
    (unique : KeysDistinct pq x.state) (S : Finset BLSPubkey) (sub : S ⊆ heldRefKeys u.state)
    -- The current epoch of `u` is at most `high + 1`.
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    -- The tail replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- The rises of the keys of `S` from their least held weights sum to at most their charges.
    ∑ k ∈ S, (effectiveWeight u.state k - (minWeight tail k).getD 0) ≤
      -- Each key pays its credits, the window term and its opening surplus at `x`.
      ∑ k ∈ S, (StakeFall.credits (keyPosition u.state k) events + StakeFall.windowTerm preset +
        openingSurplusAt x (keyPosition u.state k)) :=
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
  have unique := shared.keysDistinct_of_noLegacyKeyCollision genesis possessed.applied keys pq
  obtain ⟨events, replayed, -⟩ := shared.balanceEvents_bounded tail genesis high
  have tailEv : tailEvents tail high = events := by
    simp [tailEvents, replayed, Except.toOption]
  have inH : getCurrentEpoch u.state ≤ horizon := UInt64.le_iff_toNat_le.mpr (by omega)
  have falls := refKeys_fall_le genesis shared tail pq caps bands delays withdrawDelay twoSlots
    ring.seedRoom unique possessed room inH within replayed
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
          openingDeficitAt x (keyPosition x.state k) +
          StakeFall.openingSweepExcessAt x (keyPosition x.state k)) =
      fallChargesAt x events + StakeFall.windowTerm preset * (refKeys x.state).card +
        openingDeficit x + openingSweepExcess x := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, fallChargesAt,
      openingDeficit, openingSweepExcess]
    ring
  unfold coreBalanceDrift coreBalanceBudget balanceChargesAt riseChargesAt
  simp only [show .izar ≤ x.fork from Nat.le_trans (by decide) pq, ↓reduceIte, Nat.add_zero]
  rw [tailEv]
  omega

end EthLib.Consensus.DirectSafety
