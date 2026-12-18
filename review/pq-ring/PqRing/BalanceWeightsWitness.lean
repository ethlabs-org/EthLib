import PqRing.EnterCoreControl
import PqRing.BalanceWeightsControl
import EthLib.Consensus.Transition.StateTransition

/-!
# The balance charge weights on one real crossing (pq-orbit-swarm task 466)

Witness: positive fall and credit charges on one real crossing; effective balances unchanged.

`state` is `EpochCrossingControl`'s minimal PQ state at slot 87, with three changes.

The set of epoch 9 is `{0, 1, 2}`.

Position 0 has no flags for epoch 9, and position 2 has no head flag.

The set of epoch 10 holds all eight, and the set of epoch 11 omits position 2.

So the boundary's replay charges position 0 a penalty and credits positions 1 and 2 unequally.

On this tail no effective balance moves, so the witness is of charges, not of movement.

The state is constructed and consistent in shape only; it is not reached from genesis.

At the end `u`, key 1 is in the current core and key 2 is a boundary key.

- `check`: one Boolean that runs the slot and its balance replay and reads the facts.
- `WeightsWitnessed`: the tail, with `2 · fall(a) + credit(b) + 3 · credit(c) + 10 · windowTerm`.
- `witness_of_check`: `WeightsWitnessed` from `check = true`.

`KernelControls.BalanceWeightsWitnessControl` proves `check = true` in the kernel.
-/

namespace EthLib.Consensus.BalanceWeightsWitness

open Base Uint64 Cryptography.Bls DirectSafety BalanceWeightsControl

/-- The minimal PQ state at slot 87, the last slot of epoch 10, with eight validators. -/
def state : BeaconState Preset.minimal .pq := { Ring.EnterCoreControl.s0 with
  slot := 87
  validators := .ofData ((List.range 8).map fun i =>
      Ring.EnterCoreControl.validatorWith (i + 1).toUInt8 2048000000000).toArray
    (fun h => absurd h (by decide))
  balances := ⟨Array.replicate 8 2048000000000, fun h => absurd h (by decide)⟩
  -- Position 0 has no flags for epoch 9, position 2 only source and target, the others all three.
  previousEpochParticipation := fun _ =>
    ⟨#[0, 7, 3, 7, 7, 7, 7, 7], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨Array.replicate 8 0, fun h => absurd h (by decide)⟩
  inactivityScores := fun _ => ⟨Array.replicate 8 0, fun h => absurd h (by decide)⟩
  validatorPqRegistrations := fun _ => ⟨((List.range 8).map fun i =>
    (⟨i.toUInt64, Vector.replicate _ (i + 1).toUInt8, i.toUInt64, 0, 0⟩ :
      ValidatorPQRegistration)).toArray⟩
  -- The ring holds epoch 9 in slot 0, epoch 10 in slot 1 and epoch 11 in slot 2.
  attestingSets := fun _ => #v[⟨9, ⟨#[0, 1, 2], by decide⟩, ⟨#[], by decide⟩, 0⟩,
    ⟨10, ⟨#[0, 1, 2, 3, 4, 5, 6, 7], by decide⟩, ⟨#[], by decide⟩, 0⟩,
    ⟨11, ⟨#[0, 1, 3, 4, 5, 6, 7], by decide⟩, ⟨#[], by decide⟩, 0⟩] }

/-- The start of the tail. -/
def x : ForkedBeaconState Preset.minimal := ⟨.pq, state⟩

/-- The key of position `i`. -/
def key (i : Nat) : BLSPubkey := ⟨Vector.replicate 48 (i + 1).toUInt8⟩

/-- The keys of the eight positions. -/
def keys : List BLSPubkey := [key 0, key 1, key 2, key 3, key 4, key 5, key 6, key 7]

/-- The bytes of each key of a registry, as lists.

The kernel compares lists of bytes cheaply, and arrays of bytes at a cost of gigabytes. -/
def pubkeyBytes {fork : Fork} (s : BeaconState Preset.minimal fork) : List (List UInt8) :=
  s.validators.data.toList.map (·.pubkey.bytes.toList)

/-- The bytes of `keys`, as lists. -/
def keyBytes : List (List UInt8) := (List.range 8).map fun i => List.replicate 48 (i + 1).toUInt8

/-- The facts read at `x`: its voters, keys, no slashing and no opening surplus. -/
def startFacts : Bool :=
  getCurrentEpoch state == 10 &&
  justificationVoters state (getCurrentEpoch state) == [0, 1, 2, 3, 4, 5, 6, 7] &&
  pubkeyBytes state == keyBytes &&
  state.validators.data.toList.all (fun v => !v.slashed) &&
  (List.range 8).all fun i => openingSurplusAt x i == 0

/-- The facts read at the end `u` and on the replay's events `ev`. -/
def endFacts (u : ForkedBeaconState Preset.minimal) (ev : List (BalanceEvent Preset.minimal)) :
    Bool :=
  justificationVoters u.state (getCurrentEpoch u.state) == [0, 1, 3, 4, 5, 6, 7] &&
  justificationVoters u.state (getPreviousEpoch u.state) == [0, 1, 2, 3, 4, 5, 6, 7] &&
  pubkeyBytes u.state == keyBytes &&
  u.state.validators.data.toList.all (fun v => !v.slashed) &&
  StakeFall.penalties 0 ev == 20744032 &&
  StakeFall.credits 1 ev == 16359114 && StakeFall.credits 2 ev == 13829354 &&
  (List.range 8).all fun i =>
    (i == 0 || StakeFall.penalties i ev == 0) && StakeFall.partials i ev == 0 &&
    (i == 1 || i == 2 || StakeFall.credits i ev == 0) &&
    StakeFall.capAt u i - StakeFall.capAt x i == 0 && effectiveAt u i == effectiveAt x i

/-- `f` of the value when `e` succeeds, and `false` when it fails. -/
def okAnd {α : Type} (e : Except TransitionError α) (f : α → Bool) : Bool :=
  match e with
  | .ok a => f a
  | .error _ => false

/-- When `okAnd e f` holds, `e` succeeds with a value that `f` accepts. -/
theorem okAnd_true {α : Type} {e : Except TransitionError α} {f : α → Bool}
    (h : okAnd e f = true) : ∃ a, e = .ok a ∧ f a = true := by
  cases e with
  | ok a => exact ⟨a, rfl, h⟩
  | error _ => cases h

/-- The slot from `state` to slot 88, its balance replay and the facts, in one evaluation. -/
def check : Bool :=
  okAnd (processSlot state) fun cached =>
  okAnd (epochIfLast Config.minimal .acceptAll 88 cached) fun ep =>
  okAnd (epochBalanceReplay (config := Config.minimal) (checks := .acceptAll) cached) fun replay =>
  okAnd (processUpgrades Config.minimal .acceptAll ⟨.pq, { ep with slot := 88 }⟩) fun u =>
  okAnd (upgradeBalanceReplay (config := Config.minimal) (checks := .acceptAll)
    ⟨.pq, { ep with slot := 88 }⟩) fun crossings =>
  endFacts u (replay.2 ++ crossings)

/-- The facts at `x` hold. -/
theorem startFacts_true : startFacts = true := by decide +kernel

/-- From `check = true`, the slot is a step of a run, and its replayed events meet `endFacts`. -/
theorem step_of_check (h : check = true) :
    ∃ (u : ForkedBeaconState Preset.minimal)
      (ok : advanceSlotAcross Config.minimal .acceptAll x = .ok u)
      (ev : List (BalanceEvent Preset.minimal)),
      (Step.slot ok).balanceEvents = .ok ev ∧ endFacts u ev = true := by
  obtain ⟨cached, cachedOk, h⟩ := okAnd_true h
  obtain ⟨ep, epOk, h⟩ := okAnd_true h
  obtain ⟨replay, replayOk, h⟩ := okAnd_true h
  obtain ⟨u, upgraded, h⟩ := okAnd_true h
  obtain ⟨crossings, crossed, h⟩ := okAnd_true h
  -- The slot reaches 88, the first slot of epoch 11.
  have nextOk : liftAccessor (liftArith (Uint64.addChecked x.state.slot 1)) =
      (Except.ok 88 : Except TransitionError Slot) := rfl
  -- Rewrites only: `simp` would try to reduce the slot's stages.
  have advanced : advanceSlot Config.minimal .acceptAll x.state = .ok { ep with slot := 88 } := by
    change (liftAccessor (liftArith (Uint64.addChecked x.state.slot 1)) >>= fun next =>
      processSlot state >>= fun cached =>
      epochIfLast Config.minimal .acceptAll next cached >>= fun ep =>
      (pure { ep with slot := next } : Except TransitionError _)) = _
    rw [nextOk, ok_bind, cachedOk, ok_bind, epOk, ok_bind]
    rfl
  have ok : advanceSlotAcross Config.minimal .acceptAll x = .ok u := by
    change (advanceSlot Config.minimal .acceptAll x.state >>= fun next =>
      processUpgrades Config.minimal .acceptAll ⟨.pq, next⟩) = _
    rw [advanced, ok_bind]
    exact upgraded
  refine ⟨u, ok, _, Step.balanceEvents_epoch_slot ok cachedOk nextOk (by decide)
    (show _ = Except.ok (replay.1, replay.2) from replayOk) advanced crossed, h⟩

/-- Two keys of positions below 8 are equal only at the same position. -/
theorem key_eq_iff {i j : Nat} (hi : i < 8) (hj : j < 8) : key i = key j ↔ i = j := by
  constructor
  · intro same
    have byte := congrArg (fun k : BLSPubkey => k.bytes[0]) same
    simp only [key, Vector.getElem_replicate] at byte
    revert byte
    interval_cases i <;> interval_cases j <;> decide
  · rintro rfl
    rfl

/-- A registry whose key bytes are `keyBytes` has the keys `keys`. -/
theorem keys_of_bytes {fork : Fork} {s : BeaconState Preset.minimal fork}
    (named : pubkeyBytes s = keyBytes) : s.validators.data.toList.map (·.pubkey) = keys := by
  have bytes : keys.map (·.bytes.toList) = keyBytes := by
    simp [keys, keyBytes, key, List.range_succ]
  have injective : Function.Injective fun k : BLSPubkey => k.bytes.toList := by
    intro a b same
    cases a; cases b
    exact congrArg BLSPubkey.mk (Vector.toList_inj.mp same)
  apply (List.map_injective_iff.mpr injective)
  rw [List.map_map, bytes]
  exact named

/-- In a registry whose keys are `keys`, the key of position `i` is first at `i`. -/
theorem keyPosition_key {fork : Fork} {s : BeaconState Preset.minimal fork}
    (named : s.validators.data.toList.map (·.pubkey) = keys) {i : Nat} (below : i < 8) :
    keyPosition s (key i) = i := by
  have mapped : keyPosition s (key i) = (s.validators.data.toList.map (·.pubkey)).findIdx
      (· == key i) := by
    unfold keyPosition
    rw [List.findIdx_map]
    rfl
  rw [mapped, named]
  interval_cases i <;>
    simp [keys, List.findIdx_cons, key_eq_iff, beq_iff_eq]

/-- A key read through a registry whose keys are `keys`: the keys of the listed positions. -/
theorem keysAt_eq {fork : Fork} {s : BeaconState Preset.minimal fork}
    (named : s.validators.data.toList.map (·.pubkey) = keys) (L : List ValidatorIndex)
    (inside : ∀ i ∈ L, i.toNat < 8) : keysAt s L = (L.map fun i => key i.toNat).toFinset := by
  have read : ∀ n < 8, (s.validators.data[n]?).map (·.pubkey) = some (key n) := by
    intro n below
    have := congrArg (·[n]?) named
    simp only [List.getElem?_map, Array.getElem?_toList] at this
    rw [this]
    interval_cases n <;> rfl
  ext k
  unfold keysAt
  simp only [List.mem_toFinset, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨i, member, found⟩
    rw [read _ (inside i member)] at found
    exact ⟨i, member, Option.some_inj.mp found⟩
  · rintro ⟨i, member, rfl⟩
    exact ⟨i, member, read _ (inside i member)⟩

/-- No key is slashed at a state whose validators are all unslashed. -/
theorem not_slashed {fork : Fork} {s : BeaconState Preset.minimal fork}
    (clean : ∀ v ∈ s.validators.data.toList, v.slashed = false) (k : BLSPubkey) :
    ¬ SlashedAt s k := by
  rintro ⟨v, member, -, slashed⟩
  rw [clean v member] at slashed
  cases slashed

/-- The fall charge of a key on the events `ev`: its penalties and partials, at its place at `x`. -/
def fallOf (ev : List (BalanceEvent Preset.minimal)) (k : BLSPubkey) : Nat :=
  StakeFall.penalties (keyPosition x.state k) ev + StakeFall.partials (keyPosition x.state k) ev

/-- The credit charge of a key on the events `ev`, at its position at the end `u`. -/
def creditOf (u : ForkedBeaconState Preset.minimal) (ev : List (BalanceEvent Preset.minimal))
    (k : BLSPubkey) : Nat :=
  StakeFall.credits (keyPosition u.state k) ev

/-- Witness: positive fall and credit charges on one real crossing; effective balances unchanged.

There is a one-slot tail from `x` across the boundary of epoch 10.

On it key 0 has a fall charge, key 1 a credit in the core at the end, and key 2 a boundary credit.

The charges enter `balanceChargesAt` at 2, 1 and 3, with the window term of each recent voter. -/
def WeightsWitnessed : Prop :=
  ∃ (u : ForkedBeaconState Preset.minimal) (tail : Run Config.minimal .acceptAll x u),
    -- Three distinct keys, with their roles at the start and at the end.
    key 0 ≠ key 1 ∧ key 0 ≠ key 2 ∧ key 1 ≠ key 2 ∧
    key 0 ∈ refKeys x.state ∧ ¬ SlashedAt u.state (key 0) ∧ key 1 ∈ refKeys u.state ∧
    key 2 ∈ recentRefKeys u.state ∧ key 2 ∉ refKeys u.state ∧
    -- The charges the replay records: a penalty to key 0, credits to keys 1 and 2.
    fallOf (tailEvents tail 10) (key 0) = 20744032 ∧
    creditOf u (tailEvents tail 10) (key 1) = 16359114 ∧
    creditOf u (tailEvents tail 10) (key 2) = 13829354 ∧
    -- The weights: 2 for the fall charge, 1 for the core credit, 3 for the boundary credit.
    balanceChargesAt tail 10 = 2 * fallOf (tailEvents tail 10) (key 0) +
      creditOf u (tailEvents tail 10) (key 1) + 3 * creditOf u (tailEvents tail 10) (key 2) +
        10 * StakeFall.windowTerm Preset.minimal ∧
    -- The other terms: eight recent voters and one more boundary weight of 2 give 10 windows.
    refKeys x.state = keys.toFinset ∧ recentRefKeys u.state = keys.toFinset ∧
    refKeys u.state = [key 0, key 1, key 3, key 4, key 5, key 6, key 7].toFinset ∧
    (∀ i < 8, i ≠ 0 → fallOf (tailEvents tail 10) (key i) = 0) ∧
    (∀ i < 8, i ≠ 1 → i ≠ 2 → creditOf u (tailEvents tail 10) (key i) = 0) ∧
    (∀ i < 8, openingSurplusAt x i = 0 ∧ StakeFall.capAt u i - StakeFall.capAt x i = 0) ∧
    -- No effective balance moves.
    ∀ i < 8, effectiveAt u i = effectiveAt x i

/-- From `check = true`, `WeightsWitnessed`. -/
theorem witness_of_check (h : check = true) : WeightsWitnessed := by
  unfold WeightsWitnessed
  classical
  obtain ⟨u, ok, ev, evOk, hEnd⟩ := step_of_check h
  have hStart := startFacts_true
  simp only [startFacts, endFacts, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_true, and_assoc]
    at hStart hEnd
  obtain ⟨epochX, votersX, bytesX, cleanX, surplusX⟩ := hStart
  obtain ⟨votersU, previousU, bytesU, cleanU, pen0, cred1, cred2, perU⟩ := hEnd
  have keysX := keys_of_bytes bytesX
  have keysU := keys_of_bytes bytesU
  let tail : Run Config.minimal .acceptAll x u := Run.nil.snoc (Step.slot ok)
  -- The tail's events are the slot's, since `x` is in epoch 10.
  have tailEv : tailEvents tail 10 = ev := by
    have within : (getCurrentEpoch x.state).toNat ≤ 10 + 1 := by
      change (getCurrentEpoch state).toNat ≤ 10 + 1
      rw [epochX]
      decide
    -- Rewrites only: `simp` would unfold the slot's replay before reading `evOk`.
    have replayed : Run.balanceEvents 10 tail = .ok ([] ++ ev) := by
      rw [Run.balanceEvents.eq_2, Run.balanceEvents.eq_1, evOk]
      simp only [within, ite_true, pure, Except.pure, bind, Except.bind]
    show ((Run.balanceEvents 10 tail).toOption).getD [] = ev
    rw [replayed]
    rfl
  refine ⟨u, tail, ?_⟩
  rw [tailEv]
  -- The positions, read at `x` and at `u`.
  have posX : ∀ i < 8, keyPosition x.state (key i) = i := fun _ below => keyPosition_key keysX below
  have posU : ∀ i < 8, keyPosition u.state (key i) = i := fun _ below => keyPosition_key keysU below
  have eight : ([0, 1, 2, 3, 4, 5, 6, 7] : List ValidatorIndex).map (fun i => key i.toNat) =
      keys := by simp [keys]
  have seven : ([0, 1, 3, 4, 5, 6, 7] : List ValidatorIndex).map (fun i => key i.toNat) =
      [key 0, key 1, key 3, key 4, key 5, key 6, key 7] := by simp
  have below8 : ∀ i ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List ValidatorIndex), i.toNat < 8 := by simp
  have below7 : ∀ i ∈ ([0, 1, 3, 4, 5, 6, 7] : List ValidatorIndex), i.toNat < 8 := by simp
  -- The core of epoch 10 at `x`, and the cores of epochs 10 and 11 at `u`.
  have refX : refKeys x.state = keys.toFinset := by
    change refKeys state = _
    unfold refKeys justificationKeys
    rw [votersX, keysAt_eq keysX _ below8, eight,
      Finset.filter_true_of_mem (fun k _ => not_slashed cleanX k)]
  have refU : refKeys u.state = [key 0, key 1, key 3, key 4, key 5, key 6, key 7].toFinset := by
    unfold refKeys justificationKeys
    rw [votersU, keysAt_eq keysU _ below7, seven,
      Finset.filter_true_of_mem (fun k _ => not_slashed cleanU k)]
  have recentU : recentRefKeys u.state = keys.toFinset := by
    unfold recentRefKeys justificationKeys
    rw [votersU, previousU, keysAt_eq keysU _ below7, keysAt_eq keysU _ below8, seven, eight,
      Finset.filter_true_of_mem (fun k _ => not_slashed cleanU k)]
    ext k
    simp only [Finset.mem_union, List.mem_toFinset, keys, List.mem_cons, List.not_mem_nil,
      or_false]
    refine ⟨fun member => member.elim (fun core => ?_) id, Or.inr⟩
    rcases core with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  -- Each key's rise charge is its credits and the window term.
  have rise : ∀ i < 8,
      riseOf x u ev (key i) = StakeFall.credits i ev + StakeFall.windowTerm Preset.minimal := by
    intro i below
    obtain ⟨-, -, -, cap, -⟩ := perU i below
    unfold riseOf riseChargesAt
    rw [Finset.sum_singleton, posU i below, surplusX i below, cap, Nat.zero_min, Nat.add_zero]
  -- Only key 0 has a fall charge, and only keys 1 and 2 have credits.
  have fall : ∀ i < 8, fallOf ev (key i) = if i = 0 then 20744032 else 0 := by
    intro i below
    obtain ⟨pen, part, -⟩ := perU i below
    unfold fallOf
    rw [posX i below, part, Nat.add_zero]
    split
    · obtain rfl := ‹i = 0›
      exact pen0
    · exact pen.resolve_left ‹_›
  have credit : ∀ i < 8, creditOf u ev (key i) =
      if i = 1 then 16359114 else if i = 2 then 13829354 else 0 := by
    intro i below
    obtain ⟨-, -, cred, -⟩ := perU i below
    unfold creditOf
    rw [posU i below]
    split
    · obtain rfl := ‹i = 1›
      exact cred1
    split
    · obtain rfl := ‹i = 2›
      exact cred2
    · exact cred.resolve_left (by omega)
  have nodup : keys.Nodup := by simp [keys, key_eq_iff]
  refine ⟨by simp [key_eq_iff], by simp [key_eq_iff], by simp [key_eq_iff], ?_,
    not_slashed cleanU _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, refX, recentU, refU, ?_, ?_, ?_, ?_⟩
  · rw [refX, List.mem_toFinset]; simp [keys]
  · rw [refU, List.mem_toFinset]; simp
  · rw [recentU, List.mem_toFinset]; simp [keys]
  · rw [refU, List.mem_toFinset]; simp [key_eq_iff]
  · rw [fall 0 (by decide)]; rfl
  · rw [credit 1 (by decide)]; rfl
  · rw [credit 2 (by decide)]; rfl
  · -- The identity, from the weights on every tail.
    have fallAt : ∀ i < 8, StakeFall.penalties (keyPosition x.state (key i)) ev +
        StakeFall.partials (keyPosition x.state (key i)) ev = if i = 0 then 20744032 else 0 :=
      fall
    have creditAt : ∀ i < 8,
        StakeFall.credits i ev = if i = 1 then 16359114 else if i = 2 then 13829354 else 0 :=
      fun i below => by
        have := credit i below
        unfold creditOf at this
        rwa [posU i below] at this
    rw [weighted, tailEv, recentU, List.sum_toFinset _ nodup]
    unfold fallChargesAt
    rw [refX, List.sum_toFinset _ nodup, refU, fall 0 (by decide), credit 1 (by decide),
      credit 2 (by decide)]
    simp only [keys, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.mem_toFinset,
      List.mem_cons, List.not_mem_nil, or_false, fallAt _ (by decide : (0 : Nat) < 8),
      fallAt _ (by decide : (1 : Nat) < 8), fallAt _ (by decide : (2 : Nat) < 8),
      fallAt _ (by decide : (3 : Nat) < 8), fallAt _ (by decide : (4 : Nat) < 8),
      fallAt _ (by decide : (5 : Nat) < 8), fallAt _ (by decide : (6 : Nat) < 8),
      fallAt _ (by decide : (7 : Nat) < 8), rise _ (by decide : (0 : Nat) < 8),
      rise _ (by decide : (1 : Nat) < 8), rise _ (by decide : (2 : Nat) < 8),
      rise _ (by decide : (3 : Nat) < 8), rise _ (by decide : (4 : Nat) < 8),
      rise _ (by decide : (5 : Nat) < 8), rise _ (by decide : (6 : Nat) < 8),
      rise _ (by decide : (7 : Nat) < 8), creditAt _ (by decide : (0 : Nat) < 8),
      creditAt _ (by decide : (1 : Nat) < 8), creditAt _ (by decide : (2 : Nat) < 8),
      creditAt _ (by decide : (3 : Nat) < 8), creditAt _ (by decide : (4 : Nat) < 8),
      creditAt _ (by decide : (5 : Nat) < 8), creditAt _ (by decide : (6 : Nat) < 8),
      creditAt _ (by decide : (7 : Nat) < 8)]
    simp [key_eq_iff]
    omega
  · intro i below other
    rw [fall i below]
    simp [other]
  · intro i below one two
    rw [credit i below]
    simp [one, two]
  · exact fun i below => ⟨surplusX i below, (perU i below).2.2.2.1⟩
  · exact fun i below => (perU i below).2.2.2.2

end EthLib.Consensus.BalanceWeightsWitness
