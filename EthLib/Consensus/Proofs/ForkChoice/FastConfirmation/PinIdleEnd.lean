module

public import EthLib.Consensus.Proofs.StakeFall.Attribution
public import EthLib.Consensus.Proofs.Transition.EffectiveFall
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.Proofs.Transition.RingHolds
public import EthLib.Consensus.Proofs.Transition.EffectiveRise
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift
import EthLib.Consensus.Proofs.Transition.IneligibleRewardsPq
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointEnds

/-!
# An idle key does not fall at an epoch end past depth 4

This is a piece of the zero-cost repair of the deep end bounds (pq-orbit-swarm task 350).

A key that was not active at the previous epoch earns and pays nothing at the end.

From the epoch's first state its balance falls only by what the epoch's passes charge it.

With no such charge, it stays within its downward band, so its effective balance does not fall.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 StakeFall DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

-- `run_floor` keeps the balance at `z` above the start's floor, less the epoch's charge.
--
-- The band at the epoch's first state puts the effective balance within the downward band of it.
/-- **From PQ, an idle key with no charge in the epoch does not fall at its end.**

The epoch runs from its first state `R`, within the bands, to its last state `z`.

The key is unslashed, exits after the epoch, and was not active at the previous epoch.

The epoch's recorded passes charge it nothing.

Then its effective balance after the end is at least its effective balance at `z`. -/
theorem effectiveAt_le_at_crossing_of_idle_uncharged {g R z z' : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g R)
    (pre : Run config checks R z) (pq : .pq ≤ R.fork) (caps : CapOrder preset)
    (hysteresis : Hysteresis R.state)
    (same : getCurrentEpoch z.state = getCurrentEpoch R.state)
    (ok : advanceSlotAcross config checks z = .ok z') (within : z.state.RegistryWithinLimit)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {v : ValidatorIndex} {old : Validator} (found : z.state.validators.data[v.toNat]? = some old)
    (exits : getCurrentEpoch z.state < old.exitEpoch) (unslashed : old.slashed = false)
    (capped : old.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset z.fork old)
    (idle : isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false)
    (cappedR : effectiveAt R v.toNat ≤ capAt R v.toNat)
    {events : List (BalanceEvent preset)}
    (replayed : pre.balanceEvents (getCurrentEpoch R.state).toNat = .ok events)
    (uncharged : charged v.toNat events = 0) :
    effectiveAt z v.toNat ≤ effectiveAt z' v.toNat := by
  have pqZ : .pq ≤ z.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have keptEff := PinBranchDrift.effectiveAt_of_same_epoch pre pq same v.toNat
  -- The key is in `R`'s registry: the epoch keeps the registry's size.
  have insideZ := (Array.getElem?_eq_some_iff.mp found).1
  have sizeEq := PinBranchDrift.size_of_same_epoch pre pq same
  have insideR : v.toNat < R.state.validators.data.size := by omega
  -- The floor over the epoch, with no charge.
  have floor := run_floor genesis history pre .nil pq caps within insideR
    (fun w read => by
      rw [found, Option.some.injEq] at read
      subst read
      exact exits)
    cappedR (high := (getCurrentEpoch R.state).toNat) (by rw [same]; omega) replayed
  rw [uncharged, Nat.add_zero] at floor
  -- The band at `R`.
  have reachR := history.invariant genesis.invariant
  obtain ⟨vR, foundR⟩ : ∃ w, R.state.validators.data[v.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem insideR⟩
  obtain ⟨bR, ownedR⟩ : ∃ b, R.state.balances.data[v.toNat]? = some b := by
    refine ⟨_, Array.getElem?_eq_getElem ?_⟩
    have matched := reachR.balancesMatch
    unfold BalancesMatch at matched
    omega
  have band := hysteresis.down v.toNat vR bR foundR ownedR
  have effR : effectiveAt R v.toNat = vR.effectiveBalance.toNat := by simp [effectiveAt, foundR]
  have balR : actualBalanceAt R v.toNat = bR.toNat := by simp [actualBalanceAt, ownedR]
  have effZ : effectiveAt z v.toNat = old.effectiveBalance.toNat := by simp [effectiveAt, found]
  -- So the effective balance at `z` is within the band of the balance there.
  have within' : old.effectiveBalance.toNat ≤ actualBalanceAt z v.toNat + preset.downwardBand := by
    have := Nat.min_le_left (actualBalanceAt R v.toNat) (effectiveAt R v.toNat)
    rcases Nat.le_total (actualBalanceAt R v.toNat) (effectiveAt R v.toNat) with le | le
    · rw [Nat.min_eq_left le] at floor
      omega
    · rw [Nat.min_eq_right le] at floor
      omega
  have fall := effective_le_at_crossing_of_idle genesis (history.append pre) ok pqZ within next
    bands withdrawDelay delays lookahead found exits unslashed capped idle
  simp only [within', ↓reduceIte, Nat.add_zero] at fall
  rw [effZ]
  exact fall

/-- **From PQ, an idle key falls at its epoch's end by at most what the epoch charged, and bands.**

It is `effectiveAt_le_at_crossing_of_idle_uncharged` without the premise that nothing is charged.

With no charge it does not fall.

With a charge `c` it falls by at most `c`, the downward band and one increment.

The deep end bounds read the charge as the key's due at that end (pq-orbit-swarm task 350). -/
theorem effectiveAt_le_at_crossing_of_idle {g R z z' : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g R)
    (pre : Run config checks R z) (pq : .pq ≤ R.fork) (caps : CapOrder preset)
    (hysteresis : Hysteresis R.state)
    (same : getCurrentEpoch z.state = getCurrentEpoch R.state)
    (ok : advanceSlotAcross config checks z = .ok z') (within : z.state.RegistryWithinLimit)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {v : ValidatorIndex} {old : Validator} (found : z.state.validators.data[v.toNat]? = some old)
    (exits : getCurrentEpoch z.state < old.exitEpoch) (unslashed : old.slashed = false)
    (capped : old.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset z.fork old)
    (idle : isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false)
    (cappedR : effectiveAt R v.toNat ≤ capAt R v.toNat)
    {events : List (BalanceEvent preset)}
    (replayed : pre.balanceEvents (getCurrentEpoch R.state).toNat = .ok events) :
    effectiveAt z v.toNat ≤ effectiveAt z' v.toNat +
      (if charged v.toNat events = 0 then 0 else
        charged v.toNat events + preset.downwardBand +
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
  by_cases zero : charged v.toNat events = 0
  · simp only [zero, ↓reduceIte, Nat.add_zero]
    exact effectiveAt_le_at_crossing_of_idle_uncharged genesis history pre pq caps hysteresis same
      ok within next bands withdrawDelay delays lookahead found exits unslashed capped idle cappedR
      replayed zero
  simp only [zero, ↓reduceIte]
  have pqZ : .pq ≤ z.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have keptEff := PinBranchDrift.effectiveAt_of_same_epoch pre pq same v.toNat
  have insideZ := (Array.getElem?_eq_some_iff.mp found).1
  have sizeEq := PinBranchDrift.size_of_same_epoch pre pq same
  have insideR : v.toNat < R.state.validators.data.size := by omega
  have floor := run_floor genesis history pre .nil pq caps within insideR
    (fun w read => by
      rw [found, Option.some.injEq] at read
      subst read
      exact exits)
    cappedR (high := (getCurrentEpoch R.state).toNat) (by rw [same]; omega) replayed
  have reachR := history.invariant genesis.invariant
  obtain ⟨vR, foundR⟩ : ∃ w, R.state.validators.data[v.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem insideR⟩
  obtain ⟨bR, ownedR⟩ : ∃ b, R.state.balances.data[v.toNat]? = some b := by
    refine ⟨_, Array.getElem?_eq_getElem ?_⟩
    have matched := reachR.balancesMatch
    unfold BalancesMatch at matched
    omega
  have band := hysteresis.down v.toNat vR bR foundR ownedR
  have effR : effectiveAt R v.toNat = vR.effectiveBalance.toNat := by simp [effectiveAt, foundR]
  have balR : actualBalanceAt R v.toNat = bR.toNat := by simp [actualBalanceAt, ownedR]
  have effZ : effectiveAt z v.toNat = old.effectiveBalance.toNat := by simp [effectiveAt, found]
  -- The balance at `z` is at least the effective balance less the band and the charge.
  have low : old.effectiveBalance.toNat ≤
      actualBalanceAt z v.toNat + charged v.toNat events + preset.downwardBand := by
    rcases Nat.le_total (actualBalanceAt R v.toNat) (effectiveAt R v.toNat) with le | le
    · rw [Nat.min_eq_left le] at floor
      omega
    · rw [Nat.min_eq_right le] at floor
      omega
  have fall := effective_le_at_crossing_of_idle genesis (history.append pre) ok pqZ within next
    bands withdrawDelay delays lookahead found exits unslashed capped idle
  rw [effZ]
  -- The rounding loses less than one increment below the balance.
  have mod := Nat.mod_le (actualBalanceAt z v.toNat) preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have modLt : actualBalanceAt z v.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    rcases Nat.eq_zero_or_pos preset.EFFECTIVE_BALANCE_INCREMENT.toNat with z0 | pos
    · rw [z0, Nat.mod_zero]
      have : actualBalanceAt z v.toNat % 0 = actualBalanceAt z v.toNat := Nat.mod_zero _
      omega
    · exact Nat.le_of_lt (Nat.mod_lt _ pos)
  simp only at fall
  split at fall <;> omega

/-- What an idle key may fall at its epoch's end: `0` with no charge, else the charge and bands. -/
def idleDue (events : List (BalanceEvent preset)) (i : ℕ) : ℕ :=
  if charged i events = 0 then 0 else
    charged i events + preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- **A key that an end bound does not cover falls there by at most its idle due.**

It is upcoming at the end or idle before it, and it is not upcoming, so it is idle.

This is the per-key form of `EndsCovered`'s third conjunct (pq-orbit-swarm task 350). -/
theorem balanceAt_le_of_not_upcoming {g R z z' : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g R)
    (pre : Run config checks R z) (pq : .pq ≤ R.fork) (caps : CapOrder preset)
    (hysteresis : Hysteresis R.state)
    (same : getCurrentEpoch z.state = getCurrentEpoch R.state)
    (ok : advanceSlotAcross config checks z = .ok z') (within : z.state.RegistryWithinLimit)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {v : ValidatorIndex} {old : Validator} (found : z.state.validators.data[v.toNat]? = some old)
    (exits : getCurrentEpoch z.state < old.exitEpoch) (unslashed : old.slashed = false)
    (capped : old.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset z.fork old)
    {windowEnd : Epoch}
    (upOrIdle : pinUpcomingAt z.state windowEnd v.toNat = true ∨
      isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false)
    (out : pinUpcomingAt z.state windowEnd v.toNat = false)
    (cappedR : effectiveAt R v.toNat ≤ capAt R v.toNat)
    {events : List (BalanceEvent preset)}
    (replayed : pre.balanceEvents (getCurrentEpoch R.state).toNat = .ok events) :
    balanceAt z.state v.toNat ≤ effectiveAt z' v.toNat + idleDue events v.toNat := by
  have idle := upOrIdle.resolve_left (by rw [out]; exact Bool.false_ne_true)
  have fall := effectiveAt_le_at_crossing_of_idle genesis history pre pq caps hysteresis same ok
    within next bands withdrawDelay delays lookahead found exits unslashed capped idle cappedR
    replayed
  exact fall

/-- From genesis, each validator's effective balance is at most its own cap. -/
theorem capped_of_run {g x : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (run : Run config checks g x)
    (caps : CapOrder preset) {i : ℕ} {v : Validator}
    (found : x.state.validators.data[i]? = some v) :
    v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset x.fork v :=
  capBoundAt_eq_withdrawalMaxEffectiveBalance (fork := x.fork) v ▸
    run.effectiveBalance_le_capBoundAt genesis caps v (Array.mem_of_getElem? found)

/-- From genesis, the effective balance at each position is at most the cap there. -/
theorem effectiveAt_le_capAt_of_run {g x : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (run : Run config checks g x)
    (caps : CapOrder preset) (i : ℕ) : effectiveAt x i ≤ capAt x i := by
  cases found : x.state.validators.data[i]? with
  | none => simp [effectiveAt, capAt, found]
  | some v =>
    simpa [effectiveAt, capAt, found] using
      UInt64.le_iff_toNat_le.mp (capped_of_run genesis run caps found)

/-- **At an end of a branch run, a key outside the end bound falls by at most an idle due.**

From PQ, the branch starts at a split in the epoch of a state `b` that starts its epoch.

At an end from `z` to `w`, take a key that is upcoming or idle, and not upcoming.

It is unslashed and exits after the end's epoch.

Some recorded events of `z`'s epoch give it an idle due that bounds its fall there. -/
theorem balanceAt_le_of_not_upcoming_on_branch {g : ForkedBeaconState preset}
    {b split last : BeaconState preset .pq} {windowEnd W : Epoch}
    (genesis : Genesis (config := config) (checks := checks) g)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (toB : Run config checks g ⟨.pq, b⟩) (toSplit : Run config checks ⟨.pq, b⟩ ⟨.pq, split⟩)
    (hysteresis : Hysteresis b)
    (startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat)
    (splitEpoch : getCurrentEpoch split = getCurrentEpoch b)
    (fixed : windowEnd ≤ activityFixedEpoch b)
    (full : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
    {z : BeaconState preset .pq} {w : ForkedBeaconState preset}
    (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (member : full.Contains (Step.slot computed))
    (cross : getCurrentEpoch z < getCurrentEpoch w.state)
    (within : z.RegistryWithinLimit)
    {v : ValidatorIndex} {old : Validator} (found : z.validators.data[v.toNat]? = some old)
    (exits : getCurrentEpoch z < old.exitEpoch) (unslashed : old.slashed = false)
    (upOrIdle : pinUpcomingAt z W v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false)
    (out : pinUpcomingAt z W v.toNat = false) :
    ∃ events : List (BalanceEvent preset),
      balanceAt z v.toNat ≤ effectiveAt w v.toNat + idleDue events v.toNat := by
  obtain ⟨pre, -, -⟩ := Run.contains_split full (Step.slot computed) member
  obtain ⟨st, ⟨toSt⟩, ⟨fromSt⟩, banded, -, epochM, -⟩ :=
    PinBranchDrift.epochStart_of_branch genesis bands caps activation toB toSplit hysteresis
      startSlot splitEpoch fixed pre
  have afterPq : w.fork = .pq :=
    PinBranchDrift.eq_pq_of_le (fork_le_of_chainSteps (pre.snoc (Step.slot computed)).chainSteps)
  have stepSucc := (Step.slot computed).chainStep.epoch_le_succ
  have crossNat := UInt64.lt_iff_toNat_lt.mp cross
  have next : (getCurrentEpoch w.state).toNat = (getCurrentEpoch z).toNat + 1 := by
    dsimp only at stepSucc crossNat; omega
  obtain ⟨events, replayed⟩ := fromSt.balanceEvents_ok_any_fork (getCurrentEpoch st).toNat
  refine ⟨events, ?_⟩
  have history : Run config checks g ⟨.pq, z⟩ := toSt.append fromSt
  exact balanceAt_le_of_not_upcoming genesis toSt fromSt (Nat.le_refl _) caps banded epochM
    computed within next bands withdrawDelay delays lookahead found exits unslashed
    (capped_of_run genesis history caps found) upOrIdle out
    (effectiveAt_le_capAt_of_run genesis toSt caps _) replayed

/-- The due that the deep end bounds charge a key at an end: its fall there if `up` misses it.

It is the key's own fall, so `EndsCovered`'s third conjunct holds for it at once.

Its price reads `balanceAt_le_of_not_upcoming_on_branch`: the fall is at most an idle due. -/
def idleFall (up : ForkedBeaconState preset → ValidatorIndex → Bool) (v : ValidatorIndex)
    (z w : ForkedBeaconState preset) : ℕ :=
  if up z v = false then effectiveAt z v.toNat - effectiveAt w v.toNat else 0

/-- A key that `up` misses falls by at most its `idleFall`, at every end. -/
theorem balanceAt_le_idleFall (up : ForkedBeaconState preset → ValidatorIndex → Bool)
    {z : BeaconState preset .pq} {w : ForkedBeaconState preset} {v : ValidatorIndex}
    (out : up ⟨.pq, z⟩ v = false) :
    balanceAt z v.toNat ≤ effectiveAt w v.toNat + idleFall up v ⟨.pq, z⟩ w := by
  simp only [idleFall, out, ↓reduceIte, balanceAt, effectiveAt]
  omega

/-- **At an end of a branch run, a missed key's `idleFall` is at most an idle due.**

It is `balanceAt_le_of_not_upcoming_on_branch`, read as a bound on the due. -/
theorem idleFall_le_idleDue_on_branch {g : ForkedBeaconState preset}
    {b split last : BeaconState preset .pq} {windowEnd W : Epoch}
    (genesis : Genesis (config := config) (checks := checks) g)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (toB : Run config checks g ⟨.pq, b⟩) (toSplit : Run config checks ⟨.pq, b⟩ ⟨.pq, split⟩)
    (hysteresis : Hysteresis b)
    (startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat)
    (splitEpoch : getCurrentEpoch split = getCurrentEpoch b)
    (fixed : windowEnd ≤ activityFixedEpoch b)
    (full : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
    {z : BeaconState preset .pq} {w : ForkedBeaconState preset}
    (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (member : full.Contains (Step.slot computed))
    (cross : getCurrentEpoch z < getCurrentEpoch w.state)
    (within : z.RegistryWithinLimit)
    {v : ValidatorIndex} {old : Validator} (found : z.validators.data[v.toNat]? = some old)
    (exits : getCurrentEpoch z < old.exitEpoch) (unslashed : old.slashed = false)
    (upOrIdle : pinUpcomingAt z W v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false)
    (out : pinUpcomingAt z W v.toNat = false) :
    ∃ events : List (BalanceEvent preset),
      idleFall (fun x i => if pq : x.fork = .pq then
          pinUpcomingAt (cast (congrArg (BeaconState preset) pq) x.state) W i.toNat else true)
        v ⟨.pq, z⟩ w ≤ idleDue events v.toNat := by
  obtain ⟨events, bound⟩ := balanceAt_le_of_not_upcoming_on_branch genesis bands caps activation
    withdrawDelay delays lookahead toB toSplit hysteresis startSlot splitEpoch fixed full computed
    member cross within found exits unslashed upOrIdle out
  refine ⟨events, ?_⟩
  simp only [idleFall, ↓reduceDIte, cast_eq, out, ↓reduceIte]
  simp only [balanceAt, effectiveAt] at bound ⊢
  omega

/-- **At an end of a branch run, the end's own window bounds the rises and the clean falls.**

The window is the end's fixed epoch, `activityFixedEpoch z`, a function of the end's epoch.

Keys upcoming at `z` for it rise by at most the end's kept rise there.

Those also unslashed after the end fall by at most the end's falls there.

It is `PinBranchDrift.end_bounds` read from the end's own epoch start. -/
theorem end_bounds_own_window {g : ForkedBeaconState preset}
    {b split last : BeaconState preset .pq} {windowEnd : Epoch}
    (genesis : Genesis (config := config) (checks := checks) g)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (toB : Run config checks g ⟨.pq, b⟩) (toSplit : Run config checks ⟨.pq, b⟩ ⟨.pq, split⟩)
    (hysteresis : Hysteresis b)
    (startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat)
    (splitEpoch : getCurrentEpoch split = getCurrentEpoch b)
    (fixed : windowEnd ≤ activityFixedEpoch b)
    (full : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
    {z anc : BeaconState preset .pq} {w : ForkedBeaconState preset}
    (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (member : full.Contains (Step.slot computed))
    (cross : getCurrentEpoch z < getCurrentEpoch w.state)
    (within : z.RegistryWithinLimit) :
    (∀ V : Finset ValidatorIndex,
      (∀ v ∈ V, pinUpcomingAt z (activityFixedEpoch z) v.toNat = true) →
      ∑ v ∈ V, (effectiveAt w v.toNat - balanceAt z v.toNat) ≤
        (pinEndGainLoss config z anc (activityFixedEpoch z)).keptRise) ∧
    (∀ C : Finset ValidatorIndex,
      (∀ v ∈ C, pinUpcomingAt z (activityFixedEpoch z) v.toNat = true) →
      (∀ v ∈ C, ((w.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false) →
      ∑ v ∈ C, (balanceAt z v.toNat - effectiveAt w v.toNat) ≤
        (pinEndGainLoss config z anc (activityFixedEpoch z)).falls) := by
  obtain ⟨pre, -, -⟩ := Run.contains_split full (Step.slot computed) member
  obtain ⟨st, ⟨toSt⟩, ⟨fromSt⟩, banded, slotSt, epochM, -⟩ :=
    PinBranchDrift.epochStart_of_branch genesis bands caps activation toB toSplit hysteresis
      startSlot splitEpoch fixed pre
  -- The end's window is the fixed epoch of its own epoch start.
  have fixedSt : activityFixedEpoch z ≤ activityFixedEpoch st :=
    UInt64.le_iff_toNat_le.mpr (by
      rw [activityFixedEpoch_toNat, activityFixedEpoch_toNat, ← epochM])
  have afterPq : w.fork = .pq :=
    PinBranchDrift.eq_pq_of_le (fork_le_of_chainSteps (pre.snoc (Step.slot computed)).chainSteps)
  obtain ⟨wf, ws⟩ := w
  dsimp only at afterPq
  subst afterPq
  exact PinBranchDrift.end_bounds genesis bands withdrawDelay caps activation window delays toSt
    .nil banded slotSt rfl fixedSt (fromSt.snoc (Step.slot computed)) computed
    (.last fromSt (Step.slot computed)) cross within

/-- **`crossing_reset_le_of_missed`, with the carry after the slot.**

It is the carry that the pending balances leave. -/
theorem crossing_reset_le_of_missed_carry {g z z' : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g z)
    (ok : advanceSlotAcross config checks z = .ok z') (pq : .pq ≤ z.fork)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    ∃ reset before : BeaconState preset z.fork,
      processPendingBalances config checks reset = .ok before ∧
      RegistryLifecycle z.state reset ∧ WithdrawableKept z.state reset ∧
      EffectiveKept z.state reset ∧
      (∀ (i : ℕ) (v w : Validator), z.state.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.slashed = true → w.slashed = true) ∧
      BalancesMatch reset ∧ ExitsOrdered reset ∧ reset.slot = z.state.slot ∧
      (∀ epoch ≤ activityFixedEpoch z.state, ∀ i,
        isActiveAt reset epoch i = isActiveAt z.state epoch i) ∧
      (∀ (i : ℕ) (v w : Validator), z.state.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
        w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch z.state) ∧
      reset.pendingConsolidations = z.state.pendingConsolidations ∧
      reset.depositBalanceToConsume = z.state.depositBalanceToConsume ∧
      (∀ (v : ValidatorIndex) (old : Validator), z.state.validators.data[v.toNat]? = some old →
        (old.slashed = true ∨ isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false) →
        actualBalanceAt ⟨z.fork, reset⟩ v.toNat ≤ actualBalanceAt z v.toNat ∧
        (effectiveAt z' v.toNat ≤ old.effectiveBalance.toNat ∨
          (old.effectiveBalance.toNat + preset.upwardBand <
              actualBalanceAt ⟨z.fork, before⟩ v.toNat ∧
            effectiveAt z' v.toNat ≤ actualBalanceAt ⟨z.fork, before⟩ v.toNat))) ∧
      -- A key appended after the reset, which no queued consolidation drains, rises to its balance.
      ((∀ (electra : .pectra ≤ z.fork), ∀ c ∈ (z.state.pendingConsolidations electra).data.toList,
          c.sourceIndex.toNat < z.state.validators.data.size) →
        ∀ i, reset.validators.data.size ≤ i →
          effectiveAt z' i ≤ actualBalanceAt ⟨z.fork, before⟩ i) ∧
      -- The slot keeps the carry that the pending balances leave.
      (if h : .pectra ≤ z'.fork then (z'.state.depositBalanceToConsume h).toNat else 0) =
        (if h : .pectra ≤ z.fork then (before.depositBalanceToConsume h).toNat else 0) ∧
      reset.validators.data.size = z.state.validators.data.size := by
  have altairZ : .altair ≤ z.fork := Nat.le_trans (by decide) pq
  have inv : Invariant z.state := history.invariant genesis.invariant
  obtain ⟨cached, justified, scored, rewarded, reset, before, cachedOk, justifiedOk, scoredOk,
    rewardedOk, lower, pendingOk, slotR, -, activeR, keptR, life, wd, -, persist, exitsR, matched,
    -, queue, carry, -, exitAct, perKey, appended, carryZ, sizeEq⟩ :=
    rise_edge_full_carry ok altairZ next
  refine ⟨reset, before, pendingOk, life, wd, keptR, persist, matched inv.balancesMatch,
    exitsR inv.exitsOrdered, slotR, activeR, exitAct (Nat.le_trans (by decide) pq), queue, carry,
    fun v old found missed => ⟨?_, ?_⟩, fun sources i far =>
      appended inv.balancesMatch sources i far, carryZ, sizeEq⟩
  rotate_left
  · rcases perKey v.toNat old found with kept | ⟨rises, top, -⟩
    · exact .inl kept
    · exact .inr ⟨rises, top⟩
  refine Nat.le_trans (lower v.toNat) ?_
  -- The states before the rewards keep the validators, the balances and the slot of `z`.
  obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
  have justifiedSame : justified.validators = cached.validators ∧
      justified.balances = cached.balances ∧ justified.slot = cached.slot := by
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedOk
    · exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      exact ⟨by rw [← rest], by rw [← rest], by rw [← rest]⟩
  have frame := processInactivityUpdates_frame scoredOk
  have Svalidators : scored.validators = z.state.validators := by
    rw [frame]; exact justifiedSame.1.trans (by rw [cachedEq])
  have Sbalances : scored.balances = z.state.balances := by
    rw [frame]; exact justifiedSame.2.1.trans (by rw [cachedEq])
  have Sslot : scored.slot = z.state.slot := by
    rw [frame]; exact justifiedSame.2.2.trans (by rw [cachedEq])
  have prevS : getPreviousEpoch scored = getPreviousEpoch z.state := by
    unfold getPreviousEpoch getCurrentEpoch
    rw [Sslot]
  have insideZ := (Array.getElem?_eq_some_iff.mp found).1
  have foundS : scored.validators.data[v.toNat]? = some old := by rw [Svalidators]; exact found
  have insideS : v.toNat < scored.validators.data.size := by rw [Svalidators]; exact insideZ
  have indexable : scored.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable
    rw [Svalidators]
    exact inv.registryIndexable
  have atS : scored.validators.data[v.toNat] = old := (Array.getElem?_eq_some_iff.mp foundS).2
  -- The balance at `z`, read at the rewards' input.
  cases readZ : z.state.balances.data[v.toNat]? with
  | none =>
    have size := inv.balancesMatch
    unfold BalancesMatch at size
    have := Array.getElem?_eq_none_iff.mp readZ
    omega
  | some b =>
    have readS : scored.balances.data[v.toNat]? = some b := by rw [Sbalances]; exact readZ
    have balZ : actualBalanceAt z v.toNat = b.toNat := by simp [actualBalanceAt, readZ]
    rw [balZ]
    by_cases slashed : old.slashed = true
    · obtain ⟨b', read', le⟩ := processRewardsAndPenalties_balance_le_of_slashed_pq pq indexable
        rewardedOk insideS (by rw [atS]; exact slashed) readS
      simp [actualBalanceAt, read', le]
    · have idle := missed.resolve_left slashed
      have unslashed : old.slashed = false := by simpa using slashed
      -- The sets that the rewards read are those of `z`, whose members are active then.
      have wellFormedZ : AttestingSetsWellFormed z.state :=
        Run.attestingSetsWellFormed lookahead history (.of_lt (by rw [genesis.phase0]; decide) _)
      have setsS : ∀ (pq' : .pq ≤ z.fork) e, getAttestingSet scored pq' e =
          getAttestingSet z.state pq' e := by
        intro pq' e
        have setsJ : SetsKept z.state justified :=
          (show SetsKept z.state cached by rw [cachedEq]; exact SetsKept.of_eq).trans
            (setsKept_processJustificationAndFinalization justifiedOk)
        rw [← setsJ.getAttestingSet_eq, frame]
        rfl
      have activeS : AttestingSetsActive scored := by
        intro pq' e set read index member w foundW
        rw [setsS] at read
        exact wellFormedZ.active pq' e set read index member w (by rw [← Svalidators]; exact foundW)
      have ineligible : eligibleAtPosition scored old v.toNat = false := by
        cases eligible : eligibleAtPosition scored old v.toNat
        · rfl
        exfalso
        rcases eligibleAtPosition_active_or_slashed activeS foundS eligible with active | ⟨flag, -⟩
        · rw [prevS] at active
          have : isActiveAt z.state (getPreviousEpoch z.state) v.toNat = true :=
            isActiveAt_eq_true_iff.mpr ⟨old, found, active⟩
          rw [idle] at this
          exact Bool.false_ne_true this
        · rw [unslashed] at flag
          exact Bool.false_ne_true flag
      have kept := processRewardsAndPenalties_balance_of_ineligible_pq pq indexable rewardedOk
        insideS (by rw [atS]; exact ineligible) readS
      simp [actualBalanceAt, kept]

/-- **From PQ, a missed key's balance going into the pending balances is at most its balance.**

The states of the end are the same for every key; each key that is missed gets the bound.

A key is missed when it is slashed, or was not active at the previous epoch.

Either way the end pays it no reward, and the steps after the rewards only lower balances.

`rise_edge`'s per-key bound then reads the balance after the pending balances. -/
theorem crossing_reset_le_of_missed {g z z' : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g z)
    (ok : advanceSlotAcross config checks z = .ok z') (pq : .pq ≤ z.fork)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    ∃ reset before : BeaconState preset z.fork,
      processPendingBalances config checks reset = .ok before ∧
      RegistryLifecycle z.state reset ∧ WithdrawableKept z.state reset ∧
      EffectiveKept z.state reset ∧
      (∀ (i : ℕ) (v w : Validator), z.state.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.slashed = true → w.slashed = true) ∧
      BalancesMatch reset ∧ ExitsOrdered reset ∧ reset.slot = z.state.slot ∧
      (∀ epoch ≤ activityFixedEpoch z.state, ∀ i,
        isActiveAt reset epoch i = isActiveAt z.state epoch i) ∧
      (∀ (i : ℕ) (v w : Validator), z.state.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
        w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch z.state) ∧
      reset.pendingConsolidations = z.state.pendingConsolidations ∧
      reset.depositBalanceToConsume = z.state.depositBalanceToConsume ∧
      (∀ (v : ValidatorIndex) (old : Validator), z.state.validators.data[v.toNat]? = some old →
        (old.slashed = true ∨ isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false) →
        actualBalanceAt ⟨z.fork, reset⟩ v.toNat ≤ actualBalanceAt z v.toNat ∧
        (effectiveAt z' v.toNat ≤ old.effectiveBalance.toNat ∨
          (old.effectiveBalance.toNat + preset.upwardBand <
              actualBalanceAt ⟨z.fork, before⟩ v.toNat ∧
            effectiveAt z' v.toNat ≤ actualBalanceAt ⟨z.fork, before⟩ v.toNat))) ∧
      -- A key appended after the reset, which no queued consolidation drains, rises to its balance.
      ((∀ (electra : .pectra ≤ z.fork), ∀ c ∈ (z.state.pendingConsolidations electra).data.toList,
          c.sourceIndex.toNat < z.state.validators.data.size) →
        ∀ i, reset.validators.data.size ≤ i →
          effectiveAt z' i ≤ actualBalanceAt ⟨z.fork, before⟩ i) ∧
      reset.validators.data.size = z.state.validators.data.size := by
  obtain ⟨reset, before, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -, last⟩ :=
    crossing_reset_le_of_missed_carry genesis history ok pq next lookahead
  exact ⟨reset, before, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, last⟩

/-- **From Electra, the pending balances credit each key its deposits and its consolidation gains.**

The deposit credits of a set of keys that are not withdrawn fit the churn cap and its carry.

The consolidation gains are read after the deposits, at the next epoch. -/
theorem pendingBalances_split {f : Fork} {reset before : BeaconState preset f}
    (electra : .pectra ≤ f) (ok : processPendingBalances config checks reset = .ok before)
    (matched : BalancesMatch reset) :
    ∃ (deposited : BeaconState preset f) (credit : ℕ → ℕ),
      processPendingDeposits config checks reset electra = .ok deposited ∧
      (∀ i < reset.validators.data.size,
        actualBalanceAt ⟨f, before⟩ i ≤ actualBalanceAt ⟨f, reset⟩ i + credit i +
          ((deposited.pendingConsolidations electra).data.toList.map fun c =>
            if c.targetIndex.toNat = i then
              consolidationGain deposited (getCurrentEpoch deposited + 1) c
            else 0).sum) ∧
      ∀ U : Finset ℕ, (∀ i ∈ U, ∃ v, reset.validators.data[i]? = some v ∧
          ¬ v.withdrawableEpoch < getCurrentEpoch reset + 1) →
        ∑ i ∈ U, credit i ≤
          (reset.depositBalanceToConsume electra).toNat + depositChurnCap config f := by
  unfold processPendingBalances at ok
  simp only [electra, ↓reduceDIte] at ok
  obtain ⟨deposited, depositedOk, consolidatedOk⟩ := bind_ok_iff.mp ok
  change processPendingDeposits config checks reset electra = .ok deposited at depositedOk
  obtain ⟨credit, -, -, -, creditBound, creditSum⟩ := rise_pendingDeposits depositedOk matched
  obtain ⟨result, passed, balances, -⟩ := processPendingConsolidations_pass consolidatedOk
  obtain ⟨-, gainBound⟩ := passConsolidations_gain passed
  obtain ⟨_, _, _, _, _, _, churned, -⟩ := processPendingDeposits_pass depositedOk
  have capped := depositChurnLimit_le_cap churned
  refine ⟨deposited, credit, depositedOk, fun i inside => ?_,
    fun U notWithdrawn => Nat.le_trans (creditSum U _ churned notWithdrawn)
      (Nat.add_le_add_left capped _)⟩
  have after : actualBalanceAt ⟨f, before⟩ i = actualBalanceAt ⟨f, result.1⟩ i := by
    simp only [actualBalanceAt, balances]
  rw [after]
  have one := gainBound i
  have two := creditBound i inside
  omega

/-- **From Electra, the pending balances credit every key, appended or not, within the churn.**

A key in the registry at the start gets its deposit credit; a key appended gets its whole balance.

The credits of a set of keys whose old members are not withdrawn fit the churn cap and its carry.

The consolidation gains are read after the deposits, at the next epoch. -/
theorem pendingBalances_split_appended {f : Fork} {reset before : BeaconState preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (electra : .pectra ≤ f) (ok : processPendingBalances config checks reset = .ok before)
    (matched : BalancesMatch reset) :
    ∃ (deposited : BeaconState preset f) (credit : ℕ → ℕ),
      processPendingDeposits config checks reset electra = .ok deposited ∧
      (∀ i, actualBalanceAt ⟨f, before⟩ i ≤ actualBalanceAt ⟨f, reset⟩ i + credit i +
          ((deposited.pendingConsolidations electra).data.toList.map fun c =>
            if c.targetIndex.toNat = i then
              consolidationGain deposited (getCurrentEpoch deposited + 1) c
            else 0).sum) ∧
      ∀ U : Finset ℕ, (∀ i ∈ U, i < reset.validators.data.size → ∃ v,
          reset.validators.data[i]? = some v ∧
            ¬ v.withdrawableEpoch < getCurrentEpoch reset + 1) →
        ∑ i ∈ U, credit i ≤
          (reset.depositBalanceToConsume electra).toNat + depositChurnCap config f := by
  unfold processPendingBalances at ok
  simp only [electra, ↓reduceDIte] at ok
  obtain ⟨deposited, depositedOk, consolidatedOk⟩ := bind_ok_iff.mp ok
  change processPendingDeposits config checks reset electra = .ok deposited at depositedOk
  obtain ⟨credit, creditBound, creditSum⟩ := rise_pendingDeposits_appended delay depositedOk matched
  obtain ⟨result, passed, balances, -⟩ := processPendingConsolidations_pass consolidatedOk
  obtain ⟨-, gainBound⟩ := passConsolidations_gain passed
  obtain ⟨_, _, _, _, _, _, churned, -⟩ := processPendingDeposits_pass depositedOk
  have capped := depositChurnLimit_le_cap churned
  let n := reset.validators.data.size
  refine ⟨deposited, fun i => if i < n then credit i else actualBalanceAt ⟨f, deposited⟩ i,
    depositedOk, fun i => ?_, fun U notWithdrawn => ?_⟩
  · have after : actualBalanceAt ⟨f, before⟩ i = actualBalanceAt ⟨f, result.1⟩ i := by
      simp only [actualBalanceAt, balances]
    rw [after]
    have one := gainBound i
    by_cases inside : i < n
    · have two := creditBound i inside
      simp only [inside, ↓reduceIte]
      omega
    · simp only [inside, ↓reduceIte]
      omega
  · -- The old keys take their deposit credits; the appended ones, their balances.
    rw [← Finset.sum_filter_add_sum_filter_not U (· < n)]
    have old : ∑ i ∈ U.filter (· < n), (if i < n then credit i else
        actualBalanceAt ⟨f, deposited⟩ i) = ∑ i ∈ U.filter (· < n), credit i :=
      Finset.sum_congr rfl fun i member => by simp [(Finset.mem_filter.mp member).2]
    have new : ∑ i ∈ U.filter (¬ · < n), (if i < n then credit i else
        actualBalanceAt ⟨f, deposited⟩ i) =
        ∑ i ∈ U.filter (¬ · < n), actualBalanceAt ⟨f, deposited⟩ i :=
      Finset.sum_congr rfl fun i member => by simp [(Finset.mem_filter.mp member).2]
    rw [old, new]
    have within : U.filter (¬ · < n) ⊆
        (Finset.range (U.sup id + 1)).filter (reset.validators.data.size ≤ ·) := by
      intro i member
      obtain ⟨inU, far⟩ := Finset.mem_filter.mp member
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), by omega⟩
      exact Finset.le_sup (f := id) inU
    have appended := Finset.sum_le_sum_of_subset (f := fun i => actualBalanceAt ⟨f, deposited⟩ i)
      within
    have bound := creditSum (U.filter (· < n)) (U.sup id + 1) _ churned fun i member =>
      notWithdrawn i (Finset.mem_filter.mp member).1 (Finset.mem_filter.mp member).2
    omega

/-- **The split of `pendingBalances_split_appended`, with the carry the deposits leave.**

The credits to unwithdrawn keys and the next carry fit the carry and the churn cap. -/
theorem pendingBalances_split_appended_carry {f : Fork} {reset before : BeaconState preset f}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (electra : .pectra ≤ f) (ok : processPendingBalances config checks reset = .ok before)
    (matched : BalancesMatch reset) :
    ∃ (deposited : BeaconState preset f) (credit : ℕ → ℕ),
      processPendingDeposits config checks reset electra = .ok deposited ∧
      -- At most `MAX_PENDING_DEPOSITS_PER_EPOCH` old positions take a credit.
      (∃ K : Finset ℕ, K.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        ∀ i < reset.validators.data.size, 0 < credit i → i ∈ K) ∧
      (∀ i, actualBalanceAt ⟨f, before⟩ i ≤ actualBalanceAt ⟨f, reset⟩ i + credit i +
          ((deposited.pendingConsolidations electra).data.toList.map fun c =>
            if c.targetIndex.toNat = i then
              consolidationGain deposited (getCurrentEpoch deposited + 1) c
            else 0).sum) ∧
      ∀ U : Finset ℕ, (∀ i ∈ U, i < reset.validators.data.size → ∃ v,
          reset.validators.data[i]? = some v ∧
            ¬ v.withdrawableEpoch < getCurrentEpoch reset + 1) →
        ∑ i ∈ U, credit i + (deposited.depositBalanceToConsume electra).toNat ≤
          (reset.depositBalanceToConsume electra).toNat + depositChurnCap config f := by
  unfold processPendingBalances at ok
  simp only [electra, ↓reduceDIte] at ok
  obtain ⟨deposited, depositedOk, consolidatedOk⟩ := bind_ok_iff.mp ok
  change processPendingDeposits config checks reset electra = .ok deposited at depositedOk
  obtain ⟨credit, ⟨K, card, keys⟩, creditBound, creditSum⟩ :=
    rise_pendingDeposits_appended_carry delay depositedOk matched
  obtain ⟨result, passed, balances, -⟩ := processPendingConsolidations_pass consolidatedOk
  obtain ⟨-, gainBound⟩ := passConsolidations_gain passed
  obtain ⟨_, _, _, _, _, _, churned, -⟩ := processPendingDeposits_pass depositedOk
  have capped := depositChurnLimit_le_cap churned
  let n := reset.validators.data.size
  refine ⟨deposited, fun i => if i < n then credit i else actualBalanceAt ⟨f, deposited⟩ i,
    depositedOk,
    ⟨K, card, fun i inside pos => keys i (by simpa [show i < n from inside] using pos)⟩,
    fun i => ?_, fun U notWithdrawn => ?_⟩
  · have after : actualBalanceAt ⟨f, before⟩ i = actualBalanceAt ⟨f, result.1⟩ i := by
      simp only [actualBalanceAt, balances]
    rw [after]
    have one := gainBound i
    by_cases inside : i < n
    · have two := creditBound i inside
      simp only [inside, ↓reduceIte]
      omega
    · simp only [inside, ↓reduceIte]
      omega
  · -- The old keys take their deposit credits; the appended ones, their balances.
    rw [← Finset.sum_filter_add_sum_filter_not U (· < n)]
    have old : ∑ i ∈ U.filter (· < n), (if i < n then credit i else
        actualBalanceAt ⟨f, deposited⟩ i) = ∑ i ∈ U.filter (· < n), credit i :=
      Finset.sum_congr rfl fun i member => by simp [(Finset.mem_filter.mp member).2]
    have new : ∑ i ∈ U.filter (¬ · < n), (if i < n then credit i else
        actualBalanceAt ⟨f, deposited⟩ i) =
        ∑ i ∈ U.filter (¬ · < n), actualBalanceAt ⟨f, deposited⟩ i :=
      Finset.sum_congr rfl fun i member => by simp [(Finset.mem_filter.mp member).2]
    rw [old, new]
    have within : U.filter (¬ · < n) ⊆
        (Finset.range (U.sup id + 1)).filter (reset.validators.data.size ≤ ·) := by
      intro i member
      obtain ⟨inU, far⟩ := Finset.mem_filter.mp member
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), by omega⟩
      exact Finset.le_sup (f := id) inU
    have appended := Finset.sum_le_sum_of_subset (f := fun i => actualBalanceAt ⟨f, deposited⟩ i)
      within
    have bound := creditSum (U.filter (· < n)) (U.sup id + 1) _ churned fun i member =>
      notWithdrawn i (Finset.mem_filter.mp member).1 (Finset.mem_filter.mp member).2
    omega

/-- **A consolidation's gain read later in the epoch is at most its gain read at its last state.**

The source keeps its effective balance and its slash, and its withdrawable epoch only rises.

So a source that pays later, unslashed and due, already pays at the last state, as much. -/
theorem consolidationGain_le_of_kept {f g : Fork} {z : BeaconState preset f}
    {r d : BeaconState preset g} (effective : EffectiveKept z r)
    (withdrawable : WithdrawableKept z r)
    (persist : ∀ (i : ℕ) (v w : Validator), z.validators.data[i]? = some v →
      r.validators.data[i]? = some w → v.slashed = true → w.slashed = true)
    (epoch : getCurrentEpoch d = getCurrentEpoch z) (c : PendingConsolidation)
    (same : d.validators.data[c.sourceIndex.toNat]? = r.validators.data[c.sourceIndex.toNat]?)
    (assigned : ∃ v, z.validators.data[c.sourceIndex.toNat]? = some v ∧
      v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    consolidationGain d (getCurrentEpoch d + 1) c ≤
      consolidationGain z (getCurrentEpoch z + 1) c := by
  unfold consolidationGain
  rw [same, epoch]
  cases readR : r.validators.data[c.sourceIndex.toNat]? with
  | none => simp
  | some w =>
    simp only
    split_ifs with paysR
    swap
    · exact Nat.zero_le _
    obtain ⟨cleanR, dueR⟩ := paysR
    -- The source is in `z`'s registry with an assigned exit.
    obtain ⟨v, readZ, exitSet⟩ := assigned
    rw [readZ]
    simp only
    obtain ⟨le, -⟩ := withdrawable _ v w readZ readR exitSet
    have cleanZ : v.slashed = false := by
      cases flag : v.slashed
      · rfl
      · have := persist _ v w readZ readR flag
        rw [cleanR] at this
        exact absurd this Bool.false_ne_true
    have dueZ : v.withdrawableEpoch ≤ getCurrentEpoch z + 1 := UInt64.le_trans le dueR
    simp only [cleanZ, dueZ, and_self, ↓reduceIte]
    have insideZ := (Array.getElem?_eq_some_iff.mp readZ).1
    have kept := effective _ insideZ
    simp only [effectiveAt, readZ, readR, Option.map_some, Option.getD_some] at kept
    omega

/-- **`crossing_rise_of_missed`, with the carry after the slot.**

The credits to unwithdrawn keys and that carry fit the carry and the churn cap. -/
theorem crossing_rise_of_missed_carry {g z z' : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g z)
    (ok : advanceSlotAcross config checks z = .ok z') (pq : .pq ≤ z.fork)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (sources : ∀ (electra : .pectra ≤ z.fork),
      ∀ c ∈ (z.state.pendingConsolidations electra).data.toList,
        ∃ w, z.state.validators.data[c.sourceIndex.toNat]? = some w ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    let electra : .pectra ≤ z.fork := Nat.le_trans (by decide) pq
    ∃ (reset : BeaconState preset z.fork) (credit : ℕ → ℕ),
      reset.depositBalanceToConsume = z.state.depositBalanceToConsume ∧
      reset.slot = z.state.slot ∧ WithdrawableKept z.state reset ∧
      RegistryLifecycle z.state reset ∧ ExitsOrdered reset ∧
      (∀ epoch ≤ activityFixedEpoch z.state, ∀ i,
        isActiveAt reset epoch i = isActiveAt z.state epoch i) ∧
      (∀ (i : ℕ) (v w : Validator), z.state.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
        w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch z.state) ∧
      (∀ U : Finset ℕ, (∀ i ∈ U, i < reset.validators.data.size → ∃ v,
          reset.validators.data[i]? = some v ∧
            ¬ v.withdrawableEpoch < getCurrentEpoch reset + 1) →
        ∑ i ∈ U, credit i ≤
          (reset.depositBalanceToConsume electra).toNat + depositChurnCap config z.fork) ∧
      (∀ (v : ValidatorIndex) (old : Validator), z.state.validators.data[v.toNat]? = some old →
        (old.slashed = true ∨ isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false) →
        effectiveAt z' v.toNat ≤ old.effectiveBalance.toNat ∨
          effectiveAt z' v.toNat ≤ actualBalanceAt z v.toNat + credit v.toNat +
            ((z.state.pendingConsolidations electra).data.toList.map fun c =>
              if c.targetIndex.toNat = v.toNat then
                consolidationGain z.state (getCurrentEpoch z.state + 1) c
              else 0).sum) ∧
      -- A key appended at the end rises to at most its credit and its inflow.
      (∀ v : ValidatorIndex, z.state.validators.data.size ≤ v.toNat →
        effectiveAt z' v.toNat ≤ credit v.toNat +
          ((z.state.pendingConsolidations electra).data.toList.map fun c =>
            if c.targetIndex.toNat = v.toNat then
              consolidationGain z.state (getCurrentEpoch z.state + 1) c
            else 0).sum) ∧
      -- The credits and the carry after the slot fit the carry and the churn cap.
      (∀ U : Finset ℕ, (∀ i ∈ U, i < reset.validators.data.size → ∃ v,
          reset.validators.data[i]? = some v ∧
            ¬ v.withdrawableEpoch < getCurrentEpoch reset + 1) →
        ∑ i ∈ U, credit i +
            (if h : .pectra ≤ z'.fork then (z'.state.depositBalanceToConsume h).toNat else 0) ≤
          (reset.depositBalanceToConsume electra).toNat + depositChurnCap config z.fork) ∧
      -- A missed key whose effective balance rises passed the upward band after the deposits.
      (∀ (v : ValidatorIndex) (old : Validator), z.state.validators.data[v.toNat]? = some old →
        (old.slashed = true ∨ isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false) →
        old.effectiveBalance.toNat < effectiveAt z' v.toNat →
        old.effectiveBalance.toNat + preset.upwardBand <
          actualBalanceAt z v.toNat + credit v.toNat +
            ((z.state.pendingConsolidations electra).data.toList.map fun c =>
              if c.targetIndex.toNat = v.toNat then
                consolidationGain z.state (getCurrentEpoch z.state + 1) c
              else 0).sum) ∧
      -- At most `MAX_PENDING_DEPOSITS_PER_EPOCH` old positions take a credit.
      (∃ K : Finset ℕ, K.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        ∀ i < reset.validators.data.size, 0 < credit i → i ∈ K) ∧
      reset.validators.data.size = z.state.validators.data.size := by
  intro electra
  obtain ⟨reset, before, pendingOk, life, wd, keptR, persist, matched, exitsR, slotR, activeR,
    exitAct, queue, carry, perKey, appended, carryZ, sizeEq⟩ :=
    crossing_reset_le_of_missed_carry genesis history ok pq next lookahead
  obtain ⟨deposited, credit, depositedOk, count, split, creditSumC⟩ :=
    pendingBalances_split_appended_carry delay electra pendingOk matched
  have creditSum := fun U hU => Nat.le_trans (Nat.le_add_right _ _) (creditSumC U hU)
  -- The consolidations keep the carry that the deposits leave.
  have beforeCarry : before.depositBalanceToConsume electra =
      deposited.depositBalanceToConsume electra := by
    have pending := pendingOk
    unfold processPendingBalances at pending
    simp only [electra, ↓reduceDIte] at pending
    obtain ⟨d', dOk, cOk⟩ := bind_ok_iff.mp pending
    change processPendingDeposits config checks reset electra = .ok d' at dOk
    rw [depositedOk, Except.ok.injEq] at dOk
    subst dOk
    rw [depositCarryLaws.processPendingConsolidations cOk]
  -- The deposits keep the queue, the slot and every validator of `reset`.
  have depositedQueue : deposited.pendingConsolidations electra =
      z.state.pendingConsolidations electra := by
    rw [show deposited.pendingConsolidations = reset.pendingConsolidations from
      processPendingDeposits_pendingConsolidations depositedOk, queue]
  have depositedEpoch : getCurrentEpoch deposited = getCurrentEpoch z.state := by
    unfold getCurrentEpoch
    rw [(frame_processPendingDeposits depositedOk).slot, slotR]
  -- Each entry pays after the deposits at most what it pays at `z`.
  have gains : ∀ i : ℕ, ((deposited.pendingConsolidations electra).data.toList.map fun c =>
        if c.targetIndex.toNat = i then
          consolidationGain deposited (getCurrentEpoch deposited + 1) c else 0).sum ≤
      ((z.state.pendingConsolidations electra).data.toList.map fun c =>
        if c.targetIndex.toNat = i then
          consolidationGain z.state (getCurrentEpoch z.state + 1) c else 0).sum := by
    intro i
    rw [depositedQueue]
    apply List.sum_le_sum
    intro c member
    split
    · obtain ⟨w, readZ, exitSet⟩ := sources electra c member
      obtain ⟨later, readR, -⟩ := life.validators _ w readZ
      have same : deposited.validators.data[c.sourceIndex.toNat]? =
          reset.validators.data[c.sourceIndex.toNat]? := by
        rw [readR]; exact processPendingDeposits_getElem? depositedOk _ later readR
      exact consolidationGain_le_of_kept keptR wd persist depositedEpoch c same
        ⟨w, readZ, exitSet⟩
    · exact Nat.le_refl _
  refine ⟨reset, credit, carry, slotR, wd, life, exitsR, activeR, exitAct, creditSum,
    fun v old found missed => ?_, fun v far => ?_, fun U hU => ?_,
    fun v old found missed up => ?_, count, sizeEq⟩
  rotate_left
  · -- An appended key had no balance at the reset, and no queued consolidation drains it.
    have rise := appended (fun electra' c member => by
      obtain ⟨w, readZ, -⟩ := sources electra' c member
      exact (Array.getElem?_eq_some_iff.mp readZ).1) v.toNat (by omega)
    have zero : actualBalanceAt ⟨z.fork, reset⟩ v.toNat = 0 := by
      have := matched; unfold BalancesMatch at this
      simp [actualBalanceAt, Array.getElem?_eq_none (by omega : reset.balances.data.size ≤ v.toNat)]
    have one := split v.toNat
    have two := gains v.toNat
    omega
  · have sum := creditSumC U hU
    rw [carryZ]
    simp only [electra, ↓reduceDIte]
    rw [beforeCarry]
    exact sum
  · obtain ⟨resetLe, rise⟩ := perKey v old found missed
    rcases rise with kept | ⟨rises, -⟩
    · omega
    · have one := split v.toNat
      have two := gains v.toNat
      omega
  obtain ⟨resetLe, rise⟩ := perKey v old found missed
  rcases rise with kept | ⟨-, top⟩
  · exact .inl kept
  refine .inr ?_
  have insideR : v.toNat < reset.validators.data.size :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1 life.size_le
  -- The deposits keep the queue, the slot and every validator of `reset`.
  have one := split v.toNat
  have two := gains v.toNat
  omega

/-- **From PQ, the keys missed at an end rise by at most their deposit credit and their inflow.**

One deposit credit serves the whole end: on keys that are not withdrawn it fits the churn.

A missed key's effective balance after it is at most its old one, or its balance, credit and inflow.
-/
theorem crossing_rise_of_missed {g z z' : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g z)
    (ok : advanceSlotAcross config checks z = .ok z') (pq : .pq ≤ z.fork)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (sources : ∀ (electra : .pectra ≤ z.fork),
      ∀ c ∈ (z.state.pendingConsolidations electra).data.toList,
        ∃ w, z.state.validators.data[c.sourceIndex.toNat]? = some w ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    let electra : .pectra ≤ z.fork := Nat.le_trans (by decide) pq
    ∃ (reset : BeaconState preset z.fork) (credit : ℕ → ℕ),
      reset.depositBalanceToConsume = z.state.depositBalanceToConsume ∧
      reset.slot = z.state.slot ∧ WithdrawableKept z.state reset ∧
      RegistryLifecycle z.state reset ∧ ExitsOrdered reset ∧
      (∀ epoch ≤ activityFixedEpoch z.state, ∀ i,
        isActiveAt reset epoch i = isActiveAt z.state epoch i) ∧
      (∀ (i : ℕ) (v w : Validator), z.state.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
        w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch z.state) ∧
      (∀ U : Finset ℕ, (∀ i ∈ U, i < reset.validators.data.size → ∃ v,
          reset.validators.data[i]? = some v ∧
            ¬ v.withdrawableEpoch < getCurrentEpoch reset + 1) →
        ∑ i ∈ U, credit i ≤
          (reset.depositBalanceToConsume electra).toNat + depositChurnCap config z.fork) ∧
      (∀ (v : ValidatorIndex) (old : Validator), z.state.validators.data[v.toNat]? = some old →
        (old.slashed = true ∨ isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false) →
        effectiveAt z' v.toNat ≤ old.effectiveBalance.toNat ∨
          effectiveAt z' v.toNat ≤ actualBalanceAt z v.toNat + credit v.toNat +
            ((z.state.pendingConsolidations electra).data.toList.map fun c =>
              if c.targetIndex.toNat = v.toNat then
                consolidationGain z.state (getCurrentEpoch z.state + 1) c
              else 0).sum) ∧
      -- A key appended at the end rises to at most its credit and its inflow.
      (∀ v : ValidatorIndex, z.state.validators.data.size ≤ v.toNat →
        effectiveAt z' v.toNat ≤ credit v.toNat +
          ((z.state.pendingConsolidations electra).data.toList.map fun c =>
            if c.targetIndex.toNat = v.toNat then
              consolidationGain z.state (getCurrentEpoch z.state + 1) c
            else 0).sum) ∧
      reset.validators.data.size = z.state.validators.data.size := by
  intro electra
  obtain ⟨reset, credit, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -, -, last⟩ :=
    crossing_rise_of_missed_carry genesis history ok pq delay next lookahead sources
  exact ⟨reset, credit, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, last⟩

/-- **Under ordered exits, a validator with no exit is not withdrawn at any epoch.**

Its withdrawable epoch is at least its exit, `FAR_FUTURE_EPOCH`, so it is that too. -/
theorem not_withdrawn_of_exit_far {f : Fork} {s : BeaconState preset f} (ordered : ExitsOrdered s)
    {i : ℕ} {v : Validator} (found : s.validators.data[i]? = some v)
    (far : v.exitEpoch = FAR_FUTURE_EPOCH) (epoch : Epoch) :
    ¬ v.withdrawableEpoch < epoch := by
  have le := ordered v (Array.mem_of_getElem? found)
  rw [far] at le
  intro early
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have bounded := epoch.toNat_lt
  change epoch.toNat < 2 ^ 64 at bounded
  have := UInt64.le_iff_toNat_le.mp le
  have := UInt64.lt_iff_toNat_lt.mp early
  omega

/-- **A key scheduled by the fixed epoch, with no exit, stays not withdrawn while activity holds.**

The later state keeps activity up to the earlier state's fixed epoch, and its exits are ordered.

The key activates by that epoch and has no exit.

So it is active, before and after, at the later of its activation and the current epoch.

An exit in the later state then comes after the current epoch, and its withdrawable epoch does too.
-/
theorem not_withdrawn_of_activity_kept {f g : Fork} {z : BeaconState preset f}
    {r : BeaconState preset g}
    (active : ∀ epoch ≤ activityFixedEpoch z, ∀ i, isActiveAt r epoch i = isActiveAt z epoch i)
    (ordered : ExitsOrdered r) {i : ℕ} {v w : Validator}
    (atZ : z.validators.data[i]? = some v) (atR : r.validators.data[i]? = some w)
    (unset : v.exitEpoch = FAR_FUTURE_EPOCH) (scheduled : v.activationEpoch ≤ activityFixedEpoch z)
    (room : (activityFixedEpoch z).toNat < 2 ^ 64 - 1) :
    ¬ w.withdrawableEpoch < getCurrentEpoch z + 1 := by
  have fixedNat := activityFixedEpoch_toNat z
  have currentLe := UInt64.le_iff_toNat_le.mp (getCurrentEpoch_le_activityFixedEpoch z)
  have actNat := UInt64.le_iff_toNat_le.mp scheduled
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  -- The key is active at the later of its activation and the current epoch, at `z`.
  let epoch : Epoch := UInt64.ofNat (max v.activationEpoch.toNat (getCurrentEpoch z).toNat)
  have epochNat : epoch.toNat = max v.activationEpoch.toNat (getCurrentEpoch z).toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have bounded : epoch ≤ activityFixedEpoch z := by
    rw [UInt64.le_iff_toNat_le, epochNat]
    omega
  have activeZ : isActiveAt z epoch i = true := by
    refine isActiveAt_eq_true_iff.mpr ⟨v, atZ, ?_⟩
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, epochNat, unset, farNat]
    omega
  -- So it is active there at `r`, and its exit comes after it.
  rw [← active epoch bounded i] at activeZ
  obtain ⟨w', atR', activeR⟩ := isActiveAt_eq_true_iff.mp activeZ
  rw [atR, Option.some.injEq] at atR'
  subst atR'
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeR
  have exitAfter := UInt64.lt_iff_toNat_lt.mp activeR.2
  have wdLe := UInt64.le_iff_toNat_le.mp (ordered w (Array.mem_of_getElem? atR))
  rw [epochNat] at exitAfter
  intro early
  have earlyNat := UInt64.lt_iff_toNat_lt.mp early
  have bounded' := (getCurrentEpoch z).toNat_lt
  change (getCurrentEpoch z).toNat < 2 ^ 64 at bounded'
  rw [UInt64.toNat_add, UInt64.toNat_one] at earlyNat
  change w.withdrawableEpoch.toNat < ((getCurrentEpoch z).toNat + 1) % 2 ^ 64 at earlyNat
  rw [Nat.mod_eq_of_lt (by omega)] at earlyNat
  omega

/-- **From PQ, keys missed at an end rise by their slack, one deposit credit and their inflow.**

Each key is appended at the end, or missed: slashed, or not active at the previous epoch.

Each has an exit and is not withdrawn at the end's input, or has none.

Their summed rise is at most their balance above the effective balance, summed.

To that it adds the carry and the deposit churn cap once.

It also adds their summed consolidation inflow, read at the end's input. -/
theorem crossing_rise_sum_of_missed {g z z' : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g z)
    (ok : advanceSlotAcross config checks z = .ok z') (pq : .pq ≤ z.fork)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (sources : ∀ (electra : .pectra ≤ z.fork),
      ∀ c ∈ (z.state.pendingConsolidations electra).data.toList,
        ∃ w, z.state.validators.data[c.sourceIndex.toNat]? = some w ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (M : Finset ValidatorIndex)
    (missed : ∀ v ∈ M, z.state.validators.data.size ≤ v.toNat ∨
      ∃ old, z.state.validators.data[v.toNat]? = some old ∧
      (old.slashed = true ∨ isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false) ∧
      ((old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
          ¬ old.withdrawableEpoch < getCurrentEpoch z.state + 1) ∨
        old.exitEpoch = FAR_FUTURE_EPOCH))
    (room : (activityFixedEpoch z.state).toNat < 2 ^ 64 - 1) :
    let electra : .pectra ≤ z.fork := Nat.le_trans (by decide) pq
    ∑ v ∈ M, (effectiveAt z' v.toNat - effectiveAt z v.toNat) ≤
      ∑ v ∈ M, (actualBalanceAt z v.toNat - effectiveAt z v.toNat) +
        ((z.state.depositBalanceToConsume electra).toNat + depositChurnCap config z.fork) +
        ∑ v ∈ M, ((z.state.pendingConsolidations electra).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then
            consolidationGain z.state (getCurrentEpoch z.state + 1) c
          else 0).sum := by
  intro electra
  obtain ⟨reset, credit, carry, slotR, wd, life, exitsR, activeR, exitAct, creditSum, perKey,
    appended, sizeEq⟩ :=
    crossing_rise_of_missed genesis history ok pq delay next lookahead sources
  set inflow := fun v : ValidatorIndex =>
    ((z.state.pendingConsolidations electra).data.toList.map fun c =>
      if c.targetIndex.toNat = v.toNat then
        consolidationGain z.state (getCurrentEpoch z.state + 1) c
      else 0).sum with inflowDef
  -- Each key rises by at most its slack, its credit and its inflow.
  have each : ∀ v ∈ M, effectiveAt z' v.toNat - effectiveAt z v.toNat ≤
      (actualBalanceAt z v.toNat - effectiveAt z v.toNat) + credit v.toNat + inflow v := by
    intro v member
    rcases missed v member with far | ⟨old, found, miss, -⟩
    · -- An appended key had no effective balance at `z`.
      have effZ : effectiveAt z v.toNat = 0 := by
        simp [effectiveAt, Array.getElem?_eq_none far]
      have rise := appended v far
      rw [effZ]; simp only [inflowDef]; omega
    have effZ : effectiveAt z v.toNat = old.effectiveBalance.toNat := by
      simp [effectiveAt, found]
    rcases perKey v old found miss with kept | top
    · rw [effZ]; omega
    · rw [effZ]; simp only [inflowDef]; omega
  -- The credits of the set are those of its positions, which are not withdrawn at `reset`.
  have epochR : getCurrentEpoch reset = getCurrentEpoch z.state := by
    unfold getCurrentEpoch; rw [slotR]
  have credits : ∑ v ∈ M, credit v.toNat ≤
      (z.state.depositBalanceToConsume electra).toNat + depositChurnCap config z.fork := by
    rw [← Finset.sum_image (f := credit) (g := fun v : ValidatorIndex => v.toNat)
      (fun a _ b _ same => UInt64.toNat_inj.mp same)]
    have bound := creditSum (M.image fun v => v.toNat) (by
      intro i member inside
      obtain ⟨v, inM, rfl⟩ := Finset.mem_image.mp member
      obtain far | ⟨old, found, -, status⟩ := missed v inM
      · omega
      obtain ⟨later, readR, -⟩ := life.validators _ old found
      refine ⟨later, readR, ?_⟩
      rw [epochR]
      rcases status with ⟨exitSet, held⟩ | unset
      · have le := (wd _ old later found readR exitSet).1
        intro early
        exact held (UInt64.lt_of_le_of_lt le early)
      · -- With no exit at `z`, either none at `reset`, or one that only an activated key gets.
        by_cases still : later.exitEpoch = FAR_FUTURE_EPOCH
        · exact not_withdrawn_of_exit_far exitsR readR still _
        · have activated := exitAct _ old later found readR unset still
          exact not_withdrawn_of_activity_kept activeR exitsR found readR unset
            (UInt64.le_trans activated (getCurrentEpoch_le_activityFixedEpoch _)) room)
    rw [carry] at bound
    exact bound
  calc ∑ v ∈ M, (effectiveAt z' v.toNat - effectiveAt z v.toNat)
      ≤ ∑ v ∈ M, ((actualBalanceAt z v.toNat - effectiveAt z v.toNat) + credit v.toNat +
          inflow v) := Finset.sum_le_sum each
    _ = ∑ v ∈ M, (actualBalanceAt z v.toNat - effectiveAt z v.toNat) +
          ∑ v ∈ M, credit v.toNat + ∑ v ∈ M, inflow v := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ _ := by simp only [inflowDef]; omega


/-- **`crossing_rise_sum_of_missed`, with the carry after the slot.**

The missed keys' rise and that carry fit their slack, the carry and the churn cap, and inflow.

So the deposit terms along a run telescope through the carry. -/
theorem crossing_rise_sum_of_missed_carry {g z z' : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g z)
    (ok : advanceSlotAcross config checks z = .ok z') (pq : .pq ≤ z.fork)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (sources : ∀ (electra : .pectra ≤ z.fork),
      ∀ c ∈ (z.state.pendingConsolidations electra).data.toList,
        ∃ w, z.state.validators.data[c.sourceIndex.toNat]? = some w ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (M : Finset ValidatorIndex)
    (missed : ∀ v ∈ M, z.state.validators.data.size ≤ v.toNat ∨
      ∃ old, z.state.validators.data[v.toNat]? = some old ∧
      (old.slashed = true ∨ isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false) ∧
      ((old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
          ¬ old.withdrawableEpoch < getCurrentEpoch z.state + 1) ∨
        old.exitEpoch = FAR_FUTURE_EPOCH))
    (room : (activityFixedEpoch z.state).toNat < 2 ^ 64 - 1) :
    let electra : .pectra ≤ z.fork := Nat.le_trans (by decide) pq
    ∑ v ∈ M, (effectiveAt z' v.toNat - effectiveAt z v.toNat) +
        (if h : .pectra ≤ z'.fork then (z'.state.depositBalanceToConsume h).toNat else 0) ≤
      ∑ v ∈ M, (actualBalanceAt z v.toNat - effectiveAt z v.toNat) +
        ((z.state.depositBalanceToConsume electra).toNat + depositChurnCap config z.fork) +
        ∑ v ∈ M, ((z.state.pendingConsolidations electra).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then
            consolidationGain z.state (getCurrentEpoch z.state + 1) c
          else 0).sum := by
  intro electra
  obtain ⟨reset, credit, carry, slotR, wd, life, exitsR, activeR, exitAct, creditSum, perKey,
    appended, creditCarry, -, -, sizeEq⟩ :=
    crossing_rise_of_missed_carry genesis history ok pq delay next lookahead sources
  set inflow := fun v : ValidatorIndex =>
    ((z.state.pendingConsolidations electra).data.toList.map fun c =>
      if c.targetIndex.toNat = v.toNat then
        consolidationGain z.state (getCurrentEpoch z.state + 1) c
      else 0).sum with inflowDef
  -- Each key rises by at most its slack, its credit and its inflow.
  have each : ∀ v ∈ M, effectiveAt z' v.toNat - effectiveAt z v.toNat ≤
      (actualBalanceAt z v.toNat - effectiveAt z v.toNat) + credit v.toNat + inflow v := by
    intro v member
    rcases missed v member with far | ⟨old, found, miss, -⟩
    · -- An appended key had no effective balance at `z`.
      have effZ : effectiveAt z v.toNat = 0 := by
        simp [effectiveAt, Array.getElem?_eq_none far]
      have rise := appended v far
      rw [effZ]; simp only [inflowDef]; omega
    have effZ : effectiveAt z v.toNat = old.effectiveBalance.toNat := by
      simp [effectiveAt, found]
    rcases perKey v old found miss with kept | top
    · rw [effZ]; omega
    · rw [effZ]; simp only [inflowDef]; omega
  -- The credits of the set are those of its positions, which are not withdrawn at `reset`.
  have epochR : getCurrentEpoch reset = getCurrentEpoch z.state := by
    unfold getCurrentEpoch; rw [slotR]
  have credits : ∑ v ∈ M, credit v.toNat +
        (if h : .pectra ≤ z'.fork then (z'.state.depositBalanceToConsume h).toNat else 0) ≤
      (z.state.depositBalanceToConsume electra).toNat + depositChurnCap config z.fork := by
    rw [← Finset.sum_image (f := credit) (g := fun v : ValidatorIndex => v.toNat)
      (fun a _ b _ same => UInt64.toNat_inj.mp same)]
    have bound := creditCarry (M.image fun v => v.toNat) (by
      intro i member inside
      obtain ⟨v, inM, rfl⟩ := Finset.mem_image.mp member
      obtain far | ⟨old, found, -, status⟩ := missed v inM
      · omega
      obtain ⟨later, readR, -⟩ := life.validators _ old found
      refine ⟨later, readR, ?_⟩
      rw [epochR]
      rcases status with ⟨exitSet, held⟩ | unset
      · have le := (wd _ old later found readR exitSet).1
        intro early
        exact held (UInt64.lt_of_le_of_lt le early)
      · -- With no exit at `z`, either none at `reset`, or one that only an activated key gets.
        by_cases still : later.exitEpoch = FAR_FUTURE_EPOCH
        · exact not_withdrawn_of_exit_far exitsR readR still _
        · have activated := exitAct _ old later found readR unset still
          exact not_withdrawn_of_activity_kept activeR exitsR found readR unset
            (UInt64.le_trans activated (getCurrentEpoch_le_activityFixedEpoch _)) room)
    rw [carry] at bound
    exact bound
  have total := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at total
  simp only [inflowDef] at total ⊢
  omega

end EthLib.Consensus.Models.Network
