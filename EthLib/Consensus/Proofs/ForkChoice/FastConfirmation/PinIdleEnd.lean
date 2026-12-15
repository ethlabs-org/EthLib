module

public import EthLib.Consensus.Proofs.StakeFall.Attribution
public import EthLib.Consensus.Proofs.Transition.EffectiveFall
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.Proofs.Transition.RingHolds
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift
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

end EthLib.Consensus.Models.Network
