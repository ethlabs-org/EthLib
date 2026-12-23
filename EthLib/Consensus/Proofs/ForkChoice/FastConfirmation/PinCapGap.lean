module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinPartialQueue
public import EthLib.Consensus.Proofs.StakeFall.CapDrop
public import EthLib.Consensus.Proofs.StakeFall.Opening
-- The payment ledger of a run and the balance floor of one block, which are private there.
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinPartialQueue
import all EthLib.Consensus.Proofs.Transition.EffectiveFall
import EthLib.Consensus.Proofs.StakeFall.CapFloor
import EthLib.Consensus.Proofs.StakeFall.RunPath
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.SlotCap
import Batteries.Data.UInt

/-!
# The drop to a lowered maximum, charged once on a run from the finalized state

At Izar an owner can set a validator's stored maximum below its effective balance.

The next epoch end that leaves the band then drops the effective balance to that maximum.

`gapRead` is the part of the drop that the due partial withdrawals do not pay.

Along a run from the finalized state one end at most reads it, so one charge pays it.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinCapGap

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The partial withdrawals of a state's queue for one index that are due by an epoch. -/
def dueBy (fin : ForkedBeaconState preset) (epoch : Epoch) (i : ℕ) : ℕ :=
  if electra : .pectra ≤ fin.fork then
    (((fin.state.pendingPartialWithdrawals electra).data.toList.filter fun w =>
      w.validatorIndex.toNat = i ∧ w.withdrawableEpoch ≤ epoch).map (·.amount.toNat)).sum
  else 0

/-- Whether a validator is unslashed and exits after the state's epoch. -/
def liveAt (z : ForkedBeaconState preset) (i : ℕ) : Bool :=
  (z.state.validators.data[i]?).any fun v =>
    !v.slashed && decide (getCurrentEpoch z.state < v.exitEpoch)

/-- What the due partials do not pay of a drop to the stored maximum, at one epoch end.

`z` is the epoch's last state and `w` the first state of the next epoch.

It is `0` if the maximum is within the downward band and the due partials of the balance.

It is `0` too for an index that the finalized state `fin` does not hold. -/
def gapRead (fin z w : ForkedBeaconState preset) (i : ℕ) : ℕ :=
  let due := dueBy fin (getCurrentEpoch z.state) i
  if i < fin.state.validators.data.size ∧ liveAt z i = true ∧
      effectiveAt w i < effectiveAt z i ∧
      capAt z i + preset.downwardBand + due < effectiveAt z i then
    effectiveAt z i - capAt z i - (if due ≤ preset.downwardBand then 0 else due)
  else 0

/-- `gapRead` at a slot step that ends an epoch; other steps read `0`. -/
def stepGap (fin : ForkedBeaconState preset) (i : ℕ) :
    {x y : ForkedBeaconState preset} → Step config checks x y → ℕ
  | before, after, .slot _ =>
    if getCurrentEpoch before.state < getCurrentEpoch after.state then gapRead fin before after i
    else 0
  | _, _, .block .. => 0

/-- `gapRead` summed over the epoch ends of a run. -/
def runGap (fin : ForkedBeaconState preset) (i : ℕ) {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, .nil => 0
  | _, .snoc pre step => runGap fin i pre + stepGap fin i step

/-- The gaps of joined runs add up. -/
theorem runGap_append (fin : ForkedBeaconState preset) (i : ℕ) {x y z : ForkedBeaconState preset}
    (one : Run config checks x y) (two : Run config checks y z) :
    runGap fin i (one.append two) = runGap fin i one + runGap fin i two := by
  induction two with
  | nil => simp only [Run.append, runGap, Nat.add_zero]
  | snoc pre step ih => simp only [Run.append, runGap, ih, Nat.add_assoc]

/-- The finalized state's effective balance above its balance, if it exceeds the downward band. -/
def openDeficit (fin : ForkedBeaconState preset) (i : ℕ) : ℕ :=
  if preset.downwardBand < effectiveAt fin i - actualBalanceAt fin i then
    effectiveAt fin i - actualBalanceAt fin i
  else 0

/-! ## Arithmetic of one drop -/

/-- A whole number of increments that is not `0` is at least one increment. -/
private theorem inc_le {a b inc : ℕ} (wholeA : a % inc = 0) (wholeB : b % inc = 0) (lt : b < a) :
    inc ≤ a - b :=
  Nat.le_of_dvd (by omega)
    (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero wholeA) (Nat.dvd_of_mod_eq_zero wholeB))

/-- **A drop splits into the reserve's fall, which reads the due partials, and the gap.** -/
theorem fall_split {E C act pen due band inc drop : ℕ} (quarter : 4 * band ≤ inc)
    (positive : 0 < inc) (wholeE : E % inc = 0) (wholeC : C % inc = 0)
    (bound : drop ≤ if E ≤ min (act - pen) C + band then 0
      else E - (min (act - pen) C - min (act - pen) C % inc)) :
    drop ≤ (if E ≤ min act E - (due + pen) + band then 0
        else E - ((min act E - (due + pen)) - (min act E - (due + pen)) % inc)) +
      if C + band + due < E then E - C - (if due ≤ band then 0 else due) else 0 := by
  generalize hlow : min act E - (due + pen) = low
  have lowLe : low ≤ act - pen := by omega
  have lowDue : low ≤ E - due := by omega
  have floorLe := Nat.sub_le low (low % inc)
  rcases Nat.le_total (act - pen) C with reward | capped
  · -- The balance after the rewards is the smaller one.
    rw [Nat.min_eq_left reward] at bound
    have floors := Base.rounded_mono inc lowLe
    split at bound
    · omega
    · rw [ite_eq_right (by omega : ¬ E ≤ low + band)]
      omega
  · rw [Nat.min_eq_right capped, wholeC, Nat.sub_zero] at bound
    split at bound
    · omega
    rename_i below
    have whole := inc_le wholeE wholeC (by omega)
    by_cases covered : C + band + due < E
    · rw [ite_eq_left covered]
      split <;> split <;> omega
    · -- The due partials reach the maximum, up to the band, so their fall reaches it.
      have away : ¬ E ≤ low + band := by omega
      have reach : low - low % inc ≤ C := by
        have mono := Base.rounded_mono inc (show low ≤ C + (inc - 1) by omega)
        have rest : (C + (inc - 1)) % inc = inc - 1 := by
          rw [Nat.add_mod, wholeC, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [ite_eq_right away]
      omega

/-- **Nine gaps cost at most twelve times the excess and the deficit at the finalized state.**

`F` and `A` are the maximum and the balance there, and `C` the maximum at the end.

The maximum at the end is at least `F`, or a balance after the due partials. -/
theorem nine_gap_le {E F A C due band inc : ℕ} (quarter : 4 * band ≤ inc)
    (wholeE : E % inc = 0) (wholeF : F % inc = 0) (wholeC : C % inc = 0)
    (kept : F ≤ C ∨ A ≤ C + due) (open_ : C + band + due < E) :
    9 * (E - C - (if due ≤ band then 0 else due)) ≤
      12 * (if F < E then A - F else 0) + 12 * (if band < E - A then E - A else 0) := by
  have whole := inc_le wholeE wholeC (by omega)
  rcases kept with stored | paid
  · have wholeF' := inc_le wholeE wholeF (by omega)
    rw [ite_eq_left (by omega : F < E)]
    split <;> split <;> omega
  · rw [ite_eq_left (by omega : band < E - A)]
    split <;> omega

/-! ## The invariant along a run from the finalized state -/

private theorem liveAt_iff {z : ForkedBeaconState preset} {i : ℕ} :
    liveAt z i = true ↔ ∃ v, z.state.validators.data[i]? = some v ∧ v.slashed = false ∧
      getCurrentEpoch z.state < v.exitEpoch := by
  unfold liveAt
  cases z.state.validators.data[i]? with
  | none => simp
  | some v => simp

/-- From PQ a validator that is live after a step was live before it, if the state held it. -/
private theorem live_before {m u : ForkedBeaconState preset} (step : Step config checks m u)
    (pq : .pq ≤ m.fork) {i : ℕ} (inside : i < m.state.validators.data.size)
    (live : liveAt u i = true) : liveAt m i = true := by
  obtain ⟨w, atU, clean, exits⟩ := liveAt_iff.mp live
  have found := Array.getElem?_eq_getElem inside
  obtain ⟨w', atU', life⟩ :=
    ((Run.nil.snoc step).registryLifecycle_of_pq (Nat.le_trans (by decide) pq)).validators i _ found
  rw [atU, Option.some.injEq] at atU'
  subst w'
  refine liveAt_iff.mpr ⟨_, found, ?_, ?_⟩
  · cases flag : (m.state.validators.data[i]).slashed
    · rfl
    · obtain ⟨u', read, marked⟩ := step.slashedPersistence i _ found flag
      rw [atU, Option.some.injEq] at read
      subst u'
      rw [clean] at marked
      cases marked
  · have forward := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    have after := UInt64.lt_iff_toNat_lt.mp exits
    rw [UInt64.lt_iff_toNat_lt]
    by_cases set : (m.state.validators.data[i]).exitEpoch = FAR_FUTURE_EPOCH
    · rw [set]
      have := w.exitEpoch.toNat_lt
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      omega
    · rw [← life.exitEpoch set]
      omega

/-- **A validator that reads a gap on a run from PQ is unslashed and not exited at its start.** -/
theorem live_of_runGap {fin y : ForkedBeaconState preset} (pq : .pq ≤ fin.fork)
    (run : Run config checks fin y) {i : ℕ} (nonzero : runGap fin i run ≠ 0) :
    liveAt fin i = true ∧ i < fin.state.validators.data.size := by
  -- A live validator of the run that `fin` holds is live at `fin`.
  have back : ∀ {m : ForkedBeaconState preset} (pre : Run config checks fin m),
      i < fin.state.validators.data.size → liveAt m i = true → liveAt fin i = true := by
    intro m pre inside
    induction pre with
    | nil => exact id
    | snoc pre step ih =>
      exact fun live => ih (live_before step
        (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))
        (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)) live)
  induction run with
  | nil => exact absurd rfl nonzero
  | @snoc m u pre step ih =>
    by_cases earlier : runGap fin i pre = 0
    swap
    · exact ih earlier
    have here : stepGap fin i step ≠ 0 := fun zero => nonzero (by simp [runGap, earlier, zero])
    cases step with
    | block => exact absurd rfl here
    | slot ok =>
      simp only [stepGap] at here
      split at here
      swap
      · exact absurd rfl here
      unfold gapRead at here
      dsimp only at here
      split at here
      swap
      · exact absurd rfl here
      rename_i open_
      exact ⟨back pre open_.1 open_.2.1, open_.1⟩

/-- The due partials of `dueBy` are those that `Run.pinPartialPaid_le_due_of_pq` counts. -/
theorem dueBy_eq {fin : ForkedBeaconState preset} (electra : .pectra ≤ fin.fork) (epoch : Epoch)
    (v : ValidatorIndex) : dueBy fin epoch v.toNat = PinPartialQueue.dueAmount epoch.toNat v
      (fin.state.pendingPartialWithdrawals electra).data.toList := by
  simp only [dueBy, electra, ↓reduceDIte, PinPartialQueue.dueAmount, UInt64.toNat_inj,
    UInt64.le_iff_toNat_le]

/-- What the invariant keeps of one live validator at a state of the run.

`paid` is what the blocks so far paid it from the queue, and `gap` the gaps read so far.

Before the first drop, the balances still compare with those at the finalized state.

After it, the balance and the maximum are within the band and the payments. -/
private def Kept (fin y : ForkedBeaconState preset) (i gap paid : ℕ) : Prop :=
  (gap = 0 ∧ effectiveAt y i = effectiveAt fin i ∧
    (min (actualBalanceAt fin i) (effectiveAt y i) ≤ actualBalanceAt y i + paid ∨
      effectiveAt y i ≤ actualBalanceAt y i + preset.downwardBand + paid) ∧
    (capAt fin i ≤ capAt y i ∨ actualBalanceAt fin i ≤ capAt y i + paid ∨
      effectiveAt y i ≤ capAt y i + preset.downwardBand + paid)) ∨
  (effectiveAt y i ≤ actualBalanceAt y i + preset.downwardBand + paid ∧
    effectiveAt y i ≤ capAt y i + preset.downwardBand + paid)

/-- The bound of the gaps: the excess and the deficit of the finalized state. -/
private def Within (fin : ForkedBeaconState preset) (i gap : ℕ) : Prop :=
  9 * gap ≤ 12 * StakeFall.openingSweepExcessAt fin i + 12 * openDeficit fin i

/-- A block keeps the invariant of a validator that is live after it. -/
private theorem kept_block {g fin : ForkedBeaconState preset} {f : Fork}
    {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
    {signed : SignedBeaconBlock preset f}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨f, s⟩) (pq : .pq ≤ f) (caps : CapOrder preset)
    (due : upgradeDue config ⟨f, s⟩ = false)
    (ok : applySignedBlock config checks engine s signed true = .ok t)
    (within : t.RegistryWithinLimit) {v : ValidatorIndex}
    (inside : v.toNat < s.validators.data.size) (live : liveAt ⟨f, t⟩ v.toNat = true) {gap paid : ℕ}
    (held : Kept fin ⟨f, s⟩ v.toNat gap paid) :
    Kept fin ⟨f, t⟩ v.toNat gap
      (paid + blockQueuePaid (config := config) (checks := checks) s signed.message v) := by
  have izar : .izar ≤ f := Nat.le_trans (by decide) pq
  have liveS := live_before (Step.block engine signed due ok) pq inside live
  obtain ⟨val, found, -, exitS⟩ := liveAt_iff.mp liveS
  obtain ⟨w, atT, clean, exitT⟩ := liveAt_iff.mp live
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
  have processed := run.processedOk
  have inv := reach_invariant genesis history
  have epoch : getCurrentEpoch run.result = getCurrentEpoch s := by
    simp only [getCurrentEpoch, processBlock_slot processed]
  have floor := block_floor caps within inv.balancesMatch inv.exitsOrdered processed found
    (UInt64.lt_of_lt_of_le exitS (inv.exitsOrdered val (Array.mem_of_getElem? found)))
    (fun early => absurd izar (Nat.not_le_of_lt early))
    (fun w' read => by
      rw [show run.result.validators.data[v.toNat]? = some w from atT, Option.some.injEq] at read
      subst w'
      have exits : getCurrentEpoch run.result < w.exitEpoch := exitT
      rwa [epoch] at exits)
    (fun w' read => by
      rw [show run.result.validators.data[v.toNat]? = some w from atT, Option.some.injEq] at read
      subst w'
      exact clean)
  have stored : capAt ⟨f, s⟩ v.toNat ≤ capAt ⟨f, run.result⟩ v.toNat ∨
      actualBalanceAt ⟨f, s⟩ v.toNat ≤ capAt ⟨f, run.result⟩ v.toNat :=
    block_stored izar processed v.toNat
  have same : effectiveAt ⟨f, run.result⟩ v.toNat = effectiveAt ⟨f, s⟩ v.toNat :=
    effectiveKept_processBlock processed v.toNat inside
  have eff : effectiveAt ⟨f, s⟩ v.toNat = val.effectiveBalance.toNat := by
    simp [effectiveAt, found]
  have notDuring : ¬ (.altair ≤ f ∧ f < .izar) := fun h => Nat.not_lt_of_le izar h.2
  rw [← eff, dite_eq_right notDuring, Nat.add_zero] at floor
  dsimp only at floor
  have paidLe := Nat.min_le_left
    (blockQueuePaid (config := config) (checks := checks) s signed.message v)
    (effectiveAt ⟨f, s⟩ v.toNat - preset.MIN_ACTIVATION_BALANCE.toNat)
  unfold Kept at held ⊢
  rw [same]
  generalize blockQueuePaid (config := config) (checks := checks) s signed.message v = more
    at floor paidLe ⊢
  rcases held with ⟨none, origin, low, cap⟩ | ⟨low, cap⟩
  · refine .inl ⟨none, origin, ?_, ?_⟩ <;> omega
  · refine .inr ⟨?_, ?_⟩ <;> omega

/-- **The gaps of one validator along a run from the finalized state are charged once.**

Nine times their sum is at most twelve times its excess and its open deficit there.

The run stays within the withdrawal delay, so its blocks pay only partials that `fin` queued. -/
theorem nine_runGap_le {g fin last : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (pq : .pq ≤ fin.fork)
    (history : Run config checks g fin) (run : Run config checks fin last)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (quarter : 4 * preset.downwardBand ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (aligned : MaxEffectiveBalancesAligned preset) (params : IzarAlignment preset .pq)
    (short : (getCurrentEpoch last.state).toNat ≤ (getCurrentEpoch fin.state).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Each state before the last epoch has its registry within the limit.
    (within : ∀ z : ForkedBeaconState preset, Nonempty (Run config checks fin z) →
      getCurrentEpoch z.state < getCurrentEpoch last.state → z.state.RegistryWithinLimit)
    (v : ValidatorIndex) :
    9 * runGap fin v.toNat run ≤ 12 * StakeFall.openingSweepExcessAt fin v.toNat +
      12 * openDeficit fin v.toNat := by
  by_cases inside : v.toNat < fin.state.validators.data.size
  swap
  · -- An index that the finalized state does not hold reads nothing.
    have zero : ∀ {y : ForkedBeaconState preset} (r : Run config checks fin y),
        runGap fin v.toNat r = 0 := by
      intro y r
      induction r with
      | nil => rfl
      | snoc pre step ih =>
        cases step <;> simp [runGap, stepGap, ih, gapRead, inside]
    rw [zero run]
    exact Nat.zero_le _
  have increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := bands.1
  -- Both balances of every state are whole numbers of increments.
  have whole : ∀ {x : ForkedBeaconState preset}, Run config checks g x → .pq ≤ x.fork →
      effectiveAt x v.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 ∧
        capAt x v.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
    intro x toX pqX
    have izar : .izar ≤ x.fork := Nat.le_trans (by decide) pqX
    have all := (reach_invariant genesis toX).aligned aligned
      fun _ => params (by decide)
    cases found : x.state.validators.data[v.toNat]? with
    | none => simp [effectiveAt, capAt, found]
    | some w =>
      have one := congrArg UInt64.toNat (all.1 w (Array.mem_of_getElem? found))
      have two := congrArg UInt64.toNat (all.2 izar w (Array.mem_of_getElem? found))
      rw [UInt64.toNat_mod] at one two
      exact ⟨by simpa [effectiveAt, found] using one,
        by simpa [capAt, found, withdrawalMaxEffectiveBalance, izar] using two⟩
  suffices main : ∀ {y : ForkedBeaconState preset} (r : Run config checks fin y),
      getCurrentEpoch y.state ≤ getCurrentEpoch last.state →
      Within fin v.toNat (runGap fin v.toNat r) ∧
        (getCurrentEpoch y.state < getCurrentEpoch last.state → liveAt y v.toNat = true →
          Kept fin y v.toNat (runGap fin v.toNat r) (r.pinPartialPaid v)) from
    (main run (UInt64.le_refl _)).1
  intro y r
  induction r with
  | nil =>
    intro _
    refine ⟨by simp [Within, runGap], fun _ _ => .inl ⟨rfl, rfl, .inl ?_, .inl (Nat.le_refl _)⟩⟩
    omega
  | @snoc m u pre step ih =>
    intro high
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have insideM := Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
    have forward := currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps
    obtain ⟨bound, held⟩ := ih (UInt64.le_trans forward high)
    cases step with
    | block engine signed due ok =>
      refine ⟨by simpa only [runGap, stepGap, Nat.add_zero] using bound, fun early live => ?_⟩
      have earlyM := UInt64.lt_of_le_of_lt forward early
      have liveM := live_before (Step.block engine signed due ok) pqM insideM live
      have next := kept_block genesis (history.append pre) pqM caps due ok
        (within _ ⟨pre.snoc (.block engine signed due ok)⟩ early) insideM live
        (held earlyM liveM)
      simpa only [runGap, stepGap, Nat.add_zero, Run.pinPartialPaid, runQueuePaid, stepQueuePaid]
        using next
    | slot ok =>
      have paidEq : (pre.snoc (Step.slot ok)).pinPartialPaid v = pre.pinPartialPaid v := by
        simp only [Run.pinPartialPaid, runQueuePaid, stepQueuePaid, Nat.add_zero]
      by_cases cross : getCurrentEpoch m.state < getCurrentEpoch u.state
      swap
      · -- A slot inside the epoch keeps every balance.
        have same : getCurrentEpoch u.state = getCurrentEpoch m.state :=
          UInt64.le_antisymm (UInt64.not_lt.mp cross) forward
        have gapEq : runGap fin v.toNat (pre.snoc (Step.slot ok)) = runGap fin v.toNat pre := by
          simp only [runGap, stepGap, cross, ↓reduceIte, Nat.add_zero]
        rw [gapEq, paidEq]
        refine ⟨bound, fun early live => ?_⟩
        have before := held (UInt64.lt_of_le_of_lt forward early)
          (live_before (Step.slot ok) pqM insideM live)
        obtain ⟨cached, next, cachedOk, rfl⟩ := advanceSlotAcross_of_same_epoch ok same
        obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
        exact before
      -- The slot ends the epoch of `m`.
      have earlyM := UInt64.lt_of_lt_of_le cross high
      have crossNat := UInt64.lt_iff_toNat_lt.mp earlyM
      have gapEq : runGap fin v.toNat (pre.snoc (Step.slot ok)) =
          runGap fin v.toNat pre + gapRead fin m u v.toNat := by
        simp only [runGap, stepGap, cross, ↓reduceIte]
      rw [gapEq, paidEq]
      -- The run so far paid only partials that are due at `fin` by this epoch.
      have paidLe : pre.pinPartialPaid v ≤ dueBy fin (getCurrentEpoch m.state) v.toNat := by
        rw [dueBy_eq (Nat.le_trans (by decide) pq)]
        exact pre.pinPartialPaid_le_due_of_pq pq _ (by omega) (Nat.le_refl _) v
      have capSame : capAt u v.toNat = capAt m v.toNat := by
        obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
        rw [processUpgrades_eq_of_pq (forked := ⟨m.fork, advanced⟩) pqM upgraded]
        obtain ⟨_, atEnd, same⟩ := StakeFall.slot_max_eq pqM advancedOk v.toNat _
          (Array.getElem?_eq_getElem insideM)
        simp [capAt, atEnd, Array.getElem?_eq_getElem insideM, same]
      have moved := StakeFall.step_effective (Step.slot ok : Step config checks m u) pqM insideM
      have first : u.state.slot % preset.SLOTS_PER_EPOCH = 0 := by
        have next := (advanceSlotAcross_cases ok).1
        have more := UInt64.lt_iff_toNat_lt.mp cross
        rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, next, Nat.succ_div] at more
        have divides : preset.SLOTS_PER_EPOCH.toNat ∣ u.state.slot.toNat := by
          by_contra outside
          rw [next] at outside
          simp [outside] at more
        exact UInt64.toNat_inj.mp (by
          rw [UInt64.toNat_mod, Nat.mod_eq_zero_of_dvd divides]; rfl)
      have banded := hysteresis_of_run_slot genesis bands caps activation (history.append pre) ok
        first
      have near : effectiveAt u v.toNat ≤ actualBalanceAt u v.toNat + preset.downwardBand := by
        have insideU := Nat.lt_of_lt_of_le insideM
          (registryGrows_of_chainSteps (Run.nil.snoc (Step.slot ok)).chainSteps)
        have matched := (reach_invariant genesis
          ((history.append pre).snoc (Step.slot ok))).balancesMatch
        have found := Array.getElem?_eq_getElem insideU
        have read := Array.getElem?_eq_getElem (show v.toNat < u.state.balances.data.size by
          rw [matched]; exact insideU)
        simpa [effectiveAt, actualBalanceAt, found, read] using
          banded.down v.toNat _ _ found read
      by_cases liveM : liveAt m v.toNat = true
      swap
      · -- A validator that is not live reads no gap, and is not live after the slot.
        have zero : gapRead fin m u v.toNat = 0 := by simp [gapRead, liveM]
        rw [zero, Nat.add_zero]
        exact ⟨bound, fun _ live => absurd (live_before (Step.slot ok) pqM insideM live) liveM⟩
      have before := held earlyM liveM
      have izarFin : .izar ≤ fin.fork := Nat.le_trans (by decide) pq
      have wholeM := whole (history.append pre) pqM
      have wholeF := whole history pq
      unfold Kept at before ⊢
      unfold Within at bound ⊢
      rw [capSame]
      rcases before with ⟨none, origin, -, cap⟩ | ⟨-, cap⟩
      · by_cases opened : effectiveAt u v.toNat < effectiveAt m v.toNat ∧
            capAt m v.toNat + preset.downwardBand + dueBy fin (getCurrentEpoch m.state) v.toNat <
              effectiveAt m v.toNat
        · -- The first drop below the band reads its gap.
          have read : gapRead fin m u v.toNat = effectiveAt m v.toNat - capAt m v.toNat -
              (if dueBy fin (getCurrentEpoch m.state) v.toNat ≤ preset.downwardBand then 0
                else dueBy fin (getCurrentEpoch m.state) v.toNat) := by
            simp only [gapRead, inside, liveM, opened, and_self, ↓reduceIte]
          have nine := nine_gap_le (E := effectiveAt m v.toNat) (F := capAt fin v.toNat)
            (A := actualBalanceAt fin v.toNat) (C := capAt m v.toNat)
            (due := dueBy fin (getCurrentEpoch m.state) v.toNat) quarter wholeM.1 wholeF.2 wholeM.2
            (by omega) opened.2
          rw [none, read, Nat.zero_add]
          refine ⟨?_, fun _ _ => .inr ⟨by omega, by omega⟩⟩
          simpa only [StakeFall.openingSweepExcessAt, openDeficit, izarFin, true_and, ← origin]
            using nine
        · have zero : gapRead fin m u v.toNat = 0 := by
            unfold gapRead
            exact ite_eq_right fun h => opened ⟨h.2.2.1, h.2.2.2⟩
          rw [zero, Nat.add_zero]
          refine ⟨bound, fun _ _ => ?_⟩
          rcases moved with same | low
          · refine .inl ⟨none, same.trans origin, .inr (by omega), ?_⟩
            rw [same]
            exact cap
          · rw [capSame] at low
            exact .inr ⟨by omega, by omega⟩
      · -- The maximum is within the band and the payments, so no gap is read.
        have zero : gapRead fin m u v.toNat = 0 := by
          unfold gapRead
          exact ite_eq_right fun h => by omega
        rw [zero, Nat.add_zero]
        refine ⟨bound, fun _ _ => .inr ⟨by omega, ?_⟩⟩
        rcases moved with same | low
        · rw [same]
          exact cap
        · rw [capSame] at low
          omega

/-! ## The presets, and drops on mainnet -/

/-- **Mainnet and minimal meet every preset premise of the pin's charge for these drops.**

The withdrawal delay is `256` epochs in both configurations, more than the `3` that depth 4 needs.
-/
theorem premises_mainnet_minimal :
    (Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR ∧
      4 * Preset.mainnet.downwardBand ≤ Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
      MaxEffectiveBalancesAligned Preset.mainnet ∧ IzarAlignment Preset.mainnet .pq ∧
      3 ≤ Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) ∧
    (Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ Preset.minimal.MAX_EFFECTIVE_BALANCE_IZAR ∧
      4 * Preset.minimal.downwardBand ≤ Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
      MaxEffectiveBalancesAligned Preset.minimal ∧ IzarAlignment Preset.minimal .pq ∧
      3 ≤ Config.minimal.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) := by
  unfold MaxEffectiveBalancesAligned IzarAlignment
  decide

/-- The fall read at the maximum is exact where the fall and the gap together count too much.

A validator has 2,048 ETH effective, a balance of 2,040 ETH and a maximum of 1,948 ETH.

After a penalty of 0.01 ETH the update sets it to 1,948 ETH, so it falls by 100 ETH.

The fall read at 2,039.99 ETH is 9 ETH, and the gap from the balance to the maximum is 92 ETH.

Their sum is 101 ETH; the fall read at the maximum is 100 ETH. -/
theorem fall_at_maximum_mainnet :
    updatedEffectiveBalance Preset.mainnet (1948 * 10 ^ 9) (203999 * 10 ^ 7) (2048 * 10 ^ 9) =
        .ok (1948 * 10 ^ 9) ∧
      StakeFall.bandFall Preset.mainnet (2048 * 10 ^ 9) (203999 * 10 ^ 7) +
        (2040 * 10 ^ 9 - 1948 * 10 ^ 9) = 101 * 10 ^ 9 ∧
      StakeFall.bandFall Preset.mainnet (2048 * 10 ^ 9)
        (min (2040 * 10 ^ 9 - 10 ^ 7) (1948 * 10 ^ 9)) = 100 * 10 ^ 9 :=
  ⟨rfl, by decide, by decide⟩

/-- The end's falls alone miss a drop to a lowered maximum.

A validator has 8,192 ETH effective, the same balance and a maximum of 100 ETH.

A deposit of 2 ETH at the epoch end leaves the band, so the update sets it to 100 ETH.

It falls by 8,092 ETH, but the fall read at its balance less a penalty of 0.01 ETH is zero. -/
theorem falls_miss_drop_mainnet :
    updatedEffectiveBalance Preset.mainnet (100 * 10 ^ 9) (819399 * 10 ^ 7) (8192 * 10 ^ 9) =
        .ok (100 * 10 ^ 9) ∧
      StakeFall.bandFall Preset.mainnet (8192 * 10 ^ 9) (8192 * 10 ^ 9 - 10 ^ 7) = 0 :=
  ⟨rfl, by decide⟩

end EthLib.Consensus.Models.Network.PinCapGap
