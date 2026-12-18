module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepJoint
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinIdleEnd
import EthLib.Consensus.Proofs.Transition.SlashedFlags

/-!
# The deep producer's end bounds

`PinDeepJoint.jointDrift_le_ends` takes `EndsCovered` on every branch run, at a caller's choice.

This file makes the deep producer's choice (pq-orbit-swarm task 350) and proves it.

- `deepUp`: a key covered at an end is upcoming for the end's own fixed epoch and unslashed there.
- `deepRestPart` and `deepFallPart`: the end's kept rise and falls, read at that window.
- The due is `idleFall deepUp`: a missed key's own fall, priced by `idleFall_le_idleDue_on_branch`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 PinDeepJoint

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The keys that the deep producer's end bounds cover at an end's input.

From PQ they are upcoming for the end's own fixed epoch and unslashed at the end's input. -/
def deepUp (x : ForkedBeaconState preset) (v : ValidatorIndex) : Bool :=
  if pq : x.fork = .pq then
    let z := cast (congrArg (BeaconState preset) pq) x.state
    pinUpcomingAt z (activityFixedEpoch z) v.toNat && !((slashedFlagAt z v.toNat).getD false)
  else true

/-- The deep producer's rest part at an end: its kept rise, at the end's own fixed epoch. -/
def deepRestPart (config : Config) (fin : BeaconState preset .pq) (z : BeaconState preset .pq)
    (_ : ReserveParts) : ℕ :=
  (pinEndGainLoss config z fin (activityFixedEpoch z)).keptRise

/-- The deep producer's fall part at an end: its falls, at the end's own fixed epoch. -/
def deepFallPart (config : Config) (fin : BeaconState preset .pq) (z : BeaconState preset .pq)
    (_ : ReserveParts) : ℕ :=
  (pinEndGainLoss config z fin (activityFixedEpoch z)).falls

/-- At a PQ end's input, `deepUp` is upcoming at the end's own window and unslashed. -/
theorem deepUp_pq (z : BeaconState preset .pq) (v : ValidatorIndex) :
    deepUp ⟨.pq, z⟩ v = (pinUpcomingAt z (activityFixedEpoch z) v.toNat &&
      !((slashedFlagAt z v.toNat).getD false)) := by
  simp [deepUp]

/-- **Under `deepUp`, a key's uncovered rise is its rise when it is not upcoming or slashed.**

At a PQ end's input it is `0` for a key upcoming at the end's own window and unslashed.

Otherwise it is the key's whole effective rise over the end. -/
theorem outsideRise_deep_pq (z : BeaconState preset .pq) (v : ValidatorIndex)
    (w : ForkedBeaconState preset) :
    outsideRise deepUp v ⟨.pq, z⟩ w =
      if pinUpcomingAt z (activityFixedEpoch z) v.toNat = true ∧
          (slashedFlagAt z v.toNat).getD false = false then 0
      else effectiveAt w v.toNat - effectiveAt ⟨.pq, z⟩ v.toNat := by
  unfold outsideRise
  rw [deepUp_pq]
  cases pinUpcomingAt z (activityFixedEpoch z) v.toNat <;>
    cases (slashedFlagAt z v.toNat).getD false <;> simp

/-- **A core member withdraws more than the delay after the core's epoch.**

Take a PQ state reached from genesis, with well-formed attesting sets.

A member of its core at an epoch at or after the PQ fork epoch is active then.

So it withdraws more than `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` after that epoch, or never.

Deposits to it are then not credited outside the churn before that. -/
theorem withdrawable_gt_of_coreSetAt {g : ForkedBeaconState preset} {x : BeaconState preset .pq}
    (genesis : Genesis (config := config) (checks := checks) g)
    (run : Run config checks g ⟨.pq, x⟩) (fits : config.UpgradeDelayFits)
    (wf : AttestingSetsWellFormed x) {ep : Epoch} (late : config.PQ_FORK_EPOCH ≤ ep)
    {v : ValidatorIndex} (member : v ∈ coreSetAt x (Nat.le_refl _) ep) :
    ∃ w, x.validators.data[v.toNat]? = some w ∧
      (ep.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < w.withdrawableEpoch.toNat ∨
        w.withdrawableEpoch = FAR_FUTURE_EPOCH) := by
  obtain ⟨w, found, active⟩ :=
    isActiveAt_eq_true_iff.mp (PinBranchDrift.active_of_coreSetAt (Nat.le_refl _) wf member)
  -- The Izar fork epoch is at most the PQ one, so the epoch is past both.
  have izarLate := UInt64.le_trans (run.izarForkEpoch_le_pq genesis (Nat.le_refl _)) late
  exact ⟨w, found, run.withdrawable_gt_of_active genesis fits (fun _ => izarLate) _ w found active⟩

/-- **A withdrawable bound on a key with an assigned exit holds at every later state.**

The registry transport keeps the exit and lets the withdrawable epoch only rise (`RegistryKept`).

So a bound below the withdrawable epoch at `x`, or `FAR_FUTURE_EPOCH` there, holds at `z`. -/
theorem withdrawable_gt_of_kept {f g : Fork} {x : BeaconState preset f} {z : BeaconState preset g}
    (kept : RegistryKept x z) {i : ℕ} {v w : Validator} (atX : x.validators.data[i]? = some v)
    (atZ : z.validators.data[i]? = some w) (exited : v.exitEpoch ≠ FAR_FUTURE_EPOCH) {n : ℕ}
    (gt : n < v.withdrawableEpoch.toNat ∨ v.withdrawableEpoch = FAR_FUTURE_EPOCH) :
    n < w.withdrawableEpoch.toNat ∨ w.withdrawableEpoch = FAR_FUTURE_EPOCH := by
  have le := UInt64.le_iff_toNat_le.mp (kept.withdrawable i v w atX atZ exited).1
  rcases gt with lt | far
  · exact .inl (Nat.lt_of_lt_of_le lt le)
  · refine .inr (UInt64.toNat_inj.mp ?_)
    have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have bounded := w.withdrawableEpoch.toNat_lt
    rw [far, farNat] at le
    change w.withdrawableEpoch.toNat < 2 ^ 64 at bounded
    rw [farNat]
    omega

/-- **`exitsLate`: on a run, each newly assigned exit is one epoch and the lookahead late.**

At each step, a validator the step gives an exit leaves at least that late, or has no activation.

It holds on every run from PQ: `pinExitsLate_of_pq` discharges it (pq-orbit-swarm task 467).

The deep producer reads it from that lemma on its run from the call's split, with no premise.

Every path that assigns an exit in the PQ model meets it.

`initiateValidatorExit` goes through the exit churn (`initiateValidatorExit_exitEpoch_first`).

Slashings, voluntary exits, full-exit and PQ exit requests and ejections all call it.

A queued consolidation goes through its churn (`queueConsolidation_exitEpoch_first`).

A legacy deposit's refund record exits at its epoch, with no activation.

The upgrade to PQ lowers exits to the fork epoch, but only at the crossing, before a PQ run. -/
def PinExitsLate {x y : ForkedBeaconState preset} (run : Run config checks x y) : Prop :=
  ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), run.Contains step →
    ∀ (i : ℕ) (v v' : Validator), u.state.validators.data[i]? = some v →
      w.state.validators.data[i]? = some v' → v.exitEpoch = FAR_FUTURE_EPOCH →
      v'.exitEpoch ≠ FAR_FUTURE_EPOCH →
      (getCurrentEpoch u.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
          v'.exitEpoch.toNat ∨
        v.activationEpoch = FAR_FUTURE_EPOCH

/-- **A key that `deepUp` misses and that is active or idle at the end is slashed or idle.**

An active key is upcoming for the end's own fixed epoch, so `deepUp` misses it only if slashed. -/
theorem slashed_or_idle_of_missed (z : BeaconState preset .pq) {v : ValidatorIndex}
    (missed : deepUp ⟨.pq, z⟩ v = false)
    (activeOrIdle : isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false) :
    (slashedFlagAt z v.toNat).getD false = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false := by
  rcases activeOrIdle with active | idle
  · have up := PinDeepJoint.pinUpcomingAt_of_active_now (getCurrentEpoch_le_activityFixedEpoch z)
      active
    rw [deepUp_pq, up, Bool.true_and] at missed
    exact .inl (by simpa using missed)
  · exact .inr idle

/-- **A key with a positive gated outside rise at a PQ end is missed, and slashed or idle.**

The gate is a positive rise weight, and with it the key is active at the end or idle before.

A positive outside rise means `deepUp` misses it, so `slashed_or_idle_of_missed` applies. -/
theorem slashed_or_idle_of_gated (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
    {v : ValidatorIndex} {weight : ℤ}
    (activeOrIdle : 0 < weight → isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false)
    (pos : 0 < (if 0 < weight then outsideRise deepUp v ⟨.pq, z⟩ w else 0)) :
    deepUp ⟨.pq, z⟩ v = false ∧
      ((slashedFlagAt z v.toNat).getD false = true ∨
        isActiveAt z (getPreviousEpoch z) v.toNat = false) := by
  split at pos
  · rename_i weighted
    have missed : deepUp ⟨.pq, z⟩ v = false := by
      unfold outsideRise at pos
      split at pos
      · assumption
      · exact absurd pos (Nat.lt_irrefl 0)
    exact ⟨missed, slashed_or_idle_of_missed z missed (activeOrIdle weighted)⟩
  · exact absurd pos (Nat.lt_irrefl 0)

-- The first two conjuncts are `end_bounds_own_window`; the third is `balanceAt_le_idleFall`.
/-- **The deep producer's choice covers every end of a branch run.**

It holds for any keys `U`, window `windowEnd` and selector `sel`, with no inflow.

A covered key is upcoming and unslashed, so its rise and its clean fall fit the end's parts.

A missed key's due is its own fall. -/
theorem endsCovered_deep {g : ForkedBeaconState preset}
    {b split last fin : BeaconState preset .pq} {fixedEnd : Epoch}
    (genesis : Genesis (config := config) (checks := checks) g)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (toB : Run config checks g ⟨.pq, b⟩) (toSplit : Run config checks ⟨.pq, b⟩ ⟨.pq, split⟩)
    (hysteresis : Hysteresis b)
    (startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat)
    (splitEpoch : getCurrentEpoch split = getCurrentEpoch b)
    (fixed : fixedEnd ≤ activityFixedEpoch b)
    (full : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
    (within : ∀ (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      full.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
        z.RegistryWithinLimit) (windowEnd : Epoch)
    (U : Finset ValidatorIndex) (sel : ValidatorIndex → ℕ → Bool) :
    EndsCovered config checks fin windowEnd U deepUp (deepRestPart config fin)
      (deepFallPart config fin) (fun _ _ _ => 0) (idleFall deepUp) sel full := by
  intro z w computed member cross
  obtain ⟨riseB, fallB⟩ := end_bounds_own_window (anc := fin) genesis bands withdrawDelay caps
    activation window delays toB toSplit hysteresis startSlot splitEpoch fixed full computed
    member cross (within z w computed member cross)
  refine ⟨fun V _ covered => ?_, fun C _ covered => ?_, fun v _ _ out =>
    balanceAt_le_idleFall deepUp out⟩
  · have upcoming : ∀ v ∈ V, pinUpcomingAt z (activityFixedEpoch z) v.toNat = true := by
      intro v member
      have := covered v member
      rw [deepUp_pq, Bool.and_eq_true] at this
      exact this.1
    simp only [deepRestPart, Nat.sub_zero]
    exact riseB V upcoming
  · have upcoming : ∀ v ∈ C, pinUpcomingAt z (activityFixedEpoch z) v.toNat = true := by
      intro v member
      have := covered v member
      rw [deepUp_pq, Bool.and_eq_true] at this
      exact this.1
    have clean : ∀ v ∈ C,
        ((w.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false := by
      intro v member
      have := covered v member
      rw [deepUp_pq, Bool.and_eq_true, Bool.not_eq_true'] at this
      have kept := slashedFlagAt_advanceSlotAcross computed v.toNat
      simp only [slashedFlagAt] at kept this ⊢
      rw [kept]
      exact this.2
    simp only [deepFallPart]
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) (fallB C upcoming clean)
    omega

/-- **From PQ, an end's gated outside rise fits missed keys' slack, one credit and inflow.**

A key counts only where its rise weight `ρ` is positive, and then it is active there or idle before.

A key with an assigned exit in the end's input registry is not withdrawn there.

A key outside that registry is appended at the end.

The keys that count are missed and slashed or idle, so `crossing_rise_sum_of_missed` bounds them. -/
theorem gatedOutsideRise_le {g : ForkedBeaconState preset} {z : BeaconState preset .pq}
    {w : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨.pq, z⟩)
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (next : (getCurrentEpoch w.state).toNat = (getCurrentEpoch z).toNat + 1)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (sources : ∀ (electra : .pectra ≤ Fork.pq),
      ∀ c ∈ (z.pendingConsolidations electra).data.toList,
        ∃ u, z.validators.data[c.sourceIndex.toNat]? = some u ∧ u.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (room : (activityFixedEpoch z).toNat < 2 ^ 64 - 1)
    (U : Finset ValidatorIndex) (ρ : ValidatorIndex → ℤ)
    (activeOrIdle : ∀ v ∈ U, 0 < ρ v → isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false)
    (held : ∀ v ∈ U, ∀ old, z.validators.data[v.toNat]? = some old →
      old.exitEpoch ≠ FAR_FUTURE_EPOCH → ¬ old.withdrawableEpoch < getCurrentEpoch z + 1) :
    let M := U.filter fun v => 0 < (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0)
    ∑ v ∈ U, (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0) ≤
      ∑ v ∈ M, (actualBalanceAt ⟨.pq, z⟩ v.toNat - effectiveAt ⟨.pq, z⟩ v.toNat) +
        ((z.depositBalanceToConsume (by decide)).toNat + depositChurnCap config Fork.pq) +
        ∑ v ∈ M, ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then
            consolidationGain z (getCurrentEpoch z + 1) c
          else 0).sum := by
  intro M
  -- Only the keys of `M` count.
  rw [← Finset.sum_filter_of_ne (p := fun v => 0 <
    (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0)) (fun _ _ ne => Nat.pos_of_ne_zero ne)]
  -- Each counts its outside rise, a rise since `deepUp` misses it.
  have each : ∀ v ∈ M, (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0) ≤
      effectiveAt w v.toNat - effectiveAt ⟨.pq, z⟩ v.toNat := by
    intro v member
    have pos := (Finset.mem_filter.mp member).2
    have missed := (slashed_or_idle_of_gated z w
      (activeOrIdle v (Finset.mem_filter.mp member).1) pos).1
    split
    · simp [outsideRise, missed]
    · exact Nat.zero_le _
  refine Nat.le_trans (Finset.sum_le_sum each) ?_
  have bound := crossing_rise_sum_of_missed genesis history ok (Nat.le_refl _) delay next lookahead
    sources M (fun v member => by
      obtain ⟨inU, pos⟩ := Finset.mem_filter.mp member
      obtain ⟨-, status⟩ := slashed_or_idle_of_gated z w (activeOrIdle v inU) pos
      by_cases inside : v.toNat < z.validators.data.size
      swap
      · exact .inl (Nat.le_of_not_lt inside)
      refine .inr ⟨z.validators.data[v.toNat], Array.getElem?_eq_getElem inside, ?_, ?_⟩
      · rcases status with flag | idle
        · left
          simpa [slashedFlagAt, Array.getElem?_eq_getElem inside] using flag
        · exact .inr idle
      · by_cases far : z.validators.data[v.toNat].exitEpoch = FAR_FUTURE_EPOCH
        · exact .inr far
        · exact .inl ⟨far, held v inU _ (Array.getElem?_eq_getElem inside) far⟩) room
  exact bound


/-- **`gatedOutsideRise_le`, with the carry after the end.**

The gated outside rise and that carry fit the slack, the carry and churn cap, and the inflow.

So the deposit terms along a run telescope through the carry. -/
theorem gatedOutsideRise_le_carry {g : ForkedBeaconState preset} {z : BeaconState preset .pq}
    {w : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨.pq, z⟩)
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (next : (getCurrentEpoch w.state).toNat = (getCurrentEpoch z).toNat + 1)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (sources : ∀ (electra : .pectra ≤ Fork.pq),
      ∀ c ∈ (z.pendingConsolidations electra).data.toList,
        ∃ u, z.validators.data[c.sourceIndex.toNat]? = some u ∧ u.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (room : (activityFixedEpoch z).toNat < 2 ^ 64 - 1)
    (U : Finset ValidatorIndex) (ρ : ValidatorIndex → ℤ)
    (activeOrIdle : ∀ v ∈ U, 0 < ρ v → isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
      isActiveAt z (getPreviousEpoch z) v.toNat = false)
    (held : ∀ v ∈ U, ∀ old, z.validators.data[v.toNat]? = some old →
      old.exitEpoch ≠ FAR_FUTURE_EPOCH → ¬ old.withdrawableEpoch < getCurrentEpoch z + 1) :
    let M := U.filter fun v => 0 < (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0)
    ∑ v ∈ U, (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0) +
        (if h : .pectra ≤ w.fork then (w.state.depositBalanceToConsume h).toNat else 0) ≤
      ∑ v ∈ M, (actualBalanceAt ⟨.pq, z⟩ v.toNat - effectiveAt ⟨.pq, z⟩ v.toNat) +
        ((z.depositBalanceToConsume (by decide)).toNat + depositChurnCap config Fork.pq) +
        ∑ v ∈ M, ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then
            consolidationGain z (getCurrentEpoch z + 1) c
          else 0).sum := by
  intro M
  -- Only the keys of `M` count.
  rw [← Finset.sum_filter_of_ne (p := fun v => 0 <
    (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0)) (fun _ _ ne => Nat.pos_of_ne_zero ne)]
  -- Each counts its outside rise, a rise since `deepUp` misses it.
  have each : ∀ v ∈ M, (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0) ≤
      effectiveAt w v.toNat - effectiveAt ⟨.pq, z⟩ v.toNat := by
    intro v member
    have pos := (Finset.mem_filter.mp member).2
    have missed := (slashed_or_idle_of_gated z w
      (activeOrIdle v (Finset.mem_filter.mp member).1) pos).1
    split
    · simp [outsideRise, missed]
    · exact Nat.zero_le _
  refine Nat.le_trans (Nat.add_le_add_right (Finset.sum_le_sum each) _) ?_
  have bound := crossing_rise_sum_of_missed_carry genesis history ok (Nat.le_refl _) delay next
    lookahead sources M (fun v member => by
      obtain ⟨inU, pos⟩ := Finset.mem_filter.mp member
      obtain ⟨-, status⟩ := slashed_or_idle_of_gated z w (activeOrIdle v inU) pos
      by_cases inside : v.toNat < z.validators.data.size
      swap
      · exact .inl (Nat.le_of_not_lt inside)
      refine .inr ⟨z.validators.data[v.toNat], Array.getElem?_eq_getElem inside, ?_, ?_⟩
      · rcases status with flag | idle
        · left
          simpa [slashedFlagAt, Array.getElem?_eq_getElem inside] using flag
        · exact .inr idle
      · by_cases far : z.validators.data[v.toNat].exitEpoch = FAR_FUTURE_EPOCH
        · exact .inr far
        · exact .inl ⟨far, held v inU _ (Array.getElem?_eq_getElem inside) far⟩) room
  exact bound

end EthLib.Consensus.Models.Network
