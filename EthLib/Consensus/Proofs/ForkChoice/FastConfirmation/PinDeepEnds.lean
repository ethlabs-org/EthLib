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
  exact ⟨w, found, run.withdrawable_gt_of_active genesis fits (fun _ => late) _ w found active⟩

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
    (within : ∀ z : BeaconState preset .pq, Nonempty (Run config checks ⟨.pq, split⟩ ⟨.pq, z⟩) →
      z.RegistryWithinLimit)
    (full : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩) (windowEnd : Epoch)
    (U : Finset ValidatorIndex) (sel : ValidatorIndex → ℕ → Bool) :
    EndsCovered config checks fin windowEnd U deepUp (deepRestPart config fin)
      (deepFallPart config fin) (fun _ _ _ => 0) (idleFall deepUp) sel full := by
  intro z w computed member cross
  obtain ⟨pre, -, -⟩ := Run.contains_split full (Step.slot computed) member
  obtain ⟨riseB, fallB⟩ := end_bounds_own_window (anc := fin) genesis bands withdrawDelay caps
    activation window delays toB toSplit hysteresis startSlot splitEpoch fixed full computed
    member cross (within z ⟨pre⟩)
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

end EthLib.Consensus.Models.Network
