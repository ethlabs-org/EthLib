module

public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveTotal
import EthLib.Consensus.Proofs.Transition.BranchLedger

/-!
# What one validator's effective balance moves in a closed run

A closed run starts at `fin` and ends with an epoch, no later than the call's epoch.

`member_moves` bounds the moves of one core member by its own terms in the charge.

`entrant_moves` bounds those of any other validator, with one increment for each end.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety DirectSafety.Apriori.Internal StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {g : ForkedBeaconState preset} {fin state : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, fin⟩}

/-- The path of a present validator along a closed run, with the totals of the run. -/
private theorem closed_path (setup : Setup history state) {m y : BeaconState preset .pq}
    (pre : Run config checks ⟨.pq, fin⟩ ⟨.pq, m⟩)
    (ok : advanceSlotAcross config checks ⟨.pq, m⟩ = .ok ⟨.pq, y⟩)
    (early : (getCurrentEpoch m).toNat ≤ (getCurrentEpoch state).toNat)
    (short : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch state).toNat + 1)
    (cross : getCurrentEpoch m < getCurrentEpoch y) {i : ℕ}
    (inside : i < fin.validators.data.size)
    (present : Present config ⟨.pq, fin⟩ i (getCurrentEpoch y).toNat) :
    ∃ n b gain loss shared debit toll fine,
      PinMoveBand.Path preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.upwardBand
        preset.downwardBand (capAt ⟨.pq, fin⟩ i) (actualBalanceAt ⟨.pq, fin⟩ i)
        (effectiveAt ⟨.pq, fin⟩ i) n b (effectiveAt ⟨.pq, y⟩ i) gain loss shared toll debit fine
        ((pre.snoc (.slot ok)).keyEndRise i) ((pre.snoc (.slot ok)).keyEndFall i) ∧
      n ≤ pinDepth state fin - 1 ∧ gain ≤ runSum (stepGain i) (pre.snoc (.slot ok)) ∧
      loss ≤ runSum (stepLoss i) (pre.snoc (.slot ok)) ∧
      shared ≤ runSum (stepShared i) (pre.snoc (.slot ok)) ∧
      debit ≤ runSum (stepDebit i) (pre.snoc (.slot ok)) ∧
      toll ≤ runSum (stepToll i) (pre.snoc (.slot ok)) ∧
      fine ≤ runSum (stepFine i) (pre.snoc (.slot ok)) := by
  have crossNat := UInt64.lt_iff_toNat_lt.mp cross
  have before : Present config ⟨.pq, fin⟩ i (getCurrentEpoch y).toNat := present
  have prior := followed setup.genesis history pre (Nat.le_refl _) setup.delays setup.twoSlots
    inside before (by dsimp only; omega) (setup.within _ ⟨pre⟩ early)
  have all := prior.step setup.genesis history (.slot ok) (Nat.le_refl _) setup.delays
    setup.twoSlots inside present (Nat.le_refl _) fun stays => absurd cross stays
  obtain ⟨n, b, g1, l1, s1, q1, d1, t1, g', l', s', q', d', t', path, -, -, -, -, count, gains,
    losses, shares, tolls, debits, fines⟩ := all
  refine ⟨n, b, g1, l1, s1, d1, q1, t1, path, ?_, by omega, by omega, by omega, by omega,
    by omega, by omega⟩
  dsimp only at count
  unfold pinDepth
  omega

/-- What a validator loses to missed votes and withdrawals along a closed run. -/
theorem closed_losses (setup : Setup history state) {m y : BeaconState preset .pq}
    (pre : Run config checks ⟨.pq, fin⟩ ⟨.pq, m⟩)
    (ok : advanceSlotAcross config checks ⟨.pq, m⟩ = .ok ⟨.pq, y⟩)
    (early : (getCurrentEpoch m).toNat ≤ (getCurrentEpoch state).toNat) {i : ℕ}
    (inside : i < fin.validators.data.size) :
    runSum (stepLoss i) (pre.snoc (.slot ok)) ≤
      runSum (stepMissed i) (pre.snoc (.slot ok)) + pinDueByCall state fin i := by
  rw [← runSum_add (stepMissed i) (stepPaid i) (stepLoss i) (stepMissed_add_stepPaid i)
    (pre.snoc (.slot ok))]
  exact Nat.add_le_add_left (paid_le_due setup pre early (setup.small inside)) _

/-- **A core member moves by at most its own terms, its shared credits and its slashing.** -/
theorem member_moves (setup : Setup history state)
    -- A run from `fin` leads to `m`, and the next slot step ends an epoch at `y`.
    {m y : BeaconState preset .pq} (pre : Run config checks ⟨.pq, fin⟩ ⟨.pq, m⟩)
    (ok : advanceSlotAcross config checks ⟨.pq, m⟩ = .ok ⟨.pq, y⟩)
    -- That epoch is no later than the call's.
    (early : (getCurrentEpoch m).toNat ≤ (getCurrentEpoch state).toNat)
    (short : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch state).toNat + 1)
    (cross : getCurrentEpoch m < getCurrentEpoch y) {i : ℕ}
    -- The validator is in the registry of `fin` and can't withdraw by then.
    (inside : i < fin.validators.data.size)
    (present : Present config ⟨.pq, fin⟩ i (getCurrentEpoch y).toNat)
    -- No orbit that the window writes holds it at a later end.
    (apart : Apart (pre.snoc (.slot ok)) i) :
    -- Its rises are within its own rise, its shared credits and their tolls.
    (pre.snoc (.slot ok)).keyEndRise i ≤
        pinMemberRise config (Nat.le_refl _) state fin (pinDepth state fin - 1) i +
          runSum (stepShared i) (pre.snoc (.slot ok)) +
            runSum (stepToll i) (pre.snoc (.slot ok)) ∧
      -- Its falls are within its own fall, its slashing debits and their fines.
      (pre.snoc (.slot ok)).keyEndFall i ≤
        pinMemberFall config (Nat.le_refl _) state fin (pinDepth state fin - 1) i +
          runSum (stepDebit i) (pre.snoc (.slot ok)) +
            runSum (stepFine i) (pre.snoc (.slot ok)) := by
  have shallow := setup.shallow
  have call := setup.call
  have depth : pinDepth state fin - 1 =
      (getCurrentEpoch state).toNat + 1 - (getCurrentEpoch fin).toNat := by
    unfold pinDepth
    omega
  obtain ⟨n, b, gain, loss, shared, debit, toll, fine, path, ends, gains, losses, shares, debits,
    tolls, fines⟩ := closed_path setup pre ok early short cross inside present
  have capped : effectiveAt ⟨.pq, fin⟩ i ≤ capAt ⟨.pq, fin⟩ i :=
    setup.effective_le_cap .nil inside
  have own := gains_le setup (pre.snoc (.slot ok)) short inside apart
  have missed := (own_votes setup (pre.snoc (.slot ok)) (ends := pinDepth state fin - 1)
    (floor := pinFloor config (Nat.le_refl _) state fin) inside
    (by dsimp only; omega) apart fun {k} head _ lt total based => floor_le_total setup head (by
      have := UInt64.lt_iff_toNat_lt.mp lt
      dsimp only at this
      omega) based).2
  have lost := closed_losses setup pre ok early inside
  have wide : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.upwardBand := setup.bands.2
  have balance : balanceAt fin i = effectiveAt ⟨.pq, fin⟩ i := rfl
  have cap : PinTerms.capAt ⟨.pq, fin⟩ i = capAt ⟨.pq, fin⟩ i := rfl
  have gainLe : gain ≤ pinMemberGain config (Nat.le_refl _) state fin
    (pinDepth state fin - 1) i := gains.trans own
  have lossLe : loss ≤ pinMemberLoss config (Nat.le_refl _) state fin
    (pinDepth state fin - 1) i := losses.trans (lost.trans (Nat.add_le_add_right missed _))
  unfold pinMemberRise pinMemberFall
  dsimp only
  rw [balance, cap]
  obtain ⟨rises, falls⟩ := path.loud setup.bands.1 capped
  have steps := Nat.mul_le_mul_right preset.EFFECTIVE_BALANCE_INCREMENT.toNat ends
  have most := (path.most capped).2.trans (Nat.mul_le_mul_right (capAt ⟨.pq, fin⟩ i) ends)
  refine ⟨?_, ?_⟩
  · split
    · rename_i quiet
      have once := path.quiet_rise setup.bands.1 wide capped gainLe quiet
      unfold PinMoveBand.quietRise at once
      omega
    · omega
  · split
    · rename_i quiet
      have once := path.quiet_fall setup.bands.1 wide capped lossLe quiet
      unfold PinMoveBand.quietFall at once
      omega
    · omega

/-- **Any present validator moves by at most its credits and debts, and an increment per end.**

Its falls are also at most its stored maximum at each end. -/
theorem entrant_moves (setup : Setup history state) {m y : BeaconState preset .pq}
    (pre : Run config checks ⟨.pq, fin⟩ ⟨.pq, m⟩)
    (ok : advanceSlotAcross config checks ⟨.pq, m⟩ = .ok ⟨.pq, y⟩)
    (early : (getCurrentEpoch m).toNat ≤ (getCurrentEpoch state).toNat)
    (short : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch state).toNat + 1)
    (cross : getCurrentEpoch m < getCurrentEpoch y) {i : ℕ}
    (inside : i < fin.validators.data.size)
    (present : Present config ⟨.pq, fin⟩ i (getCurrentEpoch y).toNat) :
    (pre.snoc (.slot ok)).keyEndRise i ≤ (pinReachedBalance fin i - balanceAt fin i) +
        runSum (stepEarned i) (pre.snoc (.slot ok)) +
          runSum (stepShared i) (pre.snoc (.slot ok)) +
            (pinDepth state fin - 1) * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
      (pre.snoc (.slot ok)).keyEndFall i ≤
        (balanceAt fin i - actualBalanceAt ⟨.pq, fin⟩ i) +
          runSum (stepMissed i) (pre.snoc (.slot ok)) + pinDueByCall state fin i +
            runSum (stepDebit i) (pre.snoc (.slot ok)) +
              (pinDepth state fin - 1) * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
      (pre.snoc (.slot ok)).keyEndFall i ≤ (pinDepth state fin - 1) * capAt ⟨.pq, fin⟩ i := by
  obtain ⟨n, b, gain, loss, shared, debit, toll, fine, path, ends, gains, losses, shares, debits,
    -, -⟩ := closed_path setup pre ok early short cross inside present
  have capped : effectiveAt ⟨.pq, fin⟩ i ≤ capAt ⟨.pq, fin⟩ i :=
    setup.effective_le_cap .nil inside
  have lost := closed_losses setup pre ok early inside
  obtain ⟨rises, falls⟩ := path.loud setup.bands.1 capped
  have steps := Nat.mul_le_mul_right preset.EFFECTIVE_BALANCE_INCREMENT.toNat ends
  have balance : balanceAt fin i = effectiveAt ⟨.pq, fin⟩ i := rfl
  have reached : pinReachedBalance fin i = max (effectiveAt ⟨.pq, fin⟩ i)
    (min (actualBalanceAt ⟨.pq, fin⟩ i) (capAt ⟨.pq, fin⟩ i)) := rfl
  have same : runSum (stepEarned i) (pre.snoc (.slot ok)) =
      runSum (stepGain i) (pre.snoc (.slot ok)) :=
    Nat.le_antisymm
      (runSum_le (stepEarned i) (stepGain i) (fun _ step => (stepEarned_eq i step).le) _)
      (runSum_le (stepGain i) (stepEarned i) (fun _ step => (stepEarned_eq i step).ge) _)
  rw [same, balance, reached]
  exact ⟨by omega, by omega,
    (path.most capped).2.trans (Nat.mul_le_mul_right _ ends)⟩

end EthLib.Consensus.PinMove
