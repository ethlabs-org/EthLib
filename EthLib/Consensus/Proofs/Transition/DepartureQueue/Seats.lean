module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window

/-!
# Seat bookings in the consolidation queue

From PQ a validator joins the attesting set through `moveToAttestingSet`, which books its seat
balance in the consolidation queue.

In a handover, `replaceAttestingValidator` also ends the first attester record of the replaced
holder at the epoch of that booking.

It is the only writer of an attester record's exit epoch.

So a handover shows in the states as a first record whose exit epoch goes from the far future to
a finite epoch, as a departure shows in the registry.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A handover: a seat holder whose first attester record gains an exit epoch. -/
structure HandoverCharge where
  /-- The position of the replaced holder in the registry. -/
  index : Nat
  /-- The exit epoch that its first record gains. -/
  epoch : Nat
  /-- Its effective balance before the step, in Gwei. -/
  amount : Nat

/-- The handover charges of one step: one per validator whose first attester record has exit
epoch `FAR_FUTURE_EPOCH` before the step and a finite one after it.

Both states are at PQ, or the step charges no handover.

A charge reads the effective balance before the step. -/
def _root_.EthLib.Consensus.Step.handoverCharges {x y : ForkedBeaconState preset}
    (_step : Step config checks x y) : List HandoverCharge :=
  if before : .pq ≤ x.fork then
    if after : .pq ≤ y.fork then
      (getAttesterIndices x.state before).filterMap fun index =>
        match getAttesterRecord? x.state before index, getAttesterRecord? y.state after index with
        | some old, some next =>
          if old.attesterExitEpoch == FAR_FUTURE_EPOCH &&
              next.attesterExitEpoch != FAR_FUTURE_EPOCH then
            some ⟨index.toNat, next.attesterExitEpoch.toNat,
              ((x.state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0⟩
          else none
        | _, _ => none
    else []
  else []

/-- The handover charges of a run, step by step in order. -/
def _root_.EthLib.Consensus.Run.handoverCharges {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → List HandoverCharge
  | _, .nil => []
  | _, .snoc pre step => pre.handoverCharges ++ step.handoverCharges

end EthLib.Consensus.DirectSafety
