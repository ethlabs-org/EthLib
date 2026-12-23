import PqRing.EntryCredit
import PqRing.EnterCoreControl

namespace EthLib.Consensus.Ring.EntryCredit

open Base Uint64

private def config : Config :=
  { Config.minimal with CORE_SIZE := 3, CONSOLIDATION_CHURN_LIMIT_QUOTIENT := 1 }

private def cap : Gwei := Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA

private def state : BeaconState Preset.minimal .pq := { EnterCoreControl.s0 with
  validators := .ofData #[EnterCoreControl.validatorWith 0 cap, EnterCoreControl.validatorWith 1 cap,
    EnterCoreControl.validatorWith 2 cap, EnterCoreControl.validatorWith 3 257000000000,
    EnterCoreControl.validatorWith 4 514000000000] (by decide)
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  attestingSets := fun _ =>
    Vector.replicate _ ⟨10, ⟨#[0, 1, 4], by decide⟩, ⟨#[], by decide⟩, 0⟩ }

/-- The retained validator keeps the core from refilling during the leak. -/
private def leakUpdate := Consensus.updateCore config state (by decide) 11 [2, 3, 4]

private theorem leakUpdate_ok :
    leakUpdate = .ok ({ state with coreEntryBalance := fun _ => cap }, [4]) := by
  cbv

/-- Start the next update with the core and credit returned during the leak. -/
private def recover (banked : BeaconState Preset.minimal .pq) (kept : List ValidatorIndex) :
    Except AccessorError (BeaconState Preset.minimal .pq) := do
  let set : Consensus.AttestingSet Preset.minimal :=
    ⟨11, ← toAttestingSetIndices kept, ⟨#[], by decide⟩, 0⟩
  return { banked with
    slot := 88
    finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
    attestingSets := fun _ => Vector.replicate _ set }

private def recovered : BeaconState Preset.minimal .pq := { state with
  coreEntryBalance := fun _ => cap
  slot := 88
  finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  attestingSets := fun _ => Vector.replicate _ ⟨11, ⟨#[4], by decide⟩, ⟨#[], by decide⟩, 0⟩ }

private theorem recovered_ok :
    recover { state with coreEntryBalance := fun _ => cap } [4] = .ok recovered := by
  cbv

private theorem entrants_ok :
    Consensus.getCoreEntrants recovered 12 [4] [2, 3, 4] = .ok [2, 3] := by
  -- The deficits differ, so the hash tie breakers do not affect the order.
  have listed : ∃ h k : Nat, ([2, 3, 4] : List ValidatorIndex).filterMapM
      (m := Except AccessorError) (fun index => do
        if ([4] : List ValidatorIndex).contains index then return none
        let validator ← getValidator recovered index
        if validator.exitEpoch != FAR_FUTURE_EPOCH then return none
        return some (← coreRank recovered 12 index validator.effectiveBalance)) =
      .ok [(0, h, 2), (1791000000000, k, 3)] := ⟨_, _, rfl⟩
  obtain ⟨h, k, ranked⟩ := listed
  unfold Consensus.getCoreEntrants
  rw [ranked]
  simp only [bind, Except.bind, pure, Except.pure, Base.mergeSort_eq]
  rw [List.mergeSort_of_pairwise (by simp [List.pairwise_cons, coreRankBefore])]
  rfl

private theorem spendUpdate_ok : Consensus.updateCore config recovered (by decide) 12 [2, 3, 4] =
    .ok ({ recovered with coreEntryBalance := fun _ => 0 }, [2, 3, 4]) := by
  -- Keep the entrant read abstract while reducing the budget and the admission loop.
  have entrants : ∀ (read : List ValidatorIndex → List ValidatorIndex →
      Except AccessorError (List ValidatorIndex)), read [4] [2, 3, 4] = .ok [2, 3] →
      (do
        let next ← read [4] [2, 3, 4]
        let (core, kept) ← Consensus.admitEntrants config recovered 12 [4] next 2305000000000
        return ({ recovered with coreEntryBalance := fun _ => kept }, Base.mergeSort core)) =
        .ok ({ recovered with coreEntryBalance := fun _ => 0 }, [2, 3, 4]) := by
    intro read ok
    rw [ok]
    cbv
  unfold Consensus.updateCore
  have previous : Consensus.getAttestingSet recovered (by decide) 11 =
      .ok ⟨11, ⟨#[4], by decide⟩, ⟨#[], by decide⟩, 0⟩ := by cbv
  have epoch : liftArith (subChecked (12 : UInt64) 1) = .ok 11 := by cbv
  have leak : Consensus.inInactivityLeak recovered = .ok false := by cbv
  have churn : Consensus.getCoreEntryChurnLimitBeforeDrift config recovered = .ok 257000000000 := by
    cbv
  simp only [epoch, previous, leak, churn, bind, Except.bind, pure, Except.pure]
  generalize readEq : Consensus.getCoreEntrants recovered 12 = read
  have ok : read [4] [2, 3, 4] = .ok [2, 3] := readEq ▸ entrants_ok
  have rank := entrants read ok
  cbv
  exact rank

private def spend (banked : BeaconState Preset.minimal .pq) (kept : List ValidatorIndex) :
    Except AccessorError (Gwei × List ValidatorIndex × List ValidatorIndex × Nat × Nat × Gwei) := do
  let recovered ← recover banked kept
  let churn ← Consensus.getCoreEntryChurnLimitBeforeDrift config recovered
  let (out, core) ← Consensus.updateCore config recovered (by decide) 12 [2, 3, 4]
  -- The retained validator does not spend entry credit.
  let balances ← (core.filter (!kept.contains ·)).mapM (effectiveBalanceAt recovered)
  return (banked.coreEntryBalance (by decide), kept, core, (balances.map UInt64.toNat).sum,
    churn.toNat, out.coreEntryBalance (by decide))

/-- Validator 4 stays in the core during the leak, so the core cannot refill.

`update_core` banks `min(2 * 2048, 2048) = 2048` ETH for the two departures.

Before spec c49bb00df the bank was `min(2 * 2048, 8192) = 4096` ETH.

After recovery the current attesting set contains only validator 4, with 514 ETH.

The consolidation quotient is one, so `get_core_entry_churn_limit` gives 257 ETH.

No validator leaves in the recovery update.

Validators 2 and 3 spend `2048 + 257 = 2305` ETH to fill the two seats.

The update leaves no credit. -/
theorem capped_equality :
    (leakUpdate >>= fun (banked, kept) => spend banked kept).toOption =
      some (2048000000000, [4], [2, 3, 4], 2305000000000, 257000000000, 0) ∧
      cap.toNat + 257000000000 = 2305000000000 := by
  rw [leakUpdate_ok]
  constructor
  · simp only [bind, Except.bind, spend, recovered_ok, spendUpdate_ok, pure, Except.pure]
    cbv
  · rfl

end EthLib.Consensus.Ring.EntryCredit
