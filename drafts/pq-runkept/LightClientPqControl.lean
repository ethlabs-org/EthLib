import EthLib.Consensus.Proofs.LightClient.Sync
import EthLib.Consensus.Proofs.LightClient.Containers

/-! Controls for the PQ restriction of the light client statements: each old statement fails at PQ. -/

namespace EthLib.Consensus.PqLightClientControl

open Base

-- 1. The light client refuses PQ: every check that starts with `requireFork` fails there.
theorem requireFork_pq : LightClientError.requireFork .pq = .error (.forkNotSpecified .pq) := by
  decide

-- 2. So applying an update never succeeds at PQ, although `.altair ≤ .pq` holds.
--    The old `applyLightClientUpdate_eq_ok_iff` read only `.altair ≤ fork` for the fork.
theorem apply_pq_never_ok {preset : Preset} (store : LightClientStore preset .pq)
    (update : LightClientUpdate preset .pq) (after : LightClientStore preset .pq) :
    applyLightClientUpdate store update ≠ .ok after ∧ Fork.altair ≤ Fork.pq := by
  refine ⟨?_, by decide⟩
  intro h
  simp [applyLightClientUpdate, LightClientError.requireFork, bind, Except.bind,
    show ¬ (Fork.altair ≤ Fork.pq ∧ Fork.pq < Fork.pq) by decide] at h

-- 3. Validating an update never succeeds at PQ either.
theorem validate_pq_never_ok {preset : Preset} {config : Config} {checks : SignatureChecks}
    (store : LightClientStore preset .pq) (update : LightClientUpdate preset .pq) (slot : Slot)
    (root : Root) : validateLightClientUpdate config checks store update slot root ≠ .ok () := by
  intro h
  simp [validateLightClientUpdate, LightClientError.requireFork, bind, Except.bind,
    show ¬ (Fork.altair ≤ Fork.pq ∧ Fork.pq < Fork.pq) by decide] at h

-- 4. The PQ state has no sync committee fields, so no index of the state type names them.
theorem pq_state_has_no_sync_committees :
    "current_sync_committee" ∉ BeaconState.names .pq ∧
      "next_sync_committee" ∉ BeaconState.names .pq := by
  decide

-- 5. The signed bid of a PQ body is name 7; the old statement said 8 from Heze on.
theorem pq_signed_bid_index :
    (BeaconBlockBody.names .pq).idxOf? "signed_execution_payload_bid" = some 7 ∧
      (7 : Nat) ≠ 8 := by
  decide

-- 6. The old `forkAtEpoch_started`, without `fork < .pq`, is false.
--    A schedule ordered from Capella to Heze may still put PQ at epoch 0, before Gloas.
def schedule : Config :=
  { Config.minimal with
    CAPELLA_FORK_EPOCH := 1, DENEB_FORK_EPOCH := 1, ELECTRA_FORK_EPOCH := 1,
    FULU_FORK_EPOCH := 1, GLOAS_FORK_EPOCH := 1, HEZE_FORK_EPOCH := 1, PQ_FORK_EPOCH := 0 }

theorem old_forkAtEpoch_started_false :
    ¬ ∀ (config : Config) (epoch : Epoch) (fork : Fork), config.forkAtEpoch epoch = fork →
      (config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH ∧
        config.DENEB_FORK_EPOCH ≤ config.ELECTRA_FORK_EPOCH ∧
        config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH ∧
        config.FULU_FORK_EPOCH ≤ config.GLOAS_FORK_EPOCH ∧
        config.GLOAS_FORK_EPOCH ≤ config.HEZE_FORK_EPOCH) →
      (.glamsterdam ≤ fork → config.GLOAS_FORK_EPOCH ≤ epoch) := by
  intro old
  have scheduled : schedule.forkAtEpoch 0 = .pq := by decide
  have started := old schedule 0 .pq scheduled (by decide) (by decide)
  exact absurd started (by decide)

end EthLib.Consensus.PqLightClientControl

#print axioms EthLib.Consensus.PqLightClientControl.requireFork_pq
#print axioms EthLib.Consensus.PqLightClientControl.apply_pq_never_ok
#print axioms EthLib.Consensus.PqLightClientControl.validate_pq_never_ok
#print axioms EthLib.Consensus.PqLightClientControl.pq_state_has_no_sync_committees
#print axioms EthLib.Consensus.PqLightClientControl.pq_signed_bid_index
#print axioms EthLib.Consensus.PqLightClientControl.old_forkAtEpoch_started_false
