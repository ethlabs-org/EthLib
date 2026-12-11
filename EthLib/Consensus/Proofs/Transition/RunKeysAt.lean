module

public import EthLib.Consensus.Proofs.Transition.LegacyRequests
public import EthLib.Consensus.Proofs.Transition.RegistryKeysAt
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: along a run, every validator and every builder holds its keys in request form

The upgrade to PQ gives each validator and each builder the request form of its XMSS key.

A slot and a block from PQ keep it, so every state of a run from the upgrade holds it.

That discharges the premise of the lemmas on requests with a legacy key (`LegacyRequests`).
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A step keeps each validator and each builder in request form from PQ.

A slot may cross into PQ, where the upgrade gives them that form.

A block keeps the fork. -/
theorem Step.forkedKeysAt {before after : ForkedBeaconState preset}
    (step : Step config checks before after) (held : ForkedKeysAt before) :
    ForkedKeysAt after := by
  cases step with
  | block engine signed _ ok =>
    intro pq
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact processBlock_registryKeysAt pq run.processedOk (held pq)
  | @slot before after computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- Each upgrade reaches PQ from Heze, or ends before PQ.
    refine processUpgrades_induction (property := ForkedKeysAt) (forked := ⟨before.fork, advanced⟩)
      (fun _ stepOk late => upgradeNext_registryKeysAt_of_pq stepOk late) ?_ upgraded
    intro pq
    exact advanceSlot_registryKeysAt pq advancedOk (held pq)

/-- Along a run from a state that holds its keys from PQ, each state holds them from PQ. -/
theorem Run.forkedKeysAt {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (held : ForkedKeysAt first) : ForkedKeysAt last := by
  induction run with
  | nil => exact held
  | snoc _ step ih => exact step.forkedKeysAt ih

/-- A genesis state is before PQ, so it holds its keys from PQ. -/
theorem Genesis.forkedKeysAt {g : ForkedBeaconState preset} (genesis : Genesis config checks g) :
    ForkedKeysAt g := fun pq => by
  have early := genesis.before
  have altair : Fork.altair ≤ g.fork := Nat.le_trans (by decide) pq
  exact absurd early (Nat.not_lt_of_ge altair)

/-- **Every PQ state of a run from genesis holds each validator and each builder in request form.**

The 48-byte key of each is the request form of its XMSS key (`Validator.KeysAt`, `Builder.KeysAt`).

The PQ upgrade establishes it, and each slot and block keeps it. -/
theorem Run.registryKeysAt {g x : ForkedBeaconState preset} (run : Run config checks g x)
    (genesis : Genesis config checks g) (pq : .pq ≤ x.fork) : RegistryKeysAt x.state :=
  run.forkedKeysAt genesis.forkedKeysAt pq

/-- Along a run from genesis, from PQ each validator of a state holds its keys. -/
theorem Run.validators_keysAt {g : ForkedBeaconState preset} {fork : Fork}
    {state : BeaconState preset fork} (run : Run config checks g ⟨fork, state⟩)
    (genesis : Genesis config checks g) (pq : .pq ≤ fork) :
    ∀ validator ∈ state.validators.data, validator.KeysAt fork :=
  (run.registryKeysAt genesis pq).1

/-- Along a run from genesis, from PQ each builder of a state holds its keys. -/
theorem Run.builders_keysAt {g : ForkedBeaconState preset} {fork : Fork}
    {state : BeaconState preset fork} (run : Run config checks g ⟨fork, state⟩)
    (genesis : Genesis config checks g) (pq : .pq ≤ fork) (gloas : .glamsterdam ≤ fork) :
    ∀ builder ∈ (state.builders gloas).data, builder.KeysAt fork :=
  (run.registryKeysAt genesis pq).2 gloas

/-! ## The requests with a legacy key on the states of a run -/

variable {fork : Fork} {state after : BeaconState preset fork} {g : ForkedBeaconState preset}

/-- On a PQ state of a run from genesis, a legacy key names no validator. -/
theorem Run.findValidatorByPubkey_legacy (run : Run config checks g ⟨fork, state⟩)
    (genesis : Genesis config checks g) (pq : .pq ≤ fork) {pubkey : Cryptography.Bls.BLSPubkey}
    (legacy : isLegacyPubkey pubkey.bytes = true) : findValidatorByPubkey state pubkey = none :=
  Consensus.findValidatorByPubkey_legacy pq (run.validators_keysAt genesis pq) legacy

/-- On a PQ state of a run from genesis, a withdrawal request with a legacy key changes nothing. -/
theorem Run.processWithdrawalRequest_legacy {electra : .pectra ≤ fork}
    {request : WithdrawalRequest} (run : Run config checks g ⟨fork, state⟩)
    (genesis : Genesis config checks g) (pq : .pq ≤ fork)
    (legacy : isLegacyPubkey request.validatorPubkey.bytes = true) :
    processWithdrawalRequest config state electra request = .ok state :=
  Consensus.processWithdrawalRequest_legacy pq (run.validators_keysAt genesis pq) legacy

/-- On a PQ state of a run from genesis, a consolidation request with a legacy key does nothing. -/
theorem Run.processConsolidationRequest_legacy {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} (run : Run config checks g ⟨fork, state⟩)
    (genesis : Genesis config checks g) (pq : .pq ≤ fork)
    (legacy : isLegacyPubkey request.sourcePubkey.bytes = true ∨
      isLegacyPubkey request.targetPubkey.bytes = true)
    (computed : processConsolidationRequest config state electra request = .ok after) :
    after = state :=
  Consensus.processConsolidationRequest_legacy pq (run.validators_keysAt genesis pq) legacy computed

/-- On a PQ state of a run from genesis, a key that is not legacy names a validator by its tail.

The tail is `pubkey[12:]`. -/
theorem Run.pubkey_beq_of_keysAt (run : Run config checks g ⟨fork, state⟩)
    (genesis : Genesis config checks g) (pq : .pq ≤ fork) {validator : Validator}
    (member : validator ∈ state.validators.data) {pubkey : Cryptography.Bls.BLSPubkey}
    (current : isLegacyPubkey pubkey.bytes = false) :
    (validator.pubkey == pubkey) = (validator.xmssPubkey == requestXmssPubkey pubkey.bytes) :=
  Validator.pubkey_beq_of_keysAt pq (run.validators_keysAt genesis pq validator member) current

end EthLib.Consensus
