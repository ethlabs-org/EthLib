module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverExits
import EthLib.Consensus.Proofs.Transition.AttestingSetsSized
import EthLib.Consensus.Proofs.Transition.ValidatorCaps

/-!
# Proofs: the stake ceiling of honest checkpoint states from PQ

`CheckpointStakeCeiling` bounds the active stake of each honest checkpoint state up to a time.

From PQ the active validators of a state at an epoch are the members of its attesting set.

A run from genesis keeps each attesting set within `CORE_SIZE` and `ORBIT_SIZE` validators, and each
effective balance within `MAX_EFFECTIVE_BALANCE_PQ`.

Each honest checkpoint state follows from genesis by a run, so its active stake is at most
`(CORE_SIZE + ORBIT_SIZE) * MAX_EFFECTIVE_BALANCE_PQ`.

On mainnet and minimal that is `8192 * 8192 * 10^9` Gwei, below `2 * 10^17`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock
    assignment genesisTimeMs) J}

/-- From PQ, a state with sized attesting sets lists at most `CORE_SIZE + ORBIT_SIZE` validators as
active at an epoch. -/
theorem card_getActiveValidatorIndices_le_of_sized (pq : .pq ≤ fork)
    {state : BeaconState preset fork} (sized : AttestingSetsSized config state) (epoch : Epoch) :
    (getActiveValidatorIndices state epoch).toFinset.card ≤
      config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat := by
  refine (List.toFinset_card_le _).trans ?_
  unfold getActiveValidatorIndices
  simp only [pq, ↓reduceDIte]
  split
  · rename_i attestingSet setOk
    rw [AttestingSet.members, (List.mergeSort_perm _ _).length_eq, List.length_append,
      Array.length_toList, Array.length_toList]
    have := sized pq epoch attestingSet setOk
    omega
  · simp

/-- From PQ, a run from genesis caps the active stake of honest checkpoint states.

The cap is at least `CORE_SIZE + ORBIT_SIZE` validators at `MAX_EFFECTIVE_BALANCE_PQ` each. -/
theorem CheckpointStakeCeiling.of_run_of_pq {anchor : Store preset fork} {cap last : Nat}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
    (pq : .pq ≤ fork) (caps : CapOrder preset)
    (fits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_PQ.toNat ≤ cap) :
    CheckpointStakeCeiling (e := e) cap last := by
  intro w member k checkpoint state _ stateOk
  -- The checkpoint state follows from genesis, which is before PQ.
  obtain ⟨run⟩ := Execution.run_to_checkpointState anchored start pre pq member stateOk
  have early : g.fork < .pq := by
    rw [genesis.phase0]
    decide
  -- Its active validators number at most `CORE_SIZE + ORBIT_SIZE`.
  have count := card_getActiveValidatorIndices_le_of_sized pq
    (run.attestingSetsSized_of_lt early) (getCurrentEpoch state)
  -- Each effective balance is at most the PQ cap.
  have capped : ∀ index, balanceAt state index ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
    intro index
    unfold balanceAt
    cases found : state.validators.data[index]? with
    | none => simp
    | some validator =>
      have bound := UInt64.le_iff_toNat_le.mp
        (run.effectiveBalance_capped genesis caps validator (Array.mem_of_getElem? found))
      simpa [capMaxAt, pq] using bound
  unfold ActiveStakeAtMost stake
  exact ((Finset.sum_le_sum fun v _ => capped v.toNat).trans_eq
    (Finset.sum_const_nat fun _ _ => rfl)).trans
    ((Nat.mul_le_mul_right _ count).trans fits)

/-- On mainnet the attesting sets at the PQ cap hold at most `2 * 10^17` Gwei. -/
theorem checkpointStakeFits_mainnet :
    (Config.mainnet.CORE_SIZE.toNat + Config.mainnet.ORBIT_SIZE.toNat) *
      Preset.mainnet.MAX_EFFECTIVE_BALANCE_PQ.toNat ≤ 2 * 10 ^ 17 := by
  decide

/-- On minimal the attesting sets at the PQ cap hold at most `2 * 10^17` Gwei. -/
theorem checkpointStakeFits_minimal :
    (Config.minimal.CORE_SIZE.toNat + Config.minimal.ORBIT_SIZE.toNat) *
      Preset.minimal.MAX_EFFECTIVE_BALANCE_PQ.toNat ≤ 2 * 10 ^ 17 := by
  decide

end EthLib.Consensus.Models.Network
