import EthLib.Consensus.Proofs.Transition.UpgradePq
/-! Control for the FfgSlackActive exception.

Checked with `lake env lean` on d46f42d6a: the theorem uses only propext, Classical.choice and
Quot.sound.

When Heze and PQ start at the same boundary, no validator has registered, so the PQ upgrade
gives every active execution-credential validator that has not exited the activation epoch
`FAR_FUTURE_EPOCH`. Its position then leaves the active set of every earlier epoch. -/
namespace EthLib.Consensus
open Base Uint64

theorem control_upgradeToPq_drops_past_activity {preset : Preset} {config : Config}
    {gloas : BeaconState preset .glamsterdam} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq}
    (heze : upgradeToHeze config gloas = .ok pre) (pq : upgradeToPq config pre = .ok post)
    {i : Nat} (inPre : i < pre.validators.data.size)
    (notExited : pre.validators.data[i].exitEpoch = FAR_FUTURE_EPOCH)
    (execution : hasExecutionWithdrawalCredential pre.validators.data[i] = true)
    (activeNow : isActiveValidator pre.validators.data[i] (getCurrentEpoch pre) = true)
    (e : Epoch) (past : e < FAR_FUTURE_EPOCH) :
    ∃ inPost : i < post.validators.data.size,
      isActiveValidatorAtFork .pq post.validators.data[i] e = false := by
  have assigned := upgradeToPq_validators pq
  obtain ⟨size, each⟩ := computeValidators_spec assigned
  have inPost : i < post.validators.data.size := size ▸ inPre
  refine ⟨inPost, ?_⟩
  have step := each i inPre inPost
  -- No validator has registered, so no index signs.
  have noSigner : (pqSignerIndices config.MAX_ACTIVE_VALIDATORS pre
      (pqRegisteredIndices pre)).contains i = false := by
    rw [pqSignerIndices_of_upgradeToHeze heze]; rfl
  have noKey : (pqRegisteredIndices pre).contains i = false := by
    change Except.ok (upgradeHezeFields config gloas) = Except.ok pre at heze
    cases heze; rfl
  simp only [noSigner, noKey] at step
  have w := upgradePqValidator_eq step
  simp only [Bool.false_eq_true, ↓reduceIte, activeNow, notExited, execution,
    beq_self_eq_true, Bool.and_self] at w
  rw [w]
  simp only [isActiveValidatorAtFork, isActiveValidator]
  have : ¬ FAR_FUTURE_EPOCH ≤ e := UInt64.not_le.mpr past
  simp [this]

#print axioms control_upgradeToPq_drops_past_activity
end EthLib.Consensus
