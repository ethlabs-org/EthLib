module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Transition.UpgradePq

/-!
# Validators at the Heze to PQ boundary

The registry keeps its indices, BLS keys, credentials, effective balances and slashing flags.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- When the same boundary upgrades Gloas through Heze to PQ, no validator has registered. -/
theorem pqSignerIndices_of_upgradeToHeze {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (ok : upgradeToHeze config pre = .ok post) (cap : UInt64) :
    pqSignerIndices cap post (pqRegisteredIndices post) = ∅ := by
  change Except.ok (upgradeHezeFields config pre) = Except.ok post at ok
  cases ok
  have empty : pqRegisteredIndices (upgradeHezeFields config pre) = ∅ := rfl
  rw [empty]
  have absent (i : Nat) : (∅ : Std.TreeSet Nat).contains i = false := rfl
  have noCandidates (xs : List (Validator × Nat)) : xs.filter (fun _ => false) = [] := by
    simp
  simp [pqSignerIndices, absent, noCandidates]

/-- Each index of the old registry maps to the validator assigned that index's role. -/
theorem computeValidators_spec {pre : BeaconState preset .hegota} {out : Array Validator}
    (ok : computeValidators cap delay pre = .ok out) :
    out.size = pre.validators.data.size ∧
      ∀ (i : Nat) (hi : i < pre.validators.data.size) (ho : i < out.size),
        let keys := pqRegisteredIndices pre
        upgradePqValidator (getCurrentEpoch pre) delay ((pqSignerIndices cap pre keys).contains i)
          (keys.contains i) pre.validators.data[i] = .ok out[i] := by
  unfold computeValidators at ok
  obtain ⟨len, mapped⟩ := array_mapM_ok ok
  refine ⟨by simpa using len, fun i hi ho => ?_⟩
  have atIndex := mapped i (by simpa using hi) ho
  rw [Array.getElem_zipIdx] at atIndex
  simpa using atIndex

/-- Only epochs can change, and the role of the validator fixes all four epochs. -/
theorem upgradePqValidator_eq {v w : Validator} {epoch delay : Epoch} {signer registered : Bool}
    (ok : upgradePqValidator epoch delay signer registered v = .ok w) :
    w = if signer then v else if registered then
        { v with activationEligibilityEpoch := epoch, activationEpoch := FAR_FUTURE_EPOCH }
      else if isActiveValidator v epoch && v.exitEpoch == FAR_FUTURE_EPOCH &&
          hasExecutionWithdrawalCredential v then { v with activationEpoch := FAR_FUTURE_EPOCH }
      else { v with exitEpoch := min v.exitEpoch epoch, withdrawableEpoch :=
        if v.slashed then v.withdrawableEpoch else min (epoch + delay) v.withdrawableEpoch } := by
  cases signer <;> cases registered <;>
    simp only [upgradePqValidator, Bool.false_eq_true, ite_false, ite_true, pure, Except.pure,
      Except.ok.injEq] at ok ⊢ <;> try exact ok.symm
  cases ha : (isActiveValidator v epoch && v.exitEpoch == FAR_FUTURE_EPOCH &&
      hasExecutionWithdrawalCredential v) <;>
    simp only [ha, Bool.false_eq_true, ite_false, ite_true, Except.ok.injEq] at ok ⊢ <;>
    try exact ok.symm
  cases h : v.slashed <;> by_cases fit : epoch.toNat + delay.toNat < 2 ^ 64 <;>
    simp [h, liftAccessor, liftArith, addChecked, fit, Except.mapError, bind, Except.bind] at ok ⊢
    <;> exact ok.symm

/-- At every old index the four fields outside the epoch assignments remain equal. -/
theorem computeValidators_kept {pre : BeaconState preset .hegota} {out : Array Validator}
    (ok : computeValidators cap delay pre = .ok out) (i : Nat) (hi : i < pre.validators.data.size)
    (ho : i < out.size) :
    let v := pre.validators.data[i]
    let w := out[i]
    w.pubkey = v.pubkey ∧ w.withdrawalCredentials = v.withdrawalCredentials ∧
      w.effectiveBalance = v.effectiveBalance ∧ w.slashed = v.slashed := by
  dsimp only
  rw [upgradePqValidator_eq ((computeValidators_spec ok).2 i hi ho)]
  split <;> (try split) <;> (try split) <;> simp

/-- A successful upgrade to PQ assigns the validators that `computeValidators` gives. -/
theorem upgradeToPq_validators {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    computeValidators config.MAX_ACTIVE_VALIDATORS
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre = .ok post.validators.data := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, computed, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, rfl⟩ := ok
    exact computed
  · simp [liftSsz, Except.mapError, bind, Except.bind] at ok

/-- A successful upgrade to PQ carries the balances. -/
theorem upgradeToPq_balances {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.balances.data = pre.balances.data := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, rfl⟩ := ok
    rfl
  · simp [liftSsz, Except.mapError, bind, Except.bind] at ok

/-- A successful upgrade to PQ keeps the builders, their payments and withdrawals, and the slots.

It keeps the latest bid but for its blob commitments, whose list it carries to the PQ bound. -/
theorem upgradeToPq_builderFields {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.slot = pre.slot ∧ post.latestBlockHeader = pre.latestBlockHeader ∧
      post.builders (by decide) = pre.builders (by decide) ∧
      post.builderPendingPayments (by decide) = pre.builderPendingPayments (by decide) ∧
      post.builderPendingWithdrawals (by decide) = pre.builderPendingWithdrawals (by decide) ∧
      post.latestExecutionPayloadBid (by decide) =
        { pre.latestExecutionPayloadBid (by decide) with
          blobKzgCommitments := carryList (by decide)
            (pre.latestExecutionPayloadBid (by decide)).blobKzgCommitments } := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, rfl⟩ := ok
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [liftSsz, Except.mapError, bind, Except.bind] at ok

/-- A successful upgrade to PQ draws its lookahead on the upgraded state.

The draw reads the registry, the mixes and the slot, which the upgrade has set, not the lookahead.
-/
theorem upgradeToPq_proposerLookahead {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, _, drawn, rfl⟩ := ok
    exact drawn
  · simp [liftSsz, Except.mapError, bind, Except.bind] at ok

end EthLib.Consensus
