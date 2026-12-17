module

public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Withdrawal credentials through the PQ upgrade

The upgrade keeps all 32 bytes of every validator's withdrawal credentials, padding included.

See 9950691c4 izar/fork.md:226–276, where `compute_validators` copies `withdrawal_credentials`.

`process_validator_pq_registrations` records thresholds and moves balances.

It writes only effective balances, so no prefix changes, and a `0x00` validator stays `0x00`.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- Every position of `t` holds the withdrawal credentials of the same position of `s`. -/
abbrev CredentialsKept (s t : BeaconState preset fork) : Prop :=
  ∀ i : Nat, (t.validators.data[i]?).map (fun v : Validator => v.withdrawalCredentials) =
    (s.validators.data[i]?).map (fun v : Validator => v.withdrawalCredentials)

theorem CredentialsKept.refl (s : BeaconState preset fork) : CredentialsKept s s :=
  fun _ => rfl

theorem CredentialsKept.trans {s t u : BeaconState preset fork} (first : CredentialsKept s t)
    (second : CredentialsKept t u) : CredentialsKept s u :=
  fun i => (second i).trans (first i)

/-- A write of one validator that keeps its credentials keeps those of every position. -/
theorem CredentialsKept.setValidator {s t : BeaconState preset fork} {i : ValidatorIndex}
    {v w : Validator} (found : getValidator s i = .ok v) (set : s.setValidator i w = .ok t)
    (same : w.withdrawalCredentials = v.withdrawalCredentials) : CredentialsKept s t := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  rw [getValidator_eq_ok_iff] at found
  intro j
  by_cases here : i.toNat = j
  · subst here
    simp [BeaconState.putValidator, found, same]
  · simp [BeaconState.putValidator, here]

/-- A raised balance keeps every validator. -/
theorem CredentialsKept.increaseBalance {s t : BeaconState preset fork} {i : ValidatorIndex}
    {delta : Gwei} (ok : increaseBalance s i delta = .ok t) : CredentialsKept s t := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  exact fun _ => rfl

/-- A lowered balance keeps every validator. -/
theorem CredentialsKept.decreaseBalance {s t : BeaconState preset fork} {i : ValidatorIndex}
    {delta : Gwei} (ok : decreaseBalance s i delta = .ok t) : CredentialsKept s t := by
  obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  exact fun _ => rfl

/-- A transfer of the upgrade writes balances and effective balances only. -/
theorem applyUpgradeConsolidation_credentials {s t : BeaconState preset .hegota}
    {source target : ValidatorIndex} {amount : Gwei}
    (ok : applyUpgradeConsolidation s source target amount = .ok t) : CredentialsKept s t := by
  unfold applyUpgradeConsolidation at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨s1, inc, s2, dec, sv, svOk, b, -, ok⟩ := ok
  split at ok
  · cases ok
  simp only [bind_ok_iff] at ok
  obtain ⟨s3, set1, tv, tvOk, b', -, set2⟩ := ok
  exact (CredentialsKept.increaseBalance inc).trans <| (CredentialsKept.decreaseBalance dec).trans <|
    (CredentialsKept.setValidator svOk set1 rfl).trans (CredentialsKept.setValidator tvOk set2 rfl)

/-- One pass of the transfers keeps the credentials, whether it applies a transfer or not. -/
theorem applyCappedConsolidation_credentials {thresholds : Std.TreeMap Nat Gwei}
    {s t : BeaconState preset .hegota} {applied applied' : List (ValidatorIndex × ValidatorIndex × Gwei)}
    {pair : ValidatorIndex × ValidatorIndex}
    (ok : applyCappedConsolidation thresholds (s, applied) pair = .ok (t, applied')) :
    CredentialsKept s t := by
  unfold applyCappedConsolidation at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨src, -, ok⟩ := ok
  -- Each early return leaves the state as it is.
  have back {u} (done : (pure (s, applied) : Except AccessorError _) = .ok (u, applied')) :
      CredentialsKept s u := by
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, -⟩ := done
    exact .refl s
  split at ok
  · exact back ok
  split at ok
  · exact back ok
  simp only [bind_ok_iff] at ok
  obtain ⟨room, -, ok⟩ := ok
  split at ok
  · exact back ok
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨own, -, s', moved, rfl, -⟩ := ok
  exact applyUpgradeConsolidation_credentials moved

/-- The threshold pass records thresholds and leaves the state as it is. -/
theorem upgradeCredentials_state {pre creds : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei} (ok : upgradeCredentials pre = .ok (creds, thresholds)) :
    creds = pre := by
  unfold upgradeCredentials at ok
  rw [← Array.foldlM_toList] at ok
  -- Each step returns the state it reads.
  suffices kept : ∀ (rs : List ValidatorPQRegistration) (s : BeaconState preset .hegota) acc
      {t th}, rs.foldlM upgradeCredentialsStep (s, acc) = .ok (t, th) → t = s from
    kept _ _ _ ok
  intro rs
  induction rs with
  | nil =>
    intro s acc t th done
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
    exact done.1.symm
  | cons r rs ih =>
    intro s acc t th done
    simp only [List.foldlM_cons, bind_ok_iff] at done
    obtain ⟨⟨s', acc'⟩, step, rest⟩ := done
    unfold upgradeCredentialsStep at step
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at step
    obtain ⟨-, -, -, -, rfl, -⟩ := step
    exact ih s acc' rest

/-- `process_validator_pq_registrations` keeps every validator's credentials. -/
theorem processValidatorPqRegistrations_credentials {pre merged : BeaconState preset .hegota}
    {thresholds : Std.TreeMap Nat Gwei}
    (ok : processValidatorPqRegistrations pre = .ok (merged, thresholds)) :
    CredentialsKept pre merged := by
  unfold processValidatorPqRegistrations at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨⟨creds, recorded⟩, credsOk, ⟨moved, applied⟩, fold, done⟩ := ok
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
  obtain ⟨rfl, -⟩ := done
  obtain rfl := upgradeCredentials_state credsOk
  -- Each pass over a pair keeps the credentials.
  suffices kept : ∀ (pairs : List (ValidatorIndex × ValidatorIndex)) (s : BeaconState preset .hegota)
      acc {t acc'}, pairs.foldlM (applyCappedConsolidation recorded) (s, acc) = .ok (t, acc') →
      CredentialsKept s t from
    kept _ _ _ fold
  intro pairs
  induction pairs with
  | nil =>
    intro s acc t acc' done
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, -⟩ := done
    exact .refl s
  | cons pair pairs ih =>
    intro s acc t acc' done
    simp only [List.foldlM_cons, bind_ok_iff] at done
    obtain ⟨⟨s', acc''⟩, step, rest⟩ := done
    exact (applyCappedConsolidation_credentials step).trans (ih s' acc'' rest)

/-- The state that `process_validator_pq_registrations` leaves keeps every credential. -/
theorem mergeConsolidationRegistrations_credentialsKept {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) : CredentialsKept pre merged := by
  unfold mergeConsolidationRegistrations at ok
  simp only [Functor.map, Except.map] at ok
  split at ok
  · cases ok
  · rename_i result computed
    cases ok
    exact processValidatorPqRegistrations_credentials computed

/-- A successful upgrade keeps all 32 bytes of each validator's withdrawal credentials.

So it keeps the prefix, the padding and the address, and a `0x00` validator stays `0x00`. -/
theorem upgradeToPq_withdrawalCredentials {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {i : Nat}
    (inRange : i < pre.validators.data.size) :
    ∃ w, post.validators.data[i]? = some w ∧
      w.withdrawalCredentials = pre.validators.data[i].withdrawalCredentials := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  have computed := upgradeToPq_validators ok merge
  -- The registration pass keeps the credentials, and so does `compute_validators`.
  have kept := mergeConsolidationRegistrations_credentialsKept merge i
  rw [Array.getElem?_eq_getElem
    (inRange : i < (removeUnfinalizedRegistrations pre).validators.data.size),
    Option.map_some] at kept
  obtain ⟨v, found, same⟩ := Option.map_eq_some_iff.mp kept
  have hi := (Array.getElem?_eq_some_iff.mp found).1
  have ho : i < post.validators.data.size := (computeValidators_spec computed).1 ▸ hi
  obtain ⟨credentials, -, -⟩ := computeValidators_kept computed i hi ho
  rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at found
  refine ⟨_, Array.getElem?_eq_getElem ho, ?_⟩
  rw [credentials, found]
  exact same

/-- A successful upgrade keeps whether each validator's credentials name an address. -/
theorem upgradeToPq_hasExecutionWithdrawalCredential {config : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) {i : Nat} (inRange : i < pre.validators.data.size) :
    ∃ w, post.validators.data[i]? = some w ∧
      hasExecutionWithdrawalCredential w =
        hasExecutionWithdrawalCredential pre.validators.data[i] := by
  obtain ⟨w, found, same⟩ := upgradeToPq_withdrawalCredentials ok inRange
  refine ⟨w, found, ?_⟩
  simp only [hasExecutionWithdrawalCredential, hasEth1WithdrawalCredential,
    hasCompoundingWithdrawalCredential, same]

end EthLib.Consensus.MassConsolidation.Ranked
