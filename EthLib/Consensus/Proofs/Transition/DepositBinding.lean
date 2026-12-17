module

public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq

/-!
# Proofs: legacy deposit keys bound to their withdrawal credentials

From PQ a validator deposit that names a BLS key reaches an XMSS key bound to its credentials.

These are the properties of that rule across the upgrade to Izar, at 9b46ad6ce.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## The binding -/

/-- Two different inputs to which SHAKE256 gives one 40-byte output. -/
def Shake256Collision (one other : ByteArray) : Prop :=
  one ≠ other ∧ shake256Bytes40 one = shake256Bytes40 other

/-- **A legacy deposit key binds the BLS key and the credentials.**

Two legacy deposits that reach one XMSS key name one BLS key and one set of credentials.

Otherwise their two hash inputs collide in SHAKE256. -/
theorem computeValidatorDepositPubkey_legacy_eq {key other : Vector UInt8 48}
    {credentials otherCredentials : Bytes32} (legacy : isLegacyPubkey key = true)
    (otherLegacy : isLegacyPubkey other = true)
    (same : computeValidatorDepositPubkey key credentials =
      computeValidatorDepositPubkey other otherCredentials) :
    (key = other ∧ credentials = otherCredentials) ∨
      Shake256Collision ((packBytes (key ++ credentials)).push LEGACY_DEPOSIT_PUBKEY_DOMAIN)
        ((packBytes (other ++ otherCredentials)).push LEGACY_DEPOSIT_PUBKEY_DOMAIN) := by
  simp only [computeValidatorDepositPubkey, legacy, otherLegacy, ↓reduceIte] at same
  by_cases inputs : (packBytes (key ++ credentials)).push LEGACY_DEPOSIT_PUBKEY_DOMAIN =
      (packBytes (other ++ otherCredentials)).push LEGACY_DEPOSIT_PUBKEY_DOMAIN
  · -- One input: the bytes before the domain byte are the key, then the credentials.
    have data : (key ++ credentials).toArray.push LEGACY_DEPOSIT_PUBKEY_DOMAIN =
        (other ++ otherCredentials).toArray.push LEGACY_DEPOSIT_PUBKEY_DOMAIN :=
      congrArg ByteArray.data inputs
    rw [Array.push_inj_left, Vector.toArray_append, Vector.toArray_append] at data
    obtain ⟨keys, rest⟩ := Array.append_inj data (by simp)
    exact .inl ⟨Vector.toArray_inj.mp keys, Vector.toArray_inj.mp rest⟩
  · exact .inr ⟨inputs, same⟩

/-- From PQ, two legacy deposits with one record key name one BLS key and one set of credentials.

Otherwise their two hash inputs collide in SHAKE256. -/
theorem validatorDepositRecordPubkey_legacy_eq (pq : .pq ≤ fork) {one other : PendingDeposit}
    (legacy : isLegacyPubkey one.pubkey.bytes = true)
    (otherLegacy : isLegacyPubkey other.pubkey.bytes = true)
    (same : validatorDepositRecordPubkey fork one.pubkey one.withdrawalCredentials =
      validatorDepositRecordPubkey fork other.pubkey other.withdrawalCredentials) :
    (one.pubkey = other.pubkey ∧ one.withdrawalCredentials = other.withdrawalCredentials) ∨
      Shake256Collision
        ((packBytes (one.pubkey.bytes ++ one.withdrawalCredentials)).push
          LEGACY_DEPOSIT_PUBKEY_DOMAIN)
        ((packBytes (other.pubkey.bytes ++ other.withdrawalCredentials)).push
          LEGACY_DEPOSIT_PUBKEY_DOMAIN) := by
  simp only [validatorDepositRecordPubkey, pq, ↓reduceIte] at same
  rcases computeValidatorDepositPubkey_legacy_eq legacy otherLegacy
      (requestPubkey_injective same) with ⟨keys, credentials⟩ | collision
  · exact .inl ⟨congrArg BLSPubkey.mk keys, credentials⟩
  · exact .inr collision

/-! ## Pending deposits across the upgrade -/

/-- The filter before the upgrade keeps the pending deposits and the keys of the registry. -/
private theorem upgradeToIzar_merged_keys {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) :
    ∃ merged, upgradeToIzarMerged config merged = .ok post ∧
      (merged.pendingDeposits (by decide)).data = (pre.pendingDeposits (by decide)).data ∧
      merged.validators.data.map (·.pubkey) = pre.validators.data.map (·.pubkey) := by
  obtain ⟨merged, mid, merge, upgraded, rfl⟩ := upgradeToIzar_merged ok
  refine ⟨merged, upgraded, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, shape⟩ := removeUnfinalizedPqRegistrations_shape merge
    rw [shape]
  · exact Array.toList_inj.mp (by simpa using removeUnfinalizedPqRegistrations_pubkeys merge)

/-- Whether the upgrade keeps a deposit reads only the keys of the registry. -/
private theorem keptAtPqUpgrade_eq_of_keys {one other : BeaconState preset .hegota}
    (keys : one.validators.data.map (·.pubkey) = other.validators.data.map (·.pubkey)) :
    keptAtPqUpgrade one = keptAtPqUpgrade other := by
  funext deposit
  have any := congrArg (fun keys : Array BLSPubkey => keys.any (· == deposit.pubkey)) keys
  simp only [Array.any_map, Function.comp_def] at any
  simp only [keptAtPqUpgrade, any]

/-- The upgrade removes exactly the deposits that name an XMSS key for no validator. -/
theorem keptAtPqUpgrade_eq_false_iff {pre : BeaconState preset .hegota}
    {deposit : PendingDeposit} :
    keptAtPqUpgrade pre deposit = false ↔
      deposit.pubkey ∉ validatorKeys pre ∧ isLegacyPubkey deposit.pubkey.bytes = false := by
  simp only [keptAtPqUpgrade, Bool.or_eq_false_iff, Array.any_eq_false, beq_iff_eq, validatorKeys,
    List.mem_map, Array.mem_toList_iff, not_exists, not_and]
  refine and_congr_left fun _ =>
    ⟨fun absent v member => ?_, fun absent i inside => absent _ (Array.getElem_mem inside)⟩
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  exact absent i inside

/-- **A legacy deposit for a new key stays pending across the upgrade, unchanged.**

A pending deposit that names a BLS key of no validator keeps that key and its credentials. -/
theorem upgradeToIzar_legacyPendingDeposit_kept {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post)
    {deposit : PendingDeposit} (queued : deposit ∈ (pre.pendingDeposits (by decide)).data)
    (legacy : isLegacyPubkey deposit.pubkey.bytes = true)
    (unknown : deposit.pubkey ∉ validatorKeys pre) :
    deposit ∈ (post.pendingDeposits (by decide)).data := by
  obtain ⟨merged, upgraded, pending, keys⟩ := upgradeToIzar_merged_keys ok
  rw [upgradeToIzarMerged_pendingDeposits upgraded, computePendingDeposits,
    computePendingDepositsWith_eq_scan, Array.mem_filterMap]
  refine ⟨deposit, pending ▸ queued, ?_⟩
  have absent : merged.validators.data.findFinIdx? (·.pubkey == deposit.pubkey) = none := by
    rw [Array.findFinIdx?_eq_none_iff]
    intro v member same
    have held : v.pubkey ∈ merged.validators.data.map (·.pubkey) := Array.mem_map_of_mem member
    rw [keys, beq_iff_eq.mp same] at held
    exact unknown (by simpa [validatorKeys] using held)
  simp only [absent, legacy, ↓reduceIte]

/-- **The upgrade conserves the pending amounts, except those of the deposits it removes.**

It removes the deposits that name an XMSS key for no validator (`keptAtPqUpgrade_eq_false_iff`).

Such a deposit is not valid before the upgrade, since its key field names no BLS key. -/
theorem upgradeToIzar_pendingAmount {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) :
    pendingAmount (post.pendingDeposits (by decide)).data.toList +
        pendingAmount ((pre.pendingDeposits (by decide)).data.toList.filter
          fun deposit => !keptAtPqUpgrade pre deposit) =
      pendingAmount (pre.pendingDeposits (by decide)).data.toList := by
  obtain ⟨merged, upgraded, pending, keys⟩ := upgradeToIzar_merged_keys ok
  have amounts := upgradeToIzarMerged_pendingAmounts upgraded
  rw [pending, keptAtPqUpgrade_eq_of_keys keys] at amounts
  have post : pendingAmount (post.pendingDeposits (by decide)).data.toList =
      pendingAmount ((pre.pendingDeposits (by decide)).data.toList.filter (keptAtPqUpgrade pre)) :=
    calc pendingAmount (post.pendingDeposits (by decide)).data.toList
        = (((post.pendingDeposits (by decide)).data.toList.map (·.amount)).map (·.toNat)).sum := by
          simp [pendingAmount, Function.comp_def]
      _ = _ := by rw [amounts]; simp [pendingAmount, Function.comp_def]
  rw [post]
  -- The deposits split into those kept and those removed.
  induction (pre.pendingDeposits (by decide)).data.toList with
  | nil => rfl
  | cons deposit rest ih =>
    cases kept : keptAtPqUpgrade pre deposit <;>
      simp only [List.filter_cons, kept, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, pendingAmount, List.map_cons, List.sum_cons] at ih ⊢ <;> omega

/-! ## Deposits after the upgrade -/

/-- **A legacy deposit whose bound key is absent creates its refund record, which peers join.**

From PQ, take a deposit that names a BLS key, with credentials other than BLS ones.

It reaches no validator.

It adds a validator at the end of the registry, with the deposit's amount as its balance.

The validator holds the deposit's credentials and its credential-bound key.

It exits at the current epoch, and is withdrawable `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` later.

A later deposit with the same BLS key and the same credentials reaches that validator.

It adds its amount to that validator's balance.

This is the refund record; an actual withdrawal needs credentials that the sweep accepts.

Along a run from the first PQ state, two theorems drop the premise `new`.

They are `Run.carriedLegacyDeposit_cases` and `Run.carriedLegacyDeposit_refund`.

They assume instead that no registration kept by the upgrade registers the bound key.

They hold up to a collision of SHAKE256. -/
theorem applyPendingDeposit_legacy_refund {deposit : PendingDeposit} (pq : .pq ≤ fork)
    (legacy : isLegacyPubkey deposit.pubkey.bytes = true)
    (credentials : deposit.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
    (new : depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials = none)
    (matched : BalancesMatch state)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    ∃ refund : Validator,
      after.validators.data = state.validators.data.push refund ∧
      after.balances.data = state.balances.data.push deposit.amount ∧
      refund.withdrawalCredentials = deposit.withdrawalCredentials ∧
      refund.pubkey = validatorDepositRecordPubkey fork deposit.pubkey
        deposit.withdrawalCredentials ∧
      refund.exitEpoch = getCurrentEpoch state ∧
      refund.withdrawableEpoch.toNat =
        (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
      ∀ follow : PendingDeposit, follow.pubkey = deposit.pubkey →
        follow.withdrawalCredentials = deposit.withdrawalCredentials →
        depositTargetPosition after follow.pubkey follow.withdrawalCredentials =
            some state.validators.data.size ∧
          applyPendingDeposit config checks after follow = liftAccessor (do
            increaseBalance after (← liftArith (Uint64.ofNatChecked state.validators.data.size))
              follow.amount) := by
  obtain ⟨added, addedOk, ⟨notLegacy, -⟩ |
      ⟨-, index, validator, withdrawable, position, read, delay, written⟩⟩ :=
    applyPendingDeposit_new_pq (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq) new credentials computed
  · rw [legacy] at notLegacy
    cases notLegacy
  obtain ⟨pushed, balances, -, -⟩ := exitAtOnce_spec addedOk position read written
  have addedBalances := (addValidatorToRegistry_push addedOk matched).2
  have epoch : getCurrentEpoch added = getCurrentEpoch state := by
    simp only [getCurrentEpoch, addValidatorToRegistry_slot addedOk]
  refine ⟨_, pushed, by rw [balances]; exact addedBalances, rfl, rfl, epoch, ?_, ?_⟩
  · show withdrawable.toNat = _
    rw [(addChecked_ok_iff.mp delay).2, epoch]
  · intro follow samePubkey sameCredentials
    -- The new validator is the first with the record key, which no earlier validator holds.
    have target : depositTargetPosition after follow.pubkey follow.withdrawalCredentials =
        some state.validators.data.size := by
      unfold depositTargetPosition at new ⊢
      rw [samePubkey, sameCredentials, pushed, Array.findIdx?_push, new]
      simp [getValidatorFromDeposit]
    exact ⟨target, by simp only [applyPendingDeposit, target]⟩

/-- **A zero-filled follow-on deposit to a validator not yet created is lost.**

From PQ, take a deposit with all-zero withdrawal credentials whose record key no validator holds.

Its credentials start with the BLS prefix, so no validator is created for it.

It changes nothing, and the pass over the pending deposits drops it from the queue.

If both are legacy, its record key differs from that of the same BLS key with other credentials.

The only exception is a collision of SHAKE256 (`validatorDepositRecordPubkey_legacy_eq`).

That no validator holds its record key is the premise `notCreated`, not a fact of the hash.
-/
theorem applyPendingDeposit_zeroFilled_lost {deposit : PendingDeposit} (pq : .pq ≤ fork)
    (zeroFilled : deposit.withdrawalCredentials = Vector.replicate 32 0)
    (notCreated : depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials = none) :
    applyPendingDeposit config checks state deposit = .ok state :=
  applyPendingDeposit_of_blsCredentials (Nat.le_trans (by decide) pq) notCreated
    (by rw [zeroFilled]; decide)

/-- **From PQ a deposit adds its amount to the balances, or is a skipped BLS-credential one.**

A credited deposit adds exactly its amount to the sum of the balances.

Each validator it adds holds its credentials, and exits at once if the deposit names a BLS key.

Otherwise it reaches no validator, has BLS credentials, and changes nothing. -/
theorem applyPendingDeposit_pq_accounting {deposit : PendingDeposit} (pq : .pq ≤ fork)
    (matched : BalancesMatch state)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    (balanceSum after = balanceSum state + deposit.amount.toNat ∧
      ∀ i refund, state.validators.data.size ≤ i → after.validators.data[i]? = some refund →
        refund.withdrawalCredentials = deposit.withdrawalCredentials ∧
          (isLegacyPubkey deposit.pubkey.bytes = true →
            refund.exitEpoch = getCurrentEpoch state)) ∨
      (after = state ∧
        depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials = none ∧
        deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) := by
  cases located : depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials with
  | some position =>
    obtain ⟨sum, validators⟩ := applyPendingDeposit_known located computed
    refine .inl ⟨sum, fun i refund outside found => ?_⟩
    rw [validators, Array.getElem?_eq_none outside] at found
    cases found
  | none =>
    by_cases bls : deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
    · rw [applyPendingDeposit_of_blsCredentials (Nat.le_trans (by decide) pq) located bls]
        at computed
      cases computed
      exact .inr ⟨rfl, rfl, bls⟩
    -- A deposit with other credentials is not droppable, so it adds its amount.
    have sum : balanceSum after = balanceSum state + deposit.amount.toNat := by
      rcases balanceSum_applyPendingDeposit computed matched with sum |
        ⟨-, -, ⟨-, before⟩ | ⟨-, same⟩⟩
      · exact sum
      · exact absurd pq (Nat.not_le_of_lt (Nat.lt_trans before (by decide : Fork.izar < .pq)))
      · exact absurd same bls
    obtain ⟨added, addedOk, ⟨notLegacy, rfl⟩ |
        ⟨legacy, index, validator, withdrawable, position, read, -, written⟩⟩ :=
      applyPendingDeposit_new_pq (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq) located bls computed
    · refine .inl ⟨sum, fun i refund outside found => ?_⟩
      rw [addValidatorToRegistry_validators_eq_push addedOk, Array.getElem?_push] at found
      split at found
      · cases found
        refine ⟨rfl, fun legacy => ?_⟩
        rw [legacy] at notLegacy
        cases notLegacy
      · rw [Array.getElem?_eq_none outside] at found
        cases found
    · have epoch : getCurrentEpoch added = getCurrentEpoch state := by
        simp only [getCurrentEpoch, addValidatorToRegistry_slot addedOk]
      obtain ⟨pushed, -⟩ := exitAtOnce_spec addedOk position read written
      refine .inl ⟨sum, fun i refund outside found => ?_⟩
      rw [pushed, Array.getElem?_push] at found
      split at found
      · cases found
        exact ⟨rfl, fun _ => epoch⟩
      · rw [Array.getElem?_eq_none outside] at found
        cases found

/-- **A refund record keeps the credentials of the deposits it takes, unless SHAKE256 collides.**

From PQ, take a validator created for a legacy deposit `first` (holder provenance, a premise here).

It holds the credentials and the record key of `first`.

A legacy deposit that reaches it has the credentials of `first`.

Otherwise the two deposits' hash inputs collide in SHAKE256 (a hash collision).

A record is not a payout: an actual withdrawal needs credentials that the sweep accepts. -/
theorem depositTargetPosition_refund_credentials {first deposit : PendingDeposit} (pq : .pq ≤ fork)
    {position : Nat} {refund : Validator}
    (found : state.validators.data[position]? = some refund)
    (firstLegacy : isLegacyPubkey first.pubkey.bytes = true)
    (record : refund.pubkey = validatorDepositRecordPubkey fork first.pubkey
      first.withdrawalCredentials)
    (paid : refund.withdrawalCredentials = first.withdrawalCredentials)
    (legacy : isLegacyPubkey deposit.pubkey.bytes = true)
    (reached : depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials =
      some position) :
    deposit.withdrawalCredentials = refund.withdrawalCredentials ∨
      Shake256Collision
        ((packBytes (deposit.pubkey.bytes ++ deposit.withdrawalCredentials)).push
          LEGACY_DEPOSIT_PUBKEY_DOMAIN)
        ((packBytes (first.pubkey.bytes ++ first.withdrawalCredentials)).push
          LEGACY_DEPOSIT_PUBKEY_DOMAIN) := by
  unfold depositTargetPosition at reached
  obtain ⟨inside, holds, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp reached
  rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
  rw [found, record] at holds
  rcases validatorDepositRecordPubkey_legacy_eq pq legacy firstLegacy (beq_iff_eq.mp holds).symm
    with ⟨-, credentials⟩ | collision
  · exact .inl (credentials.trans paid.symm)
  · exact .inr collision

end EthLib.Consensus
