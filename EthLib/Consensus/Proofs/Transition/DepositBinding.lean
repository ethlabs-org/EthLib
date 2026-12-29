module

public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq
public import EthLib.Consensus.Proofs.Transition.IzarValidators
import EthLib.Consensus.Proofs.LegacyKeccakKeys
import EthLib.Consensus.Proofs.Transition.IzarConsolidations
import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits

/-!
# Proofs: legacy deposit keys bound to their withdrawal credentials

From Izar a validator deposit that names a BLS key reaches an XMSS key bound to its credentials.

These are the properties of that rule across the upgrade to Izar, at 0df637d5f.

From Izar a validator stores the address in its credentials, and no credentials.

So the state no longer records the prefix, or the 11 bytes before the address.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## The binding -/

/-- Two different inputs with one Keccak-256 digest. -/
def Keccak256Collision (one other : ByteArray) : Prop :=
  one ≠ other ∧ Cryptography.Hash.Keccak.keccak256 one = Cryptography.Hash.Keccak.keccak256 other

/-- Two different inputs with one padded digest collide in Keccak-256, since the padding is fixed.
-/
theorem Keccak256Collision.of_keccakBytes40 {one other : ByteArray} (differ : one ≠ other)
    (same : keccakBytes40 one = keccakBytes40 other) : Keccak256Collision one other :=
  ⟨differ, by rw [← LegacyKeccak.keccakBytes40_extract_head, same,
    LegacyKeccak.keccakBytes40_extract_head]⟩

/-- **A legacy deposit key binds the BLS key and the credentials.**

Two legacy deposits that reach one XMSS key name one BLS key and one set of credentials.

Otherwise their two hash inputs collide in Keccak-256. -/
theorem computeValidatorDepositPubkey_legacy_eq {key other : Vector UInt8 48}
    -- The key `key` is a legacy key.
    {credentials otherCredentials : Bytes32} (legacy : isLegacyPubkey key = true)
    -- The key `other` is a legacy key.
    (otherLegacy : isLegacyPubkey other = true)
    -- The two keys, each with its credentials, give the same deposit key.
    (same : computeValidatorDepositPubkey key credentials =
      computeValidatorDepositPubkey other otherCredentials) :
    -- The two keys are equal, and so are the credentials.
    (key = other ∧ credentials = otherCredentials) ∨
      -- Or the two hash inputs collide in Keccak-256.
      Keccak256Collision ((bytesOfVector (key ++ credentials)).push LEGACY_DEPOSIT_PUBKEY_DOMAIN)
        ((bytesOfVector (other ++ otherCredentials)).push LEGACY_DEPOSIT_PUBKEY_DOMAIN) := by
  simp only [computeValidatorDepositPubkey, legacy, otherLegacy, ↓reduceIte] at same
  by_cases inputs : (bytesOfVector (key ++ credentials)).push LEGACY_DEPOSIT_PUBKEY_DOMAIN =
      (bytesOfVector (other ++ otherCredentials)).push LEGACY_DEPOSIT_PUBKEY_DOMAIN
  · -- One input: the bytes before the domain byte are the key, then the credentials.
    have data : (key ++ credentials).toArray.push LEGACY_DEPOSIT_PUBKEY_DOMAIN =
        (other ++ otherCredentials).toArray.push LEGACY_DEPOSIT_PUBKEY_DOMAIN :=
      congrArg ByteArray.data inputs
    rw [Array.push_inj_left, Vector.toArray_append, Vector.toArray_append] at data
    obtain ⟨keys, rest⟩ := Array.append_inj data (by simp)
    exact .inl ⟨Vector.toArray_inj.mp keys, Vector.toArray_inj.mp rest⟩
  · exact .inr (.of_keccakBytes40 inputs same)

/-- From Izar, two legacy deposits with one record key name one BLS key and one set of credentials.

Otherwise their two hash inputs collide in Keccak-256. -/
theorem validatorDepositRecordPubkey_legacy_eq (pq : .pq ≤ fork) {one other : PendingDeposit}
    -- The deposit `one` names a legacy key.
    (legacy : isLegacyPubkey one.pubkey.bytes = true)
    -- The deposit `other` names a legacy key.
    (otherLegacy : isLegacyPubkey other.pubkey.bytes = true)
    -- The two deposits have the same record key.
    (same : validatorDepositRecordPubkey fork one.pubkey one.withdrawalCredentials =
      validatorDepositRecordPubkey fork other.pubkey other.withdrawalCredentials) :
    -- The two deposits name the same key and the same credentials.
    (one.pubkey = other.pubkey ∧ one.withdrawalCredentials = other.withdrawalCredentials) ∨
      -- Or their two hash inputs collide in Keccak-256.
      Keccak256Collision
        ((bytesOfVector (one.pubkey.bytes ++ one.withdrawalCredentials)).push
          LEGACY_DEPOSIT_PUBKEY_DOMAIN)
        ((bytesOfVector (other.pubkey.bytes ++ other.withdrawalCredentials)).push
          LEGACY_DEPOSIT_PUBKEY_DOMAIN) := by
  simp only [validatorDepositRecordPubkey, pq, ↓reduceIte] at same
  rcases computeValidatorDepositPubkey_legacy_eq legacy otherLegacy
      (requestPubkey_injective same) with ⟨keys, credentials⟩ | collision
  · exact .inl ⟨congrArg BLSPubkey.mk keys, credentials⟩
  · exact .inr collision

/-! ## Pending deposits across the upgrade -/

/-- The last index with the old key, counted from the start of the registry. -/
def lastKeyIndex (vs : Array Validator) (key : BLSPubkey) : Option (Fin vs.size) :=
  (vs.reverse.findFinIdx? (·.pubkey == key)).map fun i =>
    ⟨vs.size - 1 - i.val, Nat.sub_one_sub_lt_of_lt (by simpa using i.isLt)⟩

private theorem lastKeyIndex_none {vs : Array Validator} {key : BLSPubkey} :
    lastKeyIndex vs key = none ↔ vs.findFinIdx? (·.pubkey == key) = none := by
  simp [lastKeyIndex, Array.findFinIdx?_eq_none_iff]

private theorem lastKeyIndex_key {vs : Array Validator} {key : BLSPubkey} {i : Fin vs.size}
    (found : lastKeyIndex vs key = some i) : vs[i].pubkey == key := by
  obtain ⟨j, hit, rfl⟩ := Option.map_eq_some_iff.mp found
  simpa only [Fin.getElem_fin, Array.getElem_reverse] using (Array.findFinIdx?_eq_some_iff.mp hit).1

/-- With distinct validator keys the first and last matches agree, including for an absent key. -/
theorem PubkeysDistinct.lastKeyIndex_eq {pre : BeaconState preset .hegota}
    (unique : PubkeysDistinct pre) (key : BLSPubkey) :
    lastKeyIndex pre.validators.data key = pre.validators.data.findFinIdx? (·.pubkey == key) := by
  cases last : lastKeyIndex pre.validators.data key with
  | none => exact (lastKeyIndex_none.mp last).symm
  | some i =>
    cases first : pre.validators.data.findFinIdx? (·.pubkey == key) with
    | none => rw [lastKeyIndex_none.mpr first] at last; contradiction
    | some j =>
      exact congrArg some (Fin.ext (unique.index_eq (Array.getElem?_eq_getElem i.isLt)
        (Array.getElem?_eq_getElem j.isLt) ((beq_iff_eq.mp (lastKeyIndex_key last)).trans
          (beq_iff_eq.mp (Array.findFinIdx?_eq_some_iff.mp first).1).symm)))

/-- **The keys, the addresses and the pending deposits after the upgrade to Izar.**

The registry `converted` holds the Izar record of each Heze validator.

Each validator after the upgrade has the key of its record, in request form, and its address.

A pending deposit for a validator takes the key of the last validator with its old key.

Any other deposit stays, unchanged, exactly when it names a BLS key. -/
theorem upgradeToIzar1880_keys {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    ∃ converted, upgradeValidatorsToIzar LegacyKeccak.computeLegacyXmssPubkey
        LegacyKeccak.computeLegacyVrfRoot
        (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR) pre = .ok converted ∧
      post.validators.data.size = pre.validators.data.size ∧
      (∀ (i : Nat) (v : IzarValidator) (w : Validator), converted[i]? = some v →
        post.validators.data[i]? = some w →
        w.pubkey = requestPubkey v.pubkey ∧ w.executionAddress = v.executionAddress) ∧
      (post.pendingDeposits (by decide)).data =
        (pre.pendingDeposits (by decide)).data.filterMap fun deposit =>
          match lastKeyIndex pre.validators.data deposit.pubkey with
          | some index => converted[index.val]?.map fun v =>
              { deposit with pubkey := requestPubkey v.pubkey }
          | none => if isLegacyPubkey deposit.pubkey.bytes then some deposit else none := by
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨_, -, converted, convertedOk, ⟨_, _, _⟩, -, first, firstOk, moved, movedOk, pending,
    pendingOk, _, -, exited, exitedOk, updated, updatedOk, sets, setsOk, _, -, _, -, rfl⟩ := ok
  have size := upgradeValidatorsToIzar_size convertedOk
  -- The registry starts as the converted records, and the consolidations move only balances.
  have firstEq : first.validators.data = converted.map IzarUpgrade.record := by
    unfold IzarUpgrade.initial at firstOk
    dsimp only at firstOk
    split at firstOk
    · cases firstOk
      rfl
    · cases firstOk
  have movedEq : moved.validators = first.validators := by
    simp only [processConsolidations, processConsolidationsWith, bind_ok_iff] at movedOk
    obtain ⟨_, -, folded⟩ := movedOk
    refine foldlM_ok_invariant (fun s => s.validators = first.validators) ?_ rfl folded
    rintro s ⟨source, target⟩ t held step
    simp only [bind_ok_iff] at step
    obtain ⟨_, -, _, -, step⟩ := step
    split at step
    · exact (applyConsolidation_validators step).trans held
    · cases step
      exact held
  have records : moved.validators.data = converted.map IzarUpgrade.record := by
    rw [movedEq, firstEq]
  rw [records] at pendingOk exitedOk
  simp only [initiateLegacyValidatorExits, bind_ok_iff] at exitedOk
  obtain ⟨_, -, exitedOk⟩ := exitedOk
  obtain ⟨exitedSize, exits⟩ := legacyValidatorExitsWith_ok_iff.mp exitedOk
  have setsEq : sets.validators.data = updated.validators.data := by
    rw [upgradeAttestingSets_frame setsOk]
  have updatedSize : updated.validators.data.size = exited.size :=
    (sameSizes_processEffectiveBalanceUpdates updatedOk).1
  refine ⟨converted, convertedOk, ?_, fun i v w found read => ?_, ?_⟩
  · change sets.validators.data.size = _
    rw [setsEq, updatedSize, exitedSize, Array.size_map, size]
  · -- The exits write only dates, and the last pass writes only effective balances.
    change sets.validators.data[i]? = some w at read
    rw [setsEq] at read
    obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp found
    have bound : i < (converted.map IzarUpgrade.record).size := by simpa using inside
    have exitInside : i < exited.size := by omega
    obtain ⟨_, _, _, _, -, written, -⟩ :=
      (IzarEffectiveBalance.processEffectiveBalanceUpdates_ok updatedOk).2 i
        (exited[i]'exitInside) (Array.getElem?_eq_getElem exitInside)
    obtain rfl := Option.some.inj (read.symm.trans written)
    obtain ⟨old, -, notLegacy, isLegacy⟩ := exits i bound
    clear written
    generalize exited[i]'exitInside = e at notLegacy isLegacy ⊢
    rw [Array.getElem_map] at notLegacy isLegacy
    cases legacy : IzarUpgrade.legacy old (IzarUpgrade.record converted[i]) with
    | false =>
      obtain rfl := notLegacy legacy
      exact ⟨rfl, rfl⟩
    | true =>
      obtain rfl := isLegacy legacy
      unfold legacyValidatorExit
      repeat' split
      all_goals exact ⟨rfl, rfl⟩
  · have queue : (sets.pendingDeposits (by decide)).data = pending := by
      rw [upgradeAttestingSets_frame setsOk, processEffectiveBalanceUpdates_frame updatedOk]
    change (sets.pendingDeposits (by decide)).data = _
    rw [queue]
    unfold IzarUpgrade.deposits at pendingOk
    rw [← Array.toArray_toList (xs := (pre.pendingDeposits (by decide)).data),
      List.filterMapM_toArray] at pendingOk
    obtain ⟨out, outOk, rfl⟩ := map_ok_iff.mp pendingOk
    refine Array.toList_inj.mp ?_
    rw [Array.toList_filterMap]
    refine eq_filterMap_of_filterMapM_ok (fun deposit _ kept keptOk => ?_) outOk
    have lookup : (firstKeyPositions pre.validators.data.reverse)[deposit.pubkey]?.map
        (pre.validators.data.size - 1 - ·) =
        (lastKeyIndex pre.validators.data deposit.pubkey).map Fin.val := by
      rw [firstKeyPositions_getElem?, lastKeyIndex, Option.map_map, Option.map_map]
      rfl
    rw [lookup] at keptOk
    cases located : lastKeyIndex pre.validators.data deposit.pubkey with
    | none =>
      rw [located] at keptOk
      simpa [pure, Except.pure] using keptOk
    | some index =>
      have inside : index.val < converted.size := by rw [size]; exact index.isLt
      rw [located] at keptOk
      simp only [Option.map_some, Array.getElem?_map, Array.getElem?_eq_getElem inside, pure,
        Except.pure, Except.ok.injEq] at keptOk ⊢
      rw [← keptOk]
      rfl

/-- On a registry with distinct keys the original first-match description still holds. -/
theorem upgradeToIzar1880_keys_of_distinct {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post)
    (unique : PubkeysDistinct pre) :
    ∃ converted, upgradeValidatorsToIzar LegacyKeccak.computeLegacyXmssPubkey
        LegacyKeccak.computeLegacyVrfRoot
        (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR) pre = .ok converted ∧
      post.validators.data.size = pre.validators.data.size ∧
      (∀ (i : Nat) (v : IzarValidator) (w : Validator), converted[i]? = some v →
        post.validators.data[i]? = some w →
        w.pubkey = requestPubkey v.pubkey ∧ w.executionAddress = v.executionAddress) ∧
      (post.pendingDeposits (by decide)).data =
        (pre.pendingDeposits (by decide)).data.filterMap fun deposit =>
          match pre.validators.data.findFinIdx? (·.pubkey == deposit.pubkey) with
          | some index => converted[index.val]?.map fun v =>
              { deposit with pubkey := requestPubkey v.pubkey }
          | none => if isLegacyPubkey deposit.pubkey.bytes then some deposit else none := by
  simpa only [unique.lastKeyIndex_eq] using upgradeToIzar1880_keys ok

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
theorem upgradeToIzar1880_legacyPendingDeposit_kept {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post)
    {deposit : PendingDeposit} (queued : deposit ∈ (pre.pendingDeposits (by decide)).data)
    (legacy : isLegacyPubkey deposit.pubkey.bytes = true)
    (unknown : deposit.pubkey ∉ validatorKeys pre) :
    deposit ∈ (post.pendingDeposits (by decide)).data := by
  obtain ⟨_, -, -, -, pending⟩ := upgradeToIzar1880_keys ok
  rw [pending, Array.mem_filterMap]
  refine ⟨deposit, queued, ?_⟩
  have absent : lastKeyIndex pre.validators.data deposit.pubkey = none := by
    rw [lastKeyIndex_none, Array.findFinIdx?_eq_none_iff]
    intro v member same
    refine unknown ?_
    simp only [validatorKeys, List.mem_map, Array.mem_toList_iff]
    exact ⟨v, member, beq_iff_eq.mp same⟩
  simp only [absent, legacy, ↓reduceIte]

/-- **The upgrade conserves the pending amounts, except those of the deposits it removes.**

It removes the deposits that name an XMSS key for no validator (`keptAtPqUpgrade_eq_false_iff`).

Such a deposit is not valid before the upgrade, since its key field names no BLS key. -/
theorem upgradeToIzar1880_pendingAmount {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    pendingAmount (post.pendingDeposits (by decide)).data.toList +
        pendingAmount ((pre.pendingDeposits (by decide)).data.toList.filter
          fun deposit => !keptAtPqUpgrade pre deposit) =
      pendingAmount (pre.pendingDeposits (by decide)).data.toList := by
  obtain ⟨converted, convertedOk, -, -, pending⟩ := upgradeToIzar1880_keys ok
  have size := upgradeValidatorsToIzar_size convertedOk
  rw [pending, Array.toList_filterMap]
  -- The deposits split into those kept, with their amounts, and those removed.
  induction (pre.pendingDeposits (by decide)).data.toList with
  | nil => rfl
  | cons deposit rest ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases located : lastKeyIndex pre.validators.data deposit.pubkey with
    | some index =>
      have held : keptAtPqUpgrade pre deposit = true := by
        have holds := lastKeyIndex_key located
        simp only [keptAtPqUpgrade, Bool.or_eq_true]
        exact .inl (Array.any_eq_true.mpr ⟨index.val, index.isLt, holds⟩)
      have inside : index.val < converted.size := by rw [size]; exact index.isLt
      simp only [Array.getElem?_eq_getElem inside, Option.map_some, held, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, pendingAmount, List.map_cons, List.sum_cons] at ih ⊢
      omega
    | none =>
      have absent : pre.validators.data.any (·.pubkey == deposit.pubkey) = false := by
        rw [Array.any_eq_false]
        intro i inside
        simpa using Array.findFinIdx?_eq_none_iff.mp (lastKeyIndex_none.mp located) _
          (Array.getElem_mem inside)
      cases legacy : isLegacyPubkey deposit.pubkey.bytes <;>
        simp only [keptAtPqUpgrade, absent, legacy, Bool.or_false, Bool.or_true, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte, pendingAmount, List.map_cons,
          List.sum_cons] at ih ⊢ <;>
        omega

/-! ## Deposits after the upgrade -/

/-- **A legacy deposit whose bound key is absent creates its refund record, which peers join.**

From Izar, take a deposit that names a BLS key, with credentials other than BLS ones.

It reaches no validator.

It adds a validator at the end of the registry, with the deposit's amount as its balance.

The validator holds the address in the deposit's credentials, and its credential-bound key.

Its largest effective balance is the one that the prefix of the credentials decides.

Izar records neither that prefix nor the 11 bytes before the address.

It exits at the current epoch, and is withdrawable `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` later.

A later deposit with the same BLS key and the same credentials reaches that validator.

It adds its amount to that validator's balance.

This is the refund record; an actual withdrawal needs an address other than zero.

Along a run from the first Izar state, two theorems drop the premise `new`.

They are `Run.carriedLegacyDeposit_cases` and `Run.carriedLegacyDeposit_refund`.

They assume instead that no registration kept by the upgrade registers the bound key.

They hold up to a collision of Keccak-256. -/
theorem applyPendingDeposit_legacy_refund
    -- The Izar rules apply at this fork.
    {deposit : PendingDeposit} (pq : .pq ≤ fork)
    (legacy : isLegacyPubkey deposit.pubkey.bytes = true)
    (credentials : deposit.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
    (new : depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials = none)
    (matched : BalancesMatch state)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    ∃ refund : Validator,
      after.validators.data = state.validators.data.push refund ∧
      after.balances.data = state.balances.data.push deposit.amount ∧
      refund.executionAddress = depositExecutionAddress deposit.withdrawalCredentials ∧
      refund.maxEffectiveBalance =
        getDepositMaxEffectiveBalance preset deposit.withdrawalCredentials ∧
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
    applyPendingDeposit_new_pq pq new credentials computed
  · rw [legacy] at notLegacy
    cases notLegacy
  obtain ⟨pushed, balances, -, -⟩ := exitAtOnce_spec addedOk position read written
  have addedBalances := (addValidatorToRegistry_push addedOk matched).2
  have epoch : getCurrentEpoch added = getCurrentEpoch state := by
    simp only [getCurrentEpoch, addValidatorToRegistry_slot addedOk]
  refine ⟨_, pushed, by rw [balances]; exact addedBalances,
    by simp only [validatorOfDeposit, validatorOfRounded, pq, ↓reduceIte],
    by simp only [validatorOfDeposit, validatorOfRounded, pq, ↓reduceIte], rfl, epoch, ?_, ?_⟩
  · show withdrawable.toNat = _
    rw [(addChecked_ok_iff.mp delay).2, epoch]
  · intro follow samePubkey sameCredentials
    -- The new validator is the first with the record key, which no earlier validator holds.
    have target : depositTargetPosition after follow.pubkey follow.withdrawalCredentials =
        some state.validators.data.size := by
      unfold depositTargetPosition at new ⊢
      rw [samePubkey, sameCredentials, pushed, Array.findIdx?_push, new]
      simp [validatorOfDeposit, validatorOfRounded]
    exact ⟨target, by simp only [applyPendingDeposit, target]⟩

/-- **A zero-filled follow-on deposit to a validator not yet created is lost.**

From Izar, take a deposit with all-zero withdrawal credentials whose record key no validator holds.

Its credentials start with the BLS prefix, so no validator is created for it.

It changes nothing, and the pass over the pending deposits drops it from the queue.

If both are legacy, its record key differs from that of the same BLS key with other credentials.

The only exception is a collision of Keccak-256 (`validatorDepositRecordPubkey_legacy_eq`).

That no validator holds its record key is the premise `notCreated`, not a fact of the hash.
-/
theorem applyPendingDeposit_zeroFilled_lost {deposit : PendingDeposit} (pq : .pq ≤ fork)
    (zeroFilled : deposit.withdrawalCredentials = Vector.replicate 32 0)
    (notCreated : depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials = none) :
    applyPendingDeposit config checks state deposit = .ok state :=
  applyPendingDeposit_of_blsCredentials (Nat.le_trans (by decide) pq) notCreated
    (by rw [zeroFilled]; decide)

/-- **From Izar a deposit adds its amount to the balances, or is a skipped BLS-credential one.**

A credited deposit adds exactly its amount to the sum of the balances.

Each validator it adds holds the address in its credentials.

It exits at once if the deposit names a BLS key.

Otherwise it reaches no validator, has BLS credentials, and changes nothing. -/
theorem applyPendingDeposit_pq_accounting
    -- The Izar rules apply at this fork.
    {deposit : PendingDeposit} (pq : .pq ≤ fork)
    (matched : BalancesMatch state)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    (balanceSum after = balanceSum state + deposit.amount.toNat ∧
      ∀ i refund, state.validators.data.size ≤ i → after.validators.data[i]? = some refund →
        refund.executionAddress = depositExecutionAddress deposit.withdrawalCredentials ∧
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
      · exact absurd pq (Nat.not_le_of_lt before)
      · exact absurd same bls
    obtain ⟨added, addedOk, ⟨notLegacy, rfl⟩ |
        ⟨legacy, index, validator, withdrawable, position, read, -, written⟩⟩ :=
      applyPendingDeposit_new_pq pq located bls computed
    · refine .inl ⟨sum, fun i refund outside found => ?_⟩
      rw [addValidatorToRegistry_validators_eq_push addedOk, Array.getElem?_push] at found
      split at found
      · cases found
        refine ⟨by simp only [validatorOfDeposit, validatorOfRounded, pq, ↓reduceIte],
          fun legacy => ?_⟩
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
        exact ⟨by simp only [validatorOfDeposit, validatorOfRounded, pq, ↓reduceIte],
          fun _ => epoch⟩
      · rw [Array.getElem?_eq_none outside] at found
        cases found

/-- **A refund record holds the address of the deposits it takes, unless Keccak-256 collides.**

From Izar take a validator created for a legacy deposit `first` (holder provenance, a premise here).

It holds the record key of `first`, and the address in its credentials.

A legacy deposit that reaches it has that address in its credentials.

Otherwise the two deposits' hash inputs collide in Keccak-256 (a hash collision).

A record is not a payout: an actual withdrawal needs an address other than zero. -/
theorem depositTargetPosition_refund_credentials {first deposit : PendingDeposit}
    -- The fork is Izar or later.
    (pq : .pq ≤ fork) {position : Nat} {refund : Validator}
    -- The validator at `position` is `refund`.
    (found : state.validators.data[position]? = some refund)
    -- The deposit `first` names a legacy key.
    (firstLegacy : isLegacyPubkey first.pubkey.bytes = true)
    -- The key of `refund` is the record key of `first`.
    (record : refund.pubkey = validatorDepositRecordPubkey fork first.pubkey
      first.withdrawalCredentials)
    -- The validator `refund` pays the address in the credentials of `first`.
    (paid : refund.executionAddress = depositExecutionAddress first.withdrawalCredentials)
    -- The deposit `deposit` names a legacy key.
    (legacy : isLegacyPubkey deposit.pubkey.bytes = true)
    -- The deposit `deposit` reaches the validator at `position`.
    (reached : depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials =
      some position) :
    -- The credentials of `deposit` hold the address that `refund` pays.
    depositExecutionAddress deposit.withdrawalCredentials = refund.executionAddress ∨
      -- Or the hash inputs of the two deposits collide in Keccak-256.
      Keccak256Collision
        ((bytesOfVector (deposit.pubkey.bytes ++ deposit.withdrawalCredentials)).push
          LEGACY_DEPOSIT_PUBKEY_DOMAIN)
        ((bytesOfVector (first.pubkey.bytes ++ first.withdrawalCredentials)).push
          LEGACY_DEPOSIT_PUBKEY_DOMAIN) := by
  unfold depositTargetPosition at reached
  obtain ⟨inside, holds, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp reached
  rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
  rw [found, record] at holds
  rcases validatorDepositRecordPubkey_legacy_eq pq legacy firstLegacy (beq_iff_eq.mp holds).symm
    with ⟨-, credentials⟩ | collision
  · exact .inl ((congrArg depositExecutionAddress credentials).trans paid.symm)
  · exact .inr collision

end EthLib.Consensus
