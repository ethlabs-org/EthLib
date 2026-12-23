module

public import EthLib.Consensus.Proofs.Transition.IzarCapAtUpgrade
public import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
public import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits
public import EthLib.Consensus.Proofs.Transition.IzarConsolidations
import EthLib.Base.Proofs.Toolchain.ListControl

/-!
# Draft: success of the direct Heze to Izar upgrade

`Izar1880Statement` states the goal, not a proof.

## 1. Facts to derive from a run

* The finalized slot fits by `PqFinalizedNotAhead.finalizedSlot_lt`.
* `Run.registrationsReachable` supplies the owner index for both registry reads.
* The quorum uses `RunBounded.size_le`, `RunBounded.effective_le`, `tripled` and `slots`.
* `mergedPayments_named` gets nonzero payment indices from `BuilderDebtCovered`.
* `Shaped.inside` covers both parties in each queued consolidation.
* A registration request looks up its target before writing the index.
* The run proof must still propagate target bounds through registry growth.
* `Shaped.balancesMatch` covers reads and writes of balances.
* The run proof must still bound each source's pending sum by tracking insertions and removals.
* `requestPartialWithdrawal` caps the new sum at the balance at insertion.
* `RunBounded.supply` and `RunConditions.supplyRoom` bound the initial balances.
* Transfers add at most the target's remaining capacity and preserve registry length.
* Deposit positions therefore stay in range and the two exit arrays have equal lengths.
* The partial filter needs `Run.partialsAssigned`, not just `RunBounded.partialWithdrawals`.
* `pqDelayRoom` covers the addition in legacy exits.
* `Shaped.capped` and `caps.compounding` bound old effective balances for hysteresis.
* Core ranking uses the stored cap for changed balances and the Heze bound otherwise.
* `epochRoom` and `slotRoom` cover seeds, lookahead and committee slots within the run horizon.
* `load` bounds conversions and shuffles, and `loadRoom` bounds committee products.

## 2. Real assumptions

* Registration is voluntary, so `EnoughRegistered` counts distinct candidates at each epoch.
* `IzarPqUpgradeDrawsEnd` covers only weighted selection, even with nonempty inputs.

## 3. Preset and configuration facts

* `RunConditions.slots`, `ptcPq` and `bands` cover division, committee width and hysteresis.
* The Izar maximum must dominate Electra and fit below `2^63`.
* `lookahead` and `ring` cover seed subtraction, circular writes and reads of both epochs.
* `PqUpgradePreset.fits` bounds the lists and `orbit` gives enough seats for every slot.
* `quorum` is for the run proof of builder coverage, not for the payment loop itself.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 IzarUpgrade

variable {preset : Preset} {config : Config}

/-- The last finalized self-registration gives each witness a key different from its legacy key.

An exit after the epoch in question does not disqualify the witness. -/
def EnoughRegistered (_config : Config) (pre : BeaconState preset .hegota) : Prop :=
  let slot := pre.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH
  ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
    ∃ indices : List Nat, indices.Nodup ∧ preset.SLOTS_PER_EPOCH.toNat ≤ indices.length ∧
      ∀ i ∈ indices, ∃ v r, pre.validators.data[i]? = some v ∧ v.slashed = false ∧
        isActiveValidator v (getCurrentEpoch pre + offset.toUInt64) = true ∧
        lastAppliedRegistration slot (pre.validatorPqRegistrations (by decide)).data.toList
          none i = some r ∧ pqKey r.pqData ≠ LegacyKeccak.computeLegacyXmssPubkey v.pubkey.bytes

/-- The exact prefix before the first weighted draw, used only to restrict the draw premises. -/
def IzarUpgrade.beforeDraws (config : Config) (pre : BeaconState preset .hegota) :
    Except TransitionError (BeaconState preset .pq) := do
  let epoch ← liftAccessor (liftArith (divChecked pre.slot preset.SLOTS_PER_EPOCH))
  let vs ← upgradeValidatorsToIzar LegacyKeccak.computeLegacyXmssPubkey
    LegacyKeccak.computeLegacyVrfRoot
    (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR) pre
  let (builders, payments, withdrawals) ← buildersAndPayments pre
  let post ← initial config pre (vs.map record) builders
  let post ← liftAccessor (processConsolidations pre epoch (fun s i => do
    let v ← getValidator s i
    return ⟨v.activationEpoch, v.slashed, v.exitEpoch, legacy (← getValidator pre i) v⟩)
    (fun s i => return (← getValidator s i).maxEffectiveBalance) post)
  let pending ← deposits pre post.validators.data
  let partials ← (pre.pendingPartialWithdrawals (by decide)).data.filterM fun w => do
    return !(← isLegacyValidator LegacyKeccak.computeLegacyXmssPubkey pre vs w.validatorIndex)
  let exited ← liftAccessor (initiateLegacyValidatorExits legacy epoch
    config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre.validators.data post.validators.data)
  let post ← processEffectiveBalanceUpdates { post with
    validators := .ofData exited fun h => absurd h (by decide)
    pendingDeposits := fun _ => ⟨pending, fun h => absurd h (by decide)⟩
    pendingPartialWithdrawals := fun _ => ⟨partials, fun h => absurd h (by decide)⟩ }
  liftAccessor (upgradeAttestingSets config { post with
    builderPendingPayments := fun _ => payments
    builderPendingWithdrawals := fun _ => withdrawals })

/-- Only the random selections on nonempty inputs must finish, at the states that draw them. -/
def IzarPqUpgradeDrawsEnd (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  ∀ s, beforeDraws config pre = .ok s → ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
    let epoch := getCurrentEpoch pre + offset.toUInt64
    (∀ seed, getSeed s epoch DOMAIN_BEACON_PROPOSER = .ok seed →
      ∀ slot, computeEpochAtSlot preset slot = epoch →
      ∀ xs, pqProposerCandidates s (by decide) epoch = .ok xs → xs.size ≠ 0 →
        ∃ i, computeSlotProposer s xs (proposerSlotSeed seed slot) = .ok i) ∧
    ∀ l, initializeProposerLookahead s = .ok l →
      let t := { s with proposerLookahead := fun _ => l }
      ∀ seed, getSeed t epoch DOMAIN_PTC_ATTESTER = .ok seed →
      ∀ slot, computeEpochAtSlot preset slot = epoch →
      ∀ xs, slotCommitteeMembers t slot = .ok xs → xs.size ≠ 0 →
        ∃ c, computeBalanceWeightedSelection t xs (proposerSlotSeed seed slot)
          (ptcSize preset .pq) false = .ok c

/-- Draft projections of the run context and the structural facts needed in addition to it. -/
structure Izar1880RunFacts (config : Config) (pre : BeaconState preset .hegota) : Prop where
  finalized : pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  few : pre.validators.data.size ≤ 2 ^ 40
  effective : (pre.validators.data.toList.map (·.effectiveBalance.toNat)).sum < 2 ^ 64
  capped : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA
  balances : pre.balances.data.size = pre.validators.data.size
  low : ∀ b ∈ pre.balances.data, b.toNat < 2 ^ 63
  registrations : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
    r.validatorIndex.toNat < pre.validators.data.size ∧
      r.targetIndex.toNat < pre.validators.data.size
  payments : ∀ p ∈ (pre.builderPendingPayments (by decide)).elements.toArray,
    p.withdrawal.amount ≠ 0 → p.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size
  pairs : ∀ p ∈ (pre.pendingConsolidations (by decide)).data,
    p.sourceIndex.toNat < pre.validators.data.size ∧ p.targetIndex.toNat < pre.validators.data.size
  partials : ∀ w ∈ (pre.pendingPartialWithdrawals (by decide)).data,
    w.validatorIndex.toNat < pre.validators.data.size
  locked : ∀ i : ValidatorIndex, ((pre.pendingPartialWithdrawals (by decide)).data.toList.map
    fun w => if w.validatorIndex = i then w.amount.toNat else 0).sum < 2 ^ 64
  delay : (getCurrentEpoch pre).toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
    2 ^ 64
  seed : (getCurrentEpoch pre).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64
  slots : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
    preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64
  committees : pre.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
    preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64

/-- Draft projections of the preset conditions used by the direct upgrade. -/
structure Izar1880PresetFacts (preset : Preset) (config : Config) : Prop where
  slots : 6 ≤ preset.SLOTS_PER_EPOCH.toNat
  ptc : preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat
  ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA
  electra : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR
  small : preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 63
  down : (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
    preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat < 2 ^ 63
  up : (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
    preset.HYSTERESIS_UPWARD_MULTIPLIER.toNat < 2 ^ 63
  lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  one : preset.MIN_SEED_LOOKAHEAD = 1
  three : preset.ATTESTING_SET_EPOCHS = 3
  fits : AttestingSetFits preset config
  orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat

/-- The proposed general statement, without a premise that any part of the upgrade succeeds. -/
def Izar1880Statement (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  Izar1880RunFacts config pre → Izar1880PresetFacts preset config →
  EnoughRegistered config pre → IzarPqUpgradeDrawsEnd config pre →
  ∃ post, upgradeToIzar1880 config pre = .ok post

/-- A queue length of one does not ensure that its validator index is in range. -/
theorem upgradeToIzar1880_bad_partial {pre : BeaconState Preset.mainnet .hegota}
    (size : pre.validators.data.size = 32)
    (queue : (pre.pendingPartialWithdrawals (by decide)).data = #[⟨32, 1, 0⟩])
    {post} (ok : upgradeToIzar1880 config pre = .ok post) : False := by
  unfold upgradeToIzar1880 at ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨_, _, _⟩, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, failed, -⟩ := bind_ok_iff.mp ok
  rw [queue] at failed
  have miss : pre.validators.data[(32 : UInt64).toNat]? = none :=
    Array.getElem?_eq_none (by rw [size]; decide)
  rw [← Array.toArray_toList (xs := #[PendingPartialWithdrawal.mk 32 1 0]),
    List.filterM_toArray, Toolchain.List.filterM_eq, Toolchain.List.filterAuxM_cons] at failed
  simp only [Functor.map, Except.map,
    isLegacyValidator, miss, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at failed
  cases failed

end EthLib.Consensus
