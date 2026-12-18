module

public import EthLib.Consensus.AttestingSets
public import EthLib.Consensus.Transition.Upgrade
public import EthLib.Consensus.Credentials
public import EthLib.Consensus.Transition.PqRegistrations
public import EthLib.Consensus.DepositPubkey
import Std.Data.TreeSet

/-!
# The validator registry at the PQ fork

At the fork `upgradePqKeys` rewrites the keys of each validator.

A registered validator takes the XMSS key and the VRF root of its PQ data.

Any other validator takes the key and the root derived from its BLS key.

The 48-byte key field becomes `requestPubkey` of the new XMSS key.

The upgrade also forms the attesting sets of the upgrade epoch and the next.

So does `upgrade_to_pq` at the WIP mirror of pq-fast/gloas-min-ring 0272625d3.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

/-- Only finalized registrations stay.

This is `remove_unfinalized_pq_registrations` in the PQ fork document at pq-orbit c9ff9d9a8.

`upgrade_to_pq` calls it first.

It removes each validator and each builder registration last written after the finalized slot.

The finalized slot is the first slot of the finalized epoch.

Its validator or builder counts as unregistered, even if an earlier version was finalized.

Before ab9d310cc only the validator registrations were filtered (spec cf754297d).
 -/
abbrev removeUnfinalizedPqRegistrations (pre : BeaconState preset .hegota) :
    BeaconState preset .hegota :=
  -- A registration stays when its slot `s` has `s <= e * SLOTS_PER_EPOCH`, for finalized epoch `e`.
  --
  -- The product is taken in `Nat`, so this step cannot fail.
  --
  -- The specification fails when the product overflows 64 bits, and the upgrade checks that first.
  let finalizedSlot := pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat
  let kept := (pre.validatorPqRegistrations (by decide)).data.filter
    (·.slot.toNat ≤ finalizedSlot)
  let builders := (pre.builderPqRegistrations (by decide)).data.filter
    (·.slot.toNat ≤ finalizedSlot)
  { pre with
    validatorPqRegistrations := fun _ => ⟨kept⟩
    builderPqRegistrations := fun _ => ⟨builders⟩ }

/-- PQ `get_validator_pq_registrations`: the self-registrations without a validator's derived key.

A consolidation holds zero PQ data, so only a self-registered validator gets a key.

Izar does the same (izar/fork.md:164-179 at b73d7584e; pq-orbit-swarm task 526).

A derived key is the XMSS key derived from the BLS key of a validator.

Anyone can compute such a key, so two validators could otherwise share one XMSS key.

The derived keys sit in a search tree, so each registration looks its key up in `O(log V)` steps.

`getValidatorPqRegistrations_eq_filter` states the scan of the specification. -/
def getValidatorPqRegistrations (pre : BeaconState preset .hegota) :
    Array ValidatorPQRegistration :=
  let legacy : Std.TreeSet (XMSSPubkey) :=
    .ofList (pre.validators.data.toList.map fun v => computeLegacyXmssPubkey v.pubkey.bytes)
  (pre.validatorPqRegistrations (by decide)).data.filter fun r =>
    r.targetIndex == r.validatorIndex && !legacy.contains (pqKey r.pqData)

/-- PQ `get_builder_pq_registrations`: the builder registrations without a builder's derived key. -/
def upgradeBuilderRegistrations (pre : BeaconState preset .hegota) :
    Array BuilderPQRegistration :=
  let legacy := (pre.builders (by decide)).data.map fun b => computeLegacyXmssPubkey b.pubkey.bytes
  (pre.builderPqRegistrations (by decide)).data.filter fun r => !legacy.contains r.pqData

/-- The validator indices with a key registered before the PQ upgrade.

They are read from the registrations that `get_validator_pq_registrations` keeps. -/
def pqRegisteredIndices (pre : BeaconState preset .hegota) : Std.TreeSet Nat :=
  (getValidatorPqRegistrations pre).foldl
    (fun (keys : Std.TreeSet Nat) r => keys.insert r.validatorIndex.toNat) {}

/-- The PQ data that `compute_validators` reads for an index, by its dictionary of registrations.

A later registration of the index overwrites an earlier one. -/
def upgradePqData (pre : BeaconState preset .hegota) (index : Nat) : Option (PQData) :=
  ((getValidatorPqRegistrations pre).findRev? (·.validatorIndex.toNat == index)).map (·.pqData)

/-- The dictionary of `compute_validators`: the PQ data of each registered index.

It filters the registrations once, so a caller that reads many indices derives each BLS key once.

It holds `upgradePqData pre index` at each index (`upgradePqDataMap_getElem?`). -/
def upgradePqDataMap (pre : BeaconState preset .hegota) : Std.TreeMap Nat (PQData) :=
  (getValidatorPqRegistrations pre).foldl
    (fun (data : Std.TreeMap Nat (PQData)) r =>
      data.insert r.validatorIndex.toNat r.pqData)
    {}

/-- The keys of a validator after the PQ upgrade, as `compute_validators` assigns them.

A registered validator takes the XMSS key and the VRF root of its PQ data.

Any other validator takes the key and root derived from its BLS key.

The 48-byte key field takes the request form. -/
def upgradePqKeys (pqData : Option (PQData)) (v : Validator) : Validator :=
  let key := match pqData with
    | some data => pqKey data
    | none => computeLegacyXmssPubkey v.pubkey.bytes
  let root := match pqData with
    | some data => data.extract 40 80
    | none => computeLegacyVrfRoot v.pubkey.bytes
  { v with pubkey := requestPubkey key, xmssPubkey := key, vrfRoot := root }

/-- The epochs of one validator at the PQ upgrade.

PQ `compute_validators` at spec 0272625d3 assigns them (WIP mirror of pq-fast/gloas-min-ring).

A registered validator is unchanged: nothing activates at the upgrade.

An unregistered validator exits at the upgrade epoch at the latest.

Let `D` be `UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY`.

Unless it is slashed, it becomes withdrawable `D` epochs after the upgrade epoch at the latest.
-/
def upgradePqValidator (epoch withdrawabilityDelay : Epoch) (registered : Bool)
    (v : Validator) : Except TransitionError Validator := do
  if registered then return v
  let withdrawable ← if v.slashed then pure v.withdrawableEpoch else do
    let late ← liftAccessor (liftArith (addChecked epoch withdrawabilityDelay))
    pure (min v.withdrawableEpoch late)
  return { v with exitEpoch := min v.exitEpoch epoch, withdrawableEpoch := withdrawable }

/-- `computeValidators` with its dictionary of registrations, `upgradePqDataMap pre`, given.

An index is registered when the dictionary holds data for it. -/
def computeValidatorsWith (data : Std.TreeMap Nat (PQData)) (withdrawabilityDelay : Epoch)
    (pre : BeaconState preset .hegota) : Except TransitionError (Array Validator) :=
  pre.validators.data.zipIdx.mapM fun (v, i) =>
    upgradePqKeys data[i]? <$>
      upgradePqValidator (getCurrentEpoch pre) withdrawabilityDelay (data.contains i) v

/-- PQ `compute_validators`, at spec 1747ff569: the validators after the upgrade.

They are in registry order, with their XMSS keys and VRF roots.
-/
def computeValidators (withdrawabilityDelay : Epoch) (pre : BeaconState preset .hegota) :
    Except TransitionError (Array Validator) :=
  computeValidatorsWith (upgradePqDataMap pre) withdrawabilityDelay pre

/-- The PQ data of a builder key, as `compute_builders` reads it from its dictionary.

A later registration of the key overwrites an earlier one. -/
def upgradeBuilderPqData (pre : BeaconState preset .hegota) (pubkey : BLSPubkey) :
    Option XMSSPubkey :=
  ((upgradeBuilderRegistrations pre).findRev? (·.builderPubkey == pubkey)).map (·.pqData)

/-- Whether a builder registered its key before the PQ upgrade.

Only the registrations that `get_builder_pq_registrations` keeps count. -/
def isRegisteredBuilder (pre : BeaconState preset .hegota) (builder : Builder) : Bool :=
  (upgradeBuilderRegistrations pre).any (·.builderPubkey == builder.pubkey)

/-- PQ `compute_builders`, at spec 1747ff569: the builders after the upgrade, with their keys.

A registered builder keeps its epochs and takes its registered key.

Any other builder takes the key derived from its BLS key.

It becomes withdrawable at the upgrade epoch at the latest.
-/
def computeBuilders (pre : BeaconState preset .hegota) : Builders .izar :=
  let epoch := getCurrentEpoch pre
  let upgraded : Array Builder := (pre.builders (by decide)).data.map fun builder =>
    match upgradeBuilderPqData pre builder.pubkey with
    | some key => { builder with pubkey := requestPubkey key, xmssPubkey := key }
    | none =>
      let key := computeLegacyXmssPubkey builder.pubkey.bytes
      { builder with
        pubkey := requestPubkey key
        xmssPubkey := key
        withdrawableEpoch := min builder.withdrawableEpoch epoch }
  (⟨upgraded⟩ : Serialization.Ssz.ProgressiveList Builder)

/-- The builder that a pending payment pays from, `pre.builders[payment.withdrawal.builder_index]`.

Outside the registry of builders it is an error, where the spec fails. -/
def paymentBuilder (pre : BeaconState preset .hegota) (payment : BuilderPendingPayment) :
    Except TransitionError Builder := do
  let index := payment.withdrawal.builderIndex
  let some builder := (pre.builders (by decide)).data[index.toNat]?
    | throw (.accessor (.builderIndexOutOfRange index))
  return builder

/-- PQ `compute_builder_pending_payments`, at spec 0272625d3: the pending payments.

Each nonzero payment of an unregistered builder is cleared, since it can no longer settle. -/
def computeBuilderPendingPayments (pre : BeaconState preset .hegota) :
    Except TransitionError (BuilderPendingPayments preset) := do
  let payments ← (pre.builderPendingPayments (by decide)).elements.mapM fun payment => do
    if payment.withdrawal.amount == 0 then return payment
    if isRegisteredBuilder pre (← paymentBuilder pre payment) then return payment
    return BuilderPendingPayment.empty
  return .ofVector payments

/-- PQ `compute_builder_pending_withdrawals`, at spec 0272625d3.

It returns the pending withdrawals, then the withdrawal of each qualifying payment.

Those withdrawals follow in payment order.

A payment qualifies when it is nonzero, its builder is unregistered, and it reached the quorum.

The quorum is that of the Heze state. -/
def computeBuilderPendingWithdrawals (pre : BeaconState preset .hegota) :
    Except TransitionError BuilderPendingWithdrawals := do
  let quorum ← liftAccessor (getBuilderPaymentQuorumThreshold pre)
  let added ← (pre.builderPendingPayments (by decide)).elements.toList.filterMapM fun payment => do
    if payment.withdrawal.amount == 0 then return none
    let builder ← paymentBuilder pre payment
    return if !isRegisteredBuilder pre builder && quorum ≤ payment.weight then
      some payment.withdrawal else none
  return ⟨(pre.builderPendingWithdrawals (by decide)).data ++ added.toArray⟩

/-- The upgrade core of PQ `initialize_attesting_sets`, at spec 4f23e3e64.

It is the top `CORE_SIZE` by rank of the upgrade epoch's candidates that are not exiting.

The upgrade ranks it once (spec 98f9ffe58), so it has at most `CORE_SIZE` validators.
-/
def computeUpgradeCore (config : Config) (post : BeaconState preset .pq) :
    Except AccessorError (List ValidatorIndex) := do
  let epoch := getCurrentEpoch post
  let eligible ← (← getAttestingCandidates post epoch).filterMapM fun index => do
    return if (← getValidator post index).exitEpoch == FAR_FUTURE_EPOCH then some index else none
  return (← sortByCoreRank post epoch eligible).take config.CORE_SIZE.toNat

/-- The attesting set of an epoch that PQ `initialize_attesting_sets` writes, at spec fcf6be687.

Its core is the upgrade core as stored, and it draws its orbit from its other candidates.

Spec fcf6be687 drops the filter of the core by the epoch's candidates.

`computeUpgradeAttestingSet_eq` proves that the filter kept every member of the core.
-/
def computeUpgradeAttestingSetWith (config : Config) (post : BeaconState preset .pq)
    (upgradeCore : List ValidatorIndex) (epoch : Epoch) :
    Except AccessorError (AttestingSet preset) := do
  computeAttestingSet config post epoch upgradeCore (← getAttestingCandidates post epoch)

/-- The state with the attesting set of one epoch written by the upgrade, from the upgrade core. -/
def writeUpgradeAttestingSetWith (config : Config) (upgradeCore : List ValidatorIndex)
    (post : BeaconState preset .pq) (epoch : Epoch) :
    Except AccessorError (BeaconState preset .pq) := do
  let attestingSet ← computeUpgradeAttestingSetWith config post upgradeCore epoch
  let attestingSets ← writeCircular (n := preset.ATTESTING_SET_EPOCHS)
    (post.attestingSets (Nat.le_refl _)) epoch attestingSet
  return { post with attestingSets := fun _ => attestingSets }

/-- PQ `compute_upgrade_attesting_set`, at spec 1a11b371e: an attesting set of the upgrade.

It ranks the upgrade core for that epoch alone.

Spec 98f9ffe58 removes it: `initialize_attesting_sets` ranks the upgrade core once.

It keeps the members of that core that are the epoch's candidates, in rank order.

`upgradeAttestingSets_eq` proves that the upgrade writes the sets this returns.
-/
def computeUpgradeAttestingSet (config : Config) (post : BeaconState preset .pq) (epoch : Epoch) :
    Except AccessorError (AttestingSet preset) := do
  let upgradeCore ← computeUpgradeCore config post
  let candidates ← getAttestingCandidates post epoch
  -- The upgrade core in the upgrade epoch's rank order (spec 6a19d9df1).
  let core := upgradeCore.filter (candidates.contains ·)
  computeAttestingSet config post epoch core candidates

/-- The state with the set of one epoch that `compute_upgrade_attesting_set` computes. -/
def writeUpgradeAttestingSet (config : Config) (post : BeaconState preset .pq) (epoch : Epoch) :
    Except AccessorError (BeaconState preset .pq) := do
  let attestingSet ← computeUpgradeAttestingSet config post epoch
  let attestingSets ← writeCircular (n := preset.ATTESTING_SET_EPOCHS)
    (post.attestingSets (Nat.le_refl _)) epoch attestingSet
  return { post with attestingSets := fun _ => attestingSets }

/-- The state with the empty attesting set of the epoch before the upgrade.

`upgrade_to_pq` writes it at spec 48c8fb1c7.

That epoch is left to Heze: no validator attests in it.

At `GENESIS_EPOCH` there is no epoch before, and the state is unchanged. -/
def writeUpgradePreviousSet (post : BeaconState preset .pq) :
    Except AccessorError (BeaconState preset .pq) :=
  let epoch := getCurrentEpoch post
  if GENESIS_EPOCH < epoch then do
    let attestingSets ← writeCircular (n := preset.ATTESTING_SET_EPOCHS)
      (post.attestingSets (Nat.le_refl _)) (epoch - 1) (.empty (epoch - 1))
    return { post with attestingSets := fun _ => attestingSets }
  else return post

/-- PQ `initialize_attesting_sets`, at spec fcf6be687: the upgraded state with its sets.

The epoch before the upgrade gets an empty set.

The upgrade core is ranked once, and the upgrade epoch and the next get their sets from it.
-/
def upgradeAttestingSets (config : Config) (post : BeaconState preset .pq) :
    Except AccessorError (BeaconState preset .pq) := do
  let epoch := getCurrentEpoch post
  let post ← writeUpgradePreviousSet post
  let upgradeCore ← computeUpgradeCore config post
  [epoch, ← liftArith (addChecked epoch 1)].foldlM (writeUpgradeAttestingSetWith config upgradeCore)
    post

/-- The first position of each key in a registry, as `validator_pubkeys.index` finds it.

A later validator with a key already held leaves its first position. -/
def firstKeyPositions (validators : Array Validator) : Std.TreeMap BLSPubkey Nat :=
  validators.zipIdx.foldl (fun positions (v, i) => positions.insertIfNew v.pubkey i) {}

/-- `computePendingDeposits` with its dictionary of registrations, `upgradePqDataMap pre`, given.

Each deposit derives at most one key, that of the validator it names.

`validator_pubkeys.index` scans the registry for the first validator with the key of a deposit.

Here `firstKeyPositions` holds that position for every key, built once.

Building it and looking up all `D` deposit keys takes `O((V + D) log(V + 2))` key comparisons.

A matched deposit also reads `data[index]?`, whose cost depends on the `data` given.

`computePendingDepositsWith_eq_scan` states the scan of the specification. -/
def computePendingDepositsWith (data : Std.TreeMap Nat (PQData))
    (pre : BeaconState preset .hegota) : Array PendingDeposit :=
  let positions := firstKeyPositions pre.validators.data
  (pre.pendingDeposits (by decide)).data.filterMap fun deposit =>
    -- The first validator with the key of the deposit, as the spec's registry lookup finds it.
    match positions[deposit.pubkey]? with
    | some index =>
      match pre.validators.data[index]? with
      -- `Bytes48(XMSS_DEPOSIT_PREFIX + validator.pubkey)`, with the XMSS key of the PQ record.
      | some validator =>
        some { deposit with pubkey := (upgradePqKeys data[index]? validator).pubkey }
      | none => some deposit
    -- A deposit for no validator keeps a legacy key, and one that names an XMSS key goes.
    | none => if isLegacyPubkey deposit.pubkey.bytes then some deposit else none

/-- PQ `compute_pending_deposits`, at 9b46ad6ce (fork.md:398–422): the queue after the upgrade.

A deposit for a validator of the Heze state names that validator's XMSS key in request form.

A deposit for no validator keeps its key if it is legacy, and is removed otherwise.

Such a deposit is not valid before the upgrade, since its key field names no BLS key.

The specification reads the key from `validators[index]`, the output of `compute_validators`.

That validator holds the key that `upgradePqKeys` gives the old validator at `index`.

So the key is read from `pre`, and every index found is in range.
-/
def computePendingDeposits (pre : BeaconState preset .hegota) : Array PendingDeposit :=
  computePendingDepositsWith (upgradePqDataMap pre) pre

/-- The upgrade of a Heze state to Izar, after its registration filter, up to the lookahead.

It applies the validator assignments in registry order (izar fork.md, `upgrade_to_izar`).

The window of payload committees is cut to `PTC_SIZE_PQ` members, which Izar's size is.

The proposers of the upgrade epoch and of the lookahead are drawn again on the upgraded state.

From spec 0272625d3 every validator left active is registered.

So the upgrade fails when no validator is active and unslashed. -/
def upgradeToIzarMergedLookahead (config : Config) (pre : BeaconState preset .hegota) :
    Except TransitionError (BeaconState preset .izar) := do
  -- One dictionary of registrations serves the validators and the pending deposits.
  let data := upgradePqDataMap pre
  let validators ←
    computeValidatorsWith data config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre
  -- The builders that did not register exit.
  --
  -- Their pending payments are settled or cleared (spec 0272625d3).
  let builders := computeBuilders pre
  let payments ← computeBuilderPendingPayments pre
  let builderWithdrawals ← computeBuilderPendingWithdrawals pre
  let bid := pre.latestExecutionPayloadBid (by decide)
  let window := pre.ptcWindow (by decide)
  let n := preset.PTC_SIZE_PQ.toNat
  let committees ← if fits : n ≤ preset.PTC_SIZE.toNat then
    pure (window.elements.map fun committee => (committee.take n).cast (Nat.min_eq_left fits))
  else liftSsz (.error (.count n preset.PTC_SIZE.toNat))
  let post : BeaconState preset .izar := {
    genesisTime := pre.genesisTime
    genesisValidatorsRoot := pre.genesisValidatorsRoot
    slot := pre.slot
    forkVersions := ⟨pre.forkVersions.currentVersion, config.IZAR_FORK_VERSION, getCurrentEpoch pre⟩
    latestBlockHeader := pre.latestBlockHeader
    blockRoots := pre.blockRoots
    stateRoots := pre.stateRoots
    historicalRoots := pre.historicalRoots
    eth1Data := fun before => absurd before (by decide)
    eth1DataVotes := fun before => absurd before (by decide)
    eth1DepositIndex := fun before => absurd before (by decide)
    validators := .ofData validators fun before => absurd before (by decide)
    balances := carryList (by decide) pre.balances
    randaoMixes := pre.randaoMixes
    slashings := pre.slashings
    previousEpochAttestations := fun before => absurd before (by decide)
    currentEpochAttestations := fun before => absurd before (by decide)
    previousEpochParticipation := fun _ => carryList (by decide) (pre.previousEpochParticipation (by decide))
    currentEpochParticipation := fun _ => carryList (by decide) (pre.currentEpochParticipation (by decide))
    justificationBits := pre.justificationBits
    previousJustifiedCheckpoint := pre.previousJustifiedCheckpoint
    currentJustifiedCheckpoint := pre.currentJustifiedCheckpoint
    finalizedCheckpoint := pre.finalizedCheckpoint
    inactivityScores := fun _ => carryList (by decide) (pre.inactivityScores (by decide))
    currentSyncCommittee := fun during => absurd during.2 (by decide)
    nextSyncCommittee := fun during => absurd during.2 (by decide)
    latestExecutionPayloadHeader := fun during => absurd during.2 (by decide)
    latestBlockHash := fun _ => pre.latestBlockHash (by decide)
    nextWithdrawalIndex := fun _ => pre.nextWithdrawalIndex (by decide)
    nextWithdrawalValidatorIndex := fun _ => pre.nextWithdrawalValidatorIndex (by decide)
    historicalSummaries := fun _ => pre.historicalSummaries (by decide)
    depositRequestsStartIndex := fun during => absurd during.2 (by decide)
    depositBalanceToConsume := fun _ => pre.depositBalanceToConsume (by decide)
    exitBalanceToConsume := fun _ => pre.exitBalanceToConsume (by decide)
    earliestExitEpoch := fun _ => pre.earliestExitEpoch (by decide)
    consolidationBalanceToConsume := fun _ => pre.consolidationBalanceToConsume (by decide)
    earliestConsolidationEpoch := fun _ => pre.earliestConsolidationEpoch (by decide)
    pendingDeposits := fun _ =>
      ⟨computePendingDepositsWith data pre, fun before => absurd before (by decide)⟩
    pendingPartialWithdrawals := fun _ => carryList (by decide) (pre.pendingPartialWithdrawals (by decide))
    pendingConsolidations := fun _ => carryList (by decide) (pre.pendingConsolidations (by decide))
    -- The lookahead is drawn below, on the upgraded registry.
    proposerLookahead := fun _ => Vector.replicate _ 0
    builders := fun _ => builders
    nextWithdrawalBuilderIndex := fun _ => pre.nextWithdrawalBuilderIndex (by decide)
    executionPayloadAvailability := fun _ => pre.executionPayloadAvailability (by decide)
    builderPendingPayments := fun _ => payments
    builderPendingWithdrawals := fun _ => builderWithdrawals
    latestExecutionPayloadBid := fun _ =>
      { bid with blobKzgCommitments := bid.blobKzgCommitments.cast .izar }
    payloadExpectedWithdrawals := fun _ => (pre.payloadExpectedWithdrawals (by decide)).cast .izar
    ptcWindow := fun _ => .ofVector committees
    -- Izar removes the registration lists (EIP-8530), and preregistrations start empty.
    validatorPqRegistrations := fun during => absurd during.2 (by decide)
    builderPqRegistrations := fun during => absurd during.2 (by decide)
    validatorPreregistrations := fun _ => ⟨#[]⟩
    builderPreregistrations := fun _ => ⟨#[]⟩
    attestingSets := fun pq => absurd pq (by decide)
    coreEntryBalance := fun pq => absurd pq (by decide) }
  -- The proposers of the upgrade epoch and of the lookahead, with the seeds of the Heze state.
  let lookahead ← liftAccessor (initializeProposerLookahead post)
  return { post with proposerLookahead := fun _ => lookahead }

/-- The window of payload timeliness committees of a state that an upgrade made.

The epoch before the upgrade keeps its committees.

The upgrade epoch and the next take the committees drawn from the upgraded state.

Izar's and PQ's upgrades both draw them (izar fork.md and pq fork.md, the end of the upgrade). -/
def redrawUpgradePtcWindow (post : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    Except AccessorError (PayloadTimelinessCommitteeWindow preset fork) := do
  -- Let `e` be the upgrade epoch and `P = SLOTS_PER_EPOCH`.
  --
  -- Position `q >= P` takes the committee of slot `e * P + q - P`, drawn from the upgraded state.
  --
  -- The first window of Gloas draws the same committees.
  let drawn ← initializePtcWindow post
  let kept := (post.ptcWindow gloas).elements
  -- Each position `q < P`, of the epoch before the upgrade, keeps its committee.
  return .ofVector (Vector.ofFn fun q =>
    if q.val < preset.SLOTS_PER_EPOCH.toNat then kept[q] else drawn.elements[q])

/-- Upgrade a Heze state to Izar after its registration filter.

The name stays from the consolidation merge that pq-orbit dcf80de99 removes.

The state is upgraded up to the proposer lookahead.

Then the payload timeliness committees of the upgrade epoch and the next are drawn again on it.

They are drawn after the proposers (spec 196f71028, fork.md). -/
def upgradeToIzarMerged (config : Config) (pre : BeaconState preset .hegota) :
    Except TransitionError (BeaconState preset .izar) := do
  let post ← upgradeToIzarMergedLookahead config pre
  -- The committees of the upgrade epoch and the next, drawn after the proposers.
  let window ← liftAccessor (redrawUpgradePtcWindow post (by decide))
  return { post with ptcWindow := fun _ => window }

/-- Upgrade a Heze state to Izar (izar fork.md, `upgrade_to_izar`).

It first removes the validator and builder registrations written after the finalized slot.

That step is pq-orbit ab9d310cc; before it, spec cf754297d removed only validator registrations.

Then it upgrades the filtered state; from pq-orbit dcf80de99 nothing is merged in between.

From spec 1747ff569 the exit and consolidation queues carry over from the Heze state.

EthLib's rewrite transfers no consolidation; that rule of Izar is pq-orbit-swarm task 529's. -/
def upgradeToIzar (config : Config) (pre : BeaconState preset .hegota) :
    Except TransitionError (BeaconState preset .izar) := do
  -- The current epoch of the Heze state comes first.
  --
  -- It fails for `SLOTS_PER_EPOCH = 0`.
  --
  -- The finalized slot of the filter comes next, and fails when it overflows 64 bits (cf754297d).
  let _ ← liftAccessor (liftArith do
    let _ ← divChecked pre.slot preset.SLOTS_PER_EPOCH
    computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch)
  -- Only finalized validator and builder registrations count (pq-orbit ab9d310cc).
  upgradeToIzarMerged config (removeUnfinalizedPqRegistrations pre)

/-- The PQ state of an Izar state, with the attesting sets written and the lookahead drawn.

Every field of the Izar state carries over, and the fork version moves to PQ.

The attesting sets are written on it (`initialize_attesting_sets`, pq fork.md).

Then the proposers of the upgrade epoch and of the lookahead are drawn again on it. -/
def upgradeToPqLookahead (config : Config) (pre : BeaconState preset .izar) :
    Except TransitionError (BeaconState preset .pq) := do
  let post : BeaconState preset .pq := {
    genesisTime := pre.genesisTime
    genesisValidatorsRoot := pre.genesisValidatorsRoot
    slot := pre.slot
    forkVersions := ⟨pre.forkVersions.currentVersion, config.PQ_FORK_VERSION, getCurrentEpoch pre⟩
    latestBlockHeader := pre.latestBlockHeader
    blockRoots := pre.blockRoots
    stateRoots := pre.stateRoots
    historicalRoots := pre.historicalRoots
    eth1Data := fun before => absurd before (by decide)
    eth1DataVotes := fun before => absurd before (by decide)
    eth1DepositIndex := fun before => absurd before (by decide)
    validators := .ofData pre.validators.data fun before => absurd before (by decide)
    balances := recastList (by decide) pre.balances
    randaoMixes := pre.randaoMixes
    slashings := pre.slashings
    previousEpochAttestations := fun before => absurd before (by decide)
    currentEpochAttestations := fun before => absurd before (by decide)
    previousEpochParticipation := fun _ =>
      recastList (by decide) (pre.previousEpochParticipation (by decide))
    currentEpochParticipation := fun _ =>
      recastList (by decide) (pre.currentEpochParticipation (by decide))
    justificationBits := pre.justificationBits
    previousJustifiedCheckpoint := pre.previousJustifiedCheckpoint
    currentJustifiedCheckpoint := pre.currentJustifiedCheckpoint
    finalizedCheckpoint := pre.finalizedCheckpoint
    inactivityScores := fun _ => recastList (by decide) (pre.inactivityScores (by decide))
    currentSyncCommittee := fun during => absurd during.2 (by decide)
    nextSyncCommittee := fun during => absurd during.2 (by decide)
    latestExecutionPayloadHeader := fun during => absurd during.2 (by decide)
    latestBlockHash := fun _ => pre.latestBlockHash (by decide)
    nextWithdrawalIndex := fun _ => pre.nextWithdrawalIndex (by decide)
    nextWithdrawalValidatorIndex := fun _ => pre.nextWithdrawalValidatorIndex (by decide)
    historicalSummaries := fun _ => pre.historicalSummaries (by decide)
    depositRequestsStartIndex := fun during => absurd during.2 (by decide)
    depositBalanceToConsume := fun _ => pre.depositBalanceToConsume (by decide)
    exitBalanceToConsume := fun _ => pre.exitBalanceToConsume (by decide)
    earliestExitEpoch := fun _ => pre.earliestExitEpoch (by decide)
    consolidationBalanceToConsume := fun _ => pre.consolidationBalanceToConsume (by decide)
    earliestConsolidationEpoch := fun _ => pre.earliestConsolidationEpoch (by decide)
    pendingDeposits := fun _ => recastList (by decide) (pre.pendingDeposits (by decide))
    pendingPartialWithdrawals := fun _ =>
      recastList (by decide) (pre.pendingPartialWithdrawals (by decide))
    pendingConsolidations := fun _ => recastList (by decide) (pre.pendingConsolidations (by decide))
    -- The lookahead is drawn below, on the state with its attesting sets.
    proposerLookahead := fun _ => Vector.replicate _ 0
    builders := fun _ => pre.builders (by decide)
    nextWithdrawalBuilderIndex := fun _ => pre.nextWithdrawalBuilderIndex (by decide)
    executionPayloadAvailability := fun _ => pre.executionPayloadAvailability (by decide)
    builderPendingPayments := fun _ => pre.builderPendingPayments (by decide)
    builderPendingWithdrawals := fun _ => pre.builderPendingWithdrawals (by decide)
    latestExecutionPayloadBid := fun _ =>
      recastBid .pq (pre.latestExecutionPayloadBid (by decide))
    payloadExpectedWithdrawals := fun _ => (pre.payloadExpectedWithdrawals (by decide)).cast .pq
    ptcWindow := fun _ => pre.ptcWindow (by decide)
    validatorPqRegistrations := fun during => absurd during.2 (by decide)
    builderPqRegistrations := fun during => absurd during.2 (by decide)
    validatorPreregistrations := fun _ => pre.validatorPreregistrations (by decide)
    builderPreregistrations := fun _ => pre.builderPreregistrations (by decide)
    -- The attesting sets are written below, on the upgraded state.
    attestingSets := fun _ => Vector.replicate _ default
    coreEntryBalance := fun _ => 0 }
  let post ← liftAccessor (upgradeAttestingSets config post)
  -- The proposers of the upgrade epoch and of the lookahead, on the state with its sets.
  let lookahead ← liftAccessor (initializeProposerLookahead post)
  return { post with proposerLookahead := fun _ => lookahead }

/-- Upgrade an Izar state to PQ (pq fork.md, `upgrade_to_pq`).

The PQ state carries every field of the Izar state, with the attesting sets written.

The proposers and then the payload timeliness committees of the upgrade epoch are drawn again.

The previous fork version of the result is the current version of the Izar state.

The recomputation of the consolidation churn when both upgrades share an epoch is task 529's. -/
def upgradeToPq (config : Config) (pre : BeaconState preset .izar) :
    Except TransitionError (BeaconState preset .pq) := do
  let post ← upgradeToPqLookahead config pre
  -- The committees of the upgrade epoch and the next, drawn after the proposers.
  let window ← liftAccessor (redrawUpgradePtcWindow post (by decide))
  return { post with ptcWindow := fun _ => window }

end EthLib.Consensus
