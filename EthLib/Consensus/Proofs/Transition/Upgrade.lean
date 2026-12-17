module

public import EthLib.Consensus.Proofs.Transition.BuilderRequests
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.TargetFlags
public import EthLib.Consensus.Transition.ForkBoundary
public import EthLib.Consensus.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: the upgrades of the state

Each upgrade keeps the slot, the three checkpoints and the block roots.

Each upgrade keeps the invariant that each valid block keeps, and the finalized checkpoint.

The upgrades of a slot keep the effective balances within the bands of hysteresis.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Upgrade frames -/

/-- A step that keeps each byte of flags or zeroes it adds no target flag. -/
theorem TargetFlagAt.of_flagsKeptOrZero {fork : Fork} {state after : BeaconState preset fork}
    {altair : .altair ≤ fork} {current : Bool} {position : Nat}
    (kept : FlagsKeptOrZero state after)
    (flagged : TargetFlagAt (recentParticipation after altair current) position) :
    TargetFlagAt (recentParticipation state altair current) position := by
  obtain ⟨flags, found, set⟩ := flagged
  have kept := kept altair position flags
  cases current
  · rcases kept.1 found with old | ⟨rfl, -⟩
    · exact ⟨flags, old, set⟩
    · exact absurd set (by decide)
  · rcases kept.2 found with old | ⟨rfl, -⟩
    · exact ⟨flags, old, set⟩
    · exact absurd set (by decide)

/-- An upgrade to a fork no earlier than the fork before. -/
structure UpgradeFrame (config : Config) {fork post : Fork} (pre : BeaconState preset fork)
    (after : BeaconState preset post) : Prop where
  forward : fork ≤ post
  -- It keeps the slot, the three checkpoints, the bits of justification and the block roots.
  slot : after.slot = pre.slot
  finalized : after.finalizedCheckpoint = pre.finalizedCheckpoint
  previousJustified : after.previousJustifiedCheckpoint = pre.previousJustifiedCheckpoint
  currentJustified : after.currentJustifiedCheckpoint = pre.currentJustifiedCheckpoint
  justificationBits : after.justificationBits = pre.justificationBits
  blockRoots : after.blockRoots = pre.blockRoots
  -- It also keeps the genesis validators root.
  genesisValidatorsRoot : after.genesisValidatorsRoot = pre.genesisValidatorsRoot
  -- The current fork version becomes the previous one.
  previousVersion : after.forkVersions.previousVersion = pre.forkVersions.currentVersion
  -- The new current version is that of the fork after.
  currentVersion : after.forkVersions.currentVersion = config.forkVersion post
  -- It never shrinks the registry.
  registryGrows : pre.validators.data.size ≤ after.validators.data.size
  -- Before PQ, the public keys of the validators before it are a prefix of the keys after it.
  --
  -- The upgrade to PQ rewrites every key field, so it keeps no prefix.
  pubkeysPrefix : post < .pq → validatorKeys pre <+: validatorKeys after
  -- Before PQ, when no two validators share a key before it, none share a key after it.
  --
  -- After the upgrade to PQ two keys meet only on a collision of derived keys.
  pubkeysDistinct : post < .pq → PubkeysDistinct pre → PubkeysDistinct after
  -- When each validator has one balance before it, each has one after it.
  balancesMatch : BalancesMatch pre → BalancesMatch after
  -- When each validator may withdraw no earlier than it exits before it, the same holds after it.
  exitsOrdered : ExitsOrdered pre → ExitsOrdered after
  -- Let the largest effective balances of the preset be whole numbers of increments.
  --
  -- When each effective balance is a whole number of increments before it, the same holds after it.
  --
  -- From PQ the sweep thresholds before it, the caps of compounding validators, must be aligned.
  aligned : MaxEffectiveBalancesAligned preset → EffectiveBalancesAligned pre →
    SweepThresholdsAligned pre → EffectiveBalancesAligned after
  -- Let the effective balances before it be aligned, with the largest ones of the preset.
  --
  -- When the sweep thresholds are whole numbers of increments before it, they are after it.
  thresholdsAligned : MaxEffectiveBalancesAligned preset → EffectiveBalancesAligned pre →
    SweepThresholdsAligned pre → SweepThresholdsAligned after
  -- From Altair, a target flag after it was a target flag at its position before.
  flags : ∀ (altair : .altair ≤ fork) (current : Bool) (position : Nat),
    TargetFlagAt (recentParticipation after (Nat.le_trans altair forward) current) position →
      TargetFlagAt (recentParticipation pre altair current) position
  -- It keeps the slashed flag at each position of the registry.
  slashed : ∀ position, slashedFlagAt after position = slashedFlagAt pre position
  -- When the next sweep of withdrawals starts inside the registry before it, it does after it.
  sweepStartInside : SweepStartInside pre → SweepStartInside after
  -- So does the next sweep of builders, inside the registry of builders.
  builderSweepStartInside : BuilderSweepStartInside pre → BuilderSweepStartInside after
  -- When each queued partial withdrawal names a validator before it, each does after it.
  partialWithdrawalsInside : PartialWithdrawalsInside pre → PartialWithdrawalsInside after
  -- When each position of the registry fits a 64-bit index before it, each does after it.
  registryIndexable : pre.RegistryIndexable → after.RegistryIndexable

/-- An upgrade that carries the registry and both lists of flags as the same sequences.

It also keeps the number of balances.

The starts of both sweeps and the queue of partial withdrawals must stay inside their registries.
-/
theorem UpgradeFrame.of_carried {fork post : Fork} {pre : BeaconState preset fork}
    {after : BeaconState preset post} (forward : fork ≤ post) (early : post < .pq)
    (slot : after.slot = pre.slot)
    (finalized : after.finalizedCheckpoint = pre.finalizedCheckpoint)
    (previousJustified : after.previousJustifiedCheckpoint = pre.previousJustifiedCheckpoint)
    (currentJustified : after.currentJustifiedCheckpoint = pre.currentJustifiedCheckpoint)
    (justificationBits : after.justificationBits = pre.justificationBits)
    (blockRoots : after.blockRoots = pre.blockRoots)
    (genesisValidatorsRoot : after.genesisValidatorsRoot = pre.genesisValidatorsRoot)
    (previousVersion : after.forkVersions.previousVersion = pre.forkVersions.currentVersion)
    (currentVersion : after.forkVersions.currentVersion = config.forkVersion post)
    (validators : after.validators.data = pre.validators.data)
    (balances : after.balances.data.size = pre.balances.data.size)
    (participation : ∀ (altair : .altair ≤ fork) (current : Bool),
      (recentParticipation after (Nat.le_trans altair forward) current).data =
        (recentParticipation pre altair current).data)
    -- From Capella it carries the start of the sweep, or sets zero when the fork before is earlier.
    (sweepStart : ∀ capella : .shapella ≤ post, after.nextWithdrawalValidatorIndex capella =
      if early : .shapella ≤ fork then pre.nextWithdrawalValidatorIndex early else 0)
    -- From Gloas the sweep of builders starts at zero, or keeps its start in a registry no shorter.
    (builderSweepStart : ∀ gloas : .glamsterdam ≤ post,
      after.nextWithdrawalBuilderIndex gloas = 0 ∨ ∃ early : .glamsterdam ≤ fork,
        after.nextWithdrawalBuilderIndex gloas = pre.nextWithdrawalBuilderIndex early ∧
          (pre.builders early).data.size ≤ (after.builders gloas).data.size)
    -- From Electra it carries the queue, or sets an empty one when the fork before is earlier.
    (partialWithdrawals : ∀ electra : .pectra ≤ post,
      (after.pendingPartialWithdrawals electra).data =
        if early : .pectra ≤ fork then (pre.pendingPartialWithdrawals early).data else #[]) :
    UpgradeFrame config pre after where
  forward := forward
  slot := slot
  finalized := finalized
  previousJustified := previousJustified
  currentJustified := currentJustified
  justificationBits := justificationBits
  blockRoots := blockRoots
  genesisValidatorsRoot := genesisValidatorsRoot
  previousVersion := previousVersion
  currentVersion := currentVersion
  registryGrows := by rw [validators]; exact Nat.le_refl _
  pubkeysPrefix _ := by unfold validatorKeys; rw [validators]; exact List.prefix_refl _
  pubkeysDistinct _ := by unfold PubkeysDistinct validatorKeys; rw [validators]; exact id
  balancesMatch holds := by
    unfold BalancesMatch at holds ⊢
    rw [balances, validators]
    exact holds
  exitsOrdered holds := by
    unfold ExitsOrdered at holds ⊢
    rw [validators]
    exact holds
  aligned _ holds _ := by
    unfold EffectiveBalancesAligned at holds ⊢
    rw [validators]
    exact holds
  thresholdsAligned _ _ _ pq := absurd pq (Nat.not_le_of_lt early)
  flags altair current position flagged := by
    obtain ⟨flags, found, set⟩ := flagged
    exact ⟨flags, by rw [← participation altair current]; exact found, set⟩
  slashed _ := by unfold slashedFlagAt; rw [validators]
  sweepStartInside holds capella := by
    rw [sweepStart capella, validators]
    split
    · exact holds _
    · exact .inr rfl
  builderSweepStartInside holds gloas := by
    rcases builderSweepStart gloas with zero | ⟨early, start, grows⟩
    · exact .inr zero
    · rw [start]
      exact (holds early).imp (fun inside => Nat.lt_of_lt_of_le inside grows) id
  partialWithdrawalsInside holds electra entry member := by
    rw [partialWithdrawals electra] at member
    rw [validators]
    split at member
    · exact holds _ entry member
    · simp at member
  registryIndexable holds := by
    unfold BeaconState.RegistryIndexable at holds ⊢
    rw [validators]
    exact holds

/-- An upgrade frame followed by a block frame of the new fork is an upgrade frame.

It needs the steps after the upgrade to keep every slashed flag, since a block frame may slash. -/
theorem UpgradeFrame.trans_blockFrame {fork post : Fork} {pre : BeaconState preset fork}
    {middle after : BeaconState preset post} (one : UpgradeFrame config pre middle)
    (two : BlockFrame middle after)
    (slashed : ∀ position, slashedFlagAt after position = slashedFlagAt middle position) :
    UpgradeFrame config pre after where
  forward := one.forward
  slot := two.slot.trans one.slot
  finalized := two.finalized.trans one.finalized
  previousJustified := two.previousJustified.trans one.previousJustified
  currentJustified := two.currentJustified.trans one.currentJustified
  justificationBits := two.justificationBits.trans one.justificationBits
  blockRoots := two.blockRoots.trans one.blockRoots
  genesisValidatorsRoot := two.genesisValidatorsRoot.trans one.genesisValidatorsRoot
  previousVersion := by rw [two.forkVersions]; exact one.previousVersion
  currentVersion := by rw [two.forkVersions]; exact one.currentVersion
  registryGrows := Nat.le_trans one.registryGrows two.registryGrows
  pubkeysPrefix early := (one.pubkeysPrefix early).trans two.pubkeysPrefix
  pubkeysDistinct early := two.pubkeysDistinct ∘ one.pubkeysDistinct early
  balancesMatch := two.balancesMatch ∘ one.balancesMatch
  exitsOrdered := two.exitsOrdered ∘ one.exitsOrdered
  aligned maxAligned holds held :=
    two.aligned maxAligned (one.aligned maxAligned holds held)
      (one.thresholdsAligned maxAligned holds held)
  thresholdsAligned maxAligned holds held :=
    two.thresholdsAligned maxAligned (one.thresholdsAligned maxAligned holds held)
  flags altair current position flagged :=
    one.flags altair current position (flagged.of_flagsKeptOrZero two.flags)
  slashed position := (slashed position).trans (one.slashed position)
  sweepStartInside := two.sweepStartInside ∘ one.sweepStartInside
  builderSweepStartInside := two.builderSweepStartInside ∘ one.builderSweepStartInside
  partialWithdrawalsInside := two.partialWithdrawalsInside ∘ one.partialWithdrawalsInside
  registryIndexable := two.registryIndexable ∘ one.registryIndexable

/-- An upgrade frame carries the invariant from the state before to the state after. -/
theorem UpgradeFrame.invariant {fork post : Fork} {pre : BeaconState preset fork}
    {after : BeaconState preset post} (frame : UpgradeFrame config pre after)
    (holds : Invariant pre) : Invariant after where
  balancesMatch := frame.balancesMatch holds.balancesMatch
  exitsOrdered := frame.exitsOrdered holds.exitsOrdered
  ordered := by
    have := holds.ordered
    unfold CheckpointsOrdered at this ⊢
    rw [frame.finalized, frame.previousJustified, frame.currentJustified]
    exact this
  settled := by
    have := holds.settled
    unfold JustifiedSettled getPreviousEpoch getCurrentEpoch at this ⊢
    rw [frame.currentJustified, frame.slot]
    exact this
  aligned maxAligned :=
    frame.aligned maxAligned (holds.aligned maxAligned) (holds.thresholdsAligned maxAligned)
  sweepStartInside := frame.sweepStartInside holds.sweepStartInside
  builderSweepStartInside := frame.builderSweepStartInside holds.builderSweepStartInside
  partialWithdrawalsInside := frame.partialWithdrawalsInside holds.partialWithdrawalsInside
  registryIndexable := frame.registryIndexable holds.registryIndexable
  thresholdsAligned maxAligned :=
    frame.thresholdsAligned maxAligned (holds.aligned maxAligned)
      (holds.thresholdsAligned maxAligned)

/-! ## The upgrades -/

/-- An upgrade before Gloas carries the registry, the balances, the slot and the checkpoints.

The fork version moves to that of the later fork at the current epoch. -/
theorem carryFields_spec {fork post : Fork} (pre : BeaconState preset fork)
    (upgrade : fork < post) (before : post < .glamsterdam) :
    (carryFields config post pre upgrade before).validators.data = pre.validators.data ∧
      (carryFields config post pre upgrade before).balances.data = pre.balances.data ∧
      (carryFields config post pre upgrade before).slot = pre.slot ∧
      (carryFields config post pre upgrade before).finalizedCheckpoint =
        pre.finalizedCheckpoint ∧
      (carryFields config post pre upgrade before).currentJustifiedCheckpoint =
        pre.currentJustifiedCheckpoint ∧
      (carryFields config post pre upgrade before).forkVersions =
        ⟨pre.forkVersions.currentVersion, config.forkVersion post, getCurrentEpoch pre⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An upgrade from Phase 0 gives each validator zero flags and a zero inactivity score. -/
theorem carryFields_of_lt_altair {fork post : Fork} (pre : BeaconState preset fork)
    (upgrade : fork < post) (before : post < .glamsterdam) (phase0 : fork < .altair)
    (altair : .altair ≤ post) :
    ((carryFields config post pre upgrade before).previousEpochParticipation altair).data =
        Array.replicate pre.validators.data.size 0 ∧
      ((carryFields config post pre upgrade before).currentEpochParticipation altair).data =
        Array.replicate pre.validators.data.size 0 ∧
      ((carryFields config post pre upgrade before).inactivityScores altair).data =
        Array.replicate pre.validators.data.size 0 := by
  have early : ¬Fork.altair ≤ fork := Nat.not_le_of_lt phase0
  simp [carryFields, early, zeroPerValidator]

/-- One translated attestation changes only the flags of the previous epoch, and keeps their count.
-/
theorem translateAttestation_spec {fork : Fork} {state after : BeaconState preset fork}
    {altair : .altair ≤ fork} {attestation : PendingAttestation preset}
    (computed : translateAttestation state altair attestation = .ok after) :
    ∃ participation : EpochParticipation preset fork,
      after = { state with previousEpochParticipation := fun _ => participation } ∧
        participation.data.size = (state.previousEpochParticipation altair).data.size := by
  simp only [translateAttestation, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, -, _, -, participation, folded, rfl⟩ := computed
  refine ⟨participation, rfl, ?_⟩
  refine foldlM_ok_invariant
    (fun (list : EpochParticipation preset fork) =>
      list.data.size = (state.previousEpochParticipation altair).data.size)
    (fun list index list' same step => ?_) rfl folded
  split at step
  · cases step
    simpa using same
  · cases step

/-- A fold of translated attestations keeps every field but the flags of the previous epoch.

Those flags keep their count. -/
theorem foldlM_translateAttestation {fork : Fork} {altair : .altair ≤ fork}
    {attestations : List (PendingAttestation preset)} {state after : BeaconState preset fork}
    (computed : attestations.foldlM (fun state attestation =>
      translateAttestation state altair attestation) state = .ok after) :
    ∃ participation : EpochParticipation preset fork,
      after = { state with previousEpochParticipation := fun _ => participation } ∧
        participation.data.size = (state.previousEpochParticipation altair).data.size := by
  refine foldlM_ok_invariant
    (fun (middle : BeaconState preset fork) => ∃ participation : EpochParticipation preset fork,
      middle = { state with previousEpochParticipation := fun _ => participation } ∧
        participation.data.size = (state.previousEpochParticipation altair).data.size)
    (fun middle attestation next holds step => ?_) ⟨_, rfl, rfl⟩ computed
  obtain ⟨participation, rfl, same⟩ := holds
  obtain ⟨participation', rfl, same'⟩ := translateAttestation_spec step
  exact ⟨participation', rfl, same'.trans same⟩

/-- The upgrade to Altair translates the pending attestations, from the carried fields.

It then sets both sync committees to one committee. -/
theorem upgradeToAltair_ok {pre : BeaconState preset .phase0}
    {after : BeaconState preset .altair} (computed : upgradeToAltair config pre = .ok after) :
    ∃ middle, (pre.previousEpochAttestations (by decide)).data.toList.foldlM
        (fun state attestation => translateAttestation state (by decide) attestation)
        (carryFields config .altair pre (by decide) (by decide)) = .ok middle ∧
      ∃ committee, after = { middle with
        currentSyncCommittee := fun _ => committee, nextSyncCommittee := fun _ => committee } := by
  simp only [upgradeToAltair, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨middle, folded, _, -, rfl⟩ := computed
  rw [← Array.foldlM_toList] at folded
  exact ⟨middle, folded, _, rfl⟩

private theorem upgradeToAltair_frame_spec {pre : BeaconState preset .phase0}
    {after : BeaconState preset .altair} (computed : upgradeToAltair config pre = .ok after) :
    UpgradeFrame config pre after ∧
    after.validators.data = pre.validators.data ∧ after.balances.data = pre.balances.data ∧
      (after.previousEpochParticipation (by decide)).data.size = pre.validators.data.size ∧
      (after.currentEpochParticipation (by decide)).data.size = pre.validators.data.size ∧
      (after.inactivityScores (by decide)).data.size = pre.validators.data.size ∧
      after.currentSyncCommittee (by decide) = after.nextSyncCommittee (by decide) ∧
      after.forkVersions =
        ⟨pre.forkVersions.currentVersion, config.ALTAIR_FORK_VERSION, getCurrentEpoch pre⟩ := by
  obtain ⟨_, folded, _, rfl⟩ := upgradeToAltair_ok computed
  obtain ⟨participation, rfl, same⟩ := foldlM_translateAttestation folded
  obtain ⟨previous, current, scores⟩ := carryFields_of_lt_altair (config := config)
    (post := .altair) pre (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · exact UpgradeFrame.of_carried (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl
      (fun altair => absurd altair (by decide)) (fun capella => absurd capella (by decide))
      (fun gloas => absurd gloas (by decide)) fun electra => absurd electra (by decide)
  · show participation.data.size = _
    rw [same, previous, Array.size_replicate]
  · show (_ : EpochParticipation preset .altair).data.size = _
    rw [current, Array.size_replicate]
  · show (_ : InactivityScores preset .altair).data.size = _
    rw [scores, Array.size_replicate]

/-- The upgrade to Altair keeps the registry and the balances.

Each list of flags and of inactivity scores has one entry for each validator.

Both sync committees are the same committee, and the fork version moves to Altair. -/
theorem upgradeToAltair_spec {pre : BeaconState preset .phase0}
    {after : BeaconState preset .altair} (computed : upgradeToAltair config pre = .ok after) :
    after.validators.data = pre.validators.data ∧ after.balances.data = pre.balances.data ∧
      (after.previousEpochParticipation (by decide)).data.size = pre.validators.data.size ∧
      (after.currentEpochParticipation (by decide)).data.size = pre.validators.data.size ∧
      (after.inactivityScores (by decide)).data.size = pre.validators.data.size ∧
      after.currentSyncCommittee (by decide) = after.nextSyncCommittee (by decide) ∧
      after.forkVersions =
        ⟨pre.forkVersions.currentVersion, config.ALTAIR_FORK_VERSION, getCurrentEpoch pre⟩ :=
  (upgradeToAltair_frame_spec computed).2

/-- What each step of the Electra upgrade keeps.

It keeps the number of validators and of balances, the fork versions and the deposit start index.

It also keeps the slashed flag at each position of the registry.
-/
def ElectraKept {fork : Fork} (state after : BeaconState preset fork) : Prop :=
  SameSizes state after ∧ after.forkVersions = state.forkVersions ∧
    after.depositRequestsStartIndex = state.depositRequestsStartIndex ∧
    ∀ position, slashedFlagAt after position = slashedFlagAt state position

theorem ElectraKept.trans {fork : Fork} {first second third : BeaconState preset fork}
    (one : ElectraKept first second) (two : ElectraKept second third) :
    ElectraKept first third :=
  ⟨one.1.trans two.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
    fun position => (two.2.2.2 position).trans (one.2.2.2 position)⟩

theorem electraKept_queuePreActivation {fork : Fork} {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queuePreActivation state electra index = .ok after) : ElectraKept state after := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨validator, found, _, -, _, -, _, set₁, _, set₂, rfl⟩ := computed
  have sizes₁ := sameSizes_setBalance set₁
  have sizes₂ := sameSizes_setValidator set₂
  obtain ⟨_, rfl⟩ := setBalance_ok set₁
  rw [getValidator_eq_getValidatorAt] at found
  rw [setValidator_eq_setValidatorAt] at set₂
  -- The balance write keeps the registry, so the read of the validator holds after it.
  have flags := slashedFlagAt_setValidatorAt (old := validator) (by exact found) set₂ rfl
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set₂
  exact ⟨sizes₁.trans (sizes₂.trans ⟨rfl, rfl⟩), rfl, rfl, flags⟩

theorem electraKept_queueCompoundingExcess {fork : Fork} {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : Nat}
    (computed : queueCompoundingExcess state electra index = .ok after) :
    ElectraKept state after := by
  unfold queueCompoundingExcess at computed
  split at computed
  · split at computed
    · have queued := liftAccessor_ok.mp computed
      refine ⟨sameSizes_queueExcessActiveBalance queued, ?_⟩
      obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queued
      exact ⟨rfl, rfl, fun _ => rfl⟩
    · cases computed
      exact ⟨SameSizes.refl _, rfl, rfl, fun _ => rfl⟩
  · cases computed
    exact ⟨SameSizes.refl _, rfl, rfl, fun _ => rfl⟩

/-- Queueing a validator that is not yet active keeps its key and its flag.

It changes no exit epoch. -/
theorem EpochFrameLaws.queuePreActivation {fork : Fork}
    {R : BeaconState preset fork → BeaconState preset fork → Prop} (laws : EpochFrameLaws R)
    (keep : ∀ {state after : BeaconState preset fork}, BlockFrame state after →
      after.validators = state.validators → R state after)
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : Consensus.queuePreActivation state electra index = .ok after) : R state after := by
  simp only [Consensus.queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨validator, found, _, -, _, -, _, set₁, _, set₂, rfl⟩ := computed
  have sizes := sameSizes_setBalance set₁
  obtain ⟨_, rfl⟩ := setBalance_ok set₁
  exact laws.trans (keep (BlockFrame.of_validators sizes) rfl) <|
    laws.trans (laws.setValidator (old := validator) set₂ found rfl rfl
      (fun ordered => ordered validator (mem_of_getValidator found)) fun _ _ _ => UInt64.zero_mod)
      (keep (BlockFrame.of_validators ⟨rfl, rfl⟩) rfl)

theorem EpochFrameLaws.queueCompoundingExcess {fork : Fork}
    {R : BeaconState preset fork → BeaconState preset fork → Prop} (laws : EpochFrameLaws R)
    (keep : ∀ {state after : BeaconState preset fork}, BlockFrame state after →
      after.validators = state.validators → R state after)
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : Nat}
    (computed : Consensus.queueCompoundingExcess state electra index = .ok after) :
    R state after := by
  unfold Consensus.queueCompoundingExcess at computed
  split at computed
  · split at computed
    · exact laws.queueExcessActiveBalance keep (liftAccessor_ok.mp computed)
    · cases computed
      exact laws.refl _
  · cases computed
    exact laws.refl _

/-- Queueing a validator that is not yet active changes no exit epoch.

It keeps the block roots, and keeps each byte of flags or zeroes it. -/
theorem frame_queuePreActivation {fork : Fork} {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queuePreActivation state electra index = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.queuePreActivation (fun frame _ => frame) computed

/-- Queueing the excess balance of a validator with compounding credentials keeps the frame.

It keeps the block roots, and keeps each byte of flags or zeroes it. -/
theorem frame_queueCompoundingExcess {fork : Fork} {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : Nat}
    (computed : queueCompoundingExcess state electra index = .ok after) :
    BlockFrame state after :=
  blockEpochFrameLaws.queueCompoundingExcess (fun frame _ => frame) computed

private theorem upgradeToElectra_frame_spec {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok after) :
    UpgradeFrame config pre after ∧
    after.validators.data.size = pre.validators.data.size ∧
      after.balances.data.size = pre.balances.data.size ∧
      after.depositRequestsStartIndex (by decide) = UNSET_DEPOSIT_REQUESTS_START_INDEX ∧
      after.forkVersions =
        ⟨pre.forkVersions.currentVersion, config.ELECTRA_FORK_VERSION, getCurrentEpoch pre⟩ := by
  simp only [upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  have first := foldlM_ok_rel ElectraKept (fun s => ⟨SameSizes.refl s, rfl, rfl, fun _ => rfl⟩)
    ElectraKept.trans (fun _ _ _ step => electraKept_queuePreActivation step) queued
  have kept := foldlM_ok_invariant (ElectraKept _)
    (fun _ _ _ before step => before.trans (electraKept_queueCompoundingExcess step))
    first compounded
  obtain ⟨⟨validators, balances⟩, versions, start, flags⟩ := kept
  -- The two folds form one block frame, and they keep every slashed flag of the carried state.
  have frame : UpgradeFrame config pre after := by
    refine UpgradeFrame.trans_blockFrame ?_
      ((BlockFrame.foldlM (fun _ _ _ ok => frame_queuePreActivation ok) queued).trans
        (BlockFrame.foldlM (fun _ _ _ ok => frame_queueCompoundingExcess ok) compounded)) flags
    have altair : Fork.altair ≤ Fork.dencun := by decide
    exact UpgradeFrame.of_carried (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl
      (fun _ current => by cases current <;>
        simp [recentParticipation, carryFields, carryList, altair]) (fun _ => rfl)
      (fun gloas => absurd gloas (by decide)) fun _ => rfl
  exact ⟨frame, validators, balances, congrFun start _, versions⟩

/-- The upgrade to Electra keeps the number of validators and of balances.

The index of the first deposit request starts unset, and the fork version moves to Electra. -/
theorem upgradeToElectra_spec {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok after) :
    after.validators.data.size = pre.validators.data.size ∧
      after.balances.data.size = pre.balances.data.size ∧
      after.depositRequestsStartIndex (by decide) = UNSET_DEPOSIT_REQUESTS_START_INDEX ∧
      after.forkVersions =
        ⟨pre.forkVersions.currentVersion, config.ELECTRA_FORK_VERSION, getCurrentEpoch pre⟩ :=
  (upgradeToElectra_frame_spec computed).2

private theorem upgradeToFulu_frame_spec {pre : BeaconState preset .pectra}
    {after : BeaconState preset .fusaka} (computed : upgradeToFulu config pre = .ok after) :
    UpgradeFrame config pre after ∧
    after.validators.data = pre.validators.data ∧ after.balances.data = pre.balances.data ∧
      after.forkVersions =
        ⟨pre.forkVersions.currentVersion, config.FULU_FORK_VERSION, getCurrentEpoch pre⟩ := by
  simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, -, rfl⟩ := computed
  have altair : Fork.altair ≤ Fork.pectra := by decide
  refine ⟨?_, rfl, rfl, rfl⟩
  exact UpgradeFrame.of_carried (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ current => by
      cases current <;> simp [recentParticipation, carryFields, carryList, altair]) (fun _ => rfl)
    (fun gloas => absurd gloas (by decide)) fun _ => rfl

/-- The upgrade to Fulu keeps the registry and the balances.

The fork version moves to Fulu. -/
theorem upgradeToFulu_spec {pre : BeaconState preset .pectra}
    {after : BeaconState preset .fusaka} (computed : upgradeToFulu config pre = .ok after) :
    after.validators.data = pre.validators.data ∧ after.balances.data = pre.balances.data ∧
      after.forkVersions =
        ⟨pre.forkVersions.currentVersion, config.FULU_FORK_VERSION, getCurrentEpoch pre⟩ :=
  (upgradeToFulu_frame_spec computed).2

/-- The upgrade carries the registry, the balances and the queues as the same sequences. -/
theorem upgradeFields_lists (pre : BeaconState preset .fusaka) (requestsRoot : Root) :
    (upgradeFields config pre requestsRoot).validators.data = pre.validators.data ∧
      (upgradeFields config pre requestsRoot).balances.data = pre.balances.data ∧
      ((upgradeFields config pre requestsRoot).pendingDeposits (by decide)).data =
        (pre.pendingDeposits (by decide)).data ∧
      ((upgradeFields config pre requestsRoot).pendingPartialWithdrawals (by decide)).data =
        (pre.pendingPartialWithdrawals (by decide)).data ∧
      ((upgradeFields config pre requestsRoot).pendingConsolidations (by decide)).data =
        (pre.pendingConsolidations (by decide)).data ∧
      (upgradeFields config pre requestsRoot).proposerLookahead (by decide) =
        pre.proposerLookahead (by decide) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The latest block hash and the latest bid's block hash are the latest payload's hash.

The fork version moves to Gloas at the current epoch, and the Fulu version becomes the previous one.
-/
theorem upgradeFields_payload (pre : BeaconState preset .fusaka) (requestsRoot : Root) :
    (upgradeFields config pre requestsRoot).latestBlockHash (by decide) =
        (pre.latestExecutionPayloadHeader (by decide)).blockHash ∧
      ((upgradeFields config pre requestsRoot).latestExecutionPayloadBid (by decide)).blockHash =
        (pre.latestExecutionPayloadHeader (by decide)).blockHash ∧
      (upgradeFields config pre requestsRoot).forkVersions =
        ⟨pre.forkVersions.currentVersion, config.GLOAS_FORK_VERSION, getCurrentEpoch pre⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- One pending deposit stays in the queue, funds a builder with its amount, or is dropped.

It is dropped only when it has builder credentials and an invalid signature.

Every field of the state but the builders stays. -/
theorem onboardDeposit_cases {validatorKeys : List BLSPubkey}
    {state after : BeaconState preset .glamsterdam} {kept kept' : Array PendingDeposit}
    {deposit : PendingDeposit}
    (computed : onboardDeposit config checks validatorKeys (state, kept) deposit =
      .ok (after, kept')) :
    (after = state ∧ kept' = kept.push deposit) ∨
      (kept' = kept ∧ builderBalanceSum after (by decide) =
        builderBalanceSum state (by decide) + deposit.amount.toNat ∧
        ∃ builders, after = { state with builders := builders }) ∨
      (after = state ∧ kept' = kept ∧
        isBuilderWithdrawalCredential deposit.withdrawalCredentials = true ∧
        isValidDepositSignature config checks deposit.pubkey deposit.withdrawalCredentials
          deposit.amount deposit.signature = .ok false) := by
  dsimp only [onboardDeposit] at computed
  split at computed
  · cases computed
    exact .inl ⟨rfl, rfl⟩
  rename_i credential
  split at computed
  · -- A known builder adds the amount to its balance.
    rename_i index _
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨balance, summed, rest⟩ := bind_ok_iff.mp computed
    rw [liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff] at summed
    cases rest
    refine .inr (.inl ⟨rfl, ?_, _, rfl⟩)
    have := builderBalanceSum_putBuilder (state := state) (gloas := by decide)
      (builder := { (state.builders (by decide)).data[index] with balance }) index.isLt
    simp only [Fin.getElem_fin] at summed this ⊢
    omega
  obtain ⟨valid, checked, rest⟩ := bind_ok_iff.mp computed
  split at rest
  · -- A new key with a valid signature becomes a builder.
    obtain ⟨_, added, rest⟩ := bind_ok_iff.mp rest
    cases rest
    refine .inr (.inl ⟨rfl, builderBalanceSum_addBuilderToRegistry added, ?_⟩)
    simp only [addBuilderToRegistry, bind_ok_iff] at added
    obtain ⟨_, _, added⟩ := added
    split at added
    · cases added
      exact ⟨_, rfl⟩
    · cases added
      exact ⟨_, rfl⟩
  rename_i invalid
  split at rest
  · cases rest
    exact .inl ⟨rfl, rfl⟩
  obtain ⟨pending, -, rest⟩ := bind_ok_iff.mp rest
  split at rest
  · cases rest
    exact .inl ⟨rfl, rfl⟩
  · cases rest
    simp only [Bool.not_eq_true] at invalid
    subst invalid
    refine .inr (.inr ⟨rfl, rfl, ?_, checked⟩)
    simpa using credential

/-- A pending deposit without builder credentials stays in the queue, whatever its key. -/
theorem onboardDeposit_of_not_builder_credential {validatorKeys : List BLSPubkey}
    {state : BeaconState preset .glamsterdam} {kept : Array PendingDeposit}
    {deposit : PendingDeposit}
    (plain : isBuilderWithdrawalCredential deposit.withdrawalCredentials = false) :
    onboardDeposit config checks validatorKeys (state, kept) deposit =
      .ok (state, kept.push deposit) := by
  simp [onboardDeposit, plain, pure, Except.pure]

/-- A fold of the onboarding over some pending deposits changes only the builders of the state.

The builder balances and the queue then hold at most their value plus the deposits folded. -/
theorem foldlM_onboardDeposit {validatorKeys : List BLSPubkey} :
    ∀ {deposits : List PendingDeposit} {state after : BeaconState preset .glamsterdam}
      {kept kept' : Array PendingDeposit},
      deposits.foldlM (onboardDeposit config checks validatorKeys) (state, kept) =
          .ok (after, kept') →
      (∃ builders, after = { state with builders := builders }) ∧
        builderBalanceSum after (by decide) + pendingAmount kept'.toList ≤
          builderBalanceSum state (by decide) + pendingAmount kept.toList +
            pendingAmount deposits := by
  intro deposits
  induction deposits with
  | nil =>
    intro state after kept kept' folded
    cases folded
    exact ⟨⟨_, rfl⟩, by simp [pendingAmount]⟩
  | cons deposit rest ih =>
    intro state after kept kept' folded
    rw [List.foldlM_cons] at folded
    obtain ⟨⟨middle, middleKept⟩, step, folded⟩ := bind_ok_iff.mp folded
    obtain ⟨⟨builders, rfl⟩, bound⟩ := ih folded
    have amounts : pendingAmount (deposit :: rest) =
        deposit.amount.toNat + pendingAmount rest := by simp [pendingAmount]
    rcases onboardDeposit_cases step with ⟨rfl, rfl⟩ | ⟨rfl, funded, builders', rfl⟩ |
        ⟨rfl, rfl, -⟩
    · refine ⟨⟨_, rfl⟩, ?_⟩
      have pushed : pendingAmount (kept.push deposit).toList =
          pendingAmount kept.toList + deposit.amount.toNat := by simp [pendingAmount]
      simp only [builderBalanceSum] at bound ⊢
      omega
    · refine ⟨⟨_, rfl⟩, ?_⟩
      simp only [builderBalanceSum] at bound funded ⊢
      omega
    · refine ⟨⟨_, rfl⟩, ?_⟩
      simp only [builderBalanceSum] at bound ⊢
      omega

/-- A fold of the onboarding keeps the queue it starts with, then a sublist of the deposits. -/
theorem foldlM_onboardDeposit_sublist {validatorKeys : List BLSPubkey} :
    ∀ {deposits : List PendingDeposit} {state after : BeaconState preset .glamsterdam}
      {kept kept' : Array PendingDeposit},
      deposits.foldlM (onboardDeposit config checks validatorKeys) (state, kept) =
          .ok (after, kept') →
      ∃ stayed, kept'.toList = kept.toList ++ stayed ∧ List.Sublist stayed deposits := by
  intro deposits
  induction deposits with
  | nil =>
    intro state after kept kept' folded
    cases folded
    exact ⟨[], by simp, List.Sublist.slnil⟩
  | cons deposit rest ih =>
    intro state after kept kept' folded
    rw [List.foldlM_cons] at folded
    obtain ⟨⟨middle, middleKept⟩, step, folded⟩ := bind_ok_iff.mp folded
    obtain ⟨stayed, eq, sub⟩ := ih folded
    -- A deposit either stays at the end of the queue or leaves it.
    rcases onboardDeposit_cases step with ⟨-, rfl⟩ | ⟨rfl, -⟩ | ⟨-, rfl, -⟩
    · exact ⟨deposit :: stayed, by simpa using eq, sub.cons_cons deposit⟩
    all_goals exact ⟨stayed, eq, sub.cons deposit⟩

/-- The onboarding keeps a sublist of the pending deposits, in their order. -/
theorem onboardBuildersFromPendingDeposits_sublist {state after : BeaconState preset .glamsterdam}
    (computed : onboardBuildersFromPendingDeposits config checks state = .ok after) :
    List.Sublist (after.pendingDeposits (by decide)).data.toList
      (state.pendingDeposits (by decide)).data.toList := by
  unfold onboardBuildersFromPendingDeposits at computed
  obtain ⟨⟨folded, kept⟩, foldedOk, rest⟩ := bind_ok_iff.mp computed
  cases rest
  rw [← Array.foldlM_toList] at foldedOk
  obtain ⟨stayed, eq, sub⟩ := foldlM_onboardDeposit_sublist foldedOk
  simpa [eq] using sub

/-- The onboarding changes only the builders and the queue of pending deposits.

The builder balances and the queue together hold at most the value they held before. -/
theorem onboardBuildersFromPendingDeposits_spec {state after : BeaconState preset .glamsterdam}
    (computed : onboardBuildersFromPendingDeposits config checks state = .ok after) :
    (∃ builders pendingDeposits,
        after = { state with builders := builders, pendingDeposits := pendingDeposits }) ∧
      builderBalanceSum after (by decide) +
          pendingAmount ((after.pendingDeposits (by decide)).data.toList) ≤
        builderBalanceSum state (by decide) +
          pendingAmount ((state.pendingDeposits (by decide)).data.toList) := by
  unfold onboardBuildersFromPendingDeposits at computed
  obtain ⟨⟨folded, kept⟩, foldedOk, rest⟩ := bind_ok_iff.mp computed
  cases rest
  rw [← Array.foldlM_toList] at foldedOk
  obtain ⟨⟨builders, rfl⟩, bound⟩ := foldlM_onboardDeposit foldedOk
  refine ⟨⟨builders, _, rfl⟩, ?_⟩
  simp only [builderBalanceSum, pendingAmount] at bound ⊢
  simpa using bound

private theorem upgradeToGloas_frame_spec {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) :
    UpgradeFrame config pre after ∧
    after.validators.data = pre.validators.data ∧ after.balances.data = pre.balances.data ∧
      after.latestBlockHash (by decide) =
        (pre.latestExecutionPayloadHeader (by decide)).blockHash ∧
      (after.latestExecutionPayloadBid (by decide)).blockHash =
        (pre.latestExecutionPayloadHeader (by decide)).blockHash ∧
      after.forkVersions =
        ⟨pre.forkVersions.currentVersion, config.GLOAS_FORK_VERSION, getCurrentEpoch pre⟩ := by
  unfold upgradeToGloas at computed
  obtain ⟨root, -, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
  obtain ⟨⟨builders, pending, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  exact UpgradeFrame.of_carried (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ current => by cases current <;> rfl) (fun _ => rfl) (fun _ => .inl rfl) fun _ => rfl

/-- The upgrade of a Fulu state keeps its registry and balances, and the hash of its payload.

The latest block hash and the latest bid's block hash are both the hash of the latest payload.
-/
theorem upgradeToGloas_spec {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) :
    after.validators.data = pre.validators.data ∧ after.balances.data = pre.balances.data ∧
      after.latestBlockHash (by decide) =
        (pre.latestExecutionPayloadHeader (by decide)).blockHash ∧
      (after.latestExecutionPayloadBid (by decide)).blockHash =
        (pre.latestExecutionPayloadHeader (by decide)).blockHash ∧
      after.forkVersions =
        ⟨pre.forkVersions.currentVersion, config.GLOAS_FORK_VERSION, getCurrentEpoch pre⟩ :=
  (upgradeToGloas_frame_spec computed).2

/-- The upgrade of a Fulu state keeps its slot, its queue of consolidations and its deposit carry.

Onboarding the builders changes only the builders and the queue of pending deposits. -/
theorem upgradeToGloas_kept {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) :
    after.slot = pre.slot ∧
      (after.pendingConsolidations (by decide)).data =
        (pre.pendingConsolidations (by decide)).data ∧
      after.depositBalanceToConsume (by decide) = pre.depositBalanceToConsume (by decide) := by
  unfold upgradeToGloas at computed
  obtain ⟨root, -, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
  obtain ⟨⟨builders, pending, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
  exact ⟨rfl, rfl, rfl⟩

/-- The upgrade of a Fulu state keeps a sublist of its pending deposits, in their order.

The deposits that leave the queue fund a builder, top one up, or are dropped. -/
theorem upgradeToGloas_pendingDeposits_sublist {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) :
    List.Sublist (after.pendingDeposits (by decide)).data.toList
      (pre.pendingDeposits (by decide)).data.toList := by
  unfold upgradeToGloas at computed
  obtain ⟨root, -, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
  exact onboardBuildersFromPendingDeposits_sublist onboarded

/-- The upgrade to Gloas starts with no pending payment and no pending withdrawal of a builder.

The latest bid of the upgraded state has no value. -/
theorem upgradeToGloas_builderFields {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) :
    (after.builderPendingPayments (by decide)).elements = Vector.replicate _ .empty ∧
      (after.builderPendingWithdrawals (by decide)).data = #[] ∧
      (after.latestExecutionPayloadBid (by decide)).value = 0 := by
  unfold upgradeToGloas at computed
  obtain ⟨root, -, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
  obtain ⟨⟨builders, pending, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
  exact ⟨rfl, rfl, rfl⟩

/-- After the upgrade to Gloas, the payload of a recent slot counts as available.

The one exception is the fork slot: its bit is the only one that is clear. -/
theorem upgradeToGloas_executionPayloadAvailability {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after)
    (i : Fin preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    (after.executionPayloadAvailability (by decide)).bits[i] = true ↔
      i.val ≠ (pre.slot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat := by
  unfold upgradeToGloas at computed
  obtain ⟨root, -, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
  obtain ⟨⟨builders, pending, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
  simp [upgradeFields]

/-- The upgraded bid keeps every field of the Gloas bid. -/
theorem upgradeBidToHeze_spec (bid : ExecutionPayloadBid preset .glamsterdam) :
    (upgradeBidToHeze bid).parentBlockHash = bid.parentBlockHash ∧
      (upgradeBidToHeze bid).parentBlockRoot = bid.parentBlockRoot ∧
      (upgradeBidToHeze bid).blockHash = bid.blockHash ∧
      (upgradeBidToHeze bid).prevRandao = bid.prevRandao ∧
      (upgradeBidToHeze bid).feeRecipient = bid.feeRecipient ∧
      (upgradeBidToHeze bid).gasLimit = bid.gasLimit ∧
      (upgradeBidToHeze bid).builderIndex = bid.builderIndex ∧
      (upgradeBidToHeze bid).slot = bid.slot ∧
      (upgradeBidToHeze bid).value = bid.value ∧
      (upgradeBidToHeze bid).executionPayment = bid.executionPayment ∧
      (upgradeBidToHeze bid).blobKzgCommitments.data = bid.blobKzgCommitments.data ∧
      (upgradeBidToHeze bid).executionRequestsRoot = bid.executionRequestsRoot :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two Gloas bids with the same upgraded bid are equal. -/
theorem upgradeBidToHeze_injective :
    Function.Injective (upgradeBidToHeze (preset := preset)) := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, ⟨data, bound⟩, _⟩
    ⟨_, _, _, _, _, _, _, _, _, _, ⟨data', bound'⟩, _⟩ same
  simp only [upgradeBidToHeze] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
  rfl

/-- The upgrade to Heze carries the registry, the balances, the scores and the queues.

Each list keeps its elements, in order. -/
theorem upgradeHezeFields_lists (pre : BeaconState preset .glamsterdam) :
    (upgradeHezeFields config pre).validators.data = pre.validators.data ∧
      (upgradeHezeFields config pre).balances.data = pre.balances.data ∧
      ((upgradeHezeFields config pre).previousEpochParticipation (by decide)).data =
        (pre.previousEpochParticipation (by decide)).data ∧
      ((upgradeHezeFields config pre).currentEpochParticipation (by decide)).data =
        (pre.currentEpochParticipation (by decide)).data ∧
      ((upgradeHezeFields config pre).inactivityScores (by decide)).data =
        (pre.inactivityScores (by decide)).data ∧
      ((upgradeHezeFields config pre).pendingDeposits (by decide)).data =
        (pre.pendingDeposits (by decide)).data ∧
      ((upgradeHezeFields config pre).pendingPartialWithdrawals (by decide)).data =
        (pre.pendingPartialWithdrawals (by decide)).data ∧
      ((upgradeHezeFields config pre).pendingConsolidations (by decide)).data =
        (pre.pendingConsolidations (by decide)).data ∧
      ((upgradeHezeFields config pre).payloadExpectedWithdrawals (by decide)).data =
        (pre.payloadExpectedWithdrawals (by decide)).data :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The upgrade to Heze keeps every field of a Gloas state whose type does not change.

The fork version moves to Heze at the current epoch.

The Gloas version becomes the previous one. -/
theorem upgradeHezeFields_kept (pre : BeaconState preset .glamsterdam) :
    let post := upgradeHezeFields config pre
    post.genesisTime = pre.genesisTime ∧
      post.genesisValidatorsRoot = pre.genesisValidatorsRoot ∧ post.slot = pre.slot ∧
      post.forkVersions =
        ⟨pre.forkVersions.currentVersion, config.HEZE_FORK_VERSION, getCurrentEpoch pre⟩ ∧
      post.latestBlockHeader = pre.latestBlockHeader ∧ post.blockRoots = pre.blockRoots ∧
      post.stateRoots = pre.stateRoots ∧ post.historicalRoots = pre.historicalRoots ∧
      post.randaoMixes = pre.randaoMixes ∧ post.slashings = pre.slashings ∧
      post.justificationBits = pre.justificationBits ∧
      post.previousJustifiedCheckpoint = pre.previousJustifiedCheckpoint ∧
      post.currentJustifiedCheckpoint = pre.currentJustifiedCheckpoint ∧
      post.finalizedCheckpoint = pre.finalizedCheckpoint ∧
      post.currentSyncCommittee (by decide) = pre.currentSyncCommittee (by decide) ∧
      post.nextSyncCommittee (by decide) = pre.nextSyncCommittee (by decide) ∧
      post.latestBlockHash (by decide) = pre.latestBlockHash (by decide) ∧
      post.nextWithdrawalIndex (by decide) = pre.nextWithdrawalIndex (by decide) ∧
      post.nextWithdrawalValidatorIndex (by decide) =
        pre.nextWithdrawalValidatorIndex (by decide) ∧
      post.historicalSummaries (by decide) = pre.historicalSummaries (by decide) ∧
      post.depositBalanceToConsume (by decide) = pre.depositBalanceToConsume (by decide) ∧
      post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide) ∧
      post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide) ∧
      post.consolidationBalanceToConsume (by decide) =
        pre.consolidationBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) = pre.earliestConsolidationEpoch (by decide) ∧
      post.proposerLookahead (by decide) = pre.proposerLookahead (by decide) ∧
      post.builders (by decide) = pre.builders (by decide) ∧
      post.nextWithdrawalBuilderIndex (by decide) = pre.nextWithdrawalBuilderIndex (by decide) ∧
      post.executionPayloadAvailability (by decide) =
        pre.executionPayloadAvailability (by decide) ∧
      post.builderPendingPayments (by decide) = pre.builderPendingPayments (by decide) ∧
      post.builderPendingWithdrawals (by decide) = pre.builderPendingWithdrawals (by decide) ∧
      post.latestExecutionPayloadBid (by decide) =
        upgradeBidToHeze (pre.latestExecutionPayloadBid (by decide)) ∧
      post.ptcWindow (by decide) = pre.ptcWindow (by decide) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The upgrade to Heze always succeeds, with the carried fields. -/
theorem upgradeToHeze_ok_iff {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} :
    upgradeToHeze config pre = .ok post ↔ post = upgradeHezeFields config pre := by
  simp only [upgradeToHeze, pure, Except.pure, Except.ok.injEq, eq_comm]

/-! ## Each upgrade is an upgrade frame -/

/-- An upgrade that carries the fields before Gloas is an upgrade frame. -/
theorem upgradeFrame_carryFields {fork post : Fork} (pre : BeaconState preset fork)
    (upgrade : fork < post) (before : post < .glamsterdam) :
    UpgradeFrame config pre (carryFields config post pre upgrade before) :=
  UpgradeFrame.of_carried (Nat.le_of_lt upgrade) (Nat.lt_trans before (by decide)) rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl
    (fun altair current => by
      cases current <;> simp [recentParticipation, carryFields, altair, carryList]) (fun _ => rfl)
    (fun gloas => absurd gloas (Nat.not_le_of_lt before)) fun _ => by
      simp only [carryFields]
      split <;> rfl

/-- The upgrade to Altair is an upgrade frame, with no flags before it to keep. -/
theorem upgradeFrame_upgradeToAltair {pre : BeaconState preset .phase0}
    {after : BeaconState preset .altair} (computed : upgradeToAltair config pre = .ok after) :
    UpgradeFrame config pre after :=
  (upgradeToAltair_frame_spec computed).1

/-- The upgrade to Electra is an upgrade frame. -/
theorem upgradeFrame_upgradeToElectra {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok after) :
    UpgradeFrame config pre after :=
  (upgradeToElectra_frame_spec computed).1

/-- The upgrade to Fulu is an upgrade frame. -/
theorem upgradeFrame_upgradeToFulu {pre : BeaconState preset .pectra}
    {after : BeaconState preset .fusaka} (computed : upgradeToFulu config pre = .ok after) :
    UpgradeFrame config pre after :=
  (upgradeToFulu_frame_spec computed).1

/-- The upgrade to Gloas is an upgrade frame. -/
theorem upgradeFrame_upgradeToGloas {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) : UpgradeFrame config pre after :=
  (upgradeToGloas_frame_spec computed).1

/-- The upgrade to Heze is an upgrade frame. -/
theorem upgradeFrame_upgradeToHeze {pre : BeaconState preset .glamsterdam}
    {after : BeaconState preset .hegota} (computed : upgradeToHeze config pre = .ok after) :
    UpgradeFrame config pre after := by
  obtain rfl := upgradeToHeze_ok_iff.mp computed
  exact UpgradeFrame.of_carried (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ current => by cases current <;> rfl) (fun _ => rfl)
    (fun _ => .inr ⟨by decide, rfl, Nat.le_refl _⟩) fun _ => rfl

/-! ## The invariant across an upgrade -/

/-- A carry-over upgrade before Gloas keeps the invariant and the finalized checkpoint. -/
theorem carryFields_invariant {fork post : Fork} {pre : BeaconState preset fork}
    (upgrade : fork < post) (before : post < .glamsterdam) (holds : Invariant pre) :
    Invariant (carryFields config post pre upgrade before) ∧
      (carryFields config post pre upgrade before).finalizedCheckpoint = pre.finalizedCheckpoint :=
  have frame := upgradeFrame_carryFields (config := config) pre upgrade before
  ⟨frame.invariant holds, frame.finalized⟩

/-- The upgrade to Altair keeps the invariant and the finalized checkpoint. -/
theorem upgradeToAltair_invariant {pre : BeaconState preset .phase0}
    {after : BeaconState preset .altair} (holds : Invariant pre)
    (computed : upgradeToAltair config pre = .ok after) :
    Invariant after ∧ after.finalizedCheckpoint = pre.finalizedCheckpoint := by
  have frame := upgradeFrame_upgradeToAltair computed
  exact ⟨frame.invariant holds, frame.finalized⟩

/-- The upgrade to Electra keeps the invariant and the finalized checkpoint.

It moves no exit epoch, and keeps one balance for each validator. -/
theorem upgradeToElectra_invariant {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (holds : Invariant pre)
    (computed : upgradeToElectra config pre = .ok after) :
    Invariant after ∧ after.finalizedCheckpoint = pre.finalizedCheckpoint := by
  have frame := upgradeFrame_upgradeToElectra computed
  exact ⟨frame.invariant holds, frame.finalized⟩

/-- The upgrade to Fulu keeps the invariant and the finalized checkpoint. -/
theorem upgradeToFulu_invariant {pre : BeaconState preset .pectra}
    {after : BeaconState preset .fusaka} (holds : Invariant pre)
    (computed : upgradeToFulu config pre = .ok after) :
    Invariant after ∧ after.finalizedCheckpoint = pre.finalizedCheckpoint := by
  have frame := upgradeFrame_upgradeToFulu computed
  exact ⟨frame.invariant holds, frame.finalized⟩

/-- The upgrade to Gloas keeps the invariant and the finalized checkpoint.

The onboarding of builders changes only the builders and the queue of pending deposits. -/
theorem upgradeToGloas_invariant {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam} (holds : Invariant pre)
    (computed : upgradeToGloas config checks pre = .ok after) :
    Invariant after ∧ after.finalizedCheckpoint = pre.finalizedCheckpoint := by
  have frame := upgradeFrame_upgradeToGloas computed
  exact ⟨frame.invariant holds, frame.finalized⟩

/-- The upgrade to Heze keeps the invariant and the finalized checkpoint. -/
theorem upgradeToHeze_invariant {pre : BeaconState preset .glamsterdam}
    {after : BeaconState preset .hegota} (holds : Invariant pre)
    (computed : upgradeToHeze config pre = .ok after) :
    Invariant after ∧ after.finalizedCheckpoint = pre.finalizedCheckpoint := by
  have frame := upgradeFrame_upgradeToHeze computed
  exact ⟨frame.invariant holds, frame.finalized⟩

/-! ## Hysteresis across an upgrade -/

/-- The bands of hysteresis together with the largest effective balances before PQ.

From PQ the upward band skips a validator whose cap has risen.

From PQ a cap may also fall below the effective balance. -/
private def Banded (forked : ForkedBeaconState preset) : Prop :=
  HysteresisUnraised forked.state ∧ (forked.fork < .pq → ∀ validator ∈ forked.state.validators.data,
    validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset forked.fork validator)

/-- The bands and the caps carry over an upgrade before PQ that keeps validators and balances.

Both forks must be on the same side of Electra, so that the largest effective balances agree. -/
private theorem banded_carry {fork other : Fork} {state : BeaconState preset fork}
    {next : BeaconState preset other} (validators : next.validators.data = state.validators.data)
    (balances : next.balances.data = state.balances.data)
    (side : Fork.pectra ≤ other ↔ Fork.pectra ≤ fork) (before : fork < .pq)
    (early : other < .pq) (holds : Banded ⟨fork, state⟩) : Banded ⟨other, next⟩ := by
  have largest (validator : Validator) : withdrawalMaxEffectiveBalance preset other validator =
      withdrawalMaxEffectiveBalance preset fork validator := by
    have pqFork : ¬Fork.pq ≤ fork := Nat.not_le_of_lt before
    have pqOther : ¬Fork.pq ≤ other := Nat.not_le_of_lt early
    simp only [withdrawalMaxEffectiveBalance, side, pqFork, pqOther, decide_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have bands := holds.1.hysteresis fun pq => absurd pq (Nat.not_le_of_lt before)
  refine ⟨(bands.of_data validators balances largest).unraised, fun _ validator member => ?_⟩
  rw [largest]
  exact holds.2 before validator (validators ▸ member)

/-- The largest effective balance reads only the withdrawal credentials and the sweep threshold.
-/
private theorem cap_of_credentials {fork : Fork} {validator other : Validator}
    (same : validator.withdrawalCredentials = other.withdrawalCredentials)
    (threshold : validator.sweepThreshold = other.sweepThreshold) :
    withdrawalMaxEffectiveBalance preset fork validator =
      withdrawalMaxEffectiveBalance preset fork other := by
  have compounding : hasCompoundingWithdrawalCredential validator =
      hasCompoundingWithdrawalCredential other := by
    simp only [hasCompoundingWithdrawalCredential, same]
  simp only [withdrawalMaxEffectiveBalance, getMaxEffectiveBalance, compounding, threshold]

/-- Before PQ the largest effective balance reads only the withdrawal credentials. -/
private theorem cap_of_credentials_of_lt_pq {fork : Fork} (before : fork < .pq)
    {validator other : Validator}
    (same : validator.withdrawalCredentials = other.withdrawalCredentials) :
    withdrawalMaxEffectiveBalance preset fork validator =
      withdrawalMaxEffectiveBalance preset fork other := by
  have compounding : hasCompoundingWithdrawalCredential validator =
      hasCompoundingWithdrawalCredential other := by
    simp only [hasCompoundingWithdrawalCredential, same]
  have pqFork : ¬Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [withdrawalMaxEffectiveBalance, getMaxEffectiveBalance, compounding, pqFork,
    decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- At the PQ upgrade, a cap that has not risen is at most the cap before it.

A validator without compounding credentials keeps its cap.

A compounding one reads its sweep threshold from PQ.

When it has not risen, that cap is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
private theorem cap_le_of_unraised {fork other : Fork} (electra : Fork.pectra ≤ fork)
    (before : fork < .pq) (crossing : .pq ≤ other) (validator : Validator)
    (unraised : ¬ capRaised preset validator) :
    withdrawalMaxEffectiveBalance preset other validator ≤
      withdrawalMaxEffectiveBalance preset fork validator := by
  have old : withdrawalMaxEffectiveBalance preset fork validator =
      getMaxEffectiveBalance preset validator := by
    have pqFork : ¬Fork.pq ≤ fork := Nat.not_le_of_lt before
    simp only [withdrawalMaxEffectiveBalance, pqFork, decide_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, electra]
  have otherElectra : Fork.pectra ≤ other := Nat.le_trans (by decide) crossing
  have atPq : withdrawalMaxEffectiveBalance preset other validator =
      withdrawalMaxEffectiveBalance preset .pq validator := by
    have pqPq : Fork.pq ≤ Fork.pq := Nat.le_refl _
    have pectraPq : Fork.pectra ≤ Fork.pq := by decide
    simp only [withdrawalMaxEffectiveBalance, crossing, pqPq, decide_true, Bool.true_and,
      otherElectra, pectraPq]
  rw [old, atPq]
  by_cases compounding : hasCompoundingWithdrawalCredential validator = true
  · have low := UInt64.not_lt.mp fun above => unraised ⟨compounding, above⟩
    simpa only [getMaxEffectiveBalance, compounding, ↓reduceIte] using low
  · have pectraPq : Fork.pectra ≤ Fork.pq := by decide
    simp only [withdrawalMaxEffectiveBalance, compounding, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, pectraPq]
    exact UInt64.le_refl _

/-- The bands carry over the PQ upgrade, which keeps what they read of each validator.

At each position the effective balance and the withdrawal credentials stay the same.

The balances stay the same too.

A cap that has not risen is at most the cap before, so the upward band carries over.

The downward band reads no cap.

The cap of a validator may fall below its effective balance, so the caps are not kept.

Credit: L2 for this falling-cap step (`banded_keep_fall`). -/
private theorem banded_keep {fork other : Fork} {state : BeaconState preset fork}
    {next : BeaconState preset other}
    (size : next.validators.data.size = state.validators.data.size)
    (kept : ∀ (position : Nat) (inNext : position < next.validators.data.size)
      (inState : position < state.validators.data.size),
      next.validators.data[position].effectiveBalance =
          state.validators.data[position].effectiveBalance ∧
        next.validators.data[position].withdrawalCredentials =
          state.validators.data[position].withdrawalCredentials)
    (balances : next.balances.data = state.balances.data)
    (electra : Fork.pectra ≤ fork) (before : fork < .pq) (crossing : .pq ≤ other)
    (holds : Banded ⟨fork, state⟩) : Banded ⟨other, next⟩ := by
  -- Each position of the new registry reads the validator at the same position of the old one.
  have old {position : Nat} {validator : Validator}
      (found : next.validators.data[position]? = some validator) :
      ∃ (inNext : position < next.validators.data.size)
        (inState : position < state.validators.data.size),
        validator = next.validators.data[position] ∧
          state.validators.data[position]? = some state.validators.data[position] := by
    obtain ⟨inNext, rfl⟩ := Array.getElem?_eq_some_iff.mp found
    exact ⟨inNext, size ▸ inNext, rfl, Array.getElem?_eq_getElem _⟩
  refine ⟨⟨fun position validator balance found read unraised below => ?_,
    fun position validator balance found read => ?_⟩,
    fun early => absurd crossing (Nat.not_le_of_lt early)⟩
  · obtain ⟨inNext, inState, rfl, seen⟩ := old found
    obtain ⟨effective, credentials⟩ := kept position inNext inState
    -- The cap that has not risen is at most the cap before PQ, which reads the credentials.
    have falls := cap_le_of_unraised electra before crossing next.validators.data[position]
      (unraised crossing)
    rw [cap_of_credentials_of_lt_pq before credentials] at falls
    rw [effective] at below ⊢
    exact holds.1.up position _ balance seen (balances ▸ read)
      (fun pq => absurd pq (Nat.not_le_of_lt before)) (Std.lt_of_lt_of_le below falls)
  · obtain ⟨inNext, inState, rfl, seen⟩ := old found
    rw [(kept position inNext inState).1]
    exact holds.1.down position _ balance seen (balances ▸ read)

/-- Before the queues of the Electra upgrade, a balance is within the bands of its validator.

Below the activation balance, the balance exceeds the effective balance by at most the upward band.

The effective balance exceeds the balance by at most the downward band. -/
private def ElectraBands (state : BeaconState preset .pectra) : Prop :=
  ∀ (position : Nat) (validator : Validator) (balance : Gwei),
    state.validators.data[position]? = some validator →
    state.balances.data[position]? = some balance →
    validator.effectiveBalance.toNat ≤ balance.toNat + preset.downwardBand ∧
      (validator.effectiveBalance < preset.MIN_ACTIVATION_BALANCE →
        balance.toNat ≤ validator.effectiveBalance.toNat + preset.upwardBand)

/-- Every effective balance is at most the activation balance. -/
private def ElectraBelow (state : BeaconState preset .pectra) : Prop :=
  ∀ validator ∈ state.validators.data,
    validator.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE

/-- With compounding credentials at a position, the balance there is at most the activation balance.
-/
private def ExcessQueuedAt (state : BeaconState preset .pectra) (position : Nat) : Prop :=
  ∀ (validator : Validator) (balance : Gwei),
    state.validators.data[position]? = some validator →
    state.balances.data[position]? = some balance →
    hasCompoundingWithdrawalCredential validator = true →
    balance ≤ preset.MIN_ACTIVATION_BALANCE

/-- Queueing a validator that is not yet active sets its balance and effective balance to zero.

That keeps the bands at its position and every effective balance at most the activation balance.
-/
private theorem queuePreActivation_bands {state after : BeaconState preset .pectra}
    {electra : .pectra ≤ Fork.pectra} {index : ValidatorIndex}
    (computed : queuePreActivation state electra index = .ok after)
    (holds : ElectraBelow state ∧ ElectraBands state) :
    ElectraBelow after ∧ ElectraBands after := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨validator, -, _, -, _, -, _, set1, _, set2, rfl⟩ := computed
  obtain ⟨_, rfl⟩ := setBalance_ok set1
  obtain ⟨_, rfl⟩ := setValidator_ok set2
  refine ⟨fun written member => ?_, fun position written current seen read => ?_⟩
  · simp only [BeaconState.putValidator, RootedForkList.data_set] at member
    rcases Array.mem_or_eq_of_mem_set member with old | rfl
    · exact holds.1 written old
    · exact UInt64.zero_le
  · simp only [BeaconState.putValidator, BeaconState.putBalance, RootedForkList.data_set]
      at seen read
    by_cases same : index.toNat = position
    · subst same
      simp only [Array.getElem?_set_self, Option.some.injEq] at seen read
      subst seen read
      exact ⟨by simp, fun _ => by simp⟩
    · simp only [Array.getElem?_set, same, ↓reduceIte] at seen read
      exact holds.2 position written current seen read

/-- Queueing the excess balance of a validator keeps the validators.

It changes at most the balance at the index, which falls from above the activation balance to it.

Afterwards the balance at the index is at most the activation balance. -/
private theorem queueExcessActiveBalance_balances {state after : BeaconState preset .pectra}
    {electra : .pectra ≤ Fork.pectra} {index : ValidatorIndex}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    after.validators.data = state.validators.data ∧
      (∀ (position : Nat) (balance : Gwei), after.balances.data[position]? = some balance →
        state.balances.data[position]? = some balance ∨
          (balance = preset.MIN_ACTIVATION_BALANCE ∧ ∃ old : Gwei,
            state.balances.data[position]? = some old ∧ preset.MIN_ACTIVATION_BALANCE < old)) ∧
      ∀ balance : Gwei, after.balances.data[index.toNat]? = some balance →
        balance ≤ preset.MIN_ACTIVATION_BALANCE := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps computed
  have read := getBalance_eq_ok_iff.mp run.balanceOk
  refine ⟨by rw [run.result_writes], fun position balance written => ?_,
    fun balance written => ?_⟩
  -- Only the balance at the index changes, to `min b MIN_ACTIVATION_BALANCE`.
  · rw [run.getElem?_balances_result] at written
    split at written
    · rename_i same
      subst same
      rw [Option.some.injEq] at written
      subst written
      by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
      · rw [UInt64.min_def, ite_eq_right fun le => absurd above (UInt64.not_lt.mpr le)]
        exact .inr ⟨rfl, run.balance, read, above⟩
      · rw [UInt64.min_def, ite_eq_left (UInt64.not_lt.mp above)]
        exact .inl read
    · exact .inl written
  · rw [run.getElem?_balances_result, ite_eq_left rfl, Option.some.injEq] at written
    subst written
    rw [UInt64.min_def]
    split
    · assumption
    · exact UInt64.le_refl _

/-- Queueing the excess of one validator with compounding credentials keeps the validators.

With every effective balance at most the activation balance, it keeps the bands.

It keeps the queued excess at every position, and queues the excess at its own position. -/
private theorem queueCompoundingExcess_bands {state after : BeaconState preset .pectra}
    {electra : .pectra ≤ Fork.pectra} {index : Nat}
    (computed : queueCompoundingExcess state electra index = .ok after) :
    after.validators.data = state.validators.data ∧
      (ElectraBelow state ∧ ElectraBands state → ElectraBands after) ∧
      (∀ position, ExcessQueuedAt state position → ExcessQueuedAt after position) ∧
      (index.toUInt64.toNat = index → ExcessQueuedAt after index) := by
  unfold queueCompoundingExcess at computed
  rcases found : state.validators.data[index]? with _ | validator
  · simp only [found, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    refine ⟨rfl, And.right, fun _ => id, fun _ written _ seen => ?_⟩
    rw [found] at seen
    cases seen
  · simp only [found] at computed
    by_cases compounding : hasCompoundingWithdrawalCredential validator = true
    · simp only [compounding, ↓reduceIte] at computed
      obtain ⟨validators, moved, capped⟩ := queueExcessActiveBalance_balances
        (liftAccessor_ok.mp computed)
      refine ⟨validators, fun holds position written current seen read => ?_,
        fun position queued written current seen read compounds => ?_,
        fun small written current _ read _ => ?_⟩
      · rw [validators] at seen
        rcases moved position current read with old | ⟨rfl, old, before, above⟩
        · exact holds.2 position written current seen old
        · obtain ⟨_, up⟩ := holds.2 position written old seen before
          have below := UInt64.le_iff_toNat_le.mp (holds.1 written (Array.mem_of_getElem? seen))
          have above := UInt64.lt_iff_toNat_lt.mp above
          refine ⟨by omega, fun under => ?_⟩
          have := up under
          omega
      · rw [validators] at seen
        rcases moved position current read with old | ⟨rfl, _⟩
        · exact queued written current seen old compounds
        · exact UInt64.le_refl _
      · rw [small] at capped
        exact capped current read
    · simp only [compounding, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at computed
      subst computed
      refine ⟨rfl, And.right, fun _ => id, fun _ written _ seen _ compounds => ?_⟩
      rw [found, Option.some.injEq] at seen
      subst seen
      exact absurd compounds compounding

/-- What the queueing of compounding excess keeps from one state to a later one.

It keeps the validators and the queued excess at each position.

It keeps the bands when every effective balance is at most the activation balance. -/
private def ExcessKept (first second : BeaconState preset .pectra) : Prop :=
  second.validators.data = first.validators.data ∧
    (ElectraBelow first ∧ ElectraBands first → ElectraBands second) ∧
    ∀ position, ExcessQueuedAt first position → ExcessQueuedAt second position

private theorem ExcessKept.trans {first second third : BeaconState preset .pectra}
    (one : ExcessKept first second) (two : ExcessKept second third) : ExcessKept first third :=
  ⟨two.1.trans one.1, fun holds =>
    two.2.1 ⟨fun validator member => holds.1 validator (one.1 ▸ member), one.2.1 holds⟩,
    fun position queued => two.2.2 position (one.2.2 position queued)⟩

/-- The Electra upgrade keeps the bands of hysteresis and the largest effective balances.

Before Electra, the largest effective balance must be the activation balance (`electraFloor`).

The activation balance must be at most the largest Electra effective balance (`electraCap`).

Each effective balance must be at most its largest value before the upgrade. -/
private theorem upgradeToElectra_banded {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra}
    (electraFloor : preset.MAX_EFFECTIVE_BALANCE = preset.MIN_ACTIVATION_BALANCE)
    (electraCap : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (holds : Banded ⟨.dencun, pre⟩) (computed : upgradeToElectra config pre = .ok after) :
    Banded ⟨.pectra, after⟩ := by
  have early : ¬Fork.pectra ≤ Fork.dencun := by decide
  have dencunEarly : Fork.dencun < Fork.pq := by decide
  have floor (validator : Validator) :
      withdrawalMaxEffectiveBalance preset .dencun validator = preset.MIN_ACTIVATION_BALANCE := by
    simp only [withdrawalMaxEffectiveBalance, early, ↓reduceIte, electraFloor,
      show ¬Fork.pq ≤ Fork.dencun by decide, decide_false, Bool.false_and,
      Bool.false_eq_true]
  simp only [upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  have started := foldlM_ok_invariant (fun state => ElectraBelow state ∧ ElectraBands state)
    (fun _ _ _ holds step => queuePreActivation_bands step holds)
    ⟨fun validator member => floor validator ▸ holds.2 dencunEarly validator member,
      fun position validator balance seen read =>
        ⟨holds.1.down position validator balance seen read, fun below =>
          holds.1.up position validator balance seen read
            (fun pq => absurd pq (Nat.not_le_of_lt dencunEarly))
            (by rw [floor]; exact below)⟩⟩
    queued
  obtain ⟨⟨validators, bands, -⟩, steps⟩ := foldlM_ok_steps ExcessKept
    (fun _ => ⟨rfl, And.right, fun _ => id⟩) ExcessKept.trans
    (fun _ _ _ step => have kept := queueCompoundingExcess_bands step
      ⟨kept.1, kept.2.1, kept.2.2.1⟩) compounded
  have below : ElectraBelow after := fun validator member =>
    started.1 validator (validators ▸ member)
  have banded := bands started
  have queuedAt (position : Nat) : ExcessQueuedAt after position := by
    intro validator balance seen read compounds
    have inside : position < middle.validators.data.size := by
      rw [← validators]
      exact (Array.getElem?_eq_some_iff.mp seen).1
    have small := toNat_toUInt64_of_lt (middle.validators.bound (by decide)) inside
    obtain ⟨_, next, _, step, kept⟩ := steps position (by simpa using inside)
    rw [List.getElem_range] at step
    exact kept.2.2 position ((queueCompoundingExcess_bands step).2.2.2 small) validator balance
      seen read compounds
  have notPq : ¬Fork.pq ≤ Fork.pectra := by decide
  refine ⟨⟨fun position validator balance seen read _ under => ?_,
    fun position validator balance seen read => (banded position validator balance seen read).1⟩,
    fun _ validator member => ?_⟩
  · simp only [withdrawalMaxEffectiveBalance, getMaxEffectiveBalance, notPq, decide_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at under
    by_cases compounding : hasCompoundingWithdrawalCredential validator = true
    · by_cases low : validator.effectiveBalance < preset.MIN_ACTIVATION_BALANCE
      · exact (banded position validator balance seen read).2 low
      · have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp low)
        have := UInt64.le_iff_toNat_le.mp
          (queuedAt position validator balance seen read compounding)
        omega
    · simp only [compounding, Bool.false_eq_true, ↓reduceIte] at under
      exact (banded position validator balance seen read).2 under
  · have electra : Fork.pectra ≤ Fork.pectra := Nat.le_refl _
    simp only [withdrawalMaxEffectiveBalance, getMaxEffectiveBalance, electra, ↓reduceIte,
      notPq, decide_false, Bool.false_and, Bool.false_eq_true]
    split
    · exact UInt64.le_trans (below validator member) electraCap
    · exact below validator member

/-! ## The consolidation merge at the PQ upgrade -/

/-- At position `i`, the effective balance is within the downward band of the balance. -/
private def DownAt (s : BeaconState preset .hegota) (i : Nat) : Prop :=
  ∀ w b, s.validators.data[i]? = some w → s.balances.data[i]? = some b →
    w.effectiveBalance.toNat ≤ b.toNat + preset.downwardBand

/-- What a source keeps at position `i` (b2ac52cef), against `v` and `bal0` before the merge.

Its credentials stay, and its balance does not rise.

Its effective balance stays, or is more than its balance less one increment. -/
private def SourceAt (pre s : BeaconState preset .hegota) (i : Nat) : Prop :=
  ∃ v bal0 w bal, pre.validators.data[i]? = some v ∧ pre.balances.data[i]? = some bal0 ∧
    s.validators.data[i]? = some w ∧ s.balances.data[i]? = some bal ∧
    w.withdrawalCredentials = v.withdrawalCredentials ∧ bal.toNat ≤ bal0.toNat ∧
    (w.effectiveBalance = v.effectiveBalance ∨
      bal.toNat < w.effectiveBalance.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)

/-- A position that is no target and holds no registration is as it was, or is a source. -/
private def MovedAt (pre s : BeaconState preset .hegota) (targets : List ValidatorIndex)
    (i : Nat) : Prop :=
  (∀ t ∈ targets, t.toNat ≠ i) →
    (∀ r ∈ upgradeValidatorRegistrations pre, r.validatorIndex.toNat ≠ i) →
    (s.validators.data[i]? = pre.validators.data[i]? ∧
        s.balances.data[i]? = pre.balances.data[i]?) ∨ SourceAt pre s i

/-- The source write keeps the credentials, and its effective balance stays or falls to the
remainder in whole increments, which is more than the remainder less one increment. -/
private theorem sourceRecord_facts {e : Epoch} {rem : Gwei} {sv : Validator}
    (nonzero : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0) :
    (sourceRecord preset e rem sv).withdrawalCredentials = sv.withdrawalCredentials ∧
      ((sourceRecord preset e rem sv).effectiveBalance = sv.effectiveBalance ∨
        rem.toNat < (sourceRecord preset e rem sv).effectiveBalance.toNat +
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
  have pos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    rcases Nat.eq_zero_or_pos preset.EFFECTIVE_BALANCE_INCREMENT.toNat with h | h
    · exact absurd (UInt64.toNat_inj.mp (by simpa using h)) nonzero
    · exact h
  have small : rem % preset.EFFECTIVE_BALANCE_INCREMENT ≤ rem := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
    exact Nat.mod_le _ _
  have rounded := UInt64.toNat_sub_of_le _ _ small
  rw [UInt64.toNat_mod] at rounded
  have lt := Nat.mod_lt rem.toNat pos
  have eb : (sourceRecord preset e rem sv).effectiveBalance =
      min sv.effectiveBalance (rem - rem % preset.EFFECTIVE_BALANCE_INCREMENT) := by
    rfl
  have creds : (sourceRecord preset e rem sv).withdrawalCredentials = sv.withdrawalCredentials := by
    rfl
  refine ⟨creds, ?_⟩
  rw [eb, UInt64.min_def]
  split
  · exact .inl rfl
  · rename_i h
    rw [UInt64.le_iff_toNat_le] at h
    exact .inr (by omega)

/-- One transfer of the merge keeps `MovedAt` and the downward band at every position.

The target gains a balance. The source keeps a remainder, with at most that as effective balance.
-/
private theorem moved_move {pre b b1 b2 b' : BeaconState preset .hegota}
    {targets : List ValidatorIndex} {source target : ValidatorIndex} {d bal0 : Gwei}
    {sv : Validator} {e : Epoch} (held : (∀ i, MovedAt pre b targets i) ∧ ∀ i, DownAt b i)
    (isTarget : target ∈ targets)
    (inc : increaseBalance b target d = .ok b1) (dec : decreaseBalance b1 source d = .ok b2)
    (svOk : getValidator b2 source = .ok sv) (balOk : getBalance b2 source = .ok bal0)
    (nonzero : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (set : b2.setValidator source (sourceRecord preset e bal0 sv) = .ok b') :
    (∀ i, MovedAt pre b' targets i) ∧ ∀ i, DownAt b' i := by
  obtain ⟨insideT, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
  unfold decreaseBalance at dec
  simp only [bind_ok_iff] at dec
  obtain ⟨cur, curOk, zero⟩ := dec
  have balRead := getBalance_eq_ok_iff.mp balOk
  have svRead := getValidator_eq_ok_iff.mp svOk
  have curRead := getBalance_eq_ok_iff.mp curOk
  obtain ⟨sInside, rfl⟩ := setBalance_ok zero
  obtain ⟨_, rfl⟩ := setValidator_ok set
  refine ⟨fun i notTarget unregistered => ?_, fun i w bal found read => ?_⟩
  · by_cases isSource : source.toNat = i
    · subst isSource
      have apart : target.toNat ≠ source.toNat := notTarget target isTarget
      -- Before the transfer the source reads `sv`, and `cur` as its balance.
      have bV : b.validators.data[source.toNat]? = some sv := by
        simpa [BeaconState.putBalance] using svRead
      have bB : b.balances.data[source.toNat]? = some cur := by
        simpa [BeaconState.putBalance, Array.getElem?_set, apart] using curRead
      have remEq : bal0 = Uint64.saturatingSub cur d := by
        simp [BeaconState.putBalance] at balRead
        exact balRead.symm
      have remLe : bal0.toNat ≤ cur.toNat := by
        rw [remEq, Uint64.toNat_saturatingSub]; omega
      have newV : (((b.putBalance target.toNat insideT (b.balances.data[target.toNat] + d)).putBalance
          source.toNat sInside (Uint64.saturatingSub cur d)).putValidator source.toNat
          (by assumption) (sourceRecord preset e bal0 sv)).validators.data[source.toNat]? =
          some (sourceRecord preset e bal0 sv) := by
        simp [BeaconState.putValidator, BeaconState.putBalance]
      have newB : (((b.putBalance target.toNat insideT (b.balances.data[target.toNat] + d)).putBalance
          source.toNat sInside (Uint64.saturatingSub cur d)).putValidator source.toNat
          (by assumption) (sourceRecord preset e bal0 sv)).balances.data[source.toNat]? =
          some bal0 := by
        rw [remEq]; simp [BeaconState.putValidator, BeaconState.putBalance]
      obtain ⟨creds, ebCase⟩ := sourceRecord_facts (e := e) (rem := bal0) (sv := sv) nonzero
      rcases held.1 source.toNat notTarget unregistered with ⟨vSame, bSame⟩ |
          ⟨v, b0, w, wb, vPre, bPre, wNow, bNow, wCreds, wLe, wCase⟩
      · refine .inr ⟨sv, cur, _, bal0, vSame ▸ bV, bSame ▸ bB, newV, newB, creds, remLe, ?_⟩
        rcases ebCase with same | lt
        · exact .inl same
        · exact .inr lt
      · obtain rfl := Option.some.inj (wNow.symm.trans bV)
        obtain rfl := Option.some.inj (bNow.symm.trans bB)
        refine .inr ⟨v, b0, _, bal0, vPre, bPre, newV, newB, creds.trans wCreds,
          Nat.le_trans remLe wLe, ?_⟩
        rcases ebCase with same | lt
        · rw [same]
          rcases wCase with kept | below
          · exact .inl kept
          · exact .inr (by omega)
        · exact .inr lt
    have here : target.toNat ≠ i := notTarget target isTarget
    rcases held.1 i notTarget unregistered with ⟨v, bal⟩ |
        ⟨v, b0, w, wb, vPre, bPre, wNow, bNow, wCreds, wLe, wCase⟩
    · refine .inl ⟨?_, ?_⟩
      · simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set, isSource]
          using v
      · simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set, isSource,
          here] using bal
    · refine .inr ⟨v, b0, w, wb, vPre, bPre, ?_, ?_, wCreds, wLe, wCase⟩
      · simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set, isSource]
          using wNow
      · simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set, isSource,
          here] using bNow
  · by_cases isSource : source.toNat = i
    · -- The source's effective balance is at most its remainder in whole increments.
      subst isSource
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_self, Option.some.injEq] at found
      subst found
      have same : bal = bal0 := by
        have read' := read
        simp only [BeaconState.putValidator] at read'
        exact Option.some.inj (read'.symm.trans balRead)
      subst same
      have small : bal % preset.EFFECTIVE_BALANCE_INCREMENT ≤ bal := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
        exact Nat.mod_le _ _
      have below := UInt64.le_iff_toNat_le.mp (Std.min_le_right
        (a := sv.effectiveBalance) (b := bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT))
      rw [UInt64.toNat_sub_of_le _ _ small] at below
      unfold sourceRecord
      dsimp only; omega
    have found' : b.validators.data[i]? = some w := by
      simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set, isSource]
        using found
    by_cases here : target.toNat = i
    · subst here
      have read' : b.balances.data[target.toNat] + d = bal := by
        simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set, isSource]
          using read
      have before := held.2 target.toNat w _ found' (Array.getElem?_eq_getElem insideT)
      rw [← read', Uint64.toNat_add_of_lt fits]
      omega
    · exact held.2 i w bal found' (by
        simpa [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set, isSource,
          here] using read)

/-- A position whose validator and balance stay keeps `MovedAt`. -/
private theorem MovedAt.of_same {pre s t : BeaconState preset .hegota}
    {targets : List ValidatorIndex} {i : Nat} (held : MovedAt pre s targets i)
    (validator : t.validators.data[i]? = s.validators.data[i]?)
    (balance : t.balances.data[i]? = s.balances.data[i]?) : MovedAt pre t targets i := by
  intro notTarget unregistered
  rcases held notTarget unregistered with ⟨v, b⟩ |
      ⟨v, b0, w, wb, vPre, bPre, wNow, bNow, wCreds, wLe, wCase⟩
  · exact .inl ⟨validator.trans v, balance.trans b⟩
  · exact .inr ⟨v, b0, w, wb, vPre, bPre, validator.trans wNow, balance.trans bNow, wCreds, wLe,
      wCase⟩

/-- After the merge, each position keeps its effective balance within the downward band.

Each position holds a registration of its validator, or is as it was, or is a source (`SourceAt`).
-/
private theorem mergedAt_merge {pre merged : BeaconState preset .hegota}
    (down : ∀ i, DownAt pre i) (ok : mergeConsolidationRegistrations pre = .ok merged) :
    (∀ i, DownAt merged i) ∧ ∀ i,
      (∃ r ∈ upgradeValidatorRegistrations pre, r.validatorIndex.toNat = i) ∨
      (merged.validators.data[i]? = pre.validators.data[i]? ∧
          merged.balances.data[i]? = pre.balances.data[i]?) ∨
        SourceAt pre merged i := by
  have all := (mergeConsolidationRegistrations_invariant
    (fun b => (∀ i, MovedAt pre b ((appliedConsolidations pre).map (·.2)) i) ∧ ∀ i, DownAt b i)
    ?_ (fun _ source target _ _ _ _ _ _ member _ held inc dec svOk balOk nonzero set =>
      moved_move held
        (List.mem_map.mpr ⟨(source, target), mem_appliedConsolidations_of_transfer member, rfl⟩)
        inc dec svOk balOk nonzero set)
    ⟨fun _ _ _ => .inl ⟨rfl, rfl⟩, down⟩ ok).1
  · refine ⟨all.2, fun i => ?_⟩
    by_cases registered : ∃ r ∈ upgradeValidatorRegistrations pre, r.validatorIndex.toNat = i
    · exact .inl registered
    -- Even an unfiltered queued pair can apply only at a recorded threshold.
    have notTarget : ∀ t ∈ (appliedConsolidations pre).map (·.2), t.toNat ≠ i := by
      intro t member same
      obtain ⟨p, pIn, rfl⟩ := List.mem_map.mp member
      obtain ⟨_, _, _, credsOk, -⟩ := mergeConsolidationRegistrations_ok ok
      have contains := appliedConsolidations_recorded credsOk p pIn
      rw [Std.TreeMap.contains_eq_isSome_getElem?, same] at contains
      obtain ⟨cap, recorded⟩ := Option.isSome_iff_exists.mp contains
      have thresholds := (upgradeCredentials_invariant (targets := []) (fun _ => True)
        (by intros; trivial) trivial credsOk).2.2
      exact registered (thresholds i cap recorded).1
    exact .inr (all.1 i notTarget (fun r rIn same => registered ⟨r, rIn, same⟩))
  -- The writes keep the balances and the downward band, at registered positions only.
  rintro b j v w b' _ held vOk set ⟨⟨wEq, -⟩, eb, r, rIn, named⟩
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have vRead := getValidator_eq_ok_iff.mp vOk
  have written : (b.putValidator j.toNat inside w).validators.data[j.toNat]? = some w := by
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self inside]
  refine ⟨fun i => ?_, fun i u bal found read => ?_⟩
  · by_cases here : j.toNat = i
    · intro _ unregistered
      exact absurd (by rw [named]; exact here) (unregistered r rIn)
    · exact (held.1 i).of_same
        (by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
          Array.getElem?_set_ne inside here]) rfl
  · by_cases here : j.toNat = i
    · subst here
      rw [written, Option.some.injEq] at found
      subst found
      have before := held.2 _ v bal vRead read
      rcases eb with same | ⟨m, -, -, (⟨-, capped⟩ | ⟨-, b0, b0Ok, target⟩)⟩
      · rw [same]
        exact before
      · have low : w.effectiveBalance ≤ v.effectiveBalance := by
          rw [capped]
          exact Std.min_le_left
        have := UInt64.le_iff_toNat_le.mp low
        omega
      · have b0Read := getBalance_eq_ok_iff.mp b0Ok
        have read' : b.balances.data[j.toNat]? = some bal := read
        rw [read', Option.some.injEq] at b0Read
        subst b0Read
        have rounded : bal % preset.EFFECTIVE_BALANCE_INCREMENT ≤ bal := by
          rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
          exact Nat.mod_le _ _
        have whole := UInt64.toNat_sub_of_le _ _ rounded
        have low : w.effectiveBalance ≤ bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT := by
          rw [target]
          exact Std.min_le_left
        have := UInt64.le_iff_toNat_le.mp low
        omega
    · exact held.2 i u bal
        (by simpa [BeaconState.putValidator, Array.getElem?_set, here] using found) read

/-- At the PQ upgrade from `heze`, the threshold pass wrote validator `i`.

The upward band of hysteresis fails there, as the merge leaves the validator (spec 50179bbb9).

Its effective balance is below its PQ cap, and more than the upward band below its balance.

That cap reads the threshold the upgrade writes, by default `MAX_EFFECTIVE_BALANCE_ELECTRA`.

`get_upgrade_max_effective_balance` can raise a validator's cap to its balance in increments.

The pass keeps the effective balance until the next effective-balance update. -/
def UpgradeCapGap (heze : BeaconState preset .hegota) (i : Nat) : Prop :=
  ∃ merged, mergeConsolidationRegistrations (removeUnfinalizedRegistrations heze) = .ok merged ∧
    (∃ r ∈ upgradeValidatorRegistrations (removeUnfinalizedRegistrations heze),
      r.validatorIndex.toNat = i) ∧
    ∃ w b, merged.validators.data[i]? = some w ∧ merged.balances.data[i]? = some b ∧
      w.effectiveBalance < withdrawalMaxEffectiveBalance preset .pq
        { w with
          sweepThreshold := (registrationThresholds (removeUnfinalizedRegistrations heze)).getD i
            preset.MAX_EFFECTIVE_BALANCE_ELECTRA } ∧
      w.effectiveBalance.toNat + preset.upwardBand < b.toNat

/-- The bands of `HysteresisUnraised`, except that the upward band may fail at a position of `gap`.
-/
structure HysteresisUnraisedExcept {fork : Fork} (state : BeaconState preset fork)
    (gap : Nat → Prop) : Prop where
  up : ∀ (position : Nat) (validator : Validator) (balance : Gwei),
    state.validators.data[position]? = some validator →
    state.balances.data[position]? = some balance →
    -- From PQ, the cap of the validator has not risen.
    (.pq ≤ fork → ¬ capRaised preset validator) →
    validator.effectiveBalance < withdrawalMaxEffectiveBalance preset fork validator →
    balance.toNat ≤ validator.effectiveBalance.toNat + preset.upwardBand ∨ gap position
  down : ∀ (position : Nat) (validator : Validator) (balance : Gwei),
    state.validators.data[position]? = some validator →
    state.balances.data[position]? = some balance →
    validator.effectiveBalance.toNat ≤ balance.toNat + preset.downwardBand

/-- The bands of `Hysteresis`, except that the upward band may fail at a position of `gap`. -/
structure HysteresisExcept {fork : Fork} (state : BeaconState preset fork)
    (gap : Nat → Prop) : Prop where
  up : ∀ (position : Nat) (validator : Validator) (balance : Gwei),
    state.validators.data[position]? = some validator →
    state.balances.data[position]? = some balance →
    validator.effectiveBalance < withdrawalMaxEffectiveBalance preset fork validator →
    balance.toNat ≤ validator.effectiveBalance.toNat + preset.upwardBand ∨ gap position
  down : ∀ (position : Nat) (validator : Validator) (balance : Gwei),
    state.validators.data[position]? = some validator →
    state.balances.data[position]? = some balance →
    validator.effectiveBalance.toNat ≤ balance.toNat + preset.downwardBand

/-- The full bands hold with any exception. -/
theorem HysteresisUnraised.except {fork : Fork} {state : BeaconState preset fork}
    (holds : HysteresisUnraised state) (gap : Nat → Prop) : HysteresisUnraisedExcept state gap :=
  ⟨fun p v b found read unraised below => .inl (holds.up p v b found read unraised below),
    holds.down⟩

/-- The full bands hold with any exception. -/
theorem Hysteresis.except {fork : Fork} {state : BeaconState preset fork}
    (holds : Hysteresis state) (gap : Nat → Prop) : HysteresisExcept state gap :=
  ⟨fun p v b found read below => .inl (holds.up p v b found read below), holds.down⟩

/-- A larger exception keeps the bands. -/
theorem HysteresisUnraisedExcept.mono {fork : Fork} {state : BeaconState preset fork}
    {gap other : Nat → Prop} (holds : HysteresisUnraisedExcept state gap)
    (sub : ∀ i, gap i → other i) : HysteresisUnraisedExcept state other :=
  ⟨fun p v b found read unraised below => (holds.up p v b found read unraised below).imp_right
    (sub p), holds.down⟩

/-- Without an exception, the bands are `HysteresisUnraised`. -/
theorem HysteresisUnraisedExcept.unraised {fork : Fork} {state : BeaconState preset fork}
    {gap : Nat → Prop} (holds : HysteresisUnraisedExcept state gap) (none : ∀ i, ¬ gap i) :
    HysteresisUnraised state :=
  ⟨fun p v b found read unraised below =>
    (holds.up p v b found read unraised below).resolve_right (none p), holds.down⟩

/-- Without an exception, the bands are `Hysteresis`. -/
theorem HysteresisExcept.hysteresis {fork : Fork} {state : BeaconState preset fork}
    {gap : Nat → Prop} (holds : HysteresisExcept state gap) (none : ∀ i, ¬ gap i) :
    Hysteresis state :=
  ⟨fun p v b found read below => (holds.up p v b found read below).resolve_right (none p),
    holds.down⟩

/-- With no cap risen, the bands that skip risen caps are the full bands. -/
theorem HysteresisUnraisedExcept.hysteresisExcept {fork : Fork} {state : BeaconState preset fork}
    {gap : Nat → Prop} (holds : HysteresisUnraisedExcept state gap)
    (unraised : .pq ≤ fork → ∀ validator ∈ state.validators.data, ¬ capRaised preset validator) :
    HysteresisExcept state gap :=
  ⟨fun p v b found read below => holds.up p v b found read
    (fun pq => unraised pq v (Array.mem_of_getElem? found)) below, holds.down⟩

/-- Without an exception at position `i`, both bands hold there with the update cap. -/
theorem HysteresisUnraisedExcept.updateHysteresisAt {fork : Fork} {state : BeaconState preset fork}
    {gap : Nat → Prop} (holds : HysteresisUnraisedExcept state gap) (i : Nat) (outside : ¬ gap i)
    (unraised : .pq ≤ fork →
      ∀ validator, state.validators.data[i]? = some validator → ¬ capRaised preset validator) :
    UpdateHysteresisAt state i := by
  intro validator balance found read
  exact ⟨fun below => (holds.up i validator balance found read
    (fun pq => unraised pq validator found) below).resolve_right outside,
    holds.down i validator balance found read⟩

/-- The upgrade to PQ keeps the bands, except where the threshold pass leaves a gap.

A position the merge leaves keeps its bands, as the other upgrades do.

A source keeps a remainder; its upward band holds, or it is in `UpgradeCapGap`.

A position the threshold pass writes keeps the downward band.

Its effective balance falls, or, at a target, is at most its balance.

Its upward band holds, or it is in `UpgradeCapGap`. -/
private theorem banded_upgradeToPq
    (bands : preset.IncrementWithinUpwardBand)
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (holds : Banded ⟨.hegota, pre⟩)
    (ok : upgradeToPq config pre = .ok post) :
    HysteresisUnraisedExcept post (UpgradeCapGap pre) := by
  obtain ⟨merged, -, mergedOk, -, -⟩ := upgradeToPq_merged ok
  have assigned := upgradeToPq_validators ok mergedOk
  obtain ⟨size, -⟩ := computeValidators_spec assigned
  have balances := upgradeToPq_balances ok mergedOk
  -- A validator of `post` reads the one at the same position of `merged`.
  have old {position : Nat} {validator : Validator}
      (found : post.validators.data[position]? = some validator) :
      ∃ (inMerged : position < merged.validators.data.size),
        validator.effectiveBalance = merged.validators.data[position].effectiveBalance ∧
        validator.withdrawalCredentials =
          merged.validators.data[position].withdrawalCredentials ∧
        validator.sweepThreshold =
          (registrationThresholds (removeUnfinalizedRegistrations pre)).getD position
            preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
    obtain ⟨inPost, rfl⟩ := Array.getElem?_eq_some_iff.mp found
    have inMerged : position < merged.validators.data.size := size ▸ inPost
    have kept := computeValidators_kept assigned position inMerged inPost
    exact ⟨inMerged, kept.2.1, kept.1,
      computeValidators_sweepThreshold_eq assigned position inMerged inPost⟩
  obtain ⟨downs, cases⟩ := mergedAt_merge (pre := removeUnfinalizedRegistrations pre)
    (fun i w b found read => holds.1.down i w b found read) mergedOk
  refine ⟨fun position validator balance found read unraised below => ?_,
    fun position validator balance found read => ?_⟩
  · obtain ⟨inMerged, effective, credentials, threshold⟩ := old found
    rw [balances] at read
    have seen : merged.validators.data[position]? = some merged.validators.data[position] :=
      Array.getElem?_eq_getElem inMerged
    rcases cases position with registered | ⟨vSame, bSame⟩ |
        ⟨v, b0, w, wb, vPre, bPre, wNow, bNow, wCreds, wLe, wCase⟩
    · -- The threshold pass wrote the position: its upward band holds, or it is a gap.
      by_cases band : balance.toNat ≤ validator.effectiveBalance.toNat + preset.upwardBand
      · exact .inl band
      · refine .inr ⟨merged, mergedOk, registered, _, balance, seen, read, ?_, ?_⟩
        · rw [← cap_of_credentials (fork := .pq) (other := { merged.validators.data[position] with
            sweepThreshold := (registrationThresholds (removeUnfinalizedRegistrations pre)).getD
              position preset.MAX_EFFECTIVE_BALANCE_ELECTRA }) credentials threshold, ← effective]
          exact below
        · rw [← effective]
          omega
    · -- The merge left the position: its bands at Heze give the band at PQ.
      rw [vSame] at seen
      rw [bSame] at read
      rw [effective] at below ⊢
      -- The cap that has not risen is at most the Heze cap, which reads the credentials.
      have falls := cap_le_of_unraised (fork := .hegota) (by decide) (by decide) (Nat.le_refl _)
        validator (unraised (Nat.le_refl _))
      rw [cap_of_credentials_of_lt_pq (fork := .hegota) (by decide) credentials] at falls
      exact .inl (holds.1.up position _ balance seen read
        (fun pq => absurd pq (by dsimp only; decide)) (UInt64.lt_of_lt_of_le below falls))
    · -- A source keeps a remainder (b2ac52cef), and its upward band holds.
      rw [wNow, Option.some.injEq] at seen
      rw [bNow, Option.some.injEq] at read
      subst seen read
      rw [effective] at below ⊢
      rcases wCase with kept | fell
      · -- Its effective balance stays: its balance fell, and the Heze band holds before.
        have falls := cap_le_of_unraised (fork := .hegota) (by decide) (by decide) (Nat.le_refl _)
          validator (unraised (Nat.le_refl _))
        rw [cap_of_credentials_of_lt_pq (fork := .hegota) (by decide)
          (credentials.trans wCreds)] at falls
        have heze := holds.1.up position v b0 vPre bPre
          (fun pq => absurd pq (by dsimp only; decide))
          (by rw [← kept]; exact UInt64.lt_of_lt_of_le below falls)
        rw [kept]
        exact .inl (by omega)
      · -- Its effective balance fell to the remainder in whole increments, within one increment.
        exact .inl (by have := bands.2; omega)
  · obtain ⟨inMerged, effective, -⟩ := old found
    rw [balances] at read
    rw [effective]
    exact downs position _ balance (Array.getElem?_eq_getElem inMerged) read

/-- One upgrade before Heze, or from Heze before PQ, keeps the bands of hysteresis.

It also keeps the largest effective balances.

The upgrade to Electra needs the parameter conditions of `upgradeToElectra_banded`.

Every other upgrade keeps the balances, effective balances, credentials and side of Electra. -/
private theorem banded_upgradeNext {forked : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // forked.fork < post.fork}}
    (electraFloor : preset.MAX_EFFECTIVE_BALANCE = preset.MIN_ACTIVATION_BALANCE)
    (electraCap : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (notHeze : forked.fork ≠ .hegota)
    (holds : Banded forked) (computed : upgradeNext config checks forked = .ok next) :
    Banded next.val := by
  obtain ⟨fork, state⟩ := forked
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨validators, balances, -⟩ := upgradeToAltair_spec upgraded
    exact banded_carry validators balances (by decide) (by decide) (by decide) holds
  · subst computed
    exact banded_carry (state := state) rfl rfl (by decide) (by decide) (by decide) holds
  · subst computed
    exact banded_carry (state := state) rfl rfl (by decide) (by decide) (by decide) holds
  · subst computed
    exact banded_carry (state := state) rfl rfl (by decide) (by decide) (by decide) holds
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToElectra_banded electraFloor electraCap holds upgraded
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨validators, balances, -⟩ := upgradeToFulu_spec upgraded
    exact banded_carry validators balances (by decide) (by decide) (by decide) holds
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨validators, balances, -⟩ := upgradeToGloas_spec upgraded
    exact banded_carry validators balances (by decide) (by decide) (by decide) holds
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    obtain ⟨validators, balances, -⟩ := upgradeHezeFields_lists (config := config) state
    exact banded_carry validators balances (by decide) (by decide) (by decide) holds
  · exact absurd rfl notHeze

/-- The states that the upgrades due at a slot pass through, from a given state.

The given state is one of them, and so is the result of each due upgrade from one of them. -/
inductive UpgradesReach (config : Config) (checks : SignatureChecks) :
    ForkedBeaconState preset → ForkedBeaconState preset → Prop
  | refl (forked : ForkedBeaconState preset) : UpgradesReach config checks forked forked
  | step {forked reached : ForkedBeaconState preset}
      {next : {post : ForkedBeaconState preset // forked.fork < post.fork}}
      (due : upgradeDue config forked = true)
      (computed : upgradeNext config checks forked = .ok next)
      (rest : UpgradesReach config checks next.val reached) :
      UpgradesReach config checks forked reached

/-- The upgrades due at a slot reach a Heze state with the upgrade to PQ due.

There the threshold pass leaves position `i` in `UpgradeCapGap`. -/
def UpgradesCapGap (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (i : Nat) : Prop :=
  ∃ heze : BeaconState preset .hegota, UpgradesReach config checks forked ⟨.hegota, heze⟩ ∧
    upgradeDue config ⟨.hegota, heze⟩ = true ∧ UpgradeCapGap heze i

private theorem banded_processUpgrades {forked after : ForkedBeaconState preset}
    (bands : preset.IncrementWithinUpwardBand)
    (electraFloor : preset.MAX_EFFECTIVE_BALANCE = preset.MIN_ACTIVATION_BALANCE)
    (electraCap : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (holds : Banded forked) (computed : processUpgrades config checks forked = .ok after) :
    HysteresisUnraisedExcept after.state
      (fun i => Fork.pq ≤ after.fork ∧ UpgradesCapGap config checks forked i) := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    by_cases heze : forked.fork = .hegota
    · -- The upgrade from Heze reaches PQ, and no upgrade follows PQ.
      obtain ⟨fork, state⟩ := forked
      dsimp only at heze
      subst heze
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
      obtain ⟨post, upgraded, rfl⟩ := nextOk
      have notDue : upgradeDue config (⟨.pq, post⟩ : ForkedBeaconState preset) = false := by
        simp [upgradeDue, Config.nextFork]
      rw [processUpgrades] at rest
      simp only [notDue, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at rest
      subst rest
      exact (banded_upgradeToPq bands holds upgraded).mono fun i gap =>
        ⟨Nat.le_refl _, state, .refl _, due, gap⟩
    · exact (ih next (banded_upgradeNext electraFloor electraCap heze holds nextOk) rest).mono
        fun i ⟨pq, heze, reach, hezeDue, gap⟩ => ⟨pq, heze, .step due nextOk reach, hezeDue, gap⟩
  | case2 forked notDue =>
    cases computed
    exact holds.1.except _

/-- The upgrades due at a slot keep the effective balances within the bands of hysteresis.

The exception is where the PQ upgrade's threshold pass leaves a gap (`UpgradesCapGap`, 50179bbb9).

From PQ the upward band skips a validator whose cap has risen (`HysteresisUnraised`).

At the PQ upgrade a stored cap above `MAX_EFFECTIVE_BALANCE_ELECTRA` rises above the cap before.

The threshold pass can also raise a registered validator's cap above its effective balance.

Then its balance can sit above the upward band.

A `0x01` validator with 32 ETH effective balance, 34 ETH balance and threshold 0 is an example.

It leaves with cap 34 ETH and effective balance 32 ETH.

The gap is read at the Heze state that the upgrades pass through, and only at a crossing into PQ.

The bands hold before them with the largest effective balances of the fork before.

The largest effective balance before Electra must be the activation balance.

The activation balance must be at most the Electra cap.

Each effective balance must be at most its largest value before the upgrades. -/
theorem Hysteresis.upgrade {forked after : ForkedBeaconState preset}
    (holds : Hysteresis forked.state)
    -- A partial consolidation source keeps its remainder, and its effective balance can fall to
    -- that remainder in whole increments (b2ac52cef), so the increment must be within the band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The upgrade to Electra lowers a compounding balance above the activation balance to it.
    --
    -- So the largest effective balance before Electra must be the activation balance.
    (electraFloor : preset.MAX_EFFECTIVE_BALANCE = preset.MIN_ACTIVATION_BALANCE)
    -- The activation balance must be at most the largest Electra effective balance.
    (electraCap : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- Each effective balance must be at most its largest value before the upgrades.
    (capped : ∀ validator ∈ forked.state.validators.data,
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset forked.fork validator)
    (computed : processUpgrades config checks forked = .ok after) :
    HysteresisUnraisedExcept after.state
      (fun i => Fork.pq ≤ after.fork ∧ UpgradesCapGap config checks forked i) :=
  banded_processUpgrades bands electraFloor electraCap ⟨holds.unraised, fun _ => capped⟩ computed

end EthLib.Consensus
