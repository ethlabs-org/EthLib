module

public import EthLib.Consensus.Proofs.DirectSafety.Conflict

/-!
# Support of the voters of a quorum call

Previous-epoch voters may have exited the current active set, so the support includes them.

At PQ the FFG voters are the core of the target epoch, so the support is the recent core.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The keys of the unslashed validators active at the current or at the previous epoch. -/
noncomputable def recentKeys {fork : Fork} (s : BeaconState preset fork) :
    Finset BLSPubkey := by
  classical
  exact (activeKeys s ∪ keysAt s (getActiveValidatorIndices s (getPreviousEpoch s))).filter
    (¬ SlashedAt s ·)

/-- The keys of the unslashed validators active at the current epoch. -/
noncomputable def unslashedKeys {fork : Fork} (s : BeaconState preset fork) :
    Finset BLSPubkey := by
  classical
  exact (activeKeys s).filter (¬ SlashedAt s ·)

/-- The keys of the unslashed FFG voters at the current epoch.

At PQ these are the current core; before PQ, the current active set. -/
noncomputable def refKeys {fork : Fork} (s : BeaconState preset fork) :
    Finset BLSPubkey := by
  classical
  exact (justificationKeys s).filter (¬ SlashedAt s ·)

/-- The keys of the unslashed FFG voters at the current or at the previous epoch.

At PQ these are the current and the previous core. -/
noncomputable def recentRefKeys {fork : Fork} (s : BeaconState preset fork) :
    Finset BLSPubkey := by
  classical
  exact (justificationKeys s ∪
    keysAt s (justificationVoters s (getPreviousEpoch s))).filter (¬ SlashedAt s ·)

/-- Before PQ the FFG voters are the active validators. -/
theorem refKeys_of_lt {fork : Fork} (s : BeaconState preset fork) (before : fork < .pq) :
    refKeys s = unslashedKeys s := by
  have notPq : ¬ .pq ≤ fork := Nat.not_le.mpr before
  simp [refKeys, unslashedKeys, justificationKeys, justificationVoters, notPq, activeKeys]

/-- Before PQ the recent FFG voters are the recent active validators. -/
theorem recentRefKeys_of_lt {fork : Fork} (s : BeaconState preset fork) (before : fork < .pq) :
    recentRefKeys s = recentKeys s := by
  have notPq : ¬ .pq ≤ fork := Nat.not_le.mpr before
  simp [recentRefKeys, recentKeys, justificationKeys, justificationVoters, notPq, activeKeys]

/-- The current FFG voters are recent. -/
theorem refKeys_subset_recentRefKeys {fork : Fork} (s : BeaconState preset fork) :
    refKeys s ⊆ recentRefKeys s := by
  classical
  exact Finset.filter_subset_filter _ Finset.subset_union_left

/-- The unslashed FFG voters are among the keys of the FFG denominator. -/
theorem refKeys_subset_justificationKeys {fork : Fork} (s : BeaconState preset fork) :
    refKeys s ⊆ justificationKeys s := by
  classical
  exact Finset.filter_subset _ _

/-- With distinct keys, the key of an unslashed validator names no slashed validator. -/
theorem not_slashedAt {fork : Fork} {state : BeaconState preset fork}
    (unique : PubkeysDistinct state) {v : Validator} (member : v ∈ state.validators.data.toList)
    (unslashed : v.slashed = false) : ¬ SlashedAt state v.pubkey := by
  rintro ⟨u, inside, key, slashed⟩
  have same : u = v := List.inj_on_of_nodup_map unique inside member key
  rw [same, unslashed] at slashed
  cases slashed

/-- The keys counted for a link are recent FFG voters at the state that counts them.

Both participation flags and pending votes select unslashed validators active at the target epoch.

The count keeps those among the FFG voters of the target epoch. -/
private theorem counted_recent
    -- The state that counts the votes.
    {fork : Fork} {state : BeaconState preset fork}
    -- Two facts are inputs: first, before Altair its pending attestations are votes of `votes`.
    {votes : Set (ValidatorIndex × AttestationData)} (pending : PendingVoted votes state)
    -- Second, no two validators of the state share a key.
    (unique : PubkeysDistinct state)
    -- The state is more than one epoch past genesis.
    (later : GENESIS_EPOCH + 1 < getCurrentEpoch state)
    -- The flag `current` selects the current epoch when true, and the previous epoch when false.
    (current : Bool) (target : Checkpoint)
    -- The target is a checkpoint at the epoch that `current` selects.
    (targetEpoch : target.epoch =
      if current then getCurrentEpoch state else getPreviousEpoch state)
    -- The indices counted for the target epoch are `indices`.
    {indices : List ValidatorIndex}
    (counted : justificationTargetIndices state target.epoch = .ok indices) :
    -- Their keys are recent: unslashed and active at the current or at the previous epoch.
    keysAt state indices ⊆ recentRefKeys state := by
  classical
  -- Participation flags and pending votes pick unslashed validators active at the target epoch.
  have facts : ∀ i ∈ indices, i ∈ justificationVoters state
      (if current then getCurrentEpoch state else getPreviousEpoch state) ∧
      ∃ v, getValidator state i = .ok v ∧ v.slashed = false := by
    intro i member
    rw [targetEpoch] at counted
    -- The count keeps the FFG voters among the attesters of the target.
    obtain ⟨raw, rawOk, member, voter⟩ := justificationTargetIndices_member counted member
    suffices base : i ∈ getActiveValidatorIndices state
        (if current then getCurrentEpoch state else getPreviousEpoch state) ∧
        ∃ v, getValidator state i = .ok v ∧ v.slashed = false from ⟨voter base.1, base.2⟩
    rcases targetIndices_ok rawOk with ⟨_, counted⟩ | ⟨before, _, matching, counted⟩
    · exact ⟨(mem_getUnslashedParticipatingIndices counted i member).1,
        (mem_getUnslashedParticipatingIndices counted i member).2.1⟩
    · -- A count is after the two epochs where equal justified fields are required.
      have notEarly : JustifiedEarly state := by
        intro small
        have smallNat := UInt64.le_iff_toNat_le.mp small
        have laterNat := UInt64.lt_iff_toNat_lt.mp later
        omega
      refine ⟨(PendingVoted.attester before pending notEarly current matching counted member).1,
        ?_⟩
      -- Before Altair the attesters are filtered to the unslashed ones.
      simp only [getUnslashedAttestingIndices, bind_ok_iff, unslashedAmong] at counted
      obtain ⟨_, _, filtered⟩ := counted
      have passes := passes_of_mem_filterM_ok filtered member
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at passes
      obtain ⟨v, found, fresh⟩ := passes
      exact ⟨v, found, by simpa using fresh⟩
  intro key member
  simp only [keysAt, List.mem_toFinset, List.mem_filterMap] at member
  obtain ⟨i, member, found⟩ := member
  obtain ⟨active, v, validator, fresh⟩ := facts i member
  have at_ := getValidator_eq_ok_iff.mp validator
  rw [at_, Option.map_some, Option.some.injEq] at found
  subst found
  have present : v.pubkey ∈ keysAt state (justificationVoters state
      (if current then getCurrentEpoch state else getPreviousEpoch state)) := by
    simp only [keysAt, List.mem_toFinset, List.mem_filterMap]
    exact ⟨i, active, by simp [at_]⟩
  refine Finset.mem_filter.mpr ⟨?_, not_slashedAt unique
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_)) fresh⟩
  cases current
  · exact Finset.mem_union_right _ (by simpa using present)
  · exact Finset.mem_union_left _ (by simpa [justificationKeys] using present)

/-- The keys that a justification test of the run counts are recent at the state of the test.

They are unslashed FFG voters of its current or its previous epoch: the core at PQ.

The run starts at a genesis built from deposits, and the preset meets the parameters.

The registrations of the run are held by their owners.

No applied registration names the key that the upgrade derives for another validator.

The transition does not check this.

The proof of possession of the registration contract justifies it.

No two keys of the run may derive one legacy key at the upgrade to PQ. -/
theorem quorum_voters_recent {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (call : QuorumCall run) (possessed : run.RegistrationsPossessed)
    (keys : NoLegacyKeyCollision run) : call.voters ⊆ recentRefKeys call.cached :=
  counted_recent (cached_participation run parameters genesis call.toEpochCall).1
    (call.toEpochCall.pubkeysDistinct_of_keys genesis possessed keys)
    call.later call.current call.target call.targetEpoch call.counted

/-- The keys that a quorum counts are recent FFG voters at the state of its test.

The quorum is a quorum call of the run, or the test of one justification step at its last state.

The run starts at a genesis built from deposits, and the preset meets the parameters.

The registrations of the run are held by their owners, as for `quorum_voters_recent`.

No two keys of the run may derive one legacy key at the upgrade to PQ. -/
theorem view_voters_recent {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    {view : TerminalView a} (call : ViewQuorum run view)
    (possessed : run.RegistrationsPossessed) (keys : NoLegacyKeyCollision run) :
    call.voters ⊆ recentRefKeys call.state.state := by
  cases call with
  | inl c => exact quorum_voters_recent run parameters genesis c possessed keys
  | inr c =>
    -- The step counts at the last state, whose pending votes are those of the whole run.
    exact counted_recent (inherited_participation run .nil parameters genesis).1
      (run.pubkeysDistinct_of_keys genesis possessed keys) c.later c.current c.target c.targetEpoch
      c.counted

end EthLib.Consensus.DirectSafety
