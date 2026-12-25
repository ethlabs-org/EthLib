module

public import EthLib.Consensus.Proofs.DirectSafety.Signatures

/-!
# Stake-form accountable safety without the upgrade in the shared prefix

The upgrade to PQ rewrites every key from the registrations of its own branch.

Either tail can cross Izar, so `RegistrationsPossessed` covers both complete runs.

Each run includes the shared prefix and its own tail.

No applied registration may name a key the upgrade derives for another validator.

The transition leaves this check to the registration contract's proof of possession.

So a key names a validator on one side of one upgrade only.

A position of the last shared state names it on both tails, so the stake is matched by position.

The validators that cast two slashable votes then hold a third of it, less the drift.

Each of them voted under one key, which is slashable evidence, or under two keys.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Positions of the registry -/

/-- The positions of the registry whose validator holds one of the keys. -/
noncomputable def positionsOf {fork : Fork} (state : BeaconState preset fork)
    (keys : Finset BLSPubkey) : Finset Nat := by
  classical
  exact (Finset.range state.validators.data.size).filter fun i =>
    ∃ v, state.validators.data[i]? = some v ∧ v.pubkey ∈ keys

/-- The effective balance of the validator at a position, in Gwei, or zero. -/
def positionWeight {fork : Fork} (state : BeaconState preset fork) (i : Nat) : Nat :=
  ((state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0

/-- The validator at the position is slashed. -/
def SlashedAtPosition {fork : Fork} (state : BeaconState preset fork) (i : Nat) : Prop :=
  ∃ v, state.validators.data[i]? = some v ∧ v.slashed = true

/-- A position is among those of some keys when its validator holds one of them. -/
theorem mem_positionsOf {fork : Fork} {state : BeaconState preset fork}
    {keys : Finset BLSPubkey} {i : Nat} :
    i ∈ positionsOf state keys ↔ ∃ v, state.validators.data[i]? = some v ∧ v.pubkey ∈ keys := by
  classical
  simp only [positionsOf, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨v, found, -⟩
  exact (Array.getElem?_eq_some_iff.mp found).1

/-- More keys have more positions. -/
theorem positionsOf_mono {fork : Fork} (state : BeaconState preset fork)
    {keys more : Finset BLSPubkey} (sub : keys ⊆ more) :
    positionsOf state keys ⊆ positionsOf state more := by
  intro i member
  obtain ⟨v, found, inside⟩ := mem_positionsOf.mp member
  exact mem_positionsOf.mpr ⟨v, found, sub inside⟩

/-- A position of some keys is inside the registry. -/
theorem lt_size_of_mem_positionsOf {fork : Fork} {state : BeaconState preset fork}
    {keys : Finset BLSPubkey} {i : Nat} (member : i ∈ positionsOf state keys) :
    i < state.validators.data.size := by
  obtain ⟨v, found, -⟩ := mem_positionsOf.mp member
  exact (Array.getElem?_eq_some_iff.mp found).1

/-- With distinct keys, the positions of some keys of the registry weigh as much as the keys. -/
theorem stake_positionsOf {fork : Fork} {state : BeaconState preset fork}
    (unique : PubkeysDistinct state) {keys : Finset BLSPubkey}
    (present : ∀ key ∈ keys, ∃ v ∈ state.validators.data.toList, v.pubkey = key) :
    Models.stake (positionWeight state) (positionsOf state keys) =
      Models.stake (effectiveWeight state) keys := by
  classical
  unfold Models.stake
  -- Each position of the keys maps to its key, and distinct keys make the map a bijection.
  apply Finset.sum_bij
    (fun i member => (state.validators.data[i]'(lt_size_of_mem_positionsOf member)).pubkey)
  · intro i member
    obtain ⟨v, found, inside⟩ := mem_positionsOf.mp member
    obtain ⟨small, rfl⟩ := Array.getElem?_eq_some_iff.mp found
    exact inside
  · intro i memberI j memberJ same
    exact unique.index_eq (Array.getElem?_eq_getElem (lt_size_of_mem_positionsOf memberI))
      (Array.getElem?_eq_getElem (lt_size_of_mem_positionsOf memberJ)) same
  · intro key member
    obtain ⟨v, inList, rfl⟩ := present key member
    obtain ⟨i, small, rfl⟩ := List.getElem_of_mem inList
    have inside : i < state.validators.data.size := by simpa using small
    have found : state.validators.data[i]? = some state.validators.data[i] :=
      Array.getElem?_eq_getElem inside
    refine ⟨i, mem_positionsOf.mpr ⟨_, found, ?_⟩, ?_⟩
    · simpa using member
    · simp
  · intro i member
    have inside := lt_size_of_mem_positionsOf member
    have inList : state.validators.data[i] ∈ state.validators.data.toList := by simp
    simp [positionWeight, inside, effectiveWeight_of_member unique inList]

/-! ## Votes read at a position -/

/-- The step cast a vote for `data` at position `i`, whose validator holds `key` before it. -/
def _root_.EthLib.Consensus.Step.AcceptedAt {before after : ForkedBeaconState preset}
    (step : Step config checks before after) (i : Nat) (key : BLSPubkey)
    (data : AttestationData) : Prop :=
  ∃ index v, index.toNat = i ∧ (index, data) ∈ step.votes ∧
    before.state.validators.data[i]? = some v ∧ v.pubkey = key

/-- A step of the run cast a vote for `data` at position `i`, under the key `key`. -/
def _root_.EthLib.Consensus.Run.AcceptedAt {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (i : Nat) (key : BLSPubkey)
    (data : AttestationData) : Prop :=
  ∃ before after, ∃ step : Step config checks before after,
    run.Contains step ∧ step.AcceptedAt i key data

/-- A vote cast at a position under a key is a vote that the run accepted for that key. -/
theorem _root_.EthLib.Consensus.Run.accepted_of_acceptedAt
    {first last : ForkedBeaconState preset} {run : Run config checks first last} {i : Nat}
    {key : BLSPubkey} {data : AttestationData} (cast : run.AcceptedAt i key data) :
    run.Accepted key data := by
  obtain ⟨before, after, step, member, index, v, rfl, vote, found, keyEq⟩ := cast
  exact ⟨before, after, step, member, index, v, vote, found, keyEq⟩

/-- The validator at position `i` cast two votes whose data a slashing would punish.

Each vote may come from either run.

The first was cast under the key `first`, and the second under the key `second`. -/
def SlashableAt {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (i : Nat) (first second : BLSPubkey) : Prop :=
  ∃ d1 d2, (left.AcceptedAt i first d1 ∨ right.AcceptedAt i first d1) ∧
    (left.AcceptedAt i second d2 ∨ right.AcceptedAt i second d2) ∧
    isSlashableAttestationData d1 d2 = true

/-- Two slashable votes of one position under one key make that key slashable. -/
theorem slashable_of_slashableAt {g a b : ForkedBeaconState preset}
    {left : Run config checks g a} {right : Run config checks g b} {i : Nat} {key : BLSPubkey}
    (double : SlashableAt left right i key key) : Slashable left right key := by
  obtain ⟨d1, d2, first, second, conflict⟩ := double
  exact ⟨d1, d2, first.imp Run.accepted_of_acceptedAt Run.accepted_of_acceptedAt,
    second.imp Run.accepted_of_acceptedAt Run.accepted_of_acceptedAt, conflict⟩

/-- A state of the tail holds the validator at position `i` slashed. -/
def SlashedOnTail {x a : ForkedBeaconState preset} (tail : Run config checks x a)
    (i : Nat) : Prop :=
  ∃ (u : ForkedBeaconState preset) (pre : Run config checks x u)
    (post : Run config checks u a), pre.append post = tail ∧ SlashedAtPosition u.state i

/-- The validator at position `i` left slashable evidence under one key, or a tail slashed it. -/
def EvidenceAt {g x a b : ForkedBeaconState preset} (shared : Run config checks g x)
    (left : Run config checks x a) (right : Run config checks x b) (i : Nat) : Prop :=
  -- Both votes were cast under one key, so they are the evidence of an attester slashing.
  (∃ key, SlashableAt (shared.append left) (shared.append right) i key key) ∨
    -- Or a state of a tail holds the validator slashed.
    SlashedOnTail left i ∨ SlashedOnTail right i

/-- The validator at position `i` cast two slashable votes under two different keys.

Its key differs between the two votes, so no attester slashing can carry both.

The upgrades of the tails read different registrations for it, or one vote is before an upgrade. -/
def KeySplitAt {g x a b : ForkedBeaconState preset} (shared : Run config checks g x)
    (left : Run config checks x a) (right : Run config checks x b) (i : Nat) : Prop :=
  ∃ first second, first ≠ second ∧
    SlashableAt (shared.append left) (shared.append right) i first second

/-- The unslashed FFG voter keys at `x` whose position left evidence on the two runs. -/
noncomputable def evidenceKeys {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) : Finset BLSPubkey := by
  classical
  exact (refKeys x.state).filter fun key => ∃ i v, x.state.validators.data[i]? = some v ∧
    v.pubkey = key ∧ EvidenceAt shared left right i

/-- The unslashed FFG voter keys at `x` whose position voted twice under two different keys. -/
noncomputable def keySplitKeys {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) : Finset BLSPubkey := by
  classical
  exact (refKeys x.state).filter fun key => ∃ i v, x.state.validators.data[i]? = some v ∧
    v.pubkey = key ∧ KeySplitAt shared left right i

/-- When both runs end before PQ, no reference key voted under two different keys.

A position of `x` keeps its key along a run that does not reach Izar.

So the split term of the stake form is then zero. -/
theorem keySplitKeys_eq_empty_of_lt_pq {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (earlyA : a.fork < .izar) (earlyB : b.fork < .izar) :
    keySplitKeys shared left right = ∅ := by
  classical
  -- A vote of either run at a position of `x` is cast under the key that `x` holds there.
  have keyAt {z : ForkedBeaconState preset} (tail : Run config checks x z)
      (early : z.fork < .izar) {i : Nat} {v : Validator}
      (found : x.state.validators.data[i]? = some v) {key : BLSPubkey}
      {data : AttestationData} (cast : (shared.append tail).AcceptedAt i key data) :
      key = v.pubkey := by
    obtain ⟨before, after, step, member, index, w, -, -, wFound, rfl⟩ := cast
    rcases (shared.contains_append tail step).mp member with inShared | inTail
    · -- The keys before a step of the prefix are a prefix of the keys at `x`.
      obtain ⟨-, post, -⟩ := shared.contains_split step inShared
      have within : IzarUncrossed before.fork x.fork :=
        .inl (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early)
      obtain ⟨current, currentFound, same⟩ := validators_getElem?_of_validatorKeys_prefix
        (validatorKeys_prefix_and_distinct_of_chainSteps
          ((Run.nil.snoc step).append post).chainSteps within).1 wFound
      rw [← Option.some.inj (currentFound.symm.trans found)]
      exact same.symm
    · -- The keys at `x` are a prefix of the keys before a step of the tail.
      obtain ⟨pre, post, -⟩ := tail.contains_split step inTail
      have within : IzarUncrossed x.fork before.fork :=
        .inl (Nat.lt_of_le_of_lt
          (fork_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps) early)
      obtain ⟨current, currentFound, same⟩ := validators_getElem?_of_validatorKeys_prefix
        (validatorKeys_prefix_and_distinct_of_chainSteps pre.chainSteps within).1 found
      rw [← Option.some.inj (currentFound.symm.trans wFound)]
      exact same
  ext key
  simp only [keySplitKeys, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  rintro - ⟨i, v, found, -, first, second, differ, d1, d2, castOne, castTwo, -⟩
  apply differ
  have one : first = v.pubkey :=
    castOne.elim (keyAt left earlyA found) (keyAt right earlyB found)
  have two : second = v.pubkey :=
    castTwo.elim (keyAt left earlyA found) (keyAt right earlyB found)
  exact one.trans two.symm

/-! ## Drift read by position -/

/-- The loss of the unslashed reference stake, with each validator matched by its position.

A position slashed at this state is not charged here. -/
noncomputable def positionLoss (x y : ForkedBeaconState preset) : Nat := by
  classical
  exact ∑ i ∈ (positionsOf x.state (refKeys x.state)).filter (¬ SlashedAtPosition y.state ·),
    (positionWeight x.state i - Models.supported (positionsOf y.state (recentRefKeys y.state))
      (positionWeight y.state) i)

/-- The gains of the voting support over the reference stake, matched by position. -/
noncomputable def positionGain (x y : ForkedBeaconState preset) : Nat :=
  ∑ i ∈ positionsOf y.state (recentRefKeys y.state),
    (positionWeight y.state i - Models.supported (positionsOf x.state (refKeys x.state))
      (positionWeight x.state) i)

/-- The drift of a state against `x`, with the coefficients of the drift read by key.

The upgrade to PQ rewrites a key and keeps its position, so the rewrite alone costs no drift. -/
noncomputable def positionDrift (x y : ForkedBeaconState preset) : Nat :=
  2 * positionLoss x y + positionGain x y + 2 * boundaryStake y

/-- The largest drift by position over the states of a tail, up to one epoch past `high`. -/
noncomputable def derivedPositionDrift {x : ForkedBeaconState preset} (high : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => positionDrift x x
  | y, .snoc pre _ =>
    if (getCurrentEpoch y.state).toNat ≤ high + 1 then
      max (derivedPositionDrift high pre) (positionDrift x y)
    else derivedPositionDrift high pre

/-- The stake form of the direct-safety bound on two tails.

Slashable evidence under one key and votes under two keys together reach the threshold. -/
def KeySplitStake {g x a b : ForkedBeaconState preset} (shared : Run config checks g x)
    (left : Run config checks x a) (right : Run config checks x b) (epoch : Nat) : Prop :=
  -- The unslashed FFG voter stake at `x` is at most three times the stake of two sets of its keys.
  Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
      -- The first set left slashable evidence under one key, or a tail slashed it.
      3 * (Models.stake (effectiveWeight x.state) (evidenceKeys shared left right) +
        -- The second set cast its two slashable votes under two different keys.
        Models.stake (effectiveWeight x.state) (keySplitKeys shared left right)) +
      -- Twice the larger drift by position of the two tails is added, up to one epoch past `epoch`.
      2 * max (derivedPositionDrift epoch left) (derivedPositionDrift epoch right)

/-! ## Votes of the counted positions -/

/-- Each index that a quorum call counts cast a vote of the run for the link of the call. -/
private theorem counted_votes {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (parameters : Parameters preset) (genesis : Genesis config checks g) (call : QuorumCall run) :
    ∀ index ∈ call.indices, ∃ data, (index, data) ∈ run.votes ∧
      data.source = call.source ∧ data.target = call.target := by
  have backed := cached_participation run parameters genesis call.toEpochCall
  have late := UInt64.not_le.mpr call.later
  intro index inside
  have voted : ∃ vote, LinkVote call.cached call.current index.toNat vote ∧ vote ∈ run.votes := by
    obtain ⟨_, participants, inside, -⟩ := justificationTargetIndices_member call.counted inside
    rw [call.targetEpoch] at participants
    rcases targetIndices_ok participants with ⟨altair, counted⟩ | ⟨before, _, matching, indicesOk⟩
    · exact (backed.2.attester altair late call.current counted inside).2
    · obtain ⟨_, data, link, cast⟩ := backed.1.attester before
        (fun first => False.elim (late first)) call.current matching indicesOk inside
      exact ⟨(index, data), link, cast⟩
  obtain ⟨vote, link, cast⟩ := voted
  obtain ⟨position, epoch, source, root⟩ := link
  have indexEq : vote.1 = index := UInt64.toNat_inj.mp position
  have epochEq := epoch.trans call.targetEpoch.symm
  refine ⟨vote.2, by simpa [← indexEq] using cast, source, ?_⟩
  have rootEq : vote.2.target.root = call.target.root := by
    rw [epochEq, call.targetRoot, Except.ok.injEq] at root
    exact root.symm
  cases h1 : vote.2.target
  cases h2 : call.target
  simp_all

/-- A vote of a run from genesis is cast at a position of the registry before its block. -/
private theorem acceptedAt_of_vote {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (genesis : Genesis config checks g) {index : ValidatorIndex} {data : AttestationData}
    (voted : (index, data) ∈ run.votes) : ∃ key, run.AcceptedAt index.toNat key data := by
  obtain ⟨before, after, step, member, vote⟩ := voted
  -- Genesis is before PQ, so the members of the attesting sets stay in range along the run.
  have inRange : AttestingSetsInRange before.state := by
    obtain ⟨pre, -, -⟩ := run.contains_split step member
    exact pre.attestingSetsInRange (.of_lt (Nat.lt_trans genesis.before (by decide)) _)
  have atStart : ∃ old, before.state.validators.data[index.toNat]? = some old := by
    cases step with
    | slot ok => exact False.elim vote
    | block engine signed due ok =>
      rename_i fork before after
      obtain ⟨attestation, _, _, indices, computed, inIndices⟩ := vote
      have small := lt_size_of_mem_getActiveValidatorIndices inRange
        (mem_getActiveValidatorIndices_of_getAttestingIndices computed inIndices)
      exact ⟨before.validators.data[index.toNat], by simp [small]⟩
  obtain ⟨old, oldFound⟩ := atStart
  exact ⟨old.pubkey, before, after, step, member, index, old, rfl, vote, oldFound, rfl⟩

/-- Each position that a quorum call counts cast a vote of the run for the link of the call.

The keys at the state of the call are distinct, so a counted key names one position. -/
private theorem counted_position {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (parameters : Parameters preset) (genesis : Genesis config checks g) (call : QuorumCall run)
    (unique : PubkeysDistinct call.cached) {i : Nat}
    (member : i ∈ positionsOf call.cached call.voters) :
    ∃ key data, run.AcceptedAt i key data ∧ data.source = call.source ∧
      data.target = call.target := by
  obtain ⟨v, found, inside⟩ := mem_positionsOf.mp member
  simp only [QuorumCall.voters, keysAt, List.mem_toFinset, List.mem_filterMap] at inside
  obtain ⟨index, counted, read⟩ := inside
  obtain ⟨w, wFound, same⟩ := Option.map_eq_some_iff.mp read
  have position : index.toNat = i := unique.index_eq wFound found same
  obtain ⟨data, voted, source, target⟩ := counted_votes run parameters genesis call index counted
  obtain ⟨key, cast⟩ := acceptedAt_of_vote run genesis voted
  exact ⟨key, data, position ▸ cast, source, target⟩

/-! ## Keys of the registry -/

/-- A key at some indices is the key of a validator of the registry. -/
private theorem present_of_mem_keysAt {fork : Fork} {state : BeaconState preset fork}
    {indices : List ValidatorIndex} {key : BLSPubkey} (member : key ∈ keysAt state indices) :
    ∃ v ∈ state.validators.data.toList, v.pubkey = key := by
  simp only [keysAt, List.mem_toFinset, List.mem_filterMap] at member
  obtain ⟨index, -, read⟩ := member
  obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp read
  exact ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), rfl⟩

/-- A recent FFG voter key is the key of a validator of the registry. -/
private theorem present_of_mem_recentRefKeys {fork : Fork} {state : BeaconState preset fork}
    {key : BLSPubkey} (member : key ∈ recentRefKeys state) :
    ∃ v ∈ state.validators.data.toList, v.pubkey = key := by
  classical
  simp only [recentRefKeys, Finset.mem_filter, Finset.mem_union] at member
  rcases member.1 with inside | inside
  · exact present_of_mem_keysAt inside
  · exact present_of_mem_keysAt inside

/-- The positions of the recent voters outside the current ones weigh at most the boundary stake. -/
private theorem stake_boundary_positions {y : ForkedBeaconState preset}
    (unique : PubkeysDistinct y.state) :
    Models.stake (positionWeight y.state)
        (positionsOf y.state (recentRefKeys y.state) \ positionsOf y.state (refKeys y.state)) ≤
      boundaryStake y := by
  classical
  unfold boundaryStake
  rw [← stake_positionsOf unique fun key member =>
    present_of_mem_recentRefKeys (Finset.mem_sdiff.mp member).1]
  apply Models.stake_mono
  intro i member
  obtain ⟨recent, notCurrent⟩ := Finset.mem_sdiff.mp member
  obtain ⟨v, found, inside⟩ := mem_positionsOf.mp recent
  exact mem_positionsOf.mpr ⟨v, found, Finset.mem_sdiff.mpr
    ⟨inside, fun current => notCurrent (mem_positionsOf.mpr ⟨v, found, current⟩)⟩⟩

/-! ## The drift by position along a tail -/

/-- Caching the slot keeps the registry and the FFG voters, so it keeps the drift by position. -/
private theorem cached_positionDrift {g y : ForkedBeaconState preset}
    {run : Run config checks g y} (call : QuorumCall run) (x : ForkedBeaconState preset) :
    positionDrift x ⟨call.before.fork, call.cached⟩ = positionDrift x call.before := by
  obtain ⟨_, _, _, _, validators, _⟩ := call.toEpochCall.selected_prefix
  obtain ⟨sameEpoch, slashed, recent, -⟩ := call.cached_frame x
  have keys : keysAt call.cached = keysAt call.before.state := by
    funext indices
    unfold keysAt
    rw [validators]
  -- Caching the slot writes neither the registry nor, from PQ, the attesting sets.
  have voters : justificationVoters call.cached = justificationVoters call.before.state := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok call.cachedOk
    funext epoch
    rw [cachedEq]
    rfl
  have current : refKeys call.cached = refKeys call.before.state := by
    unfold refKeys justificationKeys
    rw [slashed, keys, voters, sameEpoch]
  have weight : effectiveWeight call.cached = effectiveWeight call.before.state := by
    funext k
    simp only [effectiveWeight, validators]
  have positions : positionsOf call.cached = positionsOf call.before.state := by
    funext keys
    unfold positionsOf
    rw [validators]
  have weights : positionWeight call.cached = positionWeight call.before.state := by
    funext i
    unfold positionWeight
    rw [validators]
  have flags : SlashedAtPosition call.cached = SlashedAtPosition call.before.state := by
    funext i
    unfold SlashedAtPosition
    rw [validators]
  simp only [positionDrift, positionLoss, positionGain, boundaryStake]
  rw [positions, weights, flags, weight, recent, current]

/-- The drift by position of a tail observes its last state when that state is in the horizon. -/
private theorem positionDrift_le_derived {x z : ForkedBeaconState preset} {high : Nat}
    (run : Run config checks x z) (bounded : (getCurrentEpoch z.state).toNat ≤ high + 1) :
    positionDrift x z ≤ derivedPositionDrift high run := by
  cases run with
  | nil => exact Nat.le_refl _
  | snoc pre step =>
    simp only [derivedPositionDrift, ite_eq_left bounded]
    exact Nat.le_max_right _ _

/-- A quorum call that targets epoch `low` or later runs at the end of a prefix of the tail.

The shared prefix must end no later than the first slot of epoch `low`. -/
private theorem call_before_on_tail {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (parameters : Parameters preset) (low : Nat)
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (call : QuorumCall (shared.append tail)) (lower : low ≤ call.target.epoch.toNat) :
    ∃ (pre : Run config checks x call.before) (post : Run config checks call.before y),
      pre.append post = tail := by
  have member := call_after_reference shared tail parameters low starts call lower
  obtain ⟨pre, post, split⟩ := tail.contains_split (.slot call.advanced) member
  exact ⟨pre, (Run.nil.snoc (.slot call.advanced)).append post,
    (Run.append_assoc pre (Run.nil.snoc (.slot call.advanced)) post).trans split.symm⟩

/-- The drift by position at the state of a quorum call is at most that of its tail.

The call targets an epoch from `low` to `high`, and `x` is no later than the first slot of `low`. -/
private theorem call_positionDrift_le {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (parameters : Parameters preset) (low high : Nat)
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (call : QuorumCall (shared.append tail))
    (lower : low ≤ call.target.epoch.toNat) (upper : call.target.epoch.toNat ≤ high) :
    positionDrift x ⟨call.before.fork, call.cached⟩ ≤ derivedPositionDrift high tail := by
  have member := call_after_reference shared tail parameters low starts call lower
  obtain ⟨pre, post, split⟩ := tail.contains_split (.slot call.advanced) member
  have cached := call.cached_frame x
  have epoch : (getCurrentEpoch call.before.state).toNat ≤ high + 1 := by
    have target := call.currentEpoch_le
    rw [cached.1] at target
    omega
  have mono {u v : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u v) :
      derivedPositionDrift high pre ≤ derivedPositionDrift high (pre.append post) := by
    induction post with
    | nil => exact Nat.le_refl _
    | snoc post step ih =>
      simp only [Run.append, derivedPositionDrift]
      split
      · exact ih.trans (Nat.le_max_left _ _)
      · exact ih
  have next : derivedPositionDrift high pre ≤
      derivedPositionDrift high (pre.snoc (.slot call.advanced)) := by
    simp only [derivedPositionDrift]
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _
  rw [cached_positionDrift call x]
  have result := (positionDrift_le_derived pre epoch).trans (next.trans (mono _ post))
  simpa only [← split] using result

/-! ## Two quorums with conflicting links -/

/-- The links of two quorums conflict.

They have one target epoch and two targets, or the second link surrounds the first. -/
private def LinksConflict (sourceOne targetOne sourceTwo targetTwo : Checkpoint) : Prop :=
  (targetOne.epoch = targetTwo.epoch ∧ targetOne ≠ targetTwo) ∨
    (sourceTwo.epoch < sourceOne.epoch ∧ targetOne.epoch < targetTwo.epoch)

open Classical in
/-- Two quorum calls of the two runs with conflicting links bound the reference stake at `x`.

The positions that both calls count voted twice, under one key or under two.

The drift by position at the state of each call is added. -/
private theorem call_pair_bound {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    {low high : Nat} (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (enoughA : EnoughStake (shared.append left) high)
    (enoughB : EnoughStake (shared.append right) high)
    (one : QuorumCall (shared.append left)) (two : QuorumCall (shared.append right))
    (lowerOne : low ≤ one.target.epoch.toNat) (lowerTwo : low ≤ two.target.epoch.toNat)
    (withinOne : one.target.epoch.toNat ≤ high) (withinTwo : two.target.epoch.toNat ≤ high)
    (links : LinksConflict one.source one.target two.source two.target)
    -- No two keys of a run derive one legacy key, so the keys of each of its states are distinct.
    (possessedA : (shared.append left).RegistrationsPossessed)
    (possessedB : (shared.append right).RegistrationsPossessed)
    (keysA : NoLegacyKeyCollision (shared.append left))
    (keysB : NoLegacyKeyCollision (shared.append right)) :
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
      3 * (Models.stake (effectiveWeight x.state) (evidenceKeys shared left right) +
        Models.stake (effectiveWeight x.state) (keySplitKeys shared left right)) +
      positionDrift x ⟨one.before.fork, one.cached⟩ +
      positionDrift x ⟨two.before.fork, two.cached⟩ := by
  have uniqueX : PubkeysDistinct x.state := shared.pubkeysDistinct_of_keys genesis
    possessedA.applied.of_append
    keysA.of_append
  have uniqueA : PubkeysDistinct one.cached :=
    one.toEpochCall.pubkeysDistinct_of_keys genesis possessedA.applied keysA
  have uniqueB : PubkeysDistinct two.cached :=
    two.toEpochCall.pubkeysDistinct_of_keys genesis possessedB.applied keysB
  have recentA := quorum_voters_recent _ parameters genesis one possessedA.applied keysA
  have recentB := quorum_voters_recent _ parameters genesis two possessedB.applied keysB
  -- Removing slashed keys from the denominator keeps a quorum, and positions weigh as their keys.
  have quorumA : 2 * Models.stake (positionWeight one.cached)
      (positionsOf one.cached (refKeys one.cached)) ≤
      3 * Models.stake (positionWeight one.cached) (positionsOf one.cached one.voters) := by
    rw [stake_positionsOf uniqueA fun key member =>
        present_of_mem_recentRefKeys (refKeys_subset_recentRefKeys _ member),
      stake_positionsOf uniqueA (keys := one.voters) fun key member =>
        present_of_mem_keysAt member]
    exact (Nat.mul_le_mul_left 2 (Models.stake_mono (refKeys_subset_justificationKeys _))).trans
      (quorum_count _ genesis enoughA one withinOne possessedA.applied keysA)
  have quorumB : 2 * Models.stake (positionWeight two.cached)
      (positionsOf two.cached (refKeys two.cached)) ≤
      3 * Models.stake (positionWeight two.cached) (positionsOf two.cached two.voters) := by
    rw [stake_positionsOf uniqueB fun key member =>
        present_of_mem_recentRefKeys (refKeys_subset_recentRefKeys _ member),
      stake_positionsOf uniqueB (keys := two.voters) fun key member =>
        present_of_mem_keysAt member]
    exact (Nat.mul_le_mul_left 2 (Models.stake_mono (refKeys_subset_justificationKeys _))).trans
      (quorum_count _ genesis enoughB two withinTwo possessedB.applied keysB)
  -- A position that both calls count cast a vote for each link, and the two links conflict.
  have doubled : ∀ i ∈ positionsOf one.cached one.voters ∩ positionsOf two.cached two.voters,
      EvidenceAt shared left right i ∨ KeySplitAt shared left right i := by
    intro i member
    obtain ⟨inOne, inTwo⟩ := Finset.mem_inter.mp member
    obtain ⟨keyOne, dataOne, castOne, sourceOne, targetOne⟩ :=
      counted_position _ parameters genesis one uniqueA inOne
    obtain ⟨keyTwo, dataTwo, castTwo, sourceTwo, targetTwo⟩ :=
      counted_position _ parameters genesis two uniqueB inTwo
    rcases links with ⟨epoch, different⟩ | ⟨source, target⟩
    · have conflict : isSlashableAttestationData dataOne dataTwo = true := by
        apply isSlashableAttestationData_of_double
        · intro same
          exact different (targetOne.symm.trans ((congrArg AttestationData.target same).trans
            targetTwo))
        · rw [targetOne, targetTwo]
          exact epoch
      by_cases same : keyOne = keyTwo
      · subst same
        exact .inl (.inl ⟨keyOne, dataOne, dataTwo, .inl castOne, .inr castTwo, conflict⟩)
      · exact .inr ⟨keyOne, keyTwo, same, dataOne, dataTwo, .inl castOne, .inr castTwo, conflict⟩
    · have conflict : isSlashableAttestationData dataTwo dataOne = true := by
        apply isSlashableAttestationData_of_surround
        · simpa only [sourceOne, sourceTwo] using source
        · simpa only [targetOne, targetTwo] using target
      by_cases same : keyTwo = keyOne
      · subst same
        exact .inl (.inl ⟨keyTwo, dataTwo, dataOne, .inr castTwo, .inl castOne, conflict⟩)
      · exact .inr ⟨keyTwo, keyOne, same, dataTwo, dataOne, .inr castTwo, .inl castOne, conflict⟩
  -- A position slashed at the state of a call is slashed at a state of the tail of the call.
  have slashedA : ∀ i, SlashedAtPosition one.cached i → SlashedOnTail left i := by
    intro i slashed
    obtain ⟨pre, post, joined⟩ := call_before_on_tail shared left parameters low starts one lowerOne
    obtain ⟨_, _, _, _, validators, _⟩ := one.toEpochCall.selected_prefix
    refine ⟨one.before, pre, post, joined, ?_⟩
    unfold SlashedAtPosition at slashed ⊢
    rwa [← validators]
  have slashedB : ∀ i, SlashedAtPosition two.cached i → SlashedOnTail right i := by
    intro i slashed
    obtain ⟨pre, post, joined⟩ :=
      call_before_on_tail shared right parameters low starts two lowerTwo
    obtain ⟨_, _, _, _, validators, _⟩ := two.toEpochCall.selected_prefix
    refine ⟨two.before, pre, post, joined, ?_⟩
    unfold SlashedAtPosition at slashed ⊢
    rwa [← validators]
  let reference := positionsOf x.state (refKeys x.state)
  let bad := reference.filter fun i =>
    EvidenceAt shared left right i ∨ KeySplitAt shared left right i
  -- Include overlap outside the reference set; it contributes no reference weight.
  let accountable := bad ∪
    (positionsOf one.cached one.voters ∩ positionsOf two.cached two.voters)
  have same : reference ∩ accountable = bad := by
    ext i
    simp only [accountable, bad, Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨fresh, h | h⟩
      · exact h
      · exact ⟨fresh, doubled i (Finset.mem_inter.mpr h)⟩
    · intro h
      exact ⟨h.1, .inl h⟩
  -- A reference position outside the accountable ones is slashed at neither call.
  have lossA : (∑ i ∈ reference \ accountable, (positionWeight x.state i -
      Models.supported (positionsOf one.cached (recentRefKeys one.cached))
        (positionWeight one.cached) i)) ≤ positionLoss x ⟨one.before.fork, one.cached⟩ := by
    unfold positionLoss
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i member
      obtain ⟨fresh, absent⟩ := Finset.mem_sdiff.mp member
      refine Finset.mem_filter.mpr ⟨fresh, fun slashed => absent ?_⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨fresh, .inl (.inr (.inl (slashedA i slashed)))⟩)
    · intros
      exact Nat.zero_le _
  have lossB : (∑ i ∈ reference \ accountable, (positionWeight x.state i -
      Models.supported (positionsOf two.cached (recentRefKeys two.cached))
        (positionWeight two.cached) i)) ≤ positionLoss x ⟨two.before.fork, two.cached⟩ := by
    unfold positionLoss
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i member
      obtain ⟨fresh, absent⟩ := Finset.mem_sdiff.mp member
      refine Finset.mem_filter.mpr ⟨fresh, fun slashed => absent ?_⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨fresh, .inl (.inr (.inr (slashedB i slashed)))⟩)
    · intros
      exact Nat.zero_le _
  have bound := Models.stake_le_accountable_add_change reference
    (positionsOf one.cached (refKeys one.cached)) (positionsOf two.cached (refKeys two.cached))
    (positionsOf one.cached (recentRefKeys one.cached))
    (positionsOf two.cached (recentRefKeys two.cached))
    (positionsOf one.cached one.voters) (positionsOf two.cached two.voters)
    accountable (positionWeight x.state) (positionWeight one.cached) (positionWeight two.cached)
    (positionLoss x ⟨one.before.fork, one.cached⟩) (positionLoss x ⟨two.before.fork, two.cached⟩)
    (positionGain x ⟨one.before.fork, one.cached⟩) (positionGain x ⟨two.before.fork, two.cached⟩)
    (boundaryStake ⟨one.before.fork, one.cached⟩) (boundaryStake ⟨two.before.fork, two.cached⟩)
    (positionsOf_mono _ (refKeys_subset_recentRefKeys _))
    (positionsOf_mono _ (refKeys_subset_recentRefKeys _))
    (positionsOf_mono _ recentA) (positionsOf_mono _ recentB) quorumA quorumB
    Finset.subset_union_right lossA lossB (Nat.le_refl _) (Nat.le_refl _)
    (stake_boundary_positions (y := ⟨one.before.fork, one.cached⟩) uniqueA)
    (stake_boundary_positions (y := ⟨two.before.fork, two.cached⟩) uniqueB)
  rw [same] at bound
  -- The reference positions weigh as the reference keys, and the accountable ones as their keys.
  have whole : Models.stake (positionWeight x.state) reference =
      Models.stake (effectiveWeight x.state) (refKeys x.state) :=
    stake_positionsOf uniqueX fun key member =>
      present_of_mem_recentRefKeys (refKeys_subset_recentRefKeys _ member)
  have part : Models.stake (positionWeight x.state) bad ≤
      Models.stake (effectiveWeight x.state) (evidenceKeys shared left right) +
        Models.stake (effectiveWeight x.state) (keySplitKeys shared left right) := by
    have inside : bad ⊆ positionsOf x.state
        (evidenceKeys shared left right ∪ keySplitKeys shared left right) := by
      intro i member
      obtain ⟨fresh, found⟩ := Finset.mem_filter.mp member
      obtain ⟨v, read, voter⟩ := mem_positionsOf.mp fresh
      refine mem_positionsOf.mpr ⟨v, read, ?_⟩
      rcases found with evidence | split
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨voter, i, v, read, rfl, evidence⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨voter, i, v, read, rfl, split⟩)
    have present : ∀ key ∈ evidenceKeys shared left right ∪ keySplitKeys shared left right,
        ∃ v ∈ x.state.validators.data.toList, v.pubkey = key := by
      intro key member
      apply present_of_mem_recentRefKeys (refKeys_subset_recentRefKeys _ ?_)
      rcases Finset.mem_union.mp member with evidence | split
      · exact (Finset.mem_filter.mp evidence).1
      · exact (Finset.mem_filter.mp split).1
    exact ((Models.stake_mono inside).trans (stake_positionsOf uniqueX present).le).trans
      (Models.stake_union_le _ _)
  rw [whole] at bound
  unfold positionDrift
  omega

/-- The headers of a run up to the first slot of epoch zero are none. -/
private theorem checkpointPath_genesis {g a : ForkedBeaconState preset}
    (run : Run config checks g a) : run.checkpointPath 0 = [] := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    unfold Run.checkpointPath Run.headers
    rw [List.filter_append, show pre.headers.filter
      (fun h => decide (h.slot.toNat ≤ (0 : Epoch).toNat * preset.SLOTS_PER_EPOCH.toNat)) = []
        from ih]
    cases step with
    | slot ok => rfl
    | block engine signed due ok =>
      -- A block comes after the slot of the latest header, so its slot is not zero.
      have positive : 0 < signed.message.slot.toNat := by
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        have later := UInt64.lt_iff_toNat_lt.mp
          (processBlock_parentRoot blockRun.processedOk).2.1
        omega
      simp only [Step.headers, blockHeader]
      cases root : (Serialization.Ssz.SszType.hashTreeRoot signed.message.body).toOption <;>
        simp [Option.toList]
      omega

/-- A finalized field of the left run conflicts with a field of the right run at its epoch or later.

Then two quorum calls between the two epochs have conflicting links.

Otherwise the hashes of the runs show evidence. -/
private theorem conflicting_fields_links {g a b : ForkedBeaconState preset}
    (left : Run config checks g a) (right : Run config checks g b)
    (parameters : Parameters preset) (genesis : Genesis config checks g) (j : Checkpoint)
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint ∨
      j = b.state.finalizedCheckpoint)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    (conflict : Conflict left right a.state.finalizedCheckpoint j) :
    (∃ (one : QuorumCall left) (two : QuorumCall right),
      a.state.finalizedCheckpoint.epoch.toNat ≤ one.target.epoch.toNat ∧
      one.target.epoch.toNat ≤ j.epoch.toNat ∧
      a.state.finalizedCheckpoint.epoch.toNat ≤ two.target.epoch.toNat ∧
      two.target.epoch.toNat ≤ j.epoch.toNat ∧
      LinksConflict one.source one.target two.source two.target) ∨
      HashEvidence (left.hashObjects ++ right.hashObjects) := by
  classical
  let f := a.state.finalizedCheckpoint
  have orderedNat := UInt64.le_iff_toNat_le.mp ordered
  have paths : left.checkpointPath f.epoch ≠ right.checkpointPath f.epoch := by
    simpa only [Conflict, UInt64.min_def, ite_eq_left ordered] using conflict
  have positive : 0 < f.epoch.toNat := by
    by_contra zero
    have epochZero : f.epoch = 0 := UInt64.toNat_inj.mp (by change f.epoch.toNat = 0; omega)
    exact paths (by rw [epochZero, checkpointPath_genesis left, checkpointPath_genesis right])
  have notGenesis : f ≠ ⟨GENESIS_EPOCH, Vector.replicate 32 0⟩ := by
    intro equal
    have zero : f.epoch.toNat = 0 := by rw [equal]; rfl
    omega
  obtain ⟨crossing, below, above, upper⟩ :=
    view_field_crossing right genesis .realized j field f.epoch.toNat positive orderedNat
  obtain ⟨crossing, rfl⟩ := crossing.eq_inl_of_realized
  change crossing.source.epoch.toNat < f.epoch.toNat at below
  change f.epoch.toNat ≤ crossing.target.epoch.toNat at above
  change crossing.target.epoch.toNat ≤ j.epoch.toNat at upper
  -- Equal targets bind the selected paths at every earlier checkpoint boundary.
  have pair (one : QuorumCall left) (epoch : one.target.epoch = crossing.target.epoch)
      (lower : f.epoch.toNat ≤ one.target.epoch.toNat) :
      (∃ (one : QuorumCall left) (two : QuorumCall right),
        f.epoch.toNat ≤ one.target.epoch.toNat ∧ one.target.epoch.toNat ≤ j.epoch.toNat ∧
        f.epoch.toNat ≤ two.target.epoch.toNat ∧ two.target.epoch.toNat ≤ j.epoch.toNat ∧
        LinksConflict one.source one.target two.source two.target) ∨
        HashEvidence (left.hashObjects ++ right.hashObjects) := by
    by_cases same : one.target = crossing.target
    · rcases call_target_binding left right parameters genesis one crossing same with
        bound | hash
      · have earlier : f.epoch ≤ one.target.epoch := UInt64.le_iff_toNat_le.mpr lower
        apply False.elim
        apply paths
        rw [left.checkpointPath_restrict f.epoch one.target.epoch earlier,
          right.checkpointPath_restrict f.epoch crossing.target.epoch (epoch ▸ earlier), bound]
      · exact .inr hash
    · exact .inl ⟨one, crossing, lower, by rw [epoch]; exact upper, above, upper,
        .inl ⟨epoch, same⟩⟩
  obtain initial | ⟨outgoing, source, distance, ⟨incoming, incomingTarget⟩, middle⟩ :=
    view_finalized_quorums left genesis .realized
  · exact False.elim (notGenesis initial)
  obtain ⟨outgoing, rfl⟩ := outgoing.eq_inl_of_realized
  obtain ⟨incoming, rfl⟩ := incoming.eq_inl_of_realized
  change outgoing.source = f at source
  change outgoing.target.epoch.toNat = f.epoch.toNat + 1 ∨
    outgoing.target.epoch.toNat = f.epoch.toNat + 2 at distance
  change incoming.target = f at incomingTarget
  change outgoing.target.epoch.toNat = f.epoch.toNat + 2 →
    ∃ between : ViewQuorum left .realized, between.target.epoch.toNat = f.epoch.toNat + 1
    at middle
  by_cases atFinal : crossing.target.epoch = f.epoch
  · exact pair incoming (by rw [incomingTarget, atFinal]) (by rw [incomingTarget])
  have aboveStrict : f.epoch.toNat < crossing.target.epoch.toNat := by
    have different : crossing.target.epoch.toNat ≠ f.epoch.toNat :=
      fun equal => atFinal (UInt64.toNat_inj.mp equal)
    omega
  by_cases beyond : outgoing.target.epoch.toNat < crossing.target.epoch.toNat
  · -- The link of the right run surrounds the outgoing link of the finalized checkpoint.
    refine .inl ⟨outgoing, crossing, ?_, ?_, above, upper, .inr ⟨?_, ?_⟩⟩
    · change f.epoch.toNat ≤ outgoing.target.epoch.toNat
      rcases distance with one | two <;> omega
    · omega
    · rw [source]
      exact UInt64.lt_iff_toNat_lt.mpr below
    · exact UInt64.lt_iff_toNat_lt.mpr beyond
  by_cases sameEpoch : outgoing.target.epoch = crossing.target.epoch
  · exact pair outgoing sameEpoch (by rw [sameEpoch]; exact above)
  have gap : outgoing.target.epoch.toNat = f.epoch.toNat + 2 := by
    rcases distance with one | two
    · have same : outgoing.target.epoch = crossing.target.epoch :=
        UInt64.toNat_inj.mp (by omega)
      exact False.elim (sameEpoch same)
    · exact two
  have middleEpoch : crossing.target.epoch.toNat = f.epoch.toNat + 1 := by
    have different : outgoing.target.epoch.toNat ≠ crossing.target.epoch.toNat :=
      fun equal => sameEpoch (UInt64.toNat_inj.mp equal)
    omega
  -- A two-epoch outgoing link needs the middle quorum when the crossing stops before its target.
  obtain ⟨between, betweenEpoch⟩ := middle gap
  obtain ⟨between, rfl⟩ := between.eq_inl_of_realized
  change between.target.epoch.toNat = f.epoch.toNat + 1 at betweenEpoch
  exact pair between (UInt64.toNat_inj.mp (by rw [betweenEpoch]; omega))
    (by rw [betweenEpoch]; omega)

/-- A collision among the legacy keys of the shared prefix is one among those of a whole run. -/
private theorem collision_append {g x a : ForkedBeaconState preset}
    {shared : Run config checks g x} (tail : Run config checks x a)
    (collision : LegacyKeyCollision shared.legacyKeys) :
    LegacyKeyCollision (shared.append tail).legacyKeys := by
  rw [Run.legacyKeys_append]
  exact collision.mono (List.subset_append_left _ _)

/-! ## The stake form at every fork -/

/-- A finalized field of the left run conflicts with a field of the right run at its epoch or later.

Then the stake form holds up to one epoch past the epoch of that field, at every fork.

Otherwise the hashes of the runs show evidence, or two keys of a run derive one legacy key.

The registrations of each run are held by their owners. -/
theorem keySplitStake_of_conflict {g x a b : ForkedBeaconState preset}
    -- The runs start at one genesis built from deposits, and the preset meets the parameters.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (j : Checkpoint)
    -- The registrations of each run are held by their owners.
    (possessedA : (shared.append left).RegistrationsPossessed)
    (possessedB : (shared.append right).RegistrationsPossessed)
    -- Each run's FFG voter stake exceeds 1.5 increments at epoch calls after epoch 1.
    --
    -- This holds through epoch `j.epoch + 1`.
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    -- The field of the right run is justified or finalized.
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint ∨
      j = b.state.finalizedCheckpoint)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint j) :
    KeySplitStake shared left right j.epoch.toNat ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      LegacyKeyCollision (shared.append left).legacyKeys ∨
      LegacyKeyCollision (shared.append right).legacyKeys := by
  by_cases collisionA : LegacyKeyCollision (shared.append left).legacyKeys
  · exact .inr (.inr (.inl collisionA))
  by_cases collisionB : LegacyKeyCollision (shared.append right).legacyKeys
  · exact .inr (.inr (.inr collisionB))
  have starts := conflict_starts shared left right _ j ordered conflict
  rcases conflicting_fields_links (shared.append left) (shared.append right) parameters genesis j
      field ordered conflict with
    ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, links⟩ | hashes
  · have bound := call_pair_bound shared left right parameters genesis starts enoughA enoughB
      one two lowerOne lowerTwo upperOne upperTwo links possessedA possessedB collisionA
      collisionB
    have first := call_positionDrift_le shared left parameters _ _ starts one lowerOne upperOne
    have second := call_positionDrift_le shared right parameters _ _ starts two lowerTwo upperTwo
    exact .inl (by unfold KeySplitStake; omega)
  · exact .inr (.inl hashes)

/-- Two justified fields of the runs at one epoch are equal, or the stake form holds, at every fork.

Otherwise two keys of a run derive one legacy key at its upgrade to PQ.

The registrations of each run are held by their owners. -/
theorem keySplitStake_of_justified_ne {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (parameters : Parameters preset)
    (genesis : Genesis config checks g) (j k : Checkpoint)
    -- The registrations of each run are held by their owners.
    (possessedA : (shared.append left).RegistrationsPossessed)
    (possessedB : (shared.append right).RegistrationsPossessed)
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    (fieldA : j = a.state.previousJustifiedCheckpoint ∨ j = a.state.currentJustifiedCheckpoint)
    (fieldB : k = b.state.previousJustifiedCheckpoint ∨ k = b.state.currentJustifiedCheckpoint)
    (epoch : j.epoch = k.epoch)
    -- `x` is no later than the first slot of that epoch.
    (starts : x.state.slot.toNat ≤ j.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    j = k ∨ KeySplitStake shared left right j.epoch.toNat ∨
      LegacyKeyCollision (shared.append left).legacyKeys ∨
      LegacyKeyCollision (shared.append right).legacyKeys := by
  by_cases same : j = k
  · exact .inl same
  by_cases collisionA : LegacyKeyCollision (shared.append left).legacyKeys
  · exact .inr (.inr (.inl collisionA))
  by_cases collisionB : LegacyKeyCollision (shared.append right).legacyKeys
  · exact .inr (.inr (.inr collisionB))
  -- A quorum cannot target genesis, because its current epoch is at least two.
  have positive {z : ForkedBeaconState preset} {run : Run config checks g z}
      (quorum : QuorumCall run) : 0 < quorum.target.epoch.toNat := by
    have one := toNat_genesisEpoch_add_one
    have later := UInt64.lt_iff_toNat_lt.mp quorum.later
    rw [one] at later
    rw [quorum.targetEpoch]
    cases quorum.current <;> simp only [Bool.false_eq_true, ↓reduceIte,
      getPreviousEpoch_toNat] <;> omega
  rcases view_justified_fields (shared.append left) genesis .realized j fieldA with
    initialA | ⟨one, targetA⟩ <;>
  rcases view_justified_fields (shared.append right) genesis .realized k fieldB with
    initialB | ⟨two, targetB⟩
  · exact .inl (initialA.trans initialB.symm)
  · obtain ⟨two, rfl⟩ := two.eq_inl_of_realized
    change two.target = k at targetB
    have zero : j.epoch.toNat = 0 := by rw [initialA]; rfl
    have pos := positive two
    rw [targetB, ← epoch] at pos
    omega
  · obtain ⟨one, rfl⟩ := one.eq_inl_of_realized
    change one.target = j at targetA
    have zero : k.epoch.toNat = 0 := by rw [initialB]; rfl
    have pos := positive one
    rw [targetA, epoch] at pos
    omega
  obtain ⟨one, rfl⟩ := one.eq_inl_of_realized
  obtain ⟨two, rfl⟩ := two.eq_inl_of_realized
  change one.target = j at targetA
  change two.target = k at targetB
  have withinA : one.target.epoch.toNat = j.epoch.toNat := by rw [targetA]
  have withinB : two.target.epoch.toNat = j.epoch.toNat := by rw [targetB, epoch]
  have links : LinksConflict one.source one.target two.source two.target :=
    .inl ⟨by rw [targetA, targetB]; exact epoch, by rw [targetA, targetB]; exact same⟩
  have bound := call_pair_bound shared left right parameters genesis starts enoughA enoughB
    one two withinA.ge withinB.ge withinA.le withinB.le links possessedA possessedB collisionA
      collisionB
  have first := call_positionDrift_le shared left parameters _ _ starts one withinA.ge withinA.le
  have second := call_positionDrift_le shared right parameters _ _ starts two withinB.ge
    withinB.le
  exact .inr (.inl (by unfold KeySplitStake; omega))

/-! ## Companions of the six theorems that take the upgrade in the shared prefix -/

/-- Direct accountable safety, with no hypothesis on where the upgrade to PQ lies.

When the branches split before PQ, the stake form holds in place of the bound by key.

The registrations of each run are held by their owners. -/
theorem accountable_safety_or_keySplit {g x a b : ForkedBeaconState preset}
    -- The hypotheses are those of direct accountable safety, less the one on the PQ upgrade.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The registrations of each run are held by their owners.
    (possessedA : (shared.append left).RegistrationsPossessed)
    (possessedB : (shared.append right).RegistrationsPossessed)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    AccountableOrHashEvidence shared left right b.state.finalizedCheckpoint.epoch.toNat ∨
      -- Otherwise two keys of a run derive one legacy key at its upgrade to PQ.
      (LegacyKeyCollision (shared.append left).legacyKeys ∨
        LegacyKeyCollision (shared.append right).legacyKeys) ∨
      -- Or the stake form holds: evidence under one key and votes under two keys reach the bound.
      KeySplitStake shared left right b.state.finalizedCheckpoint.epoch.toNat := by
  by_cases upgraded : .izar ≤ a.fork ∨ .izar ≤ b.fork → PqInSharedPrefix x
  · rcases accountable_safety shared left right parameters genesis upgraded
      possessedA.of_append enoughA enoughB
      ordered conflict with result | collision
    · exact .inl result
    · exact .inr (.inl (.inl (collision_append left collision)))
  · -- The branches split before PQ, so the stake form holds at their own upgrades.
    rcases keySplitStake_of_conflict shared left right parameters genesis _ possessedA possessedB
      enoughA enoughB
      (.inr (.inr rfl)) ordered conflict with split | hashes | collision | collision
    · exact .inr (.inr split)
    · exact .inl (.inr hashes)
    · exact .inr (.inl (.inl collision))
    · exact .inr (.inl (.inr collision))

/-- The one-third form, with no hypothesis on where the upgrade to PQ lies.

When the branches split before PQ, the stake form holds, with its drift by position.

The registrations of each run are held by their owners. -/
theorem accountable_safety_third_or_keySplit {g x a b : ForkedBeaconState preset}
    -- The hypotheses are those of the one-third form, less the one on the PQ upgrade.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The registrations of each run are held by their owners.
    (possessedA : (shared.append left).RegistrationsPossessed)
    (possessedB : (shared.append right).RegistrationsPossessed)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    (stableA : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u a), pre.append post = left →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u)
    (stableB : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u b), pre.append post = right →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u) :
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      (LegacyKeyCollision (shared.append left).legacyKeys ∨
        LegacyKeyCollision (shared.append right).legacyKeys) ∨
      KeySplitStake shared left right b.state.finalizedCheckpoint.epoch.toNat := by
  by_cases upgraded : .izar ≤ a.fork ∨ .izar ≤ b.fork → PqInSharedPrefix x
  · rcases accountable_safety_third shared left right parameters genesis upgraded
      possessedA.of_append enoughA enoughB
      ordered conflict stableA stableB with bound | hashes | collision
    · exact .inl bound
    · exact .inr (.inl hashes)
    · exact .inr (.inr (.inl (.inl (collision_append left collision))))
  · -- The branches split before PQ, so the stake form holds at their own upgrades.
    rcases keySplitStake_of_conflict shared left right parameters genesis _ possessedA possessedB
      enoughA enoughB
      (.inr (.inr rfl)) ordered conflict with split | hashes | collision | collision
    · exact .inr (.inr (.inr split))
    · exact .inr (.inl hashes)
    · exact .inr (.inr (.inl (.inl collision)))
    · exact .inr (.inr (.inl (.inr collision)))

/-- The signed form, with no hypothesis on where the upgrade to PQ lies.

When the branches split before PQ, the stake form holds, for votes that the runs accepted.

The registrations of each run are held by their owners. -/
theorem accountable_safety_signed_or_keySplit {g x a b : ForkedBeaconState preset}
    -- The hypotheses are those of the signed form, less the one on the PQ upgrade.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The registrations of each run are held by their owners.
    (possessedA : (shared.append left).RegistrationsPossessed)
    (possessedB : (shared.append right).RegistrationsPossessed)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (xmss : XmssVoteSoundOn checks
      (xmssVoteCalls (shared.append left) ∪ xmssVoteCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    (pqHeaders : XmssVoteSoundOn checks
      (xmssHeaderCalls (shared.append left) ∪ xmssHeaderCalls (shared.append right)) signed) :
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state)
          (signedConflictKeys config g.state.genesisValidatorsRoot signed x) +
        2 * max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      SigningEvidence (shared.append left) (shared.append right) ∨
      (LegacyKeyCollision (shared.append left).legacyKeys ∨
        LegacyKeyCollision (shared.append right).legacyKeys) ∨
      KeySplitStake shared left right b.state.finalizedCheckpoint.epoch.toNat := by
  by_cases upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x
  · rcases accountable_safety_signed shared left right parameters genesis upgraded
      possessedA.of_append enoughA
      enoughB ordered conflict aggregate xmss single pqHeaders with
      bound | hashes | signing | collision
    · exact .inl bound
    · exact .inr (.inl hashes)
    · exact .inr (.inr (.inl signing))
    · exact .inr (.inr (.inr (.inl (.inl (collision_append left collision)))))
  · -- The branches split before PQ, so the stake form holds at their own upgrades.
    rcases keySplitStake_of_conflict shared left right parameters genesis _ possessedA possessedB
      enoughA enoughB
      (.inr (.inr rfl)) ordered conflict with split | hashes | collision | collision
    · exact .inr (.inr (.inr (.inr split)))
    · exact .inr (.inl hashes)
    · exact .inr (.inr (.inr (.inl (.inl collision))))
    · exact .inr (.inr (.inr (.inl (.inr collision))))

/-- The signed one-third form, with no hypothesis on where the upgrade to PQ lies.

When the branches split before PQ, the stake form holds, with its drift by position.

The registrations of each run are held by their owners. -/
theorem accountable_safety_signed_third_or_keySplit {g x a b : ForkedBeaconState preset}
    -- The hypotheses are those of the signed one-third form, less the one on the PQ upgrade.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    -- The registrations of each run are held by their owners.
    (possessedA : (shared.append left).RegistrationsPossessed)
    (possessedB : (shared.append right).RegistrationsPossessed)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {signed : BLSPubkey → ByteArray → Prop}
    (aggregate : checks.AggregateSoundOn
      (· ∈ aggregateCalls (shared.append left) ∪ aggregateCalls (shared.append right)) signed)
    (xmss : XmssVoteSoundOn checks
      (xmssVoteCalls (shared.append left) ∪ xmssVoteCalls (shared.append right)) signed)
    (single : checks.VerifySoundOn
      (· ∈ verifyCalls (shared.append left) ∪ verifyCalls (shared.append right)) signed)
    (pqHeaders : XmssVoteSoundOn checks
      (xmssHeaderCalls (shared.append left) ∪ xmssHeaderCalls (shared.append right)) signed)
    (stableA : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u a), pre.append post = left →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u)
    (stableB : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u b), pre.append post = right →
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          StableKeys x u) :
    Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state)
          (signedConflictKeys config g.state.genesisValidatorsRoot signed x) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
      SigningEvidence (shared.append left) (shared.append right) ∨
      (LegacyKeyCollision (shared.append left).legacyKeys ∨
        LegacyKeyCollision (shared.append right).legacyKeys) ∨
      KeySplitStake shared left right b.state.finalizedCheckpoint.epoch.toNat := by
  by_cases upgraded : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x
  · rcases accountable_safety_signed_third shared left right parameters genesis upgraded
      possessedA.of_append enoughA
      enoughB ordered conflict aggregate xmss single pqHeaders stableA stableB with
      bound | hashes | signing | collision
    · exact .inl bound
    · exact .inr (.inl hashes)
    · exact .inr (.inr (.inl signing))
    · exact .inr (.inr (.inr (.inl (.inl (collision_append left collision)))))
  · -- The branches split before PQ, so the stake form holds at their own upgrades.
    rcases keySplitStake_of_conflict shared left right parameters genesis _ possessedA possessedB
      enoughA enoughB
      (.inr (.inr rfl)) ordered conflict with split | hashes | collision | collision
    · exact .inr (.inr (.inr (.inr split)))
    · exact .inr (.inl hashes)
    · exact .inr (.inr (.inr (.inl (.inl collision))))
    · exact .inr (.inr (.inr (.inl (.inr collision))))

/-- A finalized field against a justified field, with no hypothesis on the upgrade to PQ.

When the branches split before PQ, the stake form holds in place of the bound by key.

The registrations of each run are held by their owners. -/
theorem accountable_safety_justified_or_keySplit {g x a b : ForkedBeaconState preset}
    -- The hypotheses are those of the justified form, less the one on the PQ upgrade.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (j : Checkpoint)
    -- The registrations of each run are held by their owners.
    (possessedA : (shared.append left).RegistrationsPossessed)
    (possessedB : (shared.append right).RegistrationsPossessed)
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    (conflict : Conflict (shared.append left) (shared.append right) a.state.finalizedCheckpoint j) :
    AccountableOrHashEvidence shared left right j.epoch.toNat ∨
      (LegacyKeyCollision (shared.append left).legacyKeys ∨
        LegacyKeyCollision (shared.append right).legacyKeys) ∨
      KeySplitStake shared left right j.epoch.toNat := by
  by_cases upgraded : .izar ≤ a.fork ∨ .izar ≤ b.fork → PqInSharedPrefix x
  · rcases accountable_safety_justified shared left right parameters genesis upgraded
      possessedA.of_append j enoughA
      enoughB field ordered conflict with result | collision
    · exact .inl result
    · exact .inr (.inl (.inl (collision_append left collision)))
  · -- The branches split before PQ, so the stake form holds at their own upgrades.
    rcases keySplitStake_of_conflict shared left right parameters genesis j possessedA possessedB
      enoughA enoughB
      (field.imp_right Or.inl) ordered conflict with split | hashes | collision | collision
    · exact .inr (.inr split)
    · exact .inl (.inr hashes)
    · exact .inr (.inl (.inl collision))
    · exact .inr (.inl (.inr collision))

/-- Two justified fields at one epoch, with no hypothesis on where the upgrade to PQ lies.

They are equal, or the bound by key holds, or the stake form does.

The registrations of each run are held by their owners. -/
theorem accountable_justified_unique_or_keySplit {g x a b : ForkedBeaconState preset}
    -- The hypotheses are those of the uniqueness form, less the one on the PQ upgrade.
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (parameters : Parameters preset)
    (genesis : Genesis config checks g) (j k : Checkpoint)
    -- The registrations of each run are held by their owners.
    (possessedA : (shared.append left).RegistrationsPossessed)
    (possessedB : (shared.append right).RegistrationsPossessed)
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    (fieldA : j = a.state.previousJustifiedCheckpoint ∨ j = a.state.currentJustifiedCheckpoint)
    (fieldB : k = b.state.previousJustifiedCheckpoint ∨ k = b.state.currentJustifiedCheckpoint)
    (epoch : j.epoch = k.epoch)
    (starts : x.state.slot.toNat ≤ j.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    j = k ∨ AccountableOrHashEvidence shared left right j.epoch.toNat ∨
      (LegacyKeyCollision (shared.append left).legacyKeys ∨
        LegacyKeyCollision (shared.append right).legacyKeys) ∨
      KeySplitStake shared left right j.epoch.toNat := by
  by_cases upgraded : .izar ≤ a.fork ∨ .izar ≤ b.fork → PqInSharedPrefix x
  · rcases accountable_justified_unique shared left right parameters genesis upgraded
      possessedA.of_append j k enoughA
      enoughB fieldA fieldB epoch starts with same | result | collision
    · exact .inl same
    · exact .inr (.inl result)
    · exact .inr (.inr (.inl (.inl (collision_append left collision))))
  · -- The branches split before PQ, so the stake form holds at their own upgrades.
    rcases keySplitStake_of_justified_ne shared left right parameters genesis j k possessedA
      possessedB enoughA enoughB
      fieldA fieldB epoch starts with same | split | collision | collision
    · exact .inl same
    · exact .inr (.inr (.inr split))
    · exact .inr (.inr (.inl (.inl collision)))
    · exact .inr (.inr (.inl (.inr collision)))

end EthLib.Consensus.DirectSafety
