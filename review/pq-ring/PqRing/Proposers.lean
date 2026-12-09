import PqRing.Finality
import EthLib.Consensus.Proofs.Proposers

/-!
# Ring proposers are attesting candidates, so they share the candidates' key agreement

Ring lane R2, row "proposers are candidates" (#13 r588). The model `PqRing.Model` has no proposer
draw, so this file translates it from consensus-specs `pq-fast/gloas-min-ring` at fa80959a1,
`specs/_features/pq/beacon-chain.md`, `get_beacon_proposer_indices`.

- `getProposerCandidates`: the `indices` list, in registry order. A validator is in it when it is
  active at the epoch, registered, not slashed, and `has_finalized_registration`. As in the spec,
  the index conversion runs on the active positions only, before the membership test.
- `getBeaconProposerIndices` draws with the seed of `DOMAIN_BEACON_PROPOSER` through EthLib's
  `computeProposerIndices`.

The theorems:
- `mem_getProposerCandidates`: a proposer candidate is exactly a registered attesting candidate.
- `proposer_isAttestingCandidate`: every drawn proposer is one.
- `proposer_keys_agree`: two branches with PQ segments from one state `X`, each drawing at a state
  whose finalized epoch is at most `X`'s epoch, give a common proposer its registration in `X`.

Option (a) of #13 r586 applies as in `PqRing.Finality`: `X` is a PQ state, so the agreement starts
at the first finalized checkpoint at or after `PQ_FORK_EPOCH`. The Heze tail of `HezeKeyControl`
exposes proposers in the same way.

EthLib's own `pqProposerCandidates` (Proposers.lean:88–97 at pin-b002504) omits
`has_finalized_registration`, which the spec has had since orbit-v2 (f5eee2265 :1458–1459).
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset}

/-- The `indices` of `get_beacon_proposer_indices` (fa80959a1:1250–1267): the validators active
at `epoch`, registered, not slashed, and with a finalized registration, in registry order.

The spec tests activity first and converts the position to a `ValidatorIndex` only for an active
validator, before it tests membership. So the checked conversion runs on the active positions,
and fails only when one of them is `2^64` or more; the other tests read the validator again at the
converted index, which is its position. -/
def getProposerCandidates (s : RingState preset) (epoch : Epoch) :
    Except RingError (List ValidatorIndex) := do
  -- `registered = {registration.validator_index for registration in ...}`
  let registered := registeredIndices s
  -- `is_active_validator(validator, epoch)`
  let active := (s.beacon.validators.data.toList.zipIdx.filter fun (validator, _) =>
    isActiveValidator validator epoch).map (·.2)
  -- `ValidatorIndex(index)`
  let indices ← arith (active.mapM ofNatChecked)
  -- `ValidatorIndex(index) in registered and not validator.slashed and has_finalized_registration`
  return indices.filter fun index =>
    registered.contains index &&
      (match s.beacon.validators.data[index.toNat]? with
        | some validator => !validator.slashed
        | none => false) &&
      hasFinalizedRegistration s index

/-- `get_beacon_proposer_indices` [Modified in PQ] (fa80959a1). -/
def getBeaconProposerIndices (s : RingState preset) (epoch : Epoch) :
    Except RingError (Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat) := do
  let indices ← getProposerCandidates s epoch
  let seed ← accessor (getSeed s.beacon epoch DOMAIN_BEACON_PROPOSER)
  accessor (computeProposerIndices s.beacon epoch seed indices.toArray)

/-- **A proposer candidate is exactly a registered attesting candidate.** -/
theorem mem_getProposerCandidates {s : RingState preset} {epoch : Epoch}
    {candidates : List ValidatorIndex} (ok : getProposerCandidates s epoch = .ok candidates)
    (i : ValidatorIndex) :
    i ∈ candidates ↔ i ∈ registeredIndices s ∧ isAttestingCandidate s i epoch := by
  unfold getProposerCandidates at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · rcases ok with ⟨⟩
  next indices converted =>
  rcases ok with ⟨⟩
  unfold arith at converted
  rw [mapError_ok_iff] at converted
  obtain ⟨small, rfl⟩ := mapM_ofNatChecked_eq_ok_iff.mp converted
  rw [List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨n, listed, rfl⟩, tests⟩
    have back : n.toUInt64.toNat = n := UInt64.toNat_ofNat_of_lt' (small n listed)
    obtain ⟨⟨validator, position⟩, zipped, named⟩ := List.mem_map.mp listed
    obtain ⟨zipped, active⟩ := List.mem_filter.mp zipped
    dsimp only at named active
    subst named
    have found := List.mem_zipIdx_iff_getElem?.mp zipped
    simp only [Array.getElem?_toList] at found
    simp only [Bool.and_eq_true] at tests
    obtain ⟨⟨registered, unslashed⟩, finalized⟩ := tests
    rw [back, found] at unslashed
    refine ⟨List.contains_iff_mem.mp registered, ?_⟩
    unfold isAttestingCandidate
    rw [back, found]
    simp only [Bool.not_eq_true'] at unslashed
    simp [active, unslashed, finalized]
  · rintro ⟨registered, candidate⟩
    unfold isAttestingCandidate at candidate
    split at candidate
    · next validator found =>
      split at candidate
      · exact absurd candidate (by simp)
      · next pass =>
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true] at pass
        refine ⟨⟨i.toNat, List.mem_map.mpr ⟨(validator, i.toNat), List.mem_filter.mpr
          ⟨List.mem_zipIdx_iff_getElem?.mpr (by simpa using found), by simpa using pass.1⟩, rfl⟩,
          by simp⟩, ?_⟩
        simp [found, pass.2, registered, candidate]
    · exact absurd candidate (by simp)

/-- **Every drawn proposer is a registered attesting candidate** at the epoch of the draw. -/
theorem proposer_isAttestingCandidate {s : RingState preset} {epoch : Epoch}
    {proposers : Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat}
    (ok : getBeaconProposerIndices s epoch = .ok proposers) {p : ValidatorIndex}
    (member : p ∈ proposers.toList) :
    p ∈ registeredIndices s ∧ isAttestingCandidate s p epoch := by
  unfold getBeaconProposerIndices at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · rcases ok with ⟨⟩
  next candidates candidatesOk =>
  split at ok
  · rcases ok with ⟨⟩
  next seed _ =>
  unfold accessor at ok
  rw [mapError_ok_iff] at ok
  have drawn := mem_of_computeProposerIndices ok p member
  exact (mem_getProposerCandidates candidatesOk p).mp (List.mem_toArray.mp drawn)

/-- **Proposers share the key agreement.** Two branches whose PQ segments both run from `X`,
drawing at states whose finalized epochs are at most the epoch of `X`, give a proposer drawn on
both one registration: its data in `X`. -/
theorem proposer_keys_agree {x : BeaconState preset .pq} {s₁ s₂ : RingState preset}
    {e₁ e₂ : Epoch} {ps₁ ps₂ : Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat}
    {p : ValidatorIndex}
    (branch₁ : RegChain x s₁.beacon) (branch₂ : RegChain x s₂.beacon)
    (checkpoint₁ : s₁.beacon.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch x).toNat)
    (checkpoint₂ : s₂.beacon.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch x).toNat)
    (draw₁ : getBeaconProposerIndices s₁ e₁ = .ok ps₁) (member₁ : p ∈ ps₁.toList)
    (draw₂ : getBeaconProposerIndices s₂ e₂ = .ok ps₂) (member₂ : p ∈ ps₂.toList) :
    keyOf s₁.beacon p = keyOf s₂.beacon p ∧ keyOf s₁.beacon p = keyOf x p ∧
      (keyOf x p).isSome := by
  obtain ⟨registered₁, candidate₁⟩ := proposer_isAttestingCandidate draw₁ member₁
  obtain ⟨registered₂, candidate₂⟩ := proposer_isAttestingCandidate draw₂ member₂
  exact keys_agree branch₁ branch₂ checkpoint₁ checkpoint₂ registered₁ candidate₁ registered₂
    candidate₂

#print axioms mem_getProposerCandidates
#print axioms proposer_isAttestingCandidate
#print axioms proposer_keys_agree

end EthLib.Consensus.Ring
