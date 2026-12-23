module

public import EthLib.Consensus.Proofs.Gossip.Operations
public import EthLib.Consensus.Proofs.Transition.AttesterSlashingEpoch

/-!
# Proofs: the checks of an attester slashing, cheapest first

The topic checks the validity of the first attestation before cheaper checks.

This module moves the cheaper checks, and the shape of the indices, before both validity checks.

The order then gives the same outcome: accept, ignore or reject.
-/

@[expose] public section

namespace EthLib.Networking.Gossip.ValidationResult

/-- An outcome without its reason: accept, ignore or reject. -/
def withoutReason : ValidationResult → ValidationResult
  | .accept => .accept
  | .ignore _ => .ignore ""
  | .reject _ => .reject ""

end EthLib.Networking.Gossip.ValidationResult

namespace EthLib.Consensus

open Base Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {seen : Seen} {store : Store preset fork} {state : BeaconState preset fork}
  {slashing : AttesterSlashing preset fork} {currentTimeMs : UInt64}

/-- The checks of the shape of both attestations of a slashing, before the slashable validator.

From PQ they are the structure checks of the topic, the first attestation first.

Before PQ they are the shape of the indices alone, since only the validity check reads a signature.
-/
def attestationShapes (slashing : AttesterSlashing preset fork) : ValidationResult :=
  if pq : Fork.pq ≤ fork then
    (indexedAttestationStructure pq 1 slashing.attestation1).andThen fun _ =>
    indexedAttestationStructure pq 2 slashing.attestation2
  else
    (rejectUnless (indicesWellShaped slashing.attestation1)
      "invalid attesting indices in indexed attestation 1").andThen fun _ =>
    rejectUnless (indicesWellShaped slashing.attestation2)
      "invalid attesting indices in indexed attestation 2"

-- The cheaper checks are the range of the second attestation and the slashable validator.
--
-- Each validity check verifies a signature.
--
-- The theorem compares outcomes without their reasons, and an error stays the same error.
--
-- From PQ the topic checks the structure of both attestations before the slashable validator.
--
-- So the two orders are the same function there, reasons included.
/-- A reordering of the checks of an attester slashing on its topic, cheapest first.

It is a proof-side order, not the rule of the topic, and it keeps the first checks in place.

The very first one is that from PQ the clock has reached `IZAR_FORK_EPOCH`.

Then the ranges, the shape and the slashable validator run before the validity checks. -/
def validateAttesterSlashingCheapFirst (config : Config) (checks : SignatureChecks) (seen : Seen)
    (store : Store preset fork) (slashing : AttesterSlashing preset fork)
    (currentTimeMs : UInt64) : Except ForkChoiceError ValidationResult := do
  -- From PQ, IGNORE when `IZAR_FORK_EPOCH` is after the current epoch, by the clock.
  let early ← if .pq ≤ fork then store.isFutureEpoch config config.IZAR_FORK_EPOCH currentTimeMs
    else pure false
  (ignoreUnless (!early) "attester slashings are disabled").andThenM fun _ =>
  -- The validators that both attestations name.
  let slashable := slashableIndices slashing
  -- From PQ, REJECT when both attestations together carry more signatures than a block can.
  (rejectUnless (!decide (Fork.pq ≤ fork) || attesterSlashingSignaturesFit slashing)
    "too many attester slashing signatures").andThenM fun _ =>
  -- IGNORE unless one of them is not yet among the validators of valid attester slashings.
  (ignoreUnless (slashable.any (!seen.attesterSlashingIndices.contains ·))
    "all attester slashing indices already seen").andThenM fun _ =>
  -- REJECT unless the two data are slashable together: a double vote or a surround vote.
  (rejectUnless (isSlashableAttestationData slashing.attestation1.data
    slashing.attestation2.data) "attestation data is not slashable").andThenM fun _ => do
  -- The checks that follow read the state after the head, through PQ `get_head_state`.
  --
  -- At spec a5e2fd145 that function reads through the lazy checkpoint read.
  let state ← store.getHeadState config
  -- REJECT unless every index of each attestation names a validator of that state.
  (rejectUnless (indicesInRange state slashing.attestation1)
    "validator index out of range in indexed attestation 1").andThenM fun _ =>
  (rejectUnless (indicesInRange state slashing.attestation2)
    "validator index out of range in indexed attestation 2").andThenM fun _ =>
  -- REJECT unless the indices of each attestation have their shape.
  (attestationShapes slashing).andThenM fun _ =>
  -- REJECT unless one validator that both name is slashable at the current epoch.
  (rejectUnless (slashable.any (isSlashableIndex state))
    "no slashable validators in intersection").andThenM fun _ => do
  -- REJECT unless each attestation is valid in that state, its signature included.
  let valid1 ← (isValidIndexedAttestation config checks state slashing.attestation1).mapError
    .transition
  (rejectUnless valid1 "invalid indexed attestation 1").andThenM fun _ => do
  let valid2 ← (isValidIndexedAttestation config checks state slashing.attestation2).mapError
    .transition
  return rejectUnless valid2 "invalid indexed attestation 2"

/-- The range check holds exactly when each index names a validator of the state. -/
theorem indicesInRange_eq_true {attestation : IndexedAttestation preset fork} :
    indicesInRange state attestation = true ↔
      ∀ index ∈ attestation.attestingIndices.data.toList,
        index.toNat < state.validators.data.size := by
  simp only [indicesInRange, List.all_eq_true, decide_eq_true_eq]

/-- The outcome in the cheapest order is its chain of checks, in order.

This holds once the head state and the validity of both attestations are computed.

From PQ the clock must have reached `IZAR_FORK_EPOCH`. -/
theorem validateAttesterSlashingCheapFirst_eq {valid1 valid2 : Bool}
    (head : store.getHeadState config = .ok state)
    (enabled : Fork.pq ≤ fork →
      store.isFutureEpoch config config.IZAR_FORK_EPOCH currentTimeMs = .ok false)
    (attestation1 : isValidIndexedAttestation config checks state slashing.attestation1 =
      .ok valid1)
    (attestation2 : isValidIndexedAttestation config checks state slashing.attestation2 =
      .ok valid2) :
    validateAttesterSlashingCheapFirst config checks seen store slashing currentTimeMs =
      .ok ((rejectUnless (!decide (Fork.pq ≤ fork) || attesterSlashingSignaturesFit slashing)
          "too many attester slashing signatures").andThen fun _ =>
        (ignoreUnless ((slashableIndices slashing).any
          (!seen.attesterSlashingIndices.contains ·))
          "all attester slashing indices already seen").andThen fun _ =>
        (rejectUnless (isSlashableAttestationData slashing.attestation1.data
          slashing.attestation2.data) "attestation data is not slashable").andThen fun _ =>
        (rejectUnless (indicesInRange state slashing.attestation1)
          "validator index out of range in indexed attestation 1").andThen fun _ =>
        (rejectUnless (indicesInRange state slashing.attestation2)
          "validator index out of range in indexed attestation 2").andThen fun _ =>
        (attestationShapes slashing).andThen fun _ =>
        (rejectUnless ((slashableIndices slashing).any (isSlashableIndex state))
          "no slashable validators in intersection").andThen fun _ =>
        (rejectUnless valid1 "invalid indexed attestation 1").andThen fun _ =>
        rejectUnless valid2 "invalid indexed attestation 2") := by
  unfold validateAttesterSlashingCheapFirst
  -- The shape checks are the only checks whose outcome is not a boolean test.
  generalize attestationShapes slashing = shapes
  -- From PQ the clock is read first, and `enabled` says that it lets the slashing through.
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, enabled pq, ↓reduceIte, Bool.not_false, head, attestation1, attestation2, bind,
      Except.bind, pure, Except.pure, Except.mapError, ignoreUnless_andThenM, ignoreUnless_andThen,
      rejectUnless_andThenM, rejectUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]
    cases shapes <;> simp [ValidationResult.andThenM, ValidationResult.andThen, pure, Except.pure,
      apply_ite (Except.ok (ε := ForkChoiceError))]
  · simp only [pq, ↓reduceIte, Bool.not_false, head, attestation1, attestation2, bind,
      Except.bind, pure, Except.pure, Except.mapError, ignoreUnless_andThenM, ignoreUnless_andThen,
      rejectUnless_andThenM, rejectUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]
    cases shapes <;> simp [ValidationResult.andThenM, ValidationResult.andThen, pure, Except.pure,
      apply_ite (Except.ok (ε := ForkChoiceError))]

/-- From PQ the cheapest order is the order of the topic, so the two outcomes are equal.

The reasons are equal too: the topic checks the structure of both attestations itself. -/
theorem validateAttesterSlashingCheapFirst_eq_of_pq (pq : Fork.pq ≤ fork) :
    validateAttesterSlashingCheapFirst config checks seen store slashing currentTimeMs =
      validateAttesterSlashing config checks seen store slashing currentTimeMs := by
  unfold validateAttesterSlashingCheapFirst validateAttesterSlashing attestationShapes
  simp only [pq, ↓reduceDIte, ValidationResult.andThen_andThenM]

/-- The cheapest order gives the outcome of the topic, up to the reason, with the same errors.

It accepts, ignores and rejects the same attester slashings, at every fork. -/
theorem validateAttesterSlashingCheapFirst_withoutReason :
    (validateAttesterSlashingCheapFirst config checks seen store slashing currentTimeMs).map
        withoutReason =
      (validateAttesterSlashing config checks seen store slashing currentTimeMs).map
        withoutReason := by
  by_cases pq : Fork.pq ≤ fork
  · rw [validateAttesterSlashingCheapFirst_eq_of_pq pq]
  cases head : store.getHeadState config with
  | error e =>
    -- Both orders read the head state after the same two checks, so they fail alike.
    unfold validateAttesterSlashingCheapFirst validateAttesterSlashing
    simp only [pq, ↓reduceIte, head, bind, Except.bind, pure, Except.pure,
      ignoreUnless_andThenM, rejectUnless_andThenM]
    repeat' split
    all_goals rfl
  | ok state =>
    by_cases range1 : indicesInRange state slashing.attestation1 = true
    · -- An attestation whose indices name validators is checked without error.
      obtain ⟨valid1, attestation1⟩ := isValidIndexedAttestation_total (config := config)
        (checks := checks) (indicesInRange_eq_true.mp range1)
      by_cases range2 : indicesInRange state slashing.attestation2 = true
      · obtain ⟨valid2, attestation2⟩ := isValidIndexedAttestation_total (config := config)
          (checks := checks) (indicesInRange_eq_true.mp range2)
        -- Indices of the wrong shape make the validity check false.
        have shape1 : indicesWellShaped slashing.attestation1 = false → valid1 = false :=
          fun bad => Except.ok.inj (attestation1.symm.trans
            (isValidIndexedAttestation_of_indicesWellShaped_eq_false bad))
        have shape2 : indicesWellShaped slashing.attestation2 = false → valid2 = false :=
          fun bad => Except.ok.inj (attestation2.symm.trans
            (isValidIndexedAttestation_of_indicesWellShaped_eq_false bad))
        rw [validateAttesterSlashingCheapFirst_eq head (absurd · pq) attestation1 attestation2,
          validateAttesterSlashing_eq head (absurd · pq) attestation1 attestation2, range1, range2]
        simp only [attestationShapes, pq, ↓reduceDIte, decide_false, Bool.not_false,
          Bool.true_or]
        -- What is left is a chain of boolean checks, the same checks in both orders.
        generalize (slashableIndices slashing).any (!seen.attesterSlashingIndices.contains ·) =
          fresh
        generalize isSlashableAttestationData slashing.attestation1.data
          slashing.attestation2.data = data
        generalize (slashableIndices slashing).any (isSlashableIndex state) = slashable
        generalize indicesWellShaped slashing.attestation1 = well1 at shape1 ⊢
        generalize indicesWellShaped slashing.attestation2 = well2 at shape2 ⊢
        cases fresh <;> cases data <;> cases slashable <;> cases well1 <;> cases well2 <;>
          cases valid1 <;> cases valid2 <;> simp only [rejectUnless, ignoreUnless]
        all_goals first | rfl | exact absurd (shape1 rfl) (by decide) |
          exact absurd (shape2 rfl) (by decide)
      · -- The second range rejects, after a first validity check that cannot fail.
        unfold validateAttesterSlashingCheapFirst validateAttesterSlashing
        simp only [pq, ↓reduceIte, head, attestation1, range1, range2, bind, Except.bind,
          pure, Except.pure, Except.mapError, rejectUnless, Bool.false_eq_true, andThenM]
        repeat' split
        all_goals simp_all [withoutReason, Except.map]
    · -- The first range rejects in both orders.
      unfold validateAttesterSlashingCheapFirst validateAttesterSlashing
      simp only [pq, ↓reduceIte, head, range1, bind, Except.bind, pure, Except.pure,
        rejectUnless, Bool.false_eq_true, andThenM]
      repeat' split
      all_goals simp_all [withoutReason, Except.map]

/-- The cheapest order accepts exactly the attester slashings that the topic accepts. -/
theorem validateAttesterSlashingCheapFirst_eq_accept_iff :
    validateAttesterSlashingCheapFirst config checks seen store slashing currentTimeMs =
        .ok accept ↔
      validateAttesterSlashing config checks seen store slashing currentTimeMs = .ok accept := by
  have same := validateAttesterSlashingCheapFirst_withoutReason (config := config)
    (checks := checks) (seen := seen) (store := store) (slashing := slashing)
    (currentTimeMs := currentTimeMs)
  constructor
  · intro accepted
    rw [accepted] at same
    revert same
    cases validateAttesterSlashing config checks seen store slashing currentTimeMs with
    | error => intro same; cases same
    | ok result => cases result <;> intro same <;> first | rfl | cases same
  · intro accepted
    rw [accepted] at same
    revert same
    cases validateAttesterSlashingCheapFirst config checks seen store slashing currentTimeMs with
    | error => intro same; cases same
    | ok result => cases result <;> intro same <;> first | rfl | cases same

end EthLib.Consensus
