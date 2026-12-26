module

public import EthLib.Consensus.Gossip.Operations
public import EthLib.Networking.Proofs.Gossip.Validation

/-!
# Proofs: the outcomes of the operation topics

Each topic checks a message in a fixed order, so its outcome is a chain of checks.

Once the clock, the head state and each signature are computed, the outcome is that chain.

From the chain follows which messages each topic accepts, ignores and rejects.

A valid message records its key, and the same message is then ignored.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {seen : Seen} {store : Store preset fork} {currentTimeMs : UInt64}
  {state : BeaconState preset fork}

/-- A set of seen keys answers false for a key exactly when the key is not in it. -/
theorem seenKeys_contains_eq_false {keys : Std.TreeSet ValidatorIndex} {index : ValidatorIndex} :
    keys.contains index = false ↔ index ∉ keys := by
  rw [Std.TreeSet.mem_iff_contains, Bool.not_eq_true]

/-! ## Voluntary exits -/

section VoluntaryExit

variable {signed : SignedVoluntaryExit} {future : Bool} {validator : Validator}
  {eligible : Epoch} {pending : Gwei} {valid : Bool}

/-- An exit whose validator has a valid exit already is ignored. -/
theorem validateVoluntaryExit_of_seen
    (known : signed.message.validatorIndex ∈ seen.voluntaryExitIndices) :
    validateVoluntaryExit config checks seen store signed currentTimeMs =
      .ok (.ignore "already seen voluntary exit for this validator") := by
  simp [validateVoluntaryExit, seenKeys_contains_eq_false, known, pure, Except.pure]

/-- A valid exit records its validator, so the same exit is then ignored. -/
theorem validateVoluntaryExit_recordVoluntaryExit :
    validateVoluntaryExit config checks (seen.recordVoluntaryExit signed) store signed
        currentTimeMs =
      .ok (.ignore "already seen voluntary exit for this validator") :=
  validateVoluntaryExit_of_seen (by simp [Seen.recordVoluntaryExit])

/-- After the seen keys and the clock, an exit naming no validator of the head state is rejected. -/
theorem validateVoluntaryExit_of_missing
    -- The clock gives `future`: whether the epoch of the exit is in the future.
    (clock : store.isFutureEpoch config signed.message.epoch currentTimeMs = .ok future)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the exit names no validator of `state`.
    (missing : state.validators.data[signed.message.validatorIndex.toNat]? = none) :
    -- The outcome is the chain of checks below, in order.
    validateVoluntaryExit config checks seen store signed currentTimeMs =
      -- Ignore the exit if a valid exit of its validator was already seen.
      .ok ((ignoreUnless (!seen.voluntaryExitIndices.contains signed.message.validatorIndex)
          "already seen voluntary exit for this validator").andThen fun _ =>
        -- Ignore it if its epoch is in the future.
        (ignoreUnless (!future) "voluntary exit epoch is in the future").andThen fun _ =>
        -- Otherwise reject it, since its validator index is out of range.
        .reject "validator index out of range") := by
  unfold validateVoluntaryExit
  simp only [clock, head, missing, bind, Except.bind, pure, Except.pure,
    ignoreUnless_andThenM, ignoreUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, the outcome of an exit is its chain of checks, in order. -/
theorem validateVoluntaryExit_eq
    -- The clock gives `future`: whether the epoch of the exit is in the future.
    (clock : store.isFutureEpoch config signed.message.epoch currentTimeMs = .ok future)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the exit names `validator` in `state`.
    (found : state.validators.data[signed.message.validatorIndex.toNat]? = some validator)
    -- Its activation epoch plus the shard committee period is `eligible`, with no overflow.
    (sum : addChecked validator.activationEpoch config.SHARD_COMMITTEE_PERIOD = .ok eligible)
    -- The balance that the validator has queued to withdraw is `pending`.
    (owed : pendingBalanceToWithdraw state signed.message.validatorIndex = .ok pending)
    -- The check of the exit signature against the public key of `validator` gives `valid`.
    (signature : isValidVoluntaryExitSignature config checks state validator.pubkey signed =
      .ok valid) :
    -- The outcome is the chain of checks below, in order.
    validateVoluntaryExit config checks seen store signed currentTimeMs =
      -- Ignore the exit if a valid exit of its validator was already seen.
      .ok ((ignoreUnless (!seen.voluntaryExitIndices.contains signed.message.validatorIndex)
          "already seen voluntary exit for this validator").andThen fun _ =>
        -- Ignore it if its epoch is in the future.
        (ignoreUnless (!future) "voluntary exit epoch is in the future").andThen fun _ =>
        -- Ignore it unless the exit epoch of the validator is the far future epoch.
        (ignoreUnless (validator.exitEpoch == FAR_FUTURE_EPOCH)
          "validator has already initiated exit").andThen fun _ =>
        -- Reject it unless the validator is active at the current epoch of `state`.
        (rejectUnless (isActiveValidator validator (getCurrentEpoch state))
          "validator is not active").andThen fun _ =>
        -- Reject it unless `eligible` is at most that current epoch.
        (rejectUnless (decide (eligible ≤ getCurrentEpoch state))
          "validator has not been active long enough").andThen fun _ =>
        -- Ignore it unless `pending` is 0.
        (ignoreUnless (pending == 0) "validator has pending partial withdrawals").andThen fun _ =>
        -- Reject it unless the signature is valid.
        rejectUnless valid "invalid voluntary exit signature") := by
  unfold validateVoluntaryExit
  simp only [clock, head, found, sum, owed, signature, bind, Except.bind, pure, Except.pure,
    Except.mapError,
    ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError)), isActiveValidatorAtFork]

/-- Once its inputs are computed, an exit is ignored exactly in four cases. -/
theorem validateVoluntaryExit_ignored
    -- The clock gives `future`: whether the epoch of the exit is in the future.
    (clock : store.isFutureEpoch config signed.message.epoch currentTimeMs = .ok future)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the exit names `validator` in `state`.
    (found : state.validators.data[signed.message.validatorIndex.toNat]? = some validator)
    -- Its activation epoch plus the shard committee period is `eligible`, with no overflow.
    (sum : addChecked validator.activationEpoch config.SHARD_COMMITTEE_PERIOD = .ok eligible)
    -- The balance that the validator has queued to withdraw is `pending`.
    (owed : pendingBalanceToWithdraw state signed.message.validatorIndex = .ok pending)
    -- The check of the exit signature against the public key of `validator` gives `valid`.
    (signature : isValidVoluntaryExitSignature config checks state validator.pubkey signed =
      .ok valid) :
    -- The exit is ignored for some reason exactly when one of the cases below holds.
    (∃ reason, validateVoluntaryExit config checks seen store signed currentTimeMs =
        .ok (.ignore reason)) ↔
      -- A valid exit of its validator was already seen.
      signed.message.validatorIndex ∈ seen.voluntaryExitIndices ∨
        -- Or its epoch is in the future.
        future = true ∨
        -- Or the exit epoch of the validator is not the far future epoch.
        validator.exitEpoch ≠ FAR_FUTURE_EPOCH ∨
        -- Or the validator is active at the current epoch of `state`, and two more facts hold.
        (isActiveValidator validator (getCurrentEpoch state) = true ∧
          -- The first is that `eligible` is at most that current epoch.
          eligible ≤ getCurrentEpoch state ∧
          -- The second is that `pending` is not 0.
          pending ≠ 0) := by
  rw [validateVoluntaryExit_eq clock head found sum owed signature]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [seenKeys_contains_eq_false, UInt64.le_iff_toNat_le]
  all_goals omega

/-- Once its inputs are computed, an exit is valid exactly when every check passes. -/
theorem validateVoluntaryExit_eq_accept
    -- The clock gives `future`: whether the epoch of the exit is in the future.
    (clock : store.isFutureEpoch config signed.message.epoch currentTimeMs = .ok future)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the exit names `validator` in `state`.
    (found : state.validators.data[signed.message.validatorIndex.toNat]? = some validator)
    -- Its activation epoch plus the shard committee period is `eligible`, with no overflow.
    (sum : addChecked validator.activationEpoch config.SHARD_COMMITTEE_PERIOD = .ok eligible)
    -- The balance that the validator has queued to withdraw is `pending`.
    (owed : pendingBalanceToWithdraw state signed.message.validatorIndex = .ok pending)
    -- The check of the exit signature against the public key of `validator` gives `valid`.
    (signature : isValidVoluntaryExitSignature config checks state validator.pubkey signed =
      .ok valid) :
    -- The exit is accepted exactly when all the facts below hold.
    validateVoluntaryExit config checks seen store signed currentTimeMs = .ok accept ↔
      -- No valid exit of its validator was seen yet.
      signed.message.validatorIndex ∉ seen.voluntaryExitIndices ∧
        -- Its epoch is not in the future.
        future = false ∧
        -- The exit epoch of the validator is the far future epoch.
        validator.exitEpoch = FAR_FUTURE_EPOCH ∧
        -- The validator is active at the current epoch of `state`.
        isActiveValidator validator (getCurrentEpoch state) = true ∧
        -- The epoch `eligible` is at most that current epoch.
        eligible ≤ getCurrentEpoch state ∧
        -- The value `pending` is 0.
        pending = 0 ∧
        -- The signature is valid.
        valid = true := by
  rw [validateVoluntaryExit_eq clock head found sum owed signature]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [seenKeys_contains_eq_false, UInt64.le_iff_toNat_le]
  all_goals omega

end VoluntaryExit

/-! ## Proposer slashings -/

section ProposerSlashing

variable {slashing : ProposerSlashing fork} {proposer : Validator} {valid1 valid2 : Bool}

/-- A slashing of a proposer that has a valid slashing already is ignored. -/
theorem validateProposerSlashing_of_seen
    (known : slashing.signedHeader1.message.proposerIndex ∈ seen.proposerSlashingIndices) :
    validateProposerSlashing config checks seen store slashing =
      .ok (.ignore "already seen proposer slashing for this proposer") := by
  simp [validateProposerSlashing, seenKeys_contains_eq_false, known, pure, Except.pure]

/-- A valid proposer slashing records its proposer, so the same slashing is then ignored. -/
theorem validateProposerSlashing_recordProposerSlashing :
    validateProposerSlashing config checks (seen.recordProposerSlashing slashing) store slashing =
      .ok (.ignore "already seen proposer slashing for this proposer") :=
  validateProposerSlashing_of_seen (by simp [Seen.recordProposerSlashing])

/-- Once its inputs are computed, the outcome of a proposer slashing is its chain of checks. -/
theorem validateProposerSlashing_eq
    -- The state after the head is `state`.
    (head : store.getHeadState config = .ok state)
    -- The proposer index of the first header names `proposer` in `state`.
    (found : state.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the first header signature against the public key of `proposer` gives `valid1`.
    (signature1 : isValidHeaderSignature config checks state proposer.pubkey
      slashing.signedHeader1.message.proposerIndex slashing.signedHeader1 = .ok valid1)
    -- The check of the second header signature against that public key gives `valid2`.
    (signature2 : isValidHeaderSignature config checks state proposer.pubkey
      slashing.signedHeader1.message.proposerIndex slashing.signedHeader2 = .ok valid2) :
    -- The outcome is the chain of checks below, in order.
    validateProposerSlashing config checks seen store slashing =
      -- Ignore the slashing if a valid slashing of its proposer was already seen.
      .ok ((ignoreUnless (!seen.proposerSlashingIndices.contains
          slashing.signedHeader1.message.proposerIndex)
          "already seen proposer slashing for this proposer").andThen fun _ =>
        -- Reject it unless the two headers have the same slot.
        (rejectUnless (slashing.signedHeader1.message.slot == slashing.signedHeader2.message.slot)
          "header slots do not match").andThen fun _ =>
        -- Reject it unless the two headers have the same proposer index.
        (rejectUnless (slashing.signedHeader1.message.proposerIndex ==
          slashing.signedHeader2.message.proposerIndex)
          "header proposer indices do not match").andThen fun _ =>
        -- Reject it unless the two headers differ.
        (rejectUnless (slashing.signedHeader1.message != slashing.signedHeader2.message)
          "headers are not different").andThen fun _ =>
        -- Reject it unless the proposer is slashable at the current epoch of `state`.
        (rejectUnless (isSlashableValidator proposer (getCurrentEpoch state))
          "proposer is not slashable").andThen fun _ =>
        -- Reject it unless the first signature is valid.
        (rejectUnless valid1 "invalid proposer slashing signature").andThen fun _ =>
        -- Reject it unless the second signature is valid.
        rejectUnless valid2 "invalid proposer slashing signature") := by
  unfold validateProposerSlashing
  simp only [head, found, signature1, signature2, bind, Except.bind, pure, Except.pure,
    ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, a proposer slashing is valid exactly when every check passes. -/
theorem validateProposerSlashing_eq_accept
    -- The state after the head is `state`.
    (head : store.getHeadState config = .ok state)
    -- The proposer index of the first header names `proposer` in `state`.
    (found : state.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the first header signature against the public key of `proposer` gives `valid1`.
    (signature1 : isValidHeaderSignature config checks state proposer.pubkey
      slashing.signedHeader1.message.proposerIndex slashing.signedHeader1 = .ok valid1)
    -- The check of the second header signature against that public key gives `valid2`.
    (signature2 : isValidHeaderSignature config checks state proposer.pubkey
      slashing.signedHeader1.message.proposerIndex slashing.signedHeader2 = .ok valid2) :
    -- The slashing is accepted exactly when all the facts below hold.
    validateProposerSlashing config checks seen store slashing = .ok accept ↔
      -- No valid slashing of its proposer was seen yet.
      slashing.signedHeader1.message.proposerIndex ∉ seen.proposerSlashingIndices ∧
        -- The two headers have the same slot.
        slashing.signedHeader1.message.slot = slashing.signedHeader2.message.slot ∧
        -- The two headers have the same proposer index.
        slashing.signedHeader1.message.proposerIndex =
          slashing.signedHeader2.message.proposerIndex ∧
        -- The two headers differ.
        slashing.signedHeader1.message ≠ slashing.signedHeader2.message ∧
        -- The proposer is slashable at the current epoch of `state`.
        isSlashableValidator proposer (getCurrentEpoch state) = true ∧
        -- The first signature is valid.
        valid1 = true ∧
        -- The second signature is valid.
        valid2 = true := by
  rw [validateProposerSlashing_eq head found signature1 signature2]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [seenKeys_contains_eq_false]

/-- Once its inputs are computed, a proposer slashing is ignored only as a duplicate. -/
theorem validateProposerSlashing_ignored
    -- The state after the head is `state`.
    (head : store.getHeadState config = .ok state)
    -- The proposer index of the first header names `proposer` in `state`.
    (found : state.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the first header signature against the public key of `proposer` gives `valid1`.
    (signature1 : isValidHeaderSignature config checks state proposer.pubkey
      slashing.signedHeader1.message.proposerIndex slashing.signedHeader1 = .ok valid1)
    -- The check of the second header signature against that public key gives `valid2`.
    (signature2 : isValidHeaderSignature config checks state proposer.pubkey
      slashing.signedHeader1.message.proposerIndex slashing.signedHeader2 = .ok valid2) :
    -- The slashing is ignored for some reason exactly when the fact below holds.
    (∃ reason, validateProposerSlashing config checks seen store slashing =
        .ok (.ignore reason)) ↔
      -- A valid slashing of its proposer was already seen.
      slashing.signedHeader1.message.proposerIndex ∈ seen.proposerSlashingIndices := by
  rw [validateProposerSlashing_eq head found signature1 signature2]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [seenKeys_contains_eq_false]

end ProposerSlashing

/-! ## Attester slashings -/

section AttesterSlashing

variable {slashing : AttesterSlashing preset fork} {valid1 valid2 : Bool}
  {currentTimeMs : UInt64} {opened : Bool}

/-- Before Fulu the topic takes attester slashings, and it reads no clock. -/
theorem attesterSlashingsOpen_of_lt_fulu
    -- The fork is before Fulu.
    (before : ¬ .fusaka ≤ fork) :
    -- The topic takes attester slashings.
    attesterSlashingsOpen config store currentTimeMs = .ok true := by
  simp [attesterSlashingsOpen, before, pure, Except.pure]

/-- Before the epoch that disables attester slashings, the topic takes them at every fork.

EIP-8560, §Attester Slashings Outside Blocks. -/
theorem attesterSlashingsOpen_of_early
    -- The clock is before `ATTESTER_SLASHINGS_DISABLED_EPOCH`, up to the disparity.
    (early : store.isFutureEpoch config config.ATTESTER_SLASHINGS_DISABLED_EPOCH
      currentTimeMs = .ok true) :
    -- The topic takes attester slashings.
    attesterSlashingsOpen config store currentTimeMs = .ok true := by
  by_cases fulu : .fusaka ≤ fork
  · simp [attesterSlashingsOpen, fulu, early, bind, Except.bind, pure, Except.pure]
  · exact attesterSlashingsOpen_of_lt_fulu fulu

/-- During the EIP-8560 pause the topic takes no attester slashing.

The pause of a topic before Izar has no end. -/
theorem attesterSlashingsOpen_of_paused
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The clock is at `ATTESTER_SLASHINGS_DISABLED_EPOCH` or later, up to the disparity.
    (started : store.isFutureEpoch config config.ATTESTER_SLASHINGS_DISABLED_EPOCH
      currentTimeMs = .ok false)
    -- On a topic from Izar, the clock is before `IZAR_FORK_EPOCH`, up to the disparity.
    (early : .izar ≤ fork →
      store.isFutureEpoch config config.IZAR_FORK_EPOCH currentTimeMs = .ok true) :
    -- The topic takes no attester slashing.
    attesterSlashingsOpen config store currentTimeMs = .ok false := by
  by_cases izar : .izar ≤ fork
  · simp [attesterSlashingsOpen, fulu, started, izar, early izar, bind, Except.bind, pure,
      Except.pure]
  · simp [attesterSlashingsOpen, fulu, started, izar, bind, Except.bind, pure, Except.pure]

/-- On mainnet, a block with an attester slashing is allowed exactly before slot 16,039,936.

That is the first slot of epoch 501,248, where the pause starts.

EIP-8560 at ac34b0a5761332f33805f910d6aab52ccc495954, §Activation and End, gives the epoch. -/
theorem attesterSlashingsAllowed_mainnet {fork : Fork} {block : BeaconBlock Preset.mainnet fork}
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The fork is before Izar, where the pause ends.
    (beforeIzar : fork < .izar)
    -- The block carries an attester slashing.
    (carries : block.body.attesterSlashings.data.isEmpty = false) :
    -- The rule allows the block exactly when its slot is before the pause.
    attesterSlashingsAllowed Config.mainnet block = true ↔ block.slot < 16039936 := by
  have notIzar : ¬ .izar ≤ fork := Nat.not_le_of_lt beforeIzar
  simp only [attesterSlashingsAllowed, fulu, notIzar, carries, decide_true, decide_false,
    Bool.not_true, Bool.false_or, Bool.or_false, decide_eq_true_eq]
  rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, computeEpochAtSlot, UInt64.toNat_div]
  -- An epoch has 32 slots on mainnet, and 501,248 * 32 = 16,039,936.
  change block.slot.toNat / 32 < 501248 ↔ block.slot.toNat < 16039936
  omega

/-- On mainnet, the topic stops taking attester slashings 500 ms before 2027-01-07 06:27:35 UTC.

EIP-8560 at ac34b0a5761332f33805f910d6aab52ccc495954, §Activation and End, gives that time.

It is 1,799,303,255 in Unix seconds.

The networking specification adds the clock disparity, 500 ms, so the pause starts that much early.

Mainnet genesis is at 1,606,824,023 in Unix seconds. -/
theorem attesterSlashingsOpen_mainnet {fork : Fork} {store : Store Preset.mainnet fork}
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The fork is before Izar, where the pause ends.
    (beforeIzar : fork < .izar)
    -- The store has the genesis time of mainnet.
    (genesis : store.genesisTimeMs = 1606824023000) :
    -- One millisecond before that instant, the topic takes attester slashings.
    attesterSlashingsOpen Config.mainnet store 1799303254499 = .ok true ∧
      -- At that instant, it takes none.
      attesterSlashingsOpen Config.mainnet store 1799303254500 = .ok false := by
  have notIzar : ¬ .izar ≤ fork := Nat.not_le_of_lt beforeIzar
  constructor
  · refine attesterSlashingsOpen_of_early ?_
    simp only [Store.isFutureEpoch, genesis]
    rfl
  · refine attesterSlashingsOpen_of_paused fulu ?_ (absurd · notIzar)
    simp only [Store.isFutureEpoch, genesis]
    rfl

/-- Once Izar starts, a topic from Izar takes attester slashings again. -/
theorem attesterSlashingsOpen_of_izar_started
    -- The fork is Izar or later.
    (izar : .izar ≤ fork)
    -- The clock is at `ATTESTER_SLASHINGS_DISABLED_EPOCH` or later, up to the disparity.
    (disabled : store.isFutureEpoch config config.ATTESTER_SLASHINGS_DISABLED_EPOCH
      currentTimeMs = .ok false)
    -- The clock is at `IZAR_FORK_EPOCH` or later, up to the disparity.
    (started : store.isFutureEpoch config config.IZAR_FORK_EPOCH currentTimeMs = .ok false) :
    -- The topic takes attester slashings.
    attesterSlashingsOpen config store currentTimeMs = .ok true := by
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) izar
  simp [attesterSlashingsOpen, fulu, disabled, izar, started, bind, Except.bind, pure,
    Except.pure]

/-- Once the topic takes no attester slashing, it ignores every one, before any other check.

EIP-8560, §Attester Slashings Outside Blocks. -/
theorem validateAttesterSlashing_of_closed
    -- The topic takes no attester slashing at the time.
    (closed : attesterSlashingsOpen config store currentTimeMs = .ok false) :
    -- The slashing is ignored, whatever the seen validators, the head and the signatures.
    validateAttesterSlashing config checks seen store slashing currentTimeMs =
      .ok (.ignore "attester slashings are disabled") := by
  simp [validateAttesterSlashing, closed, bind, Except.bind, ignoreUnless, andThenM, pure,
    Except.pure]

/-- From Izar, the topic ignores an attester slashing during the EIP-8560 pause.

This is the first check, so nothing else about the slashing or the store is read. -/
theorem validateAttesterSlashing_of_early
    -- The fork is Izar or later.
    (izar : .izar ≤ fork)
    -- The clock is at `ATTESTER_SLASHINGS_DISABLED_EPOCH` or later, up to the disparity.
    (started : store.isFutureEpoch config config.ATTESTER_SLASHINGS_DISABLED_EPOCH
      currentTimeMs = .ok false)
    -- The clock is before `IZAR_FORK_EPOCH`, up to the disparity.
    (early : store.isFutureEpoch config config.IZAR_FORK_EPOCH currentTimeMs = .ok true) :
    -- The slashing is ignored.
    validateAttesterSlashing config checks seen store slashing currentTimeMs =
      .ok (.ignore "attester slashings are disabled") :=
  validateAttesterSlashing_of_closed
    (attesterSlashingsOpen_of_paused (Nat.le_trans (by decide) izar) started fun _ => early)

/-- An attester slashing whose every slashable validator is already recorded is ignored.

This holds when the two attestations share no validator, since then nothing is new.

The reason is the seen one when the topic still takes attester slashings.

From Fulu, the topic reads the clock for that.

From PQ the slashing must also carry no more signatures than a block can. -/
theorem validateAttesterSlashing_of_seen
    -- The topic still takes attester slashings at the time.
    (opened : attesterSlashingsOpen config store currentTimeMs = .ok true)
    -- From PQ, the slashing carries no more signatures than a block can.
    (fits : Fork.pq ≤ fork → attesterSlashingSignaturesFit slashing = true)
    (known : ∀ index ∈ slashableIndices slashing,
      index ∈ seen.attesterSlashingIndices) :
    validateAttesterSlashing config checks seen store slashing currentTimeMs =
      .ok (.ignore "all attester slashing indices already seen") := by
  have none_new : (slashableIndices slashing).any
      (!seen.attesterSlashingIndices.contains ·) = false := by
    simpa [seenKeys_contains_eq_false] using known
  by_cases pq : Fork.pq ≤ fork
  · simp [validateAttesterSlashing, opened, pq, none_new, fits pq, bind, Except.bind, pure,
      Except.pure]
  · simp [validateAttesterSlashing, opened, pq, none_new, bind, Except.bind, pure, Except.pure]

/-- A valid attester slashing records its slashable validators.

So the same slashing is then ignored, for the same reason while the topic takes them.

From PQ this needs that it carries no more signatures than a block can. -/
theorem validateAttesterSlashing_recordAttesterSlashing
    -- The topic still takes attester slashings at the time.
    (opened : attesterSlashingsOpen config store currentTimeMs = .ok true)
    -- From PQ, the slashing carries no more signatures than a block can.
    (fits : Fork.pq ≤ fork → attesterSlashingSignaturesFit slashing = true) :
    validateAttesterSlashing config checks (seen.recordAttesterSlashing slashing) store
        slashing currentTimeMs =
      .ok (.ignore "all attester slashing indices already seen") :=
  validateAttesterSlashing_of_seen opened fits fun index mem => by
    simp [Seen.recordAttesterSlashing, mem]

/-- At PQ, an indexed attestation that checks as valid has the structure that the topic asks.

Its indices are nonempty and strictly increasing, and one XMSS signature stands for each index. -/
theorem structure_of_valid (pq : Fork.pq ≤ fork) {attestation : IndexedAttestation preset fork}
    (valid : isValidIndexedAttestation config checks state attestation = .ok true) :
    attestation.attestingIndices.data.toList ≠ [] ∧
      attestation.attestingIndices.data.toList =
        sortedSet attestation.attestingIndices.data.toList ∧
      (attestation.signature.xmss pq).data.size =
        attestation.attestingIndices.data.toList.length := by
  unfold isValidIndexedAttestation at valid
  try dsimp only at valid
  by_cases bad : (attestation.attestingIndices.data.toList = [] ∨
      attestation.attestingIndices.data.toList ≠ sortedSet attestation.attestingIndices.data.toList)
  · rw [ite_eq_left bad] at valid
    simp [pure, Except.pure] at valid
  · rw [ite_eq_right bad, dite_eq_left pq] at valid
    refine ⟨fun empty => bad (.inl empty), Classical.byContradiction fun h => bad (.inr h), ?_⟩
    by_cases size : (attestation.signature.xmss pq).data.size =
        attestation.attestingIndices.data.toList.length
    · exact size
    · rw [dite_eq_right size] at valid
      simp [pure, Except.pure] at valid

/-- The structure checks of the topic accept exactly when each of the three holds. -/
theorem indexedAttestationStructure_eq_accept_iff {pq : Fork.pq ≤ fork} {number : Nat}
    {attestation : IndexedAttestation preset fork} :
    indexedAttestationStructure pq number attestation = .accept ↔
      (attestation.attestingIndices.data.toList ≠ [] ∧
        attestation.attestingIndices.data.toList =
          sortedSet attestation.attestingIndices.data.toList ∧
        (attestation.signature.xmss pq).data.size =
          attestation.attestingIndices.data.toList.length) := by
  simp only [indexedAttestationStructure, ValidationResult.andThen_eq_accept,
    rejectUnless_eq_accept, decide_eq_true_eq]

/-- The structure checks of the topic reject or accept, and never ignore. -/
theorem indexedAttestationStructure_ne_ignore {pq : Fork.pq ≤ fork} {number : Nat}
    {attestation : IndexedAttestation preset fork} {reason : String} :
    indexedAttestationStructure pq number attestation ≠ .ignore reason := by
  intro h
  unfold indexedAttestationStructure at h
  rcases ValidationResult.andThen_eq_ignore.mp h with h | ⟨-, h⟩
  · exact rejectUnless_ne_ignore h
  · rcases ValidationResult.andThen_eq_ignore.mp h with h | ⟨-, h⟩
    · exact rejectUnless_ne_ignore h
    · exact rejectUnless_ne_ignore h

/-- Once its inputs are computed, the outcome of an attester slashing is its chain of checks.

From PQ the signature count follows the clock, and both attestations have structure checks. -/
theorem validateAttesterSlashing_eq
    -- The topic takes attester slashings at the time exactly when `opened` holds.
    (clock : attesterSlashingsOpen config store currentTimeMs = .ok opened)
    -- The state after the head is `state`.
    (head : store.getHeadState config = .ok state)
    -- The validity of the first attestation in `state`, its signature included, is `valid1`.
    (attestation1 : isValidIndexedAttestation config checks state slashing.attestation1 =
      .ok valid1)
    -- The validity of the second attestation in `state`, its signature included, is `valid2`.
    (attestation2 : isValidIndexedAttestation config checks state slashing.attestation2 =
      .ok valid2) :
    -- The outcome is the chain of checks below, in order.
    validateAttesterSlashing config checks seen store slashing currentTimeMs =
      -- Ignore the slashing unless the topic still takes attester slashings.
      .ok ((ignoreUnless opened "attester slashings are disabled").andThen fun _ =>
        -- From PQ, reject the slashing if it carries more signatures than a block can.
        (rejectUnless (!decide (Fork.pq ≤ fork) || attesterSlashingSignaturesFit slashing)
          "too many attester slashing signatures").andThen fun _ =>
        -- Ignore it unless a validator that both attestations name is not yet seen.
        (ignoreUnless ((slashableIndices slashing).any
          (!seen.attesterSlashingIndices.contains ·))
          "all attester slashing indices already seen").andThen fun _ =>
        -- Reject it unless the two data are slashable together: a double or a surround vote.
        (rejectUnless (isSlashableAttestationData slashing.attestation1.data
          slashing.attestation2.data) "attestation data is not slashable").andThen fun _ =>
        -- Reject it unless every index of the first attestation names a validator of `state`.
        (rejectUnless (indicesInRange state slashing.attestation1)
          "validator index out of range in indexed attestation 1").andThen fun _ =>
        -- From PQ, the ranges and the structure of both come before the signature checks.
        if pq : Fork.pq ≤ fork then
          (rejectUnless (indicesInRange state slashing.attestation2)
            "validator index out of range in indexed attestation 2").andThen fun _ =>
          (indexedAttestationStructure pq 1 slashing.attestation1).andThen fun _ =>
          (indexedAttestationStructure pq 2 slashing.attestation2).andThen fun _ =>
          (rejectUnless ((slashableIndices slashing).any (isSlashableIndex state))
            "no slashable validators in intersection").andThen fun _ =>
          (rejectUnless valid1 "invalid indexed attestation 1").andThen fun _ =>
          rejectUnless valid2 "invalid indexed attestation 2"
        else
        -- Before PQ, reject it unless the first attestation is valid.
        (rejectUnless valid1 "invalid indexed attestation 1").andThen fun _ =>
        -- Reject it unless every index of the second attestation names a validator of `state`.
        (rejectUnless (indicesInRange state slashing.attestation2)
          "validator index out of range in indexed attestation 2").andThen fun _ =>
        -- Reject it unless the second attestation is valid.
        (rejectUnless valid2 "invalid indexed attestation 2").andThen fun _ =>
        -- Reject it unless a validator that both name is slashable at the current epoch.
        rejectUnless ((slashableIndices slashing).any (isSlashableIndex state))
          "no slashable validators in intersection") := by
  unfold validateAttesterSlashing
  cases opened
  · simp [clock, bind, Except.bind, pure, Except.pure]
  by_cases pq : Fork.pq ≤ fork
  · simp only [clock, pq, ↓reduceIte, ↓reduceDIte, head, attestation1, attestation2, bind,
      Except.bind, pure, Except.pure, Except.mapError, ignoreUnless_andThenM,
      ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
      apply_ite (Except.ok (ε := ForkChoiceError))]
    -- The structure checks are the only checks whose outcome is not a boolean test.
    generalize indexedAttestationStructure pq 1 slashing.attestation1 = r1
    generalize indexedAttestationStructure pq 2 slashing.attestation2 = r2
    cases r1 <;> cases r2 <;>
      simp [ValidationResult.andThenM, ValidationResult.andThen, pure, Except.pure,
        apply_ite (Except.ok (ε := ForkChoiceError))]
  · simp only [clock, pq, ↓reduceIte, ↓reduceDIte, head, attestation1, attestation2, bind,
      Except.bind, pure, Except.pure, Except.mapError, ignoreUnless_andThenM,
      ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
      apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, an attester slashing is ignored only for two reasons.

The topic takes no attester slashing at the time, or no validator that both name is new.

From PQ the second reason needs that the slashing carries no more signatures than a block can.

Else the slashing is rejected before it. -/
theorem validateAttesterSlashing_ignored
    -- The topic takes attester slashings at the time exactly when `opened` holds.
    (clock : attesterSlashingsOpen config store currentTimeMs = .ok opened)
    -- The state after the head is `state`.
    (head : store.getHeadState config = .ok state)
    -- The validity of the first attestation in `state`, its signature included, is `valid1`.
    (attestation1 : isValidIndexedAttestation config checks state slashing.attestation1 =
      .ok valid1)
    -- The validity of the second attestation in `state`, its signature included, is `valid2`.
    (attestation2 : isValidIndexedAttestation config checks state slashing.attestation2 =
      .ok valid2) :
    -- The slashing is ignored for some reason exactly when one of the facts below holds.
    (∃ reason, validateAttesterSlashing config checks seen store slashing currentTimeMs =
        .ok (.ignore reason)) ↔
      -- The topic takes no attester slashing at the time.
      opened = false ∨
        -- From PQ, the slashing carries no more signatures than a block can.
        ((Fork.pq ≤ fork → attesterSlashingSignaturesFit slashing = true) ∧
          -- Every validator that both attestations name is already seen.
          ∀ index ∈ slashableIndices slashing, index ∈ seen.attesterSlashingIndices) := by
  rw [validateAttesterSlashing_eq clock head attestation1 attestation2]
  cases opened
  · simp
  simp only [ignoreUnless_andThen, ↓reduceIte, Bool.true_eq_false, false_or]
  by_cases pq : Fork.pq ≤ fork
  · have none1 := fun r => indexedAttestationStructure_ne_ignore (pq := pq) (number := 1)
      (attestation := slashing.attestation1) (reason := r)
    have none2 := fun r => indexedAttestationStructure_ne_ignore (pq := pq) (number := 2)
      (attestation := slashing.attestation2) (reason := r)
    simp only [pq, ↓reduceDIte, Except.ok.injEq, rejectUnless_andThen]
    generalize indexedAttestationStructure pq 1 slashing.attestation1 = r1 at none1 ⊢
    generalize indexedAttestationStructure pq 2 slashing.attestation2 = r2 at none2 ⊢
    cases r1 <;> cases r2 <;> simp only [ValidationResult.andThen] <;>
      first
      | exact absurd rfl (none1 _)
      | exact absurd rfl (none2 _)
      | skip
    all_goals
      repeat' split
      all_goals simp_all [seenKeys_contains_eq_false, Decidable.imp_iff_not_or]
  · simp only [pq, ↓reduceDIte, Except.ok.injEq, rejectUnless_andThen]
    repeat' split
    all_goals simp_all [seenKeys_contains_eq_false, Decidable.imp_iff_not_or]

/-- Once its inputs are computed, an attester slashing is valid exactly when each check passes. -/
theorem validateAttesterSlashing_eq_accept
    -- The topic takes attester slashings at the time exactly when `opened` holds.
    (clock : attesterSlashingsOpen config store currentTimeMs = .ok opened)
    -- The state after the head is `state`.
    (head : store.getHeadState config = .ok state)
    -- The validity of the first attestation in `state`, its signature included, is `valid1`.
    (attestation1 : isValidIndexedAttestation config checks state slashing.attestation1 =
      .ok valid1)
    -- The validity of the second attestation in `state`, its signature included, is `valid2`.
    (attestation2 : isValidIndexedAttestation config checks state slashing.attestation2 =
      .ok valid2) :
    -- The slashing is accepted exactly when all the facts below hold.
    validateAttesterSlashing config checks seen store slashing currentTimeMs = .ok accept ↔
      -- The topic still takes attester slashings.
      opened = true ∧
        -- From PQ, the slashing carries no more signatures than a block can.
        (Fork.pq ≤ fork → attesterSlashingSignaturesFit slashing = true) ∧
        -- A validator that both attestations name is not yet seen.
        (∃ index ∈ slashableIndices slashing,
          index ∉ seen.attesterSlashingIndices) ∧
        -- The two data are slashable together: a double or a surround vote.
        isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true ∧
        -- Every index of the first attestation names a validator of `state`.
        indicesInRange state slashing.attestation1 = true ∧
        -- The first attestation is valid.
        valid1 = true ∧
        -- Every index of the second attestation names a validator of `state`.
        indicesInRange state slashing.attestation2 = true ∧
        -- The second attestation is valid.
        valid2 = true ∧
        -- A validator that both name is slashable at the current epoch of `state`.
        ∃ index ∈ slashableIndices slashing, isSlashableIndex state index = true := by
  rw [validateAttesterSlashing_eq clock head attestation1 attestation2]
  cases opened
  · simp
  simp only [ignoreUnless_andThen, ↓reduceIte, eq_self, true_and]
  by_cases pq : Fork.pq ≤ fork
  · -- A valid attestation passes the structure checks, so they add no condition to the iff.
    have shape1 : valid1 = true → indexedAttestationStructure pq 1 slashing.attestation1 =
        .accept := fun v => indexedAttestationStructure_eq_accept_iff.mpr
          (structure_of_valid pq (v ▸ attestation1))
    have shape2 : valid2 = true → indexedAttestationStructure pq 2 slashing.attestation2 =
        .accept := fun v => indexedAttestationStructure_eq_accept_iff.mpr
          (structure_of_valid pq (v ▸ attestation2))
    simp only [pq, ↓reduceDIte, Except.ok.injEq, rejectUnless_andThen]
    generalize indexedAttestationStructure pq 1 slashing.attestation1 = r1 at shape1 ⊢
    generalize indexedAttestationStructure pq 2 slashing.attestation2 = r2 at shape2 ⊢
    cases r1 <;> cases r2 <;> simp only [ValidationResult.andThen]
    all_goals
      repeat' split
      all_goals simp_all [seenKeys_contains_eq_false, Decidable.imp_iff_not_or]
  · simp only [pq, ↓reduceDIte, Except.ok.injEq, rejectUnless_andThen]
    repeat' split
    all_goals simp_all [seenKeys_contains_eq_false, Decidable.imp_iff_not_or]

end AttesterSlashing

/-! ## Changes of BLS credentials -/

section BlsToExecutionChange

variable {signed : SignedBLSToExecutionChange} {early : Bool} {validator : Validator}
  {valid : Bool}

/-- A change for a validator that has a valid change already is ignored. -/
theorem validateBlsToExecutionChange_of_seen
    (known : signed.message.validatorIndex ∈ seen.blsToExecutionChangeIndices) :
    validateBlsToExecutionChange config checks seen store signed currentTimeMs =
      .ok (.ignore "already seen BLS to execution change for this validator") := by
  simp [validateBlsToExecutionChange, seenKeys_contains_eq_false, known, pure, Except.pure]

/-- A valid change records its validator, so the same change is then ignored. -/
theorem validateBlsToExecutionChange_recordBlsToExecutionChange :
    validateBlsToExecutionChange config checks (seen.recordBlsToExecutionChange signed) store
        signed currentTimeMs =
      .ok (.ignore "already seen BLS to execution change for this validator") :=
  validateBlsToExecutionChange_of_seen (by simp [Seen.recordBlsToExecutionChange])

/-- Once its inputs are computed, the outcome of a change of credentials is its chain of checks.

The check compares the last 31 bytes of the credentials with the hash of the key.

The Capella networking specification sets it, §New `bls_to_execution_change`. -/
theorem validateBlsToExecutionChange_eq
    -- The clock gives `early`: whether the Capella fork epoch is in the future.
    (clock : store.isFutureEpoch config config.CAPELLA_FORK_EPOCH currentTimeMs = .ok early)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the change names `validator` in `state`.
    (found : state.validators.data[signed.message.validatorIndex.toNat]? = some validator)
    -- The check of the change signature against the BLS key of the change gives `valid`.
    (signature : isValidBlsToExecutionChangeSignature config checks state signed = .ok valid) :
    -- The outcome is the chain of checks below, in order.
    validateBlsToExecutionChange config checks seen store signed currentTimeMs =
      -- Ignore the change if a valid change for its validator was already seen.
      .ok ((ignoreUnless (!seen.blsToExecutionChangeIndices.contains
          signed.message.validatorIndex)
          "already seen BLS to execution change for this validator").andThen fun _ =>
        -- Ignore it if the Capella fork epoch is in the future.
        (ignoreUnless (!early) "current epoch is pre-capella").andThen fun _ =>
        -- Reject it unless the withdrawal credentials of the validator have the BLS prefix.
        (rejectUnless (blsCredentialsPrefixed validator.withdrawalCredentials)
          "validator does not have BLS withdrawal credentials").andThen fun _ =>
        -- Reject it unless their last 31 bytes are those of the SHA-256 hash of its BLS key.
        (rejectUnless (blsCredentialsMatch validator.withdrawalCredentials
          signed.message.fromBlsPubkey)
          "pubkey does not match validator withdrawal credentials").andThen fun _ =>
        -- Reject it unless the signature is valid.
        rejectUnless valid "invalid BLS to execution change signature") := by
  unfold validateBlsToExecutionChange
  simp only [clock, head, found, signature, bind, Except.bind, pure, Except.pure,
    ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, a change of BLS credentials is ignored exactly in two cases. -/
theorem validateBlsToExecutionChange_ignored
    -- The clock gives `early`: whether the Capella fork epoch is in the future.
    (clock : store.isFutureEpoch config config.CAPELLA_FORK_EPOCH currentTimeMs = .ok early)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the change names `validator` in `state`.
    (found : state.validators.data[signed.message.validatorIndex.toNat]? = some validator)
    -- The check of the change signature against the BLS key of the change gives `valid`.
    (signature : isValidBlsToExecutionChangeSignature config checks state signed = .ok valid) :
    -- The change is ignored for some reason exactly when one of the cases below holds.
    (∃ reason, validateBlsToExecutionChange config checks seen store signed currentTimeMs =
        .ok (.ignore reason)) ↔
      -- A valid change for its validator was already seen.
      signed.message.validatorIndex ∈ seen.blsToExecutionChangeIndices ∨
        -- Or the Capella fork epoch is in the future.
        early = true := by
  rw [validateBlsToExecutionChange_eq clock head found signature]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [seenKeys_contains_eq_false]

/-- Once its inputs are computed, a change of credentials is valid exactly when all checks pass.

The check compares the last 31 bytes of the credentials with the hash of the key.

The Capella networking specification sets it, §New `bls_to_execution_change`. -/
theorem validateBlsToExecutionChange_eq_accept
    -- The clock gives `early`: whether the Capella fork epoch is in the future.
    (clock : store.isFutureEpoch config config.CAPELLA_FORK_EPOCH currentTimeMs = .ok early)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The validator index of the change names `validator` in `state`.
    (found : state.validators.data[signed.message.validatorIndex.toNat]? = some validator)
    -- The check of the change signature against the BLS key of the change gives `valid`.
    (signature : isValidBlsToExecutionChangeSignature config checks state signed = .ok valid) :
    -- The change is accepted exactly when all the facts below hold.
    validateBlsToExecutionChange config checks seen store signed currentTimeMs = .ok accept ↔
      -- No valid change for its validator was seen yet.
      signed.message.validatorIndex ∉ seen.blsToExecutionChangeIndices ∧
        -- The Capella fork epoch is not in the future.
        early = false ∧
        -- The withdrawal credentials of the validator have the BLS prefix.
        blsCredentialsPrefixed validator.withdrawalCredentials = true ∧
        -- Their last 31 bytes are those of the SHA-256 hash of the BLS key of the change.
        blsCredentialsMatch validator.withdrawalCredentials signed.message.fromBlsPubkey =
          true ∧
        -- The signature is valid.
        valid = true := by
  rw [validateBlsToExecutionChange_eq clock head found signature]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all [seenKeys_contains_eq_false]

end BlsToExecutionChange

end EthLib.Consensus
