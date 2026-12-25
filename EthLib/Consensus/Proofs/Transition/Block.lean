module

public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Transition.Block

/-!
# Proofs: the first steps of a block

Each step keeps the number of validators and the number of balances.

The header step stores the header of the block, and the RANDAO and vote steps change one field.

The module also proves these checks:

- A valid proposer slashing slashes its proposer.
- A valid attester slashing slashes a validator that signed both attestations.
- Casper FFG never forbids a vote together with itself.
- The slashing check accepts a double vote in both orders, and a surround vote only outer first.
- So an attester slashing whose second vote surrounds its first is rejected.
- A valid indexed attestation has strictly increasing indices.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz SszType

variable {preset : Preset} {fork : Base.Fork}

/-- The constructor index that a code names, so that codes are read back in one pass. -/
private def ctorIdxOfCode : UInt32 → Nat
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 6
  | 8 => 7
  | 9 => 8
  | 10 => 9
  | 11 => 10
  | 12 => 11
  | 13 => 12
  | 14 => 13
  | 15 => 14
  | 16 => 15
  | 17 => 16
  | 18 => 17
  | 19 => 18
  | 20 => 19
  | 21 => 20
  | 22 => 21
  | 23 => 22
  | 24 => 23
  | 25 => 24
  | 26 => 25
  | 27 => 26
  | 28 => 27
  | 29 => 28
  | 30 => 29
  | 31 => 30
  | 32 => 31
  | 34 => 32
  | 35 => 33
  | 36 => 34
  | 37 => 35
  | 38 => 36
  | 39 => 37
  | 40 => 38
  | 41 => 39
  | 42 => 40
  | 43 => 41
  | 44 => 42
  | 45 => 43
  | 46 => 44
  | 47 => 45
  | 48 => 46
  | 49 => 47
  | 50 => 48
  | 51 => 49
  | 61 => 50
  | 62 => 51
  | 63 => 52
  | 64 => 53
  | 65 => 54
  | 52 => 55
  | 53 => 56
  | 54 => 57
  | 55 => 58
  | 66 => 59
  | 67 => 60
  | 68 => 61
  | 69 => 62
  | 70 => 63
  | 71 => 64
  | 72 => 65
  | 73 => 66
  | 74 => 67
  | 75 => 68
  | 76 => 69
  | 77 => 70
  | 78 => 71
  | 79 => 72
  | 80 => 73
  | 81 => 74
  | 82 => 75
  | 83 => 76
  | 84 => 77
  | 85 => 78
  | 86 => 79
  | 87 => 80
  | 88 => 81
  | 89 => 82
  | 90 => 83
  | _ => 0

/-- Two errors with one code come from one constructor. -/
theorem TransitionError.code_injective (e₁ e₂ : TransitionError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  -- Each code names the index of its constructor, so the code determines the index.
  have back : ∀ e : TransitionError, ctorIdxOfCode e.code = e.ctorIdx := by
    intro e
    cases e <;> rfl
  rw [← back e₁, ← back e₂, h]

theorem liftAccessor_ok {α : Type} {result : Except AccessorError α} {value : α} :
    liftAccessor result = .ok value ↔ result = .ok value :=
  mapError_ok_iff

theorem liftSsz_ok {α : Type} {result : Except Err α} {value : α} :
    liftSsz result = .ok value ↔ result = .ok value :=
  mapError_ok_iff

/-- Adding one to a 64-bit value succeeds when the sum fits in 64 bits. -/
theorem liftAccessor_liftArith_addChecked_one_ok {n : UInt64} (fits : n.toNat + 1 < 2 ^ 64) :
    liftAccessor (liftArith (addChecked n 1)) = .ok (n + 1) := by
  rw [addChecked_of_lt (by simpa using fits)]
  rfl

/-- Adding one to the largest 64-bit value overflows. -/
theorem liftAccessor_liftArith_addChecked_one_error {n : UInt64} (overflow : n.toNat + 1 = 2 ^ 64) :
    liftAccessor (liftArith (addChecked n 1)) = .error (.accessor (.arith .overflow)) := by
  rw [addChecked_error_iff.mpr ⟨rfl, by rw [UInt64.toNat_one]; omega⟩]
  rfl

/-! ## The block header -/

/-- A valid block is at the slot of the state, after the latest block, and from its proposer.

Its parent is the latest block, and its proposer is not slashed. -/
theorem processBlockHeader_checks {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork} (computed : processBlockHeader state block = .ok after) :
    block.slot = state.slot ∧ state.latestBlockHeader.slot < block.slot ∧
      getBeaconProposerIndex state = .ok block.proposerIndex ∧
      hashTreeRoot state.latestBlockHeader = .ok block.parentRoot ∧
      ∃ proposer, getValidator state block.proposerIndex = .ok proposer ∧
        proposer.slashed = false := by
  simp only [processBlockHeader, bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftSsz_ok, pure,
    Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, slot, _, newer, _, proposer, _, same, _, parent, _, parentSame, _, _, validator,
    found, _, notSlashed, _⟩ := computed
  subst same parentSame
  exact ⟨slot, newer, proposer, parent, validator, found, notSlashed⟩

/-- The header step stores the header of the block, with a zero state root, and nothing else. -/
theorem processBlockHeader_eq {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork} (computed : processBlockHeader state block = .ok after) :
    ∃ bodyRoot, hashTreeRoot block.body = .ok bodyRoot ∧
      after = { state with
        latestBlockHeader :=
          { slot := block.slot, proposerIndex := block.proposerIndex,
            parentRoot := block.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot } } := by
  simp only [processBlockHeader, bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftSsz_ok, pure,
    Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, bodyRoot, body, _, _, _, _, stored⟩ := computed
  exact ⟨bodyRoot, body, stored.symm⟩

theorem sameSizes_processBlockHeader {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork} (computed : processBlockHeader state block = .ok after) :
    SameSizes state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  exact SameSizes.refl state

/-! ## RANDAO -/

/-- The values that a successful RANDAO step computes, each with the step that gives it. -/
structure RandaoRun (config : Config) (checks : SignatureChecks) (state : BeaconState preset fork)
    (body : BeaconBlockBody preset fork) where
  /-- The index of the proposer of the slot. -/
  index : ValidatorIndex
  /-- The record of the proposer. -/
  proposer : Validator
  /-- The mix of the current epoch before the step. -/
  mix : Bytes32
  /-- The mixes with the new mix of the current epoch written. -/
  randaoMixes : RootedVector Bytes32 preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  /-- The proposer index is read. -/
  indexOk : getBeaconProposerIndex state = .ok index
  /-- The record of the proposer is read. -/
  proposerOk : getValidator state index = .ok proposer
  /-- The reveal is valid for the proposer. -/
  revealOk : randaoRevealValid config checks state body index proposer = .ok true
  /-- The mix of the current epoch is read. -/
  mixOk : getRandaoMix state (getCurrentEpoch state) = .ok mix
  /-- The reveal is mixed into it, and the result is written back. -/
  randaoMixesOk :
    writeCircularRooted state.randaoMixes (getCurrentEpoch state) (body.mixReveal mix) =
      .ok randaoMixes

/-- The result of a successful RANDAO step: the state with the new mixes. -/
abbrev RandaoRun.result {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (run : RandaoRun config checks state body) : BeaconState preset fork :=
  { state with randaoMixes := run.randaoMixes }

/-- The RANDAO step checks that the reveal is valid for the proposer.

It then mixes the reveal into the mix of the epoch, and changes nothing else. -/
theorem processRandao_eq {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) :
    ∃ run : RandaoRun config checks state body, after = run.result := by
  simp only [processRandao, bind_ok_iff, ensure_ok_iff, liftAccessor_ok, pure,
    Except.pure, Except.ok.injEq] at computed
  obtain ⟨index, indexOk, proposer, found, valid, validOk, _, checked, mix, mixOk, randaoMixes,
    written, stored⟩ := computed
  subst checked
  exact ⟨⟨index, proposer, mix, randaoMixes, indexOk, found, validOk, mixOk, written⟩,
    stored.symm⟩

/-- Before Izar the reveal is the proposer's signature of the current epoch in the RANDAO domain.
-/
theorem randaoRevealValid_of_lt_pq {config : Config} {checks : SignatureChecks}
    -- The fork is before Izar.
    (before : fork < .izar) (state : BeaconState preset fork) (body : BeaconBlockBody preset fork)
    (index : ValidatorIndex) (proposer : Validator) :
    -- The check of the reveal runs the steps below.
    randaoRevealValid config checks state body index proposer = (do
      -- The domain is the RANDAO domain of the state.
      let domain ← liftAccessor (getDomain config state DOMAIN_RANDAO)
      -- The signing root is that of the current epoch under the domain.
      let signingRoot ← liftSsz (computeSigningRoot (getCurrentEpoch state) domain)
      -- The key of the proposer verifies the reveal over the signing root.
      return checks.verify proposer.pubkey (bytesOfVector signingRoot)
        (body.randaoReveal before)) := by
  simp only [randaoRevealValid, before, ↓reduceDIte]

/-- From Izar the reveal opens the leaf of the slot of the state under the proposer's VRF root. -/
theorem randaoRevealValid_of_pq_le {config : Config} {checks : SignatureChecks}
    (pq : .izar ≤ fork) (state : BeaconState preset fork) (body : BeaconBlockBody preset fork)
    (index : ValidatorIndex) (proposer : Validator) :
    randaoRevealValid config checks state body index proposer =
      .ok (isValidVrfProof (getValidatorVrfRoot state (Nat.le_trans (by decide) pq) index)
        state.slot (body.vrfReveal pq)) := by
  have notBefore : ¬fork < .izar := Nat.not_lt.mpr pq
  simp only [randaoRevealValid, notBefore, ↓reduceDIte]
  rfl

/-- From Izar the new mix is the SHA-256 hash of the mix, the revealed secret and the RANDAO domain.
-/
theorem mixReveal_of_pq_le (pq : .izar ≤ fork) (body : BeaconBlockBody preset fork)
    (mix : Bytes32) :
    body.mixReveal mix = Cryptography.Hash.Sha256.hash32
      (bytesOfVector mix ++ bytesOfVector (body.vrfReveal pq)[0] ++
        bytesOfVector DOMAIN_RANDAO) := by
  have notBefore : ¬fork < .izar := Nat.not_lt.mpr pq
  simp only [BeaconBlockBody.mixReveal, notBefore, ↓reduceDIte]

theorem sameSizes_processRandao {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) : SameSizes state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  exact SameSizes.refl state

/-! ## Votes on the deposit contract -/

/-- The vote step appends the vote, adopts it on a majority, and changes nothing else. -/
theorem processEth1Data_eq
    -- The fork is before Heze.
    {before : fork < .hegota} {state after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork}
    -- The vote step takes `state` to `after`.
    (computed : processEth1Data before state body = .ok after) :
    -- The votes after are the votes before with the vote of the block appended.
    (after.eth1DataVotes before).data =
        (state.eth1DataVotes before).data.push (body.eth1Data before) ∧
      -- The vote is adopted once more than half the slots of the period cast it.
      after.eth1Data before =
        (if preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat <
            ((state.eth1DataVotes before).data.push (body.eth1Data before)).count
              (body.eth1Data before) * 2
          then body.eth1Data before else state.eth1Data before) ∧
      -- Nothing else changes.
      { after with eth1DataVotes := state.eth1DataVotes, eth1Data := state.eth1Data } = state := by
  simp only [processEth1Data] at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
      mulChecked_ok_iff] at computed
    obtain ⟨slots, ⟨_, product⟩, computed⟩ := computed
    rw [product] at computed
    split at computed <;>
      · simp only [pure, Except.pure, Except.ok.injEq] at computed
        subst computed
        simp_all
        try (intro; omega)
  · simp [throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at computed

theorem sameSizes_processEth1Data {before : fork < .hegota}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) :
    SameSizes state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  rw [← rest]
  exact SameSizes.refl after

/-- Two distinct votes together fill at most the whole list. -/
private theorem eth1VoteCounts_add_le (votes : List Eth1Data) {v w : Eth1Data} (distinct : v ≠ w) :
    votes.count v + votes.count w ≤ votes.length := by
  -- The votes for `w` are among those that are not for `v`.
  rw [List.length_eq_countP_add_countP (· == v)]
  refine Nat.add_le_add_left (List.countP_mono_left fun vote _ same => ?_) _
  simp only [beq_iff_eq] at same
  simp [same, Ne.symm distinct]

private theorem eth1VotingPeriod_mulChecked_of_ok {before : fork < .hegota}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) :
    ∃ slots, mulChecked preset.EPOCHS_PER_ETH1_VOTING_PERIOD
      preset.SLOTS_PER_EPOCH = .ok slots := by
  simp only [processEth1Data] at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at computed
    obtain ⟨slots, checked, -⟩ := computed
    exact ⟨slots, checked⟩
  · simp [throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at computed

/-- After one successful vote, any next vote succeeds if the period has room for it. -/
theorem processEth1Data_exists_ok_of_size_lt {before : fork < .hegota}
    {state after : BeaconState preset fork} {body nextBody : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after)
    (room : (after.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    ∃ next, processEth1Data before after nextBody = .ok next := by
  obtain ⟨slots, checked⟩ := eth1VotingPeriod_mulChecked_of_ok computed
  have fits : ((after.eth1DataVotes before).data.push (nextBody.eth1Data before)).size ≤
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    rw [Array.size_push]
    omega
  simp only [processEth1Data, fits, ↓reduceDIte, liftAccessor, liftArith, checked, Except.mapError,
    bind, Except.bind]
  split <;> exact ⟨_, rfl⟩

/-- A vote on a full list returns the capacity error with the attempted size and the limit. -/
theorem processEth1Data_eq_error_of_votes_full {before : fork < .hegota}
    {state : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (full : (state.eth1DataVotes before).data.size =
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    processEth1Data before state body = .error (.tooManyEth1Votes
      (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat + 1)
      (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)) := by
  have exceeds : ¬ ((state.eth1DataVotes before).data.push (body.eth1Data before)).size ≤
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    rw [Array.size_push, full]
    omega
  have rejected : processEth1Data before state body = .error (.tooManyEth1Votes
      ((state.eth1DataVotes before).data.push (body.eth1Data before)).size
      (preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)) := by
    unfold processEth1Data
    simp only [exceeds, ↓reduceDIte]
    rfl
  simpa only [Array.size_push, full] using rejected

/-- A successful vote raises its count by one. -/
theorem processEth1Data_count_vote {before : fork < .hegota}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) :
    (after.eth1DataVotes before).data.count (body.eth1Data before) =
      (state.eth1DataVotes before).data.count (body.eth1Data before) + 1 := by
  rw [(processEth1Data_eq computed).1]
  exact Array.count_push_self

/-- A vote gains its majority exactly when its earlier count is half the slots, rounded down. -/
theorem processEth1Data_crosses_majority_iff
    -- The fork is before Heze.
    {before : fork < .hegota}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    -- The vote step takes `state` to `after`.
    (computed : processEth1Data before state body = .ok after) :
    -- The earlier count of the vote is half the slots of the voting period, rounded down.
    (state.eth1DataVotes before).data.count (body.eth1Data before) =
        preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat / 2 ↔
      -- Twice its earlier count is at most the slots of the period.
      2 * (state.eth1DataVotes before).data.count (body.eth1Data before) ≤
          preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
        -- Twice its later count is more than the slots of the period.
        preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat <
          2 * (after.eth1DataVotes before).data.count (body.eth1Data before) := by
  rw [processEth1Data_count_vote computed]
  omega

/-- Adopted data that holds more than half the period's slots stays adopted after a vote. -/
theorem processEth1Data_preserves_majority
    -- The fork is before Heze.
    {before : fork < .hegota} {data : Eth1Data}
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    -- The vote step takes `state` to `after`.
    (computed : processEth1Data before state body = .ok after)
    -- The state has adopted `data`.
    (adopted : state.eth1Data before = data)
    -- More than half the slots of the voting period cast `data`.
    (majority : preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat <
      (state.eth1DataVotes before).data.count data * 2) :
    -- The data stays adopted.
    after.eth1Data before = data ∧
      -- It keeps its majority.
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat <
        (after.eth1DataVotes before).data.count data * 2 := by
  obtain ⟨votes, result, -⟩ := processEth1Data_eq computed
  -- A vote never lowers the count of any data.
  have grows : (state.eth1DataVotes before).data.count data ≤
      (after.eth1DataVotes before).data.count data := by
    rw [votes, Array.count_push]
    split <;> omega
  refine ⟨?_, by omega⟩
  rw [← votes] at result
  rw [result]
  split
  · rename_i wins
    by_cases same : body.eth1Data before = data
    · exact same
    -- Two distinct data with a majority each would need more votes than the period has slots.
    · have disjoint := eth1VoteCounts_add_le (state.eth1DataVotes before).data.toList (Ne.symm same)
      rw [Array.count_toList, Array.count_toList, ← Array.size_eq_length_toList] at disjoint
      have size := (after.eth1DataVotes before).bound
      rw [votes, Array.size_push] at size
      rw [processEth1Data_count_vote computed] at wins
      omega
  · exact adopted

/-! ## Slashable votes and indexed attestations -/

/-- Casper FFG never forbids a vote together with itself. -/
theorem isSlashableAttestationData_self (data : AttestationData) :
    isSlashableAttestationData data data = false := by
  simp [isSlashableAttestationData]

/-- Two different votes for one target epoch are a double vote. -/
theorem isSlashableAttestationData_of_double {data1 data2 : AttestationData}
    (distinct : data1 ≠ data2) (sameTarget : data1.target.epoch = data2.target.epoch) :
    isSlashableAttestationData data1 data2 = true := by
  simp [isSlashableAttestationData, distinct, sameTarget]

/-- A vote whose source and target lie strictly around those of another is a surround vote. -/
theorem isSlashableAttestationData_of_surround {data1 data2 : AttestationData}
    (source : data1.source.epoch < data2.source.epoch)
    (target : data2.target.epoch < data1.target.epoch) :
    isSlashableAttestationData data1 data2 = true := by
  simp [isSlashableAttestationData, source, target]

/-- The slashing check rejects a surround vote given with its inner vote first.

It accepts the pair only with the outer vote first. -/
theorem isSlashableAttestationData_swap_of_surround {data1 data2 : AttestationData}
    (source : data1.source.epoch < data2.source.epoch)
    (target : data2.target.epoch < data1.target.epoch) :
    isSlashableAttestationData data2 data1 = false := by
  -- The targets differ, so the pair is no double vote.
  have targets : data2.target.epoch ≠ data1.target.epoch := UInt64.ne_of_lt target
  -- The outer source is the earlier one, so the swapped pair is no surround vote.
  have sources : ¬data2.source.epoch < data1.source.epoch :=
    UInt64.not_lt.mpr (UInt64.le_of_lt source)
  simp [isSlashableAttestationData, targets, sources]

/-- The slashing check accepts two votes in both orders exactly when they are a double vote. -/
theorem isSlashableAttestationData_and_swap_iff {data1 data2 : AttestationData} :
    (isSlashableAttestationData data1 data2 = true ∧
        isSlashableAttestationData data2 data1 = true) ↔
      data1 ≠ data2 ∧ data1.target.epoch = data2.target.epoch := by
  constructor
  · rintro ⟨forward, backward⟩
    -- A surround in the first order makes the second order false.
    simp only [isSlashableAttestationData, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq, decide_eq_true_eq] at forward
    rcases forward with double | ⟨source, target⟩
    · exact double
    · rw [isSlashableAttestationData_swap_of_surround source target] at backward
      cases backward
  · rintro ⟨distinct, sameTarget⟩
    exact ⟨isSlashableAttestationData_of_double distinct sameTarget,
      isSlashableAttestationData_of_double (Ne.symm distinct) sameTarget.symm⟩

/-! ## The counts that the types of the lists bound

Decoding refuses a list past the limit of its type, so a decoded body holds each bound below.

From Gloas no step of the state transition or of gossip checks these counts again. -/

/-- From Gloas, the deposits of a block are empty. -/
theorem Deposits.size_of_gloas {preset : Preset} {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (deposits : Deposits preset fork) :
    deposits.data.size = 0 :=
  Nat.le_zero.mp (le_of_forkLimit_progressive deposits.bound gloas rfl)

/-- From Electra until PQ, a block holds at most `MAX_ATTESTER_SLASHINGS_ELECTRA` slashings. -/
theorem AttesterSlashings.size_le {preset : Preset} {fork : Fork} (electra : .pectra ≤ fork)
    (beforePq : fork < .pq) (slashings : AttesterSlashings preset fork) :
    slashings.data.size ≤ preset.MAX_ATTESTER_SLASHINGS_ELECTRA.toNat := by
  have notPq : ¬ .pq ≤ fork := Nat.not_le_of_lt beforePq
  simpa [parameters, electra, notPq] using slashings.size_le_limit

/-- From Electra until PQ, a block holds at most `MAX_ATTESTATIONS_ELECTRA` attestations. -/
theorem Attestations.size_le {preset : Preset} {fork : Fork} (electra : .pectra ≤ fork)
    (beforePq : fork < .pq) (attestations : Attestations preset fork) :
    attestations.data.size ≤ preset.MAX_ATTESTATIONS_ELECTRA.toNat := by
  have notPq : ¬ .pq ≤ fork := Nat.not_le_of_lt beforePq
  simpa [parameters, electra, notPq] using attestations.size_le_limit

/-- A valid indexed attestation has nonempty, strictly increasing indices. -/
theorem isValidIndexedAttestation_indices {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {attestation : IndexedAttestation preset fork}
    (valid : isValidIndexedAttestation config checks state attestation = .ok true) :
    attestation.attestingIndices.data.toList ≠ [] ∧
      attestation.attestingIndices.data.toList.Pairwise (· < ·) := by
  simp only [isValidIndexedAttestation] at valid
  split at valid
  · simp [pure, Except.pure] at valid
  · rename_i accepted
    simp only [not_or, Decidable.not_not] at accepted
    obtain ⟨nonempty, sorted⟩ := accepted
    exact ⟨nonempty, sorted ▸ sortedSet_sorted _⟩

/-- Before Izar, a valid indexed attestation carries the aggregate signature of its validators.

At Izar it carries none, and from PQ one XMSS signature per index, under registered keys. -/
theorem isValidIndexedAttestation_signature {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {attestation : IndexedAttestation preset fork}
    -- The indexed attestation is valid.
    (valid : isValidIndexedAttestation config checks state attestation = .ok true)
    (before : fork < .izar := by decide) :
    -- The keys of its attesters, in order, are read as `pubkeys`.
    ∃ pubkeys domain signingRoot,
      attestation.attestingIndices.data.toList.toArray.mapM
          (fun index => do return (← liftAccessor (getValidator state index)).pubkey) =
        .ok pubkeys ∧
      -- The attester domain of the epoch of its target is `domain`.
      getDomain config state DOMAIN_BEACON_ATTESTER (some attestation.data.target.epoch) =
        .ok domain ∧
      -- The signing root of its data in that domain is `signingRoot`.
      computeSigningRoot attestation.data domain = .ok signingRoot ∧
      -- Its signature verifies as an aggregate of those keys on that root.
      checks.fastAggregateVerify pubkeys (bytesOfVector signingRoot)
        (attestation.signature.bls before) = true := by
  have bls : ¬Fork.pq ≤ fork := Nat.not_le_of_lt (Nat.lt_trans before (by decide))
  have notIzar : ¬Fork.izar ≤ fork := Nat.not_le_of_lt before
  simp only [isValidIndexedAttestation, bls, notIzar, ↓reduceDIte] at valid
  split at valid
  · simp [pure, Except.pure] at valid
  · simp only [bind_ok_iff, liftAccessor_ok, liftSsz_ok, pure, Except.pure,
      Except.ok.injEq] at valid
    obtain ⟨pubkeys, pubkeysOk, domain, domainOk, signingRoot, rootOk, verified⟩ := valid
    exact ⟨pubkeys, domain, signingRoot, pubkeysOk, domainOk, rootOk, verified⟩

/-- From PQ, the validity of an indexed attestation reads the registry only through XMSS keys.

A registry of the same size, with the same XMSS key at every index, gives the same validity.

The size matters because a missing index is an error of the key lookup.

So the BLS facts above need `fork < .izar`. -/
theorem isValidIndexedAttestation_validators_of_pq {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {attestation : IndexedAttestation preset fork}
    (pq : .pq ≤ fork) (validators : Validators preset fork)
    (size : validators.data.size = state.validators.data.size)
    (keys : ∀ index, getValidatorXmssPubkey { state with validators } (Nat.le_trans (by decide) pq)
      index = getValidatorXmssPubkey state (Nat.le_trans (by decide) pq) index) :
    isValidIndexedAttestation config checks { state with validators } attestation =
      isValidIndexedAttestation config checks state attestation := by
  -- Each index reads the same key, or fails the same way, in both registries.
  have lookup : ∀ index : ValidatorIndex,
      ((getValidator { state with validators } index).map (·.xmssPubkey)) =
        ((getValidator state index).map (·.xmssPubkey)) := by
    intro index
    have same := keys index
    simp only [getValidatorXmssPubkey] at same
    unfold getValidator
    cases found : validators.data[index.toNat]? with
    | none =>
      have outside : state.validators.data[index.toNat]? = none := by
        rw [Array.getElem?_eq_none_iff] at found ⊢
        omega
      simp [outside]
    | some validator =>
      have inside : index.toNat < state.validators.data.size := by
        have := (Array.getElem?_eq_some_iff.mp found).1
        omega
      rw [found, Array.getElem?_eq_getElem inside] at same
      simp [Array.getElem?_eq_getElem inside, same, Except.map]
  simp only [isValidIndexedAttestation, pq, ↓reduceDIte, getDomain, getCurrentEpoch]
  split
  · rfl
  split
  · congr 1; funext domain; congr 1; funext root; congr 1; funext i
    -- The signer's key, or the failed lookup, is the same in both registries.
    have same := lookup (attestation.attestingIndices.data.toList[i])
    generalize getValidator { state with validators } _ = one at same ⊢
    generalize getValidator state _ = two at same ⊢
    cases one <;> cases two <;>
      simp_all [Except.map, liftAccessor, Except.mapError, bind, Except.bind, pure, Except.pure]
  · rfl

/-- From PQ, a valid indexed attestation carries exactly one XMSS signature per index.

So a signature list of any other length, such as one signature short or one extra, is invalid. -/
theorem isValidIndexedAttestation_xmss_size {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {attestation : IndexedAttestation preset fork}
    (pq : .pq ≤ fork)
    (valid : isValidIndexedAttestation config checks state attestation = .ok true) :
    (attestation.signature.xmss pq).data.size =
      attestation.attestingIndices.data.toList.length := by
  simp only [isValidIndexedAttestation, pq, ↓reduceDIte] at valid
  split at valid
  · simp [pure, Except.pure] at valid
  · split at valid
    · assumption
    · simp [pure, Except.pure] at valid

/-- Each item of a list whose checks all pass has a check that passes. -/
private theorem allM_ok_true_of_mem {ε α : Type} {check : α → Except ε Bool} :
    ∀ {items : List α}, items.allM check = .ok true → ∀ item ∈ items, check item = .ok true
  | [], _, _, member => absurd member List.not_mem_nil
  | first :: rest, passed, item, member => by
    rw [List.allM_cons] at passed
    cases checked : check first with
    | error e => simp [checked, bind, Except.bind] at passed
    | ok result =>
      cases result
      · simp [checked, bind, Except.bind, pure, Except.pure] at passed
      · rw [checked] at passed
        rcases List.mem_cons.mp member with rfl | later
        · exact checked
        · exact allM_ok_true_of_mem passed item later

/-- From PQ, the signature checks see signature `i` under the key of the `i`-th index.

With checks that reject every XMSS signature, no indexed attestation is valid. -/
theorem isValidIndexedAttestation_reject_of_pq {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {attestation : IndexedAttestation preset fork}
    (pq : .pq ≤ fork)
    (rejects : ∀ key message signature, checks.xmssVerify key message signature = false) :
    isValidIndexedAttestation config checks state attestation ≠ .ok true := by
  intro valid
  obtain ⟨nonempty, -⟩ := isValidIndexedAttestation_indices valid
  simp only [isValidIndexedAttestation, pq, ↓reduceDIte] at valid
  split at valid
  · simp [pure, Except.pure] at valid
  · split at valid
    · simp only [bind_ok_iff, liftAccessor_ok, liftSsz_ok, pure, Except.pure] at valid
      obtain ⟨_, _, _, _, all⟩ := valid
      obtain ⟨first, rest, split⟩ := List.exists_cons_of_ne_nil nonempty
      have zero : 0 < attestation.attestingIndices.data.toList.length := by
        rw [split]; exact Nat.zero_lt_succ _
      -- The first signature's check passes, but the checks reject every signature.
      have passed := allM_ok_true_of_mem all ⟨0, zero⟩ (List.mem_finRange _)
      generalize getValidator state _ = lookup at passed
      cases lookup <;>
        simp [rejects, liftAccessor, Except.mapError, bind, Except.bind] at passed
    · simp [pure, Except.pure] at valid

/-- A valid indexed attestation names only validators of the registry, at every fork.

Before Izar its signature check reads the key of each of them.

At Izar its check reads that each index is inside the registry.

From PQ its check reads the record of each of them. -/
theorem isValidIndexedAttestation_lt_size {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {indexed : IndexedAttestation preset fork}
    (valid : isValidIndexedAttestation config checks state indexed = .ok true) :
    ∀ index ∈ indexed.attestingIndices.data.toList,
      index.toNat < state.validators.data.size := by
  intro index member
  by_cases pq : .pq ≤ fork
  · simp only [isValidIndexedAttestation, pq, ↓reduceDIte] at valid
    split at valid
    · simp [pure, Except.pure] at valid
    · split at valid
      · simp only [bind_ok_iff, liftAccessor_ok, liftSsz_ok] at valid
        obtain ⟨_, _, _, _, all⟩ := valid
        obtain ⟨position, inside, rfl⟩ := List.getElem_of_mem member
        have passed := allM_ok_true_of_mem all ⟨position, inside⟩ (List.mem_finRange _)
        -- The check of this position read the validator that its index names.
        obtain ⟨validator, found, -⟩ := bind_ok_iff.mp passed
        exact (Array.getElem?_eq_some_iff.mp
          (getValidator_eq_ok_iff.mp (liftAccessor_ok.mp found))).1
      · simp [pure, Except.pure] at valid
  by_cases izar : .izar ≤ fork
  · simp only [isValidIndexedAttestation, pq, izar, ↓reduceDIte] at valid
    split at valid
    · simp [pure, Except.pure] at valid
    · simp only [pure, Except.pure, Except.ok.injEq, List.all_eq_true, decide_eq_true_eq] at valid
      exact valid index member
  obtain ⟨pubkeys, -, -, keysOk, -⟩ :=
    isValidIndexedAttestation_signature valid (Nat.lt_of_not_le izar)
  rw [Array.mapM_eq_mapM_toList] at keysOk
  change (do
    let keys ← indexed.attestingIndices.data.toList.mapM
      (fun index => do return (← liftAccessor (getValidator state index)).pubkey)
    pure keys.toArray) = .ok _ at keysOk
  obtain ⟨keys, mapped, -⟩ := bind_ok_iff.mp keysOk
  -- The key of the index is read, so its validator is found.
  obtain ⟨key, computed⟩ := mapM_ok_of_mem mapped index member
  obtain ⟨validator, found, -⟩ := bind_ok_iff.mp computed
  exact (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp (liftAccessor_ok.mp found))).1

/-! ## Proposer slashings -/

/-- A header signature that passes is a signature of the key on the header in its epoch. -/
theorem checkHeaderSignature_ok {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {pubkey : BLSPubkey} {signed : SignedBeaconBlockHeader fork}
    -- The signature check of the header with the key passes.
    {u : Unit} (computed : checkHeaderSignature config checks state pubkey signed = .ok u) :
    -- The proposer domain of the epoch of the slot of the header is `domain`.
    ∃ domain signingRoot,
      getDomain config state DOMAIN_BEACON_PROPOSER
          (some (computeEpochAtSlot preset signed.message.slot)) = .ok domain ∧
      -- The signing root of the header in that domain is `signingRoot`.
      computeSigningRoot signed.message domain = .ok signingRoot ∧
      -- From Izar the XMSS signature verifies against the key registered for the proposer.
      (if izar : .izar ≤ fork then
        checks.xmssVerify (getValidatorXmssPubkey state (Nat.le_trans (by decide) izar)
          signed.message.proposerIndex) (pqSigningMessage signingRoot) (signed.xmssSignature izar)
       else
        -- Before Izar the signature verifies against the key and that root.
        checks.verify pubkey (bytesOfVector signingRoot)
          (signed.signature (Nat.lt_of_not_le izar))) = true := by
  simp only [checkHeaderSignature, bind_ok_iff, ensure_ok_iff, liftAccessor_ok,
    liftSsz_ok] at computed
  obtain ⟨domain, domainOk, signingRoot, rootOk, verified⟩ := computed
  exact ⟨domain, signingRoot, domainOk, rootOk, verified⟩

/-- The values that a successful proposer slashing computes, each with its fact, in order. -/
structure ProposerSlashingRun (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (slashing : ProposerSlashing fork) where
  /-- The record of the proposer of the two headers. -/
  proposer : Validator
  /-- The state after the proposer is slashed. -/
  next : BeaconState preset fork
  /-- The two headers have one slot. -/
  sameSlot : slashing.signedHeader1.message.slot = slashing.signedHeader2.message.slot
  /-- The two headers have one proposer. -/
  sameProposer :
    slashing.signedHeader1.message.proposerIndex = slashing.signedHeader2.message.proposerIndex
  /-- The two headers differ. -/
  distinct : slashing.signedHeader1.message ≠ slashing.signedHeader2.message
  /-- The record of the proposer is read. -/
  proposerOk : getValidator state slashing.signedHeader1.message.proposerIndex = .ok proposer
  /-- The proposer is slashable in the current epoch. -/
  slashable : isSlashableValidator proposer (getCurrentEpoch state) = true
  /-- The proposer signed the first header. -/
  firstSigned :
    checkHeaderSignature config checks state proposer.pubkey slashing.signedHeader1 = .ok ()
  /-- The proposer signed the second header. -/
  secondSigned :
    checkHeaderSignature config checks state proposer.pubkey slashing.signedHeader2 = .ok ()
  /-- The proposer is slashed. -/
  nextOk : slashValidator config state slashing.signedHeader1.message.proposerIndex = .ok next

/-- The result of a successful proposer slashing. -/
abbrev ProposerSlashingRun.result {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} {slashing : ProposerSlashing fork}
    (run : ProposerSlashingRun config checks state slashing) : BeaconState preset fork :=
  run.next

/-- The steps of a successful proposer slashing, in order. -/
theorem processProposerSlashing_steps {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    ∃ run : ProposerSlashingRun config checks state slashing, after = run.result := by
  simp only [processProposerSlashing, bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, slot, _, index, _, distinct, proposer, found, _, slashable, _, first, _, second,
    slashed⟩ := computed
  exact ⟨⟨proposer, after, slot, index, distinct, found, slashable, first, second, slashed⟩, rfl⟩

/-- A valid proposer slashing gives the state that slashing its proposer gives. -/
theorem slashValidator_of_processProposerSlashing {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    slashValidator config state slashing.signedHeader1.message.proposerIndex = .ok after := by
  obtain ⟨run, rfl⟩ := processProposerSlashing_steps computed
  exact run.nextOk

/-- A valid proposer slashing slashes its proposer. -/
theorem processProposerSlashing_slashed {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    slashedFlag after slashing.signedHeader1.message.proposerIndex = .ok true := by
  have slashed := slashValidator_of_processProposerSlashing computed
  exact (slashValidator_slashedFlag slashed).1

/-- **An accepted proposer slashing slashes only a proposer that was slashable before it.** -/
theorem processProposerSlashing_slashed_or_slashable {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork}
    {slashing : ProposerSlashing fork}
    -- The proposer slashing takes `state` to `after`.
    (computed : processProposerSlashing config checks state slashing = .ok after)
    -- The validator is slashed after it.
    {index : ValidatorIndex} (slashed : slashedFlag after index = .ok true) :
    -- Either the validator was slashed before.
    slashedFlag state index = .ok true ∨
      -- Or it is the proposer of the first header.
      index = slashing.signedHeader1.message.proposerIndex ∧
        -- And it was slashable at the epoch of the state before the slashing.
        ∃ validator, getValidator state index = .ok validator ∧
          isSlashableValidator validator (getCurrentEpoch state) = true := by
  by_cases same : index = slashing.signedHeader1.message.proposerIndex
  · -- The slashing read the proposer and checked that it was slashable.
    subst same
    obtain ⟨run, -⟩ := processProposerSlashing_steps computed
    exact .inr ⟨rfl, run.proposer, run.proposerOk, run.slashable⟩
  · -- Another validator keeps its record.
    have kept := getValidator_slashValidator_of_ne
      (slashValidator_of_processProposerSlashing computed) same
    exact .inl (by rw [slashedFlag, ← kept]; exact slashed)

theorem sameSizes_processProposerSlashing {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    SameSizes state after := by
  have slashed := slashValidator_of_processProposerSlashing computed
  exact sameSizes_slashValidator slashed

/-- A valid proposer slashing changes no slashed flag at a position other than its proposer's. -/
theorem slashedFlagAt_processProposerSlashing {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) (position : Nat)
    (other : slashing.signedHeader1.message.proposerIndex.toNat ≠ position) :
    slashedFlagAt after position = slashedFlagAt state position := by
  have slashed := slashValidator_of_processProposerSlashing computed
  exact (slashValidator_slashedFlag slashed).2 position other.symm

/-! ## Attester slashings -/

/-- The values that a successful step of an attester slashing computes, each with its fact. -/
structure SlashIfSlashableRun (config : Config) (state : BeaconState preset fork)
    (index : ValidatorIndex) where
  /-- The record of the validator. -/
  validator : Validator
  /-- The state after the validator is slashed, when it is slashable in the current epoch.

  Nothing constrains it otherwise. -/
  next : BeaconState preset fork
  /-- The record of the validator is read. -/
  validatorOk : getValidator state index = .ok validator
  /-- A validator slashable in the current epoch is slashed. -/
  nextOk : isSlashableValidator validator (getCurrentEpoch state) = true →
    slashValidator config state index = .ok next

/-- The result of a successful step of an attester slashing, given the flag before the step.

A validator slashable in the current epoch is slashed and sets the flag.

Otherwise the state and the flag are kept. -/
abbrev SlashIfSlashableRun.result {config : Config} {state : BeaconState preset fork}
    {index : ValidatorIndex} (run : SlashIfSlashableRun config state index) (slashedAny : Bool) :
    BeaconState preset fork × Bool :=
  if isSlashableValidator run.validator (getCurrentEpoch state) then (run.next, true)
  else (state, slashedAny)

/-- A successful step of an attester slashing reads the record of its validator.

It slashes a validator slashable in the current epoch and sets the flag.

Otherwise it keeps the state and the flag. -/
theorem slashIfSlashable_steps {config : Config} {state : BeaconState preset fork}
    {slashedAny : Bool} {after : BeaconState preset fork × Bool} {index : ValidatorIndex}
    (computed : slashIfSlashable config (state, slashedAny) index = .ok after) :
    ∃ run : SlashIfSlashableRun config state index, after = run.result slashedAny := by
  simp only [slashIfSlashable, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, computed⟩ := computed
  split at computed
  · rename_i slashable
    simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨next, nextOk, rfl⟩ := computed
    exact ⟨⟨validator, next, found, fun _ => nextOk⟩, by simp [slashable]⟩
  · rename_i unslashable
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    -- A validator that is not slashable keeps the state, so any state stands for the slashed one.
    exact ⟨⟨validator, state, found, fun slashable => absurd slashable unslashable⟩,
      by simp [SlashIfSlashableRun.result, unslashable, computed]⟩

/-- A successful step of an attester slashing slashes a slashable validator and sets the flag.

Slashable means slashable in the current epoch.

Otherwise it keeps the state and the flag. -/
theorem SlashIfSlashableRun.result_cases {config : Config} {state : BeaconState preset fork}
    {index : ValidatorIndex} (run : SlashIfSlashableRun config state index) (slashedAny : Bool) :
    (isSlashableValidator run.validator (getCurrentEpoch state) = true ∧
        slashValidator config state index = .ok (run.result slashedAny).1 ∧
        (run.result slashedAny).2 = true) ∨
      (isSlashableValidator run.validator (getCurrentEpoch state) = false ∧
        run.result slashedAny = (state, slashedAny)) := by
  unfold SlashIfSlashableRun.result
  split
  · rename_i slashable
    exact .inl ⟨slashable, run.nextOk slashable, rfl⟩
  · rename_i unslashable
    exact .inr ⟨Bool.eq_false_iff.mpr unslashable, rfl⟩

/-- A property holds after a successful step of an attester slashing if it holds before the step.

It must also hold after the slashing of the validator of the step.

It needs to hold there only when that validator is slashable in the current epoch. -/
@[elab_as_elim]
theorem SlashIfSlashableRun.result_of {config : Config} {state : BeaconState preset fork}
    {index : ValidatorIndex} (run : SlashIfSlashableRun config state index) (slashedAny : Bool)
    {P : BeaconState preset fork → Prop} (kept : P state)
    (slashed : ∀ next, isSlashableValidator run.validator (getCurrentEpoch state) = true →
      slashValidator config state index = .ok next → P next) :
    P (run.result slashedAny).1 := by
  unfold SlashIfSlashableRun.result
  split
  · rename_i slashable
    exact slashed run.next slashable (run.nextOk slashable)
  · exact kept

/-- A successful step of an attester slashing has a run, and one of its two cases holds. -/
theorem slashIfSlashable_cases {config : Config} {state next : BeaconState preset fork}
    {slashedAny flag : Bool} {index : ValidatorIndex}
    -- The step at `index` takes `state` and `slashedAny` to `next` and `flag`.
    (computed : slashIfSlashable config (state, slashedAny) index = .ok (next, flag)) :
    -- The step reads the validator at `index`.
    ∃ run : SlashIfSlashableRun config state index,
      -- Either the validator is slashable in the current epoch.
      (isSlashableValidator run.validator (getCurrentEpoch state) = true ∧
          -- In that case the step slashes it and sets the flag.
          slashValidator config state index = .ok next ∧ flag = true) ∨
        -- Or the validator is not slashable in the current epoch.
        (isSlashableValidator run.validator (getCurrentEpoch state) = false ∧
          -- In that case the step keeps the state and the flag.
          next = state ∧ flag = slashedAny) := by
  obtain ⟨run, done⟩ := slashIfSlashable_steps computed
  refine ⟨run, ?_⟩
  rcases run.result_cases slashedAny with ⟨slashable, slashed, set⟩ | ⟨unslashable, kept⟩
  -- The state and the flag after the step are the two components of the result.
  · simp only [← done] at slashed set
    exact .inl ⟨slashable, slashed, set⟩
  · rw [kept, Prod.mk.injEq] at done
    exact .inr ⟨unslashable, done⟩

/-- A step of an attester slashing keeps the sizes, and keeps every slashed flag that is set.

The flag it returns is set only if it was set, or if the step slashed its validator.

It changes no slashed flag at a position other than that of its index. -/
theorem slashIfSlashable_ok {config : Config} {step after : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (computed : slashIfSlashable config step index = .ok after) :
    SameSizes step.1 after.1 ∧
      (∀ other, slashedFlag step.1 other = .ok true → slashedFlag after.1 other = .ok true) ∧
      (after.2 = true → step.2 = true ∨ slashedFlag after.1 index = .ok true) ∧
      (∀ position, position ≠ index.toNat →
        slashedFlagAt after.1 position = slashedFlagAt step.1 position) := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps computed
  rcases run.result_cases slashedAny with ⟨-, slashed, -⟩ | ⟨-, kept⟩
  · obtain ⟨flag, others⟩ := slashValidator_slashedFlag slashed
    refine ⟨sameSizes_slashValidator slashed, fun other set => ?_, fun _ => .inr flag, others⟩
    by_cases same : other = index
    · exact same ▸ flag
    · have positions : other.toNat ≠ index.toNat := fun equal => same (UInt64.toNat_inj.mp equal)
      rw [slashedFlag_eq_of_slashed (others _ positions)]
      exact set
  · rw [kept]
    exact ⟨SameSizes.refl _, fun _ set => set, .inl, fun _ _ => rfl⟩

/-- The steps of an attester slashing over some indices keep the sizes and every set flag. -/
theorem foldlM_slashIfSlashable {config : Config} (indices : List ValidatorIndex) :
    -- The statement holds for each starting and final pair of a state and a flag.
    ∀ {step after : BeaconState preset fork × Bool},
      -- The steps over the indices take `step` to `after`.
      indices.foldlM (slashIfSlashable config) step = .ok after →
      -- The sizes stay.
      SameSizes step.1 after.1 ∧
        -- Every set slashed flag stays set.
        (∀ other, slashedFlag step.1 other = .ok true → slashedFlag after.1 other = .ok true) ∧
        -- If the returned flag is set, either it was set before.
        (after.2 = true → step.2 = true ∨
          -- Or one of the indices is slashed after the steps.
          ∃ index ∈ indices, slashedFlag after.1 index = .ok true) ∧
        -- No slashed flag changes at a position that none of the indices names.
        (∀ position, (∀ index ∈ indices, index.toNat ≠ position) →
          slashedFlagAt after.1 position = slashedFlagAt step.1 position) := by
  intro step after computed
  have flags := slashedFlagAt_foldlM Prod.fst (fun index => [index])
    (fun _ _ _ ok position outside => (slashIfSlashable_ok ok).2.2.2 position
      fun equal => outside _ List.mem_cons_self equal.symm) computed
  suffices kept : SameSizes step.1 after.1 ∧
      (∀ other, slashedFlag step.1 other = .ok true → slashedFlag after.1 other = .ok true) ∧
      (after.2 = true → step.2 = true ∨
        ∃ index ∈ indices, slashedFlag after.1 index = .ok true) from
    ⟨kept.1, kept.2.1, kept.2.2, fun position outside => flags position
      fun _ member _ named => List.mem_singleton.mp named ▸ outside _ member⟩
  clear flags
  induction indices generalizing step with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨SameSizes.refl _, fun _ set => set, .inl⟩
  | cons first rest ih =>
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, firstOk, restOk⟩ := computed
    obtain ⟨sizes, kept, flagged, -⟩ := slashIfSlashable_ok firstOk
    obtain ⟨restSizes, restKept, restFlagged⟩ := ih restOk
    refine ⟨sizes.trans restSizes, fun other set => restKept other (kept other set),
      fun done => ?_⟩
    rcases restFlagged done with middleFlag | ⟨index, member, flag⟩
    · rcases flagged middleFlag with stepFlag | flag
      · exact .inl stepFlag
      · exact .inr ⟨first, List.mem_cons_self, restKept first flag⟩
    · exact .inr ⟨index, List.mem_cons_of_mem first member, flag⟩

/-- A reflexive and transitive relation holds across the steps of an attester slashing. -/
theorem foldlM_slashIfSlashable_rel {config : Config}
    -- The binder `R` is a relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation `R` is reflexive.
    (refl : ∀ state, R state state)
    -- The relation `R` is transitive.
    (trans : ∀ {first second third}, R first second → R second third → R first third)
    -- Each slashing of a validator slashable in the current epoch keeps the relation.
    (slash : ∀ {state next : BeaconState preset fork} {index : ValidatorIndex}
      {validator : Validator}, getValidator state index = .ok validator →
      isSlashableValidator validator (getCurrentEpoch state) = true →
      slashValidator config state index = .ok next → R state next)
    {indices : List ValidatorIndex} {step after : BeaconState preset fork × Bool}
    -- The steps over the indices take `step` to `after`.
    (computed : indices.foldlM (slashIfSlashable config) step = .ok after) :
    -- The relation holds from the state of `step` to the state of `after`.
    R step.1 after.1 :=
  foldlM_ok_rel (fun first last => R first.1 last.1) (fun _ => refl _) trans
    (fun ⟨state, slashedAny⟩ _ _ stepped => by
      obtain ⟨run, rfl⟩ := slashIfSlashable_steps stepped
      exact run.result_of slashedAny (refl state) fun _ slashable slashed =>
        slash run.validatorOk slashable slashed) computed

/-- A valid attester slashing gives the result of its steps over the indices in both attestations.

The steps start from the state and an unset flag, and they end with the flag set. -/
theorem foldlM_slashIfSlashable_of_processAttesterSlashing {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    (slashingIndices slashing).foldlM (slashIfSlashable config) (state, false) =
      .ok (after, true) := by
  simp only [processAttesterSlashing, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨folded, slashedAny⟩, foldOk, computed⟩ := computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, rfl, rfl⟩ := computed
  exact foldOk

/-- A valid attester slashing holds two valid attestations that Casper FFG forbids together. -/
theorem processAttesterSlashing_checks {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true ∧
      isValidIndexedAttestation config checks state slashing.attestation1 = .ok true ∧
      isValidIndexedAttestation config checks state slashing.attestation2 = .ok true := by
  simp only [processAttesterSlashing, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, slashable, valid1, first, _, valid1True, valid2, second, _, valid2True, _⟩ := computed
  subst valid1True valid2True
  exact ⟨slashable, first, second⟩

/-- An attester slashing whose second vote surrounds its first is rejected. -/
theorem processAttesterSlashing_eq_error_of_surrounded {config : Config}
    {checks : SignatureChecks} {state : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    -- The source of the second vote is before the source of the first.
    (source : slashing.attestation2.data.source.epoch < slashing.attestation1.data.source.epoch)
    -- The target of the first vote is before the target of the second.
    (target : slashing.attestation1.data.target.epoch < slashing.attestation2.data.target.epoch) :
    -- The step fails with the error of data that is not slashable.
    processAttesterSlashing config checks state slashing =
      -- The error carries the source and target epochs of the first vote, then of the second.
      .error (.notSlashableData slashing.attestation1.data.source.epoch
        slashing.attestation1.data.target.epoch slashing.attestation2.data.source.epoch
        slashing.attestation2.data.target.epoch) := by
  simp only [processAttesterSlashing, isSlashableAttestationData_swap_of_surround source target]
  rfl

/-- A valid attester slashing slashes a validator that signed both attestations. -/
theorem processAttesterSlashing_slashed {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    ∃ index, index ∈ slashing.attestation1.attestingIndices.data.toList ∧
      index ∈ slashing.attestation2.attestingIndices.data.toList ∧
      slashedFlag after index = .ok true := by
  obtain ⟨_, _, flagged, -⟩ :=
    foldlM_slashIfSlashable _ (foldlM_slashIfSlashable_of_processAttesterSlashing computed)
  rcases flagged rfl with never | ⟨index, member, flag⟩
  · cases never
  · rw [slashingIndices, mem_sortedSet, List.mem_filter, decide_eq_true_iff] at member
    exact ⟨index, member.1, member.2, flag⟩

/-- A valid attester slashing changes no slashed flag at a position that none of its indices names.
-/
theorem slashedFlagAt_processAttesterSlashing {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) (position : Nat)
    (outside : ∀ index ∈ slashingIndices slashing, index.toNat ≠ position) :
    slashedFlagAt after position = slashedFlagAt state position := by
  have foldOk := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  exact (foldlM_slashIfSlashable _ foldOk).2.2.2 position outside

theorem sameSizes_processAttesterSlashing {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    SameSizes state after := by
  have foldOk := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  exact (foldlM_slashIfSlashable _ foldOk).1

end EthLib.Consensus
