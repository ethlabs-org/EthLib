module

public import EthLib.Consensus.Proofs.Transition.Totality.EpochElectra
public import EthLib.Consensus.Proofs.Transition.Totality.Quiet
public import EthLib.Consensus.Transition.Genesis

/-!
# Proofs: the hypotheses that a run of slots takes on the states it reaches

A run of slots succeeds under bounds that each epoch keeps, and under four more hypotheses.

They are not consequences of the bounds, so a run takes them as assumptions.

There are four of them:

- The signers of the first two epochs hold at most the total active balance.
- Each draw of committees and proposers ends.
- Each state from Gloas that the run reaches is sized, so that it has a root.
- A run that starts before Altair ends at an epoch within a limit.

The run applies no block, so from the third epoch no one has signed and the first bound holds.

A draw is certain to end when it meets a validator at the cap of its fork.

A leak can lower their balances or make them exit.

So the run cannot count on one staying at the cap.

Without a validator at the cap, whether a draw ends depends on the hashes.

The chance that such a draw fails is small but not zero, so the end of each draw stays a hypothesis.

Before Altair, the inactivity penalty grows with the epochs since the last finality.

It fits when the epoch is at most a limit, at least `2 * 10^6` epochs on mainnet.

A run that stays before Altair on a quiet state meets all four, since nothing is drawn there.
-/

@[expose] public section

namespace EthLib.Consensus

open Base EpochStage EpochTrace

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-! ## The draws at the cap -/

/-- The draws of an epoch transition stop at a validator at the cap, at the states they read.

Each draw reads the state that the stages before it reach.

From PQ the cap is `MAX_EFFECTIVE_BALANCE_PQ`, so the draws of proposers and payload committees
take their end as the premise. -/
structure EpochDraws (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) : Prop where
  /-- From Altair, at a sync committee period, every key that the draw reads is valid. -/
  keys : .altair ≤ fork →
    -- When the next epoch starts a sync committee period, a new committee is drawn.
    (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
    ∀ ready, run (action config checks) readyStages state = .ok ready →
      ∀ validator ∈ ready.validators.data,
        ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point
  /-- Before PQ, from Altair, at a sync committee period, a cap validator is active next epoch. -/
  sync : .altair ≤ fork ∧ fork < .pq →
    (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
    -- The state that the draw reads must hold that validator.
    ∀ ready, run (action config checks) readyStages state = .ok ready →
      ∃ validator ∈ ready.validators.data,
        isActiveValidatorAtFork fork validator (getCurrentEpoch state + 1) ∧
          validator.effectiveBalance.toNat = drawCap preset fork
  /-- From Fulu before PQ, a validator at the cap is active one epoch past the seed lookahead. -/
  proposers : .fusaka ≤ fork ∧ fork < .pq → ∀ synced,
    -- The proposers of the epoch one past the seed lookahead are drawn from this state.
    run (action config checks) (readyStages ++ [.syncCommittees]) state = .ok synced →
      ∃ validator ∈ synced.validators.data,
        isActiveValidatorAtFork fork validator
          (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) ∧
          -- From Gloas, that validator must also be unslashed.
          (.glamsterdam ≤ fork → validator.slashed = false) ∧
          validator.effectiveBalance.toNat = drawCap preset fork
  /-- From PQ, the draws of the proposers one epoch past the seed lookahead end.

  The cap of the draw is `MAX_EFFECTIVE_BALANCE_PQ`, which no validator need reach.

  So the end of the draws is the premise, as for a draw without a validator at the cap. -/
  proposersPq : .pq ≤ fork → ∀ synced,
    run (action config checks) (readyStages ++ [.syncCommittees]) state = .ok synced →
      ProposersDrawEnd synced (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)
  /-- From Gloas before PQ, in each slot of that epoch, a committee member is at the cap. -/
  ptc : .glamsterdam ≤ fork ∧ fork < .pq → ∀ moved,
    run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead]) state =
        .ok moved →
      -- The payload committees of the slots of that epoch are drawn.
      ∀ slot, computeEpochAtSlot preset slot =
          getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1 →
        ∀ members, slotCommitteeMembers moved slot = .ok members →
          ∃ index ∈ members, ∃ validator, getValidator moved index = .ok validator ∧
            validator.effectiveBalance.toNat = drawCap preset fork
  /-- From PQ, the draws of the payload committees of that epoch end, a premise as above. -/
  ptcPq : .pq ≤ fork → ∀ moved,
    run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead]) state =
        .ok moved →
      PtcDrawsEnd moved (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)
  /-- From Gloas, the state that the payload committees read holds unique attester records.

  Before PQ it holds none; from PQ, L1's `RecordsWellFormed.unique` gives it. -/
  ptcUnique : .glamsterdam ≤ fork → ∀ moved,
    run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead]) state =
        .ok moved → moved.AttesterRecordsUnique

/-- The draws of the upgrade from the fork of a state stop at a validator at the cap.

The upgrade to PQ takes the end of its draws as the premise, since its cap is the PQ maximum. -/
def UpgradeDraws (forked : ForkedBeaconState preset) : Prop :=
  match forked with
  -- The upgrade to Altair draws a sync committee.
  --
  -- Every key must pass validation.
  --
  -- A validator at the cap must be active in the next epoch.
  | ⟨.phase0, pre⟩ =>
    (∀ validator ∈ pre.validators.data,
      ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point) ∧
    ∃ validator ∈ pre.validators.data, isActiveValidator validator (getCurrentEpoch pre + 1) ∧
      validator.effectiveBalance.toNat = drawCap preset .phase0
  -- The upgrade to Fulu draws the proposers of the epochs up to the seed lookahead.
  --
  -- In each such epoch a validator at the cap must be active.
  | ⟨.pectra, pre⟩ =>
    ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat, ∃ validator ∈ pre.validators.data,
      isActiveValidator validator (getCurrentEpoch pre + offset.toUInt64) ∧
        validator.effectiveBalance.toNat = drawCap preset .pectra
  -- The upgrade to Gloas draws the payload committees of the slots of those epochs.
  --
  -- In each slot, one member of the beacon committees must be at the cap.
  | ⟨.fusaka, pre⟩ =>
    ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat, ∀ slot,
      computeEpochAtSlot preset slot = getCurrentEpoch pre + offset.toUInt64 →
      ∀ members, slotCommitteeMembers pre slot = .ok members →
        ∃ index ∈ members, ∃ validator, getValidator pre index = .ok validator ∧
          validator.effectiveBalance.toNat = drawCap preset .fusaka
  -- The upgrade to PQ draws the proposers of its epoch and the lookahead on the upgraded state.
  --
  -- It needs a registered validator in each of these epochs, as fork.md:79 states.
  --
  -- The cap of the draw is `MAX_EFFECTIVE_BALANCE_PQ`, above any Heze balance.
  --
  -- So the end of the draws on the upgraded registry is the premise.
  | ⟨.hegota, pre⟩ =>
    PqUpgradeReady pre ∧
      ∀ delay out, computeValidators delay pre = .ok out →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          ∀ post : BeaconState preset .pq, post.validators.data = out →
            post.randaoMixes.elements = pre.randaoMixes.elements →
            (post.validatorPqRegistrations (by decide)).data =
              (pre.validatorPqRegistrations (by decide)).data →
            ProposersDrawEnd post (getCurrentEpoch pre + offset.toUInt64)
  | _ => True

/-- The states that the upgrades due at a slot pass through, from a given state.

The given state is one of them, and so is the result of each due upgrade from one of them. -/
inductive UpgradesPass (config : Config) (checks : SignatureChecks) :
    ForkedBeaconState preset → ForkedBeaconState preset → Prop
  | refl (forked : ForkedBeaconState preset) : UpgradesPass config checks forked forked
  | step {forked reached : ForkedBeaconState preset}
      {next : {post : ForkedBeaconState preset // forked.fork < post.fork}}
      (due : upgradeDue config forked = true)
      (computed : upgradeNext config checks forked = .ok next)
      (rest : UpgradesPass config checks next.val reached) :
      UpgradesPass config checks forked reached

/-- The draws of a run of slots stop at a validator at the cap, at each state they read.

Each state that the run reaches before its end must allow the draws of its next slot.

At the end of an epoch, the epoch transition reads the state with the roots of the slot cached.

The upgrades due at the next slot read the states they pass through. -/
def DrawsAtCap (config : Config) (checks : SignatureChecks) (forked : ForkedBeaconState preset)
    (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    ((reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot reached.state = .ok cached → EpochDraws config checks cached) ∧
    ∀ advanced, advanceSlot config checks reached.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨reached.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → UpgradeDraws upgrading

/-! ## The draws end -/

/-- The draws of an epoch transition end, at the states they read.

Each draw reads the state that the stages before it reach.

Each draw must end under the bounds that the run proves on the state it reads.

From Altair, at a sync committee period, every key of the state it reads must also be valid. -/
structure EpochDrawsEnd (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) : Prop where
  /-- From Altair, at a sync committee period, every key that the draw reads is valid. -/
  keys : .altair ≤ fork →
    (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
    ∀ ready, run (action config checks) readyStages state = .ok ready →
      ∀ validator ∈ ready.validators.data,
        ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point
  /-- Before PQ, from Altair, at a sync committee period, the draw of the next committee ends. -/
  sync : .altair ≤ fork ∧ fork < .pq →
    (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
    ∀ ready, run (action config checks) readyStages state = .ok ready →
      -- No effective balance is above the cap of the draw.
      --
      -- The registry holds at most `2^40` validators.
      --
      -- The size of a sync committee, times the validators, is below `2^64`.
      (∀ validator ∈ ready.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap preset fork) →
      ready.validators.data.size ≤ 2 ^ 40 →
      preset.SYNC_COMMITTEE_SIZE.toNat * ready.validators.data.size < 2 ^ 64 →
      SyncDrawEnds ready (getCurrentEpoch state + 1)
  /-- From Fulu, the draws of the proposers one epoch past the seed lookahead end. -/
  proposers : .fusaka ≤ fork → ∀ synced,
    run (action config checks) (readyStages ++ [.syncCommittees]) state = .ok synced →
      -- No effective balance is above the cap of the draw.
      --
      -- The registry holds at most `2^40` validators.
      (∀ validator ∈ synced.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap preset fork) →
      synced.validators.data.size ≤ 2 ^ 40 →
      ProposersDrawEnd synced (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)
  /-- From Gloas, the draws of the payload committees of that epoch end. -/
  ptc : .glamsterdam ≤ fork → ∀ moved,
    run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead]) state =
        .ok moved →
      -- No effective balance is above the cap of the draw.
      --
      -- The registry holds at most `2^40` validators.
      --
      -- The size of a payload committee of the fork, times the validators, is below `2^64`.
      (∀ validator ∈ moved.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap preset fork) →
      moved.validators.data.size ≤ 2 ^ 40 →
      (ptcSize preset fork).toNat * moved.validators.data.size < 2 ^ 64 →
      PtcDrawsEnd moved (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)
  /-- From Gloas, the state that the payload committees read holds unique attester records. -/
  ptcUnique : .glamsterdam ≤ fork → ∀ moved,
    run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead]) state =
        .ok moved → moved.AttesterRecordsUnique

/-- The draws of the upgrade from the fork of a state end, under the bounds that it reads.

Each draw ends under the bounds that it reads. -/
def UpgradeDrawsEnd (forked : ForkedBeaconState preset) : Prop :=
  match forked with
  -- The upgrade to Altair draws a sync committee.
  --
  -- Every key must also pass validation.
  | ⟨.phase0, pre⟩ =>
    (∀ validator ∈ pre.validators.data,
      ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point) ∧
    -- No effective balance is above the cap of the draw.
    --
    -- The registry holds at most `2^40` validators.
    --
    -- The size of a sync committee, times the validators, is below `2^64`.
    ((∀ validator ∈ pre.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap preset .phase0) →
      pre.validators.data.size ≤ 2 ^ 40 →
      preset.SYNC_COMMITTEE_SIZE.toNat * pre.validators.data.size < 2 ^ 64 →
      SyncDrawEnds pre (getCurrentEpoch pre + 1))
  -- The upgrade to Fulu draws the proposers of the epochs up to the seed lookahead.
  | ⟨.pectra, pre⟩ =>
    ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
      -- No effective balance is above the cap of the draw.
      --
      -- The registry holds at most `2^40` validators.
      (∀ validator ∈ pre.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap preset .pectra) →
      pre.validators.data.size ≤ 2 ^ 40 →
      ProposersDrawEnd pre (getCurrentEpoch pre + offset.toUInt64)
  -- The upgrade to Gloas draws the payload committees of the slots of those epochs.
  | ⟨.fusaka, pre⟩ =>
    ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
      -- No effective balance is above the cap of the draw.
      --
      -- The registry holds at most `2^40` validators.
      --
      -- The size of a payload committee, times the validators, is below `2^64`.
      (∀ validator ∈ pre.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap preset .fusaka) →
      pre.validators.data.size ≤ 2 ^ 40 →
      preset.PTC_SIZE.toNat * pre.validators.data.size < 2 ^ 64 →
      PtcDrawsEnd pre (getCurrentEpoch pre + offset.toUInt64)
  -- The upgrade to PQ draws the proposers of its epoch and the lookahead on the upgraded state.
  --
  -- It needs a registered validator in each of these epochs, as fork.md:79 states.
  --
  -- Given one, the draws on the upgraded registry end.
  | ⟨.hegota, pre⟩ =>
    PqUpgradeReady pre ∧
      ∀ delay out, computeValidators delay pre = .ok out →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          -- A registered, unslashed validator is active in the epoch, as the upgrade leaves it.
          (∃ (i : Nat) (v : Validator), pre.validators.data[i]? = some v ∧
            (pqRegisteredIndices pre).contains i = true ∧ v.slashed = false ∧
            isActiveValidator (computeRegisteredValidator pre v)
              (getCurrentEpoch pre + offset.toUInt64) = true) →
          -- No effective balance is above the cap of the draw.
          --
          -- The registry holds at most `2^40` validators.
          (∀ validator ∈ out, validator.effectiveBalance.toNat ≤ drawCap preset .pq) →
          out.size ≤ 2 ^ 40 →
          ∀ post : BeaconState preset .pq, post.validators.data = out →
            post.randaoMixes.elements = pre.randaoMixes.elements →
            (post.validatorPqRegistrations (by decide)).data =
              (pre.validatorPqRegistrations (by decide)).data →
            ProposersDrawEnd post (getCurrentEpoch pre + offset.toUInt64)
  | _ => True

/-- The draws of a run of slots end, at each state they read.

This holds when each draw meets a validator at the cap of its fork.

Without one, whether a draw ends depends on the hashes, so it stays a hypothesis. -/
def DrawsEnd (config : Config) (checks : SignatureChecks) (forked : ForkedBeaconState preset)
    (count : Nat) : Prop :=
  -- A leak can lower the balances of the validators at the cap, or make them exit.
  --
  -- So the run cannot count on one staying at the cap.
  --
  -- Without a validator at the cap, whether a draw ends depends on the hashes.
  --
  -- Take the random oracle model, and a search of at most `2^32` members.
  --
  -- The search fails with chance below `2^-128`.
  --
  -- That needs a fresh cache and at least one candidate.
  --
  -- That bound is not a deterministic fact.
  --
  -- No theorem sums it over the draws of a run.
  --
  -- Each state that the run reaches before its end must let the draws of its next slot end.
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    -- At the end of an epoch, the epoch transition reads the state.
    --
    -- The roots of the slot are cached in that state.
    ((reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot reached.state = .ok cached → EpochDrawsEnd config checks cached) ∧
    -- The upgrades due at the next slot read the states they pass through.
    ∀ advanced, advanceSlot config checks reached.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨reached.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → UpgradeDrawsEnd upgrading

/-- Each state from Gloas that a run of slots reaches before its end is sized, so it has a root.

Before Gloas the preset bounds every count of a state.

From Gloas the lists that EIP-7688 makes progressive have no limit, so this stays a hypothesis. -/
def StatesSized (config : Config) (checks : SignatureChecks) (forked : ForkedBeaconState preset)
    (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    .glamsterdam ≤ reached.fork → Serialization.Ssz.SszType.Sized reached.state

/-- Before PQ, an active validator of a bounded registry is attesting at its index. -/
private theorem attestingWitness_of_lt {state : BeaconState preset fork} {epoch : Epoch}
    {cap : Nat} (before : fork < .pq) (few : state.validators.data.size ≤ 2 ^ 40)
    (full : ∃ validator ∈ state.validators.data,
      isActiveValidatorAtFork fork validator epoch ∧ validator.effectiveBalance.toNat = cap) :
    ∃ index validator, state.validators.data[index.toNat]? = some validator ∧
      isAttestingAtFork state index validator epoch = true ∧
      validator.effectiveBalance.toNat = cap := by
  obtain ⟨validator, member, active, atCap⟩ := full
  obtain ⟨position, inside, rfl⟩ := Array.getElem_of_mem member
  have positionNat : (UInt64.ofNat position).toNat = position :=
    UInt64.toNat_ofNat_of_lt' (by
      have : UInt64.size = 2 ^ 64 := rfl
      omega)
  refine ⟨UInt64.ofNat position, _, ?_, ?_, atCap⟩
  · rw [positionNat, Array.getElem?_eq_getElem inside]
  · rw [isAttestingAtFork_of_lt before]
    exact active

/-- The draws of an epoch end when each meets a validator at the cap of its fork.

The products of each draw fit in 64 bits. -/
theorem EpochDraws.drawsEnd {state : BeaconState preset fork} (fits : DrawFits preset fork)
    (draws : EpochDraws config checks state) : EpochDrawsEnd config checks state where
  keys := draws.keys
  sync during boundary ready ran capped few room :=
    SyncDrawEnds.of_atCap fits capped (BeaconState.attesterRecordsUnique_of_lt during.2 ready)
      (attestingWitness_of_lt during.2 few (draws.sync during boundary ready ran)) few room
  proposers fulu synced ran capped few := by
    by_cases pq : .pq ≤ fork
    · exact draws.proposersPq pq synced ran
    obtain ⟨validator, member, active, unslashed, atCap⟩ :=
      draws.proposers ⟨fulu, Nat.lt_of_not_le pq⟩ synced ran
    exact ProposersDrawEnd.of_atCap fits capped
      ⟨validator, member, active, unslashed, fun late => absurd late pq, atCap⟩ few
  ptc gloas moved ran capped few room := by
    by_cases pq : .pq ≤ fork
    · exact draws.ptcPq pq moved ran
    exact PtcDrawsEnd.of_atCap fits capped (draws.ptc ⟨gloas, Nat.lt_of_not_le pq⟩ moved ran)
      few room (draws.ptcUnique gloas moved ran)
  ptcUnique := draws.ptcUnique

/-- The draws of an upgrade end when each meets a validator at the cap of its fork.

The upgrade to PQ takes their end as given.

The products of each draw fit in 64 bits. -/
theorem UpgradeDraws.drawsEnd {forked : ForkedBeaconState preset}
    (fits : ∀ fork, DrawFits preset fork) (draws : UpgradeDraws forked) :
    UpgradeDrawsEnd forked := by
  obtain ⟨fork, pre⟩ := forked
  cases fork with
  | phase0 =>
    obtain ⟨keys, full⟩ := draws
    -- Before PQ, activity at the fork is plain activity.
    exact ⟨keys, fun capped few room => SyncDrawEnds.of_atCap (fits _) capped
      (BeaconState.attesterRecordsUnique_of_lt (by decide) pre)
      (attestingWitness_of_lt (by decide) few full) few room⟩
  | pectra =>
    -- Before Gloas no candidate is dropped for being slashed.
    exact fun offset le capped few => ProposersDrawEnd.of_atCap (fits _) capped
      (by
        obtain ⟨validator, member, active, atCap⟩ := draws offset le
        -- Before PQ, activity at the fork is plain activity.
        exact ⟨validator, member,
          (by rw [isActiveValidatorAtFork_before_pq (by decide)]; exact active),
          fun gloas => absurd gloas (by decide), fun pq => absurd pq (by decide), atCap⟩)
      few
  | fusaka =>
    exact fun offset le capped few room =>
      -- Before PQ, a payload timeliness committee has `PTC_SIZE` members.
      PtcDrawsEnd.of_atCap (fits _) capped (draws offset le) few (by
        have early : ¬ Fork.pq ≤ Fork.fusaka := by decide
        simpa [ptcSize, early] using room)
        (BeaconState.attesterRecordsUnique_of_lt (by decide) pre)
  | glamsterdam => exact draws
  | hegota =>
    exact ⟨draws.1, fun delay out outOk offset le _ _ _ post validators mixes registrations =>
      draws.2 delay out outOk offset le post validators mixes registrations⟩
  | _ => trivial

/-- The draws of a run end when each meets a validator at the cap of its fork.

The products of each draw fit in 64 bits. -/
theorem DrawsAtCap.drawsEnd {forked : ForkedBeaconState preset} {count : Nat}
    (fits : ∀ fork, DrawFits preset fork) (draws : DrawsAtCap config checks forked count) :
    DrawsEnd config checks forked count := fun steps lt reached advanced =>
  ⟨fun last cached ok => ((draws steps lt reached advanced).1 last cached ok).drawsEnd (fits _),
    fun next ok upgrading pass due =>
      ((draws steps lt reached advanced).2 next ok upgrading pass due).drawsEnd fits⟩

/-! ## The signers of the first two epochs -/

/-- In the first two epochs of a run, the signers hold at most the total active balance.

The condition reads the state at the end of each of those epochs, with the roots cached. -/
def SignersEarly (config : Config) (checks : SignatureChecks) (forked : ForkedBeaconState preset)
    (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    -- A validator that exits at the epoch boundary still counts as a signer but is not active.
    --
    -- The run applies no block, so from the third epoch no one has signed and the bound holds.
    (getCurrentEpoch reached.state).toNat < (getCurrentEpoch forked.state).toNat + 2 →
    (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot reached.state = .ok cached → SignersWithinActive cached

/-! ## The epochs before Altair -/

/-- The largest epoch at which the penalties before Altair fit in 64 bits.

The penalties of a validator are at most seven base rewards of the largest cap.

The inactivity penalty multiplies the balance by the epochs since the last finality, then divides.

That count is at most the epoch, so the cap times the epoch must fit with the seven rewards. -/
def Preset.epochLimitBeforeAltair (preset : Preset) : Nat :=
  (2 ^ 64 - 1 - 7 * preset.baseRewardBoundBeforeAltair preset.largestEffectiveBalance) /
    preset.largestEffectiveBalance

/-- When seven base rewards fit, the penalties before Altair fit in 64 bits up to the limit. -/
theorem Preset.penalties_lt_of_le_epochLimitBeforeAltair {preset : Preset} {epochBound : Nat}
    (within : epochBound ≤ preset.epochLimitBeforeAltair)
    (rewards : 7 * preset.baseRewardBoundBeforeAltair preset.largestEffectiveBalance < 2 ^ 64) :
    7 * preset.baseRewardBoundBeforeAltair preset.largestEffectiveBalance +
      preset.largestEffectiveBalance * epochBound < 2 ^ 64 := by
  -- The cap times the limit is at most the room left by the seven rewards.
  have scaled := Nat.mul_le_mul_left preset.largestEffectiveBalance within
  have floor := Nat.mul_div_le (2 ^ 64 - 1 -
    7 * preset.baseRewardBoundBeforeAltair preset.largestEffectiveBalance)
    preset.largestEffectiveBalance
  unfold Preset.epochLimitBeforeAltair at scaled
  omega

/-- On mainnet, the limit before Altair is at least `2 * 10^6` epochs, about 24 years.

It reads the largest cap of every fork, the 8192 ETH of PQ. -/
theorem Preset.epochLimitBeforeAltair_mainnet :
    2000000 ≤ Preset.mainnet.epochLimitBeforeAltair := by
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.epochLimitBeforeAltair, Preset.baseRewardBoundBeforeAltair, root]
  decide

/-- The largest effective balance that the limit before Altair reads at a fork.

Before PQ use master's maximum over all pre-PQ forks; from PQ use the current all-fork maximum.

It is not the cap of the fork itself: Phase 0 reads 2048 ETH, though its cap is 32 ETH. -/
def Preset.largestEffectiveBalanceAt (preset : Preset) (fork : Base.Fork) : Nat :=
  if .pq ≤ fork then preset.largestEffectiveBalance
  else max preset.MAX_EFFECTIVE_BALANCE.toNat
    (max preset.MIN_ACTIVATION_BALANCE.toNat preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)

/-- The limit before Altair, read at `largestEffectiveBalanceAt`.

Before PQ it reads master's maximum over all pre-PQ forks; from PQ, the current all-fork maximum.
-/
def Preset.epochLimitBeforeAltairAt (preset : Preset) (fork : Base.Fork) : Nat :=
  (2 ^ 64 - 1 -
      7 * preset.baseRewardBoundBeforeAltair (preset.largestEffectiveBalanceAt fork)) /
    preset.largestEffectiveBalanceAt fork

/-- From PQ, the limit read at the fork is the limit before Altair. -/
theorem Preset.epochLimitBeforeAltairAt_of_pq {preset : Preset} {fork : Base.Fork}
    (pq : .pq ≤ fork) : preset.epochLimitBeforeAltairAt fork = preset.epochLimitBeforeAltair := by
  simp only [Preset.epochLimitBeforeAltairAt, Preset.largestEffectiveBalanceAt, pq, ↓reduceIte,
    Preset.epochLimitBeforeAltair]

/-- Before PQ, the limit read at a fork does not depend on the fork. -/
theorem Preset.epochLimitBeforeAltairAt_eq_of_lt_pq {preset : Preset} {f g : Base.Fork}
    (early : f < .pq) (earlier : g < .pq) :
    preset.epochLimitBeforeAltairAt f = preset.epochLimitBeforeAltairAt g := by
  have notF : ¬Fork.pq ≤ f := Nat.not_le_of_lt early
  have notG : ¬Fork.pq ≤ g := Nat.not_le_of_lt earlier
  simp only [Preset.epochLimitBeforeAltairAt, Preset.largestEffectiveBalanceAt, notF, notG,
    ↓reduceIte]

/-- On mainnet, for a fork before PQ, the limit is at least `9 * 10^6` epochs, about 109 years.

This is the old statement: the largest cap before PQ is the 2048 ETH of Electra. -/
theorem Preset.epochLimitBeforeAltairAt_mainnet_of_lt_pq {fork : Base.Fork}
    (before : fork < .pq) : 9000000 ≤ Preset.mainnet.epochLimitBeforeAltairAt fork := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt before
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.epochLimitBeforeAltairAt, Preset.largestEffectiveBalanceAt, notPq,
    ↓reduceIte, Preset.baseRewardBoundBeforeAltair, root]
  decide

/-- When seven base rewards fit, the penalties before Altair fit up to the limit read at a fork.

It is `penalties_lt_of_le_epochLimitBeforeAltair` at `largestEffectiveBalanceAt`. -/
theorem Preset.penalties_lt_of_le_epochLimitBeforeAltairAt {preset : Preset} {fork : Base.Fork}
    {epochBound : Nat} (within : epochBound ≤ preset.epochLimitBeforeAltairAt fork)
    (rewards : 7 * preset.baseRewardBoundBeforeAltair (preset.largestEffectiveBalanceAt fork) <
      2 ^ 64) :
    7 * preset.baseRewardBoundBeforeAltair (preset.largestEffectiveBalanceAt fork) +
      preset.largestEffectiveBalanceAt fork * epochBound < 2 ^ 64 := by
  -- The cap times the limit is at most the room left by the seven rewards.
  have scaled := Nat.mul_le_mul_left (preset.largestEffectiveBalanceAt fork) within
  have floor := Nat.mul_div_le (2 ^ 64 - 1 -
    7 * preset.baseRewardBoundBeforeAltair (preset.largestEffectiveBalanceAt fork))
    (preset.largestEffectiveBalanceAt fork)
  unfold Preset.epochLimitBeforeAltairAt at scaled
  omega

/-- The largest effective balance read at a fork is at most the largest of every fork. -/
theorem Preset.largestEffectiveBalanceAt_le (preset : Preset) (fork : Base.Fork) :
    preset.largestEffectiveBalanceAt fork ≤ preset.largestEffectiveBalance := by
  unfold Preset.largestEffectiveBalanceAt Preset.largestEffectiveBalance
  split <;> omega

/-- The limit read at a fork is at least the fork-free limit, when the balance it reads is positive.

It reads a smaller largest effective balance, so it divides less room by less. -/
theorem Preset.epochLimitBeforeAltair_le_At {preset : Preset} {fork : Base.Fork}
    (positive : 0 < preset.largestEffectiveBalanceAt fork) :
    preset.epochLimitBeforeAltair ≤ preset.epochLimitBeforeAltairAt fork := by
  have le := preset.largestEffectiveBalanceAt_le fork
  -- Seven base rewards at the smaller balance leave at least as much room.
  have bound : preset.baseRewardBoundBeforeAltair (preset.largestEffectiveBalanceAt fork) ≤
      preset.baseRewardBoundBeforeAltair preset.largestEffectiveBalance :=
    Nat.div_le_div_right (Nat.div_le_div_right (Nat.mul_le_mul_right _ le))
  unfold Preset.epochLimitBeforeAltair Preset.epochLimitBeforeAltairAt
  exact Nat.div_le_div (by omega) le (Nat.pos_iff_ne_zero.mp positive)

/-- A run that starts before Altair ends at an epoch within the limit before Altair.

Before Altair, the inactivity penalty grows with the epochs since the last finality.

It fits when the epoch is at most the limit read at the fork of the start.

Before PQ that limit is at least `9 * 10^6` epochs on mainnet. -/
def EpochLimitBeforeAltair (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  forked.fork < .altair →
    (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤
      preset.epochLimitBeforeAltairAt forked.fork

/-! ## The four hold together -/

/-- Before the Altair fork epoch, no upgrade is due from Phase 0. -/
private theorem upgradeDue_phase0 {state : BeaconState preset .phase0}
    (before : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat < config.ALTAIR_FORK_EPOCH.toNat) :
    upgradeDue config (⟨.phase0, state⟩ : ForkedBeaconState preset) = false := by
  simp only [upgradeDue, Config.nextFork, Option.any_some, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  refine .inr fun same => ?_
  have epoch : (computeEpochAtSlot preset state.slot).toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div]
  rw [same] at epoch
  omega

/-- The caching of a slot keeps the absence of signers. -/
private theorem Quiet.of_processSlot {state cached : BeaconState preset fork}
    (quiet : Quiet state) (computed : processSlot state = .ok cached) : Quiet cached := by
  obtain ⟨_, rfl⟩ := processSlot_ok computed
  exact quiet

/-- A run before the Altair fork epoch stays at Phase 0 and moves the slot by its length.

It also keeps the absence of signers. -/
private theorem advanceSlotsAcross_quiet : ∀ (steps : Nat) {state : BeaconState preset .phase0}
    {reached : ForkedBeaconState preset}, Quiet state →
    (state.slot.toNat + steps) / preset.SLOTS_PER_EPOCH.toNat < config.ALTAIR_FORK_EPOCH.toNat →
    advanceSlotsAcross config checks steps ⟨.phase0, state⟩ = .ok reached →
    ∃ ended : BeaconState preset .phase0, reached = ⟨.phase0, ended⟩ ∧
      ended.slot.toNat = state.slot.toNat + steps ∧ Quiet ended
  | 0, state, reached, quiet, _, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    exact ⟨state, computed.symm, rfl, quiet⟩
  | steps + 1, state, reached, quiet, before, computed => by
    simp only [advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp nextOk
    have slot : advanced.slot.toNat = state.slot.toNat + 1 := advanceSlot_slot advancedOk
    -- The next slot is still before the fork epoch, so no upgrade runs.
    have notDue : upgradeDue config (⟨.phase0, advanced⟩ : ForkedBeaconState preset) = false :=
      upgradeDue_phase0 (Nat.lt_of_le_of_lt (Nat.div_le_div_right (by omega)) before)
    rw [processUpgrades_of_not_due notDue, Except.ok.injEq] at upgraded
    subst upgraded
    obtain ⟨ended, same, endedSlot, endedQuiet⟩ := advanceSlotsAcross_quiet steps
      (Quiet.of_advanceSlot quiet advancedOk)
      (by rwa [slot, Nat.add_right_comm, Nat.add_assoc]) rest
    exact ⟨ended, same, by omega, endedQuiet⟩

/-- A run that stays before Altair, from a state where no one has signed, meets all four.

It meets the draws in their form at the cap, which gives the end of each draw.

That shows only that the three are consistent, not that the draws from Altair can be met. -/
theorem runHypotheses_of_quiet {state : BeaconState preset .phase0} {count : Nat}
    (quiet : Quiet state)
    (before : (state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat <
      config.ALTAIR_FORK_EPOCH.toNat)
    (limit : (state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤
      preset.epochLimitBeforeAltairAt .phase0) :
    -- No one signs in the run, so the signers hold at most the total active balance.
    SignersEarly config checks ⟨.phase0, state⟩ count ∧
      -- An epoch before Altair draws nothing.
      --
      -- No upgrade is due before the Altair fork epoch.
      DrawsAtCap config checks ⟨.phase0, state⟩ count ∧
      -- The run stays at Phase 0, so it reaches no state of Gloas.
      StatesSized config checks ⟨.phase0, state⟩ count ∧
      -- The run ends at an epoch within the limit before Altair.
      EpochLimitBeforeAltair (preset := preset) ⟨.phase0, state⟩ count := by
  -- Every slot the run reaches before its end stays before the fork epoch.
  have early : ∀ {slot}, slot ≤ state.slot.toNat + count →
      slot / preset.SLOTS_PER_EPOCH.toNat < config.ALTAIR_FORK_EPOCH.toNat :=
    fun within => Nat.lt_of_le_of_lt (Nat.div_le_div_right within) before
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro steps short reached computed _ _ cached cachedOk
    obtain ⟨ended, rfl, -, endedQuiet⟩ :=
      advanceSlotsAcross_quiet steps quiet (early (by omega)) computed
    exact (endedQuiet.of_processSlot cachedOk).signers
  · intro steps short reached computed
    obtain ⟨ended, rfl, endedSlot, -⟩ :=
      advanceSlotsAcross_quiet steps quiet (early (by omega)) computed
    -- At Phase 0 an epoch draws nothing.
    refine ⟨fun _ _ _ => ⟨fun altair => absurd altair (by decide : ¬ Fork.altair ≤ .phase0),
      fun during => absurd during.1 (by decide : ¬ Fork.altair ≤ .phase0),
      fun during => absurd during.1 (by decide : ¬ Fork.fusaka ≤ .phase0),
      fun pq => absurd pq (by decide : ¬ Fork.pq ≤ .phase0),
      fun during => absurd during.1 (by decide : ¬ Fork.glamsterdam ≤ .phase0),
      fun pq => absurd pq (by decide : ¬ Fork.pq ≤ .phase0),
      fun gloas => absurd gloas (by decide : ¬ Fork.glamsterdam ≤ .phase0)⟩, ?_⟩
    intro advanced advancedOk upgrading passes due
    have slot : advanced.slot.toNat = ended.slot.toNat + 1 := advanceSlot_slot advancedOk
    have notDue : upgradeDue config (⟨.phase0, advanced⟩ : ForkedBeaconState preset) = false :=
      upgradeDue_phase0 (early (by omega))
    -- With no upgrade due, the upgrades pass through the state alone.
    cases passes with
    | refl => exact (Bool.false_ne_true (notDue.symm.trans due)).elim
    | step stepDue => exact (Bool.false_ne_true (notDue.symm.trans stepDue)).elim
  · intro steps short reached computed gloas
    obtain ⟨ended, rfl, -, -⟩ :=
      advanceSlotsAcross_quiet steps quiet (early (by omega)) computed
    exact absurd gloas (by decide : ¬Fork.glamsterdam ≤ .phase0)
  · exact fun _ => limit

/-- The empty state at genesis, before any deposit, is quiet. -/
theorem emptyGenesisState_quiet (before : fork < .altair) (genesisTime : UInt64)
    (eth1BlockHash : Hash32) (depositCount : UInt64) (bodyRoot : Root) :
    Quiet (emptyGenesisState (preset := preset) config before genesisTime eth1BlockHash
      depositCount bodyRoot) := by
  -- Both lists of attestations are empty, and no participation exists before Altair.
  have never : ¬ .altair ≤ fork := fun altair => absurd (Nat.lt_of_lt_of_le before altair) (by simp)
  exact ⟨⟨fun _ => rfl, fun altair => absurd altair never⟩, fun _ => rfl,
    fun altair => absurd altair never⟩

/-- On mainnet, a run from a quiet state before Altair meets all four, up to the Altair fork.

It meets the draws in their form at the cap. -/
theorem runHypotheses_mainnet {state : BeaconState Preset.mainnet .phase0} {count : Nat}
    (quiet : Quiet state)
    (before : (state.slot.toNat + count) / 32 < 74240) :
    SignersEarly Config.mainnet checks ⟨.phase0, state⟩ count ∧
      DrawsAtCap Config.mainnet checks ⟨.phase0, state⟩ count ∧
      StatesSized Config.mainnet checks ⟨.phase0, state⟩ count ∧
      EpochLimitBeforeAltair (preset := Preset.mainnet) ⟨.phase0, state⟩ count := by
  have epochLength : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := rfl
  have altair : Config.mainnet.ALTAIR_FORK_EPOCH.toNat = 74240 := rfl
  have limit := Preset.epochLimitBeforeAltairAt_mainnet_of_lt_pq (fork := .phase0) (by decide)
  exact runHypotheses_of_quiet quiet (by rw [epochLength, altair]; exact before)
    (by rw [epochLength]; omega)

end EthLib.Consensus
