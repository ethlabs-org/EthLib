module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.DriftBoundPq
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointMembership
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinPostBookings
public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq
import EthLib.Consensus.Proofs.PlausibleLivenessSteps
import EthLib.Consensus.Proofs.Transition.InactivityLeakCore
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock
import Batteries.Data.UInt

/-!
# The exits that land in a window from PQ

The membership law prices each key at its least held price on a tail, `minWeight`.

A key held at any state of a tail is priced at most at its effective balance there.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Uint64 Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A tail starting at or after Izar adds no registration check to the shared prefix. -/
theorem registrationsPossessed_append_of_izar {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) (izar : .pq ≤ x.fork)
    (possessed : shared.RegistrationsPossessed) : (shared.append tail).RegistrationsPossessed := by
  have suffix := tail.registrationsPossessed_of_uncrossed (.of_izar_le izar)
  induction tail with
  | nil => exact possessed
  | snoc pre step ih =>
    rw [Run.RegistrationsPossessed] at suffix
    exact ⟨ih suffix.1, suffix.2⟩

/-- A key that a tail prices keeps a price, at most that one, on any longer tail. -/
theorem minWeight_append_le {x m y : ForkedBeaconState preset} (pre : Run config checks x m)
    (rest : Run config checks m y) {k : BLSPubkey} {w : Nat} (priced : minWeight pre k = some w) :
    ∃ w', minWeight (pre.append rest) k = some w' ∧ w' ≤ w := by
  induction rest with
  | nil => exact ⟨w, priced, le_rfl⟩
  | snoc rest step ih =>
    obtain ⟨w', eq, le⟩ := ih
    show ∃ w'', minWeight ((pre.append rest).snoc step) k = some w'' ∧ w'' ≤ w
    simp only [minWeight, eq]
    split
    · exact ⟨_, rfl, (min_le_left _ _).trans le⟩
    · exact ⟨w', rfl, le⟩

/-- A key that a tail's state `m` holds is priced at most at its effective balance at `m`.

The tail may go on past `m`. -/
theorem minWeight_le_of_held {x m y : ForkedBeaconState preset} (pre : Run config checks x m)
    (rest : Run config checks m y) {k : BLSPubkey} (held : k ∈ heldRefKeys m.state) :
    (minWeight (pre.append rest) k).getD 0 ≤ effectiveWeight m.state k := by
  -- The tail up to `m` prices the key at most at its balance at `m`.
  obtain ⟨w, priced, le⟩ : ∃ w, minWeight pre k = some w ∧ w ≤ effectiveWeight m.state k := by
    cases pre with
    | nil => exact ⟨_, by simp [minWeight, held], le_rfl⟩
    | snoc pre step =>
      simp only [minWeight, held, ite_true]
      cases minWeight pre k <;> simp
  obtain ⟨w', eq, le'⟩ := minWeight_append_le pre rest priced
  rw [eq, Option.getD_some]
  exact le'.trans le

/-- **Keys priced at a held state cost at most that price.**

Take keys that a state of a tail holds, each priced at its effective balance there.

Their least held prices sum to at most their prices. -/
theorem minWeight_sum_le_held {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (keys : Finset BLSPubkey) (price : BLSPubkey → Nat)
    (priced : ∀ k ∈ keys, ∃ (m : ForkedBeaconState preset) (pre : Run config checks x m)
      (rest : Run config checks m y), pre.append rest = tail ∧ k ∈ heldRefKeys m.state ∧
        price k = effectiveWeight m.state k) :
    ∑ k ∈ keys, (minWeight tail k).getD 0 ≤ ∑ k ∈ keys, price k := by
  refine Finset.sum_le_sum fun k member => ?_
  obtain ⟨m, pre, rest, rfl, held, eq⟩ := priced k member
  rw [eq]
  exact minWeight_le_of_held pre rest held

/-- **A departure charge of a run is charged at a state of the run.**

The run splits at the charging step's input `m`.

The charge's amount is the effective balance of its validator at `m`. -/
theorem Run.departureCharge_at {x y : ForkedBeaconState preset} (run : Run config checks x y)
    {charge : DepartureCharge} (member : charge ∈ run.departureCharges) :
    ∃ (m : ForkedBeaconState preset) (pre : Run config checks x m) (rest : Run config checks m y),
      pre.append rest = run ∧ ∃ v, m.state.validators.data[charge.index]? = some v ∧
        v.exitEpoch = FAR_FUTURE_EPOCH ∧ charge.amount = v.effectiveBalance.toNat := by
  induction run with
  | nil => simp [Run.departureCharges] at member
  | @snoc middle last pre step ih =>
    rcases List.mem_append.mp member with earlier | here
    · obtain ⟨m, pre', rest, split, found⟩ := ih earlier
      exact ⟨m, pre', rest.snoc step, by rw [← split]; rfl, found⟩
    · refine ⟨middle, pre, Run.nil.snoc step, rfl, ?_⟩
      unfold Step.departureCharges at here
      obtain ⟨⟨v, i⟩, inList, made⟩ := List.mem_filterMap.mp here
      have read : middle.state.validators.data[i]? = some v := by
        simpa using List.mem_zipIdx_iff_getElem?.mp inList
      dsimp only at made
      split at made
      · cases made
      · split at made
        · rename_i set
          cases Option.some.inj made
          exact ⟨v, read, beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ set).1, rfl⟩
        · cases made

/-- **A departure charge of a run is made by one of its steps, which sets the exit.**

The run splits at the charging step, from `m` to `a`.

The validator has no exit at `m` and one at `a`, and the charge's amount is its balance at `m`. -/
theorem Run.departureCharge_at_step {x y : ForkedBeaconState preset} (run : Run config checks x y)
    {charge : DepartureCharge} (member : charge ∈ run.departureCharges) :
    ∃ (m a : ForkedBeaconState preset) (pre : Run config checks x m)
      (step : Step config checks m a) (rest : Run config checks a y),
      (pre.snoc step).append rest = run ∧ ∃ v, m.state.validators.data[charge.index]? = some v ∧
        v.exitEpoch = FAR_FUTURE_EPOCH ∧ charge.amount = v.effectiveBalance.toNat ∧
        ∃ w, a.state.validators.data[charge.index]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  induction run with
  | nil => simp [Run.departureCharges] at member
  | @snoc middle last pre step ih =>
    rcases List.mem_append.mp member with earlier | here
    · obtain ⟨m, a, pre', step', rest, split, found⟩ := ih earlier
      exact ⟨m, a, pre', step', rest.snoc step, by rw [← split]; rfl, found⟩
    · refine ⟨middle, last, pre, step, .nil, rfl, ?_⟩
      unfold Step.departureCharges at here
      obtain ⟨⟨v, i⟩, inList, made⟩ := List.mem_filterMap.mp here
      have read : middle.state.validators.data[i]? = some v := by
        simpa using List.mem_zipIdx_iff_getElem?.mp inList
      dsimp only at made
      split at made
      · cases made
      · rename_i next readNext
        split at made
        · rename_i set
          cases Option.some.inj made
          obtain ⟨unset, assigned⟩ := Bool.and_eq_true _ _ ▸ set
          exact ⟨v, read, beq_iff_eq.mp unset, rfl, next, readNext,
            fun same => by simp [same] at assigned⟩
        · cases made

/-- PQ is the last fork. -/
theorem fork_eq_pq {f : Fork} (late : .pq ≤ f) : f = .pq := by
  cases f <;> first | rfl | exact absurd late (by decide)

/-- **A departure charge on a key held where it is made costs at least its least held price.**

The charge is made at `m`, where the keys are distinct and a held core has its validator's key. -/
theorem minWeight_le_charge {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    {charge : DepartureCharge} (member : charge ∈ tail.departureCharges) :
    ∃ (m : ForkedBeaconState preset) (pre : Run config checks x m) (rest : Run config checks m y)
      (v : Validator), pre.append rest = tail ∧ m.state.validators.data[charge.index]? = some v ∧
      v.exitEpoch = FAR_FUTURE_EPOCH ∧
      (PubkeysDistinct m.state → v.pubkey ∈ heldRefKeys m.state →
        (minWeight tail v.pubkey).getD 0 ≤ charge.amount) := by
  obtain ⟨m, pre, rest, split, v, read, unexited, amount⟩ := Run.departureCharge_at tail member
  refine ⟨m, pre, rest, v, split, read, unexited, fun unique held => ?_⟩
  subst split
  rw [amount, ← effectiveWeight_of_member unique (Array.mem_toList_iff.mpr
    (Array.mem_of_getElem? read))]
  exact minWeight_le_of_held pre rest held

/-- **Keys charged where they are held cost at most their charges.**

Each key has a departure charge of the tail, made where a held core has it and keys are distinct.

Their least held prices sum to at most their charges. -/
theorem minWeight_sum_le_charges {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (keys : Finset BLSPubkey) (charged : BLSPubkey → DepartureCharge)
    (member : ∀ k ∈ keys, charged k ∈ tail.departureCharges)
    (held : ∀ k ∈ keys, ∀ (m : ForkedBeaconState preset) (pre : Run config checks x m)
      (rest : Run config checks m y) (v : Validator), pre.append rest = tail →
      m.state.validators.data[(charged k).index]? = some v →
        v.pubkey = k ∧ PubkeysDistinct m.state ∧ k ∈ heldRefKeys m.state) :
    ∑ k ∈ keys, (minWeight tail k).getD 0 ≤ ∑ k ∈ keys, (charged k).amount := by
  refine Finset.sum_le_sum fun k inKeys => ?_
  obtain ⟨m, pre, rest, v, split, read, -, priced⟩ := minWeight_le_charge tail (member k inKeys)
  obtain ⟨key, unique, isHeld⟩ := held k inKeys m pre rest v split read
  subst key
  exact priced unique isHeld

/-- **Booked exits cost at least their keys' least held prices.**

Each position of `post` has a key, distinct across `post`, and a booking charge of the tail.

Where a booking is made, the position has no exit yet.

There it must hold its key, the keys must be distinct, and a held core must have the key.

Then the keys' least held prices sum to at most the booked prices. -/
theorem minWeight_sum_le_booked {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (post : Finset ValidatorIndex) (booked : ValidatorIndex → ℕ)
    (charged : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      charge.amount = booked v)
    (keyOf : ValidatorIndex → BLSPubkey)
    (distinct : ∀ a ∈ post, ∀ b ∈ post, keyOf a = keyOf b → a = b)
    (held : ∀ v ∈ post, ∀ (m : ForkedBeaconState preset) (pre : Run config checks x m)
      (rest : Run config checks m y) (w : Validator), pre.append rest = tail →
      m.state.validators.data[v.toNat]? = some w → w.exitEpoch = FAR_FUTURE_EPOCH →
        w.pubkey = keyOf v ∧ PubkeysDistinct m.state ∧ keyOf v ∈ heldRefKeys m.state) :
    ∑ k ∈ post.image keyOf, (minWeight tail k).getD 0 ≤ Models.stake booked post := by
  classical
  rw [Finset.sum_image distinct]
  refine Finset.sum_le_sum fun v member => ?_
  obtain ⟨charge, inCharges, index, amount⟩ := charged v member
  obtain ⟨m, pre, rest, w, split, read, unexited, priced⟩ := minWeight_le_charge tail inCharges
  rw [index] at read
  obtain ⟨key, unique, isHeld⟩ := held v member m pre rest w split read unexited
  rw [← amount, ← key]
  exact priced unique (key ▸ isHeld)

/-- **Booked exits cost at least their keys' least held prices, read at the charging steps.**

As `minWeight_sum_le_booked`, but the key need only be held where its charging step starts.

That is a state `m` with no exit for the position, followed by a step that sets one. -/
theorem minWeight_sum_le_booked_at_step {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (post : Finset ValidatorIndex) (booked : ValidatorIndex → ℕ)
    (charged : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      charge.amount = booked v)
    (keyOf : ValidatorIndex → BLSPubkey)
    (distinct : ∀ a ∈ post, ∀ b ∈ post, keyOf a = keyOf b → a = b)
    (held : ∀ v ∈ post, ∀ (m a : ForkedBeaconState preset) (pre : Run config checks x m)
      (step : Step config checks m a) (rest : Run config checks a y) (w w' : Validator),
      (pre.snoc step).append rest = tail → m.state.validators.data[v.toNat]? = some w →
      w.exitEpoch = FAR_FUTURE_EPOCH → a.state.validators.data[v.toNat]? = some w' →
      w'.exitEpoch ≠ FAR_FUTURE_EPOCH →
        w.pubkey = keyOf v ∧ PubkeysDistinct m.state ∧ keyOf v ∈ heldRefKeys m.state) :
    ∑ k ∈ post.image keyOf, (minWeight tail k).getD 0 ≤ Models.stake booked post := by
  classical
  rw [Finset.sum_image distinct]
  refine Finset.sum_le_sum fun v member => ?_
  obtain ⟨charge, inCharges, index, amount⟩ := charged v member
  obtain ⟨m, a, pre, step, rest, split, w, read, unexited, price, w', readA, setA⟩ :=
    Run.departureCharge_at_step tail inCharges
  rw [index] at read readA
  obtain ⟨key, unique, isHeld⟩ :=
    held v member m a pre step rest w w' split read unexited readA setA
  rw [← amount, price, ← effectiveWeight_of_member unique (Array.mem_toList_iff.mpr
    (Array.mem_of_getElem? read)), ← split, Run.snoc_append_eq, key]
  exact minWeight_le_of_held pre _ (key ▸ isHeld)

/-- An update's core step, with the cores that `updateWritten` and `updateRead` name.

The update at epoch `E` runs `computeCoreIndicesFrom` for `E + 2`, which reads the core of `E + 1`.

The state after the update keeps the carry that the core step writes. -/
private theorem update_cores (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    {fork : Fork} {update after : BeaconState preset fork} {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config update pq = .ok after) :
    ∃ (candidates core : List ValidatorIndex) (middle : BeaconState preset fork),
      computeCoreIndicesFrom config update pq (getCurrentEpoch update + 2) candidates =
        .ok (middle, core) ∧
      after.coreEntryBalance pq = middle.coreEntryBalance pq ∧
      updateWritten config pq update = core.toFinset ∧
      ∀ {previousEpoch : Epoch} {previousSet : AttestingSet preset},
        liftArith (Uint64.subChecked (getCurrentEpoch update + 2) 1) = .ok previousEpoch →
        getAttestingSet update pq previousEpoch = .ok previousSet →
        updateRead pq update = previousSet.core.data.toList.toFinset := by
  have writtenEq : updateWritten config pq update =
      heldCore pq after (getCurrentEpoch update + 2) := by
    unfold updateWritten
    rw [computed]
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk
  -- The epoch written is the current one plus two.
  obtain ⟨sum, sumOk, oneOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
  have sumEq := (addChecked_ok_iff.mp sumOk).2
  have epochEq := (addChecked_ok_iff.mp oneOk).2
  rw [lookahead] at sumEq
  simp only [UInt64.toNat_one] at sumEq epochEq
  have fits : (getCurrentEpoch update).toNat + 2 < 2 ^ 64 := by
    have := epoch.toNat_lt
    omega
  have epochIs : epoch = getCurrentEpoch update + 2 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega)
  subst epochIs
  -- The written set holds the new core.
  have coreEq : written.core.data.toList = core := by
    unfold computeAttestingSet at writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨storedCore, storedOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    simp only [pure, Except.pure, Except.ok.injEq] at writtenOk
    subst writtenOk
    exact toAttestingSetIndices_ok storedOk
  have read : getAttestingSet { middle with attestingSets := fun _ => ring } pq
      (getCurrentEpoch update + 2) = .ok written := by
    unfold getAttestingSet
    dsimp only
    rw [readCircular_writeCircular ringOk]
    simp [writtenEpoch, bind, Except.bind, pure, Except.pure]
  refine ⟨candidates, core, middle, coreOk, rfl, by rw [writtenEq, heldCore_of_ok read, coreEq],
    @fun previousEpoch previousSet previousEpochOk previousOk => ?_⟩
  -- The core step reads the epoch before the one it writes.
  have previousEq := (Uint64.subChecked_ok_iff.mp (mapError_ok_iff.mp previousEpochOk)).2
  simp only [UInt64.toNat_one] at previousEq
  rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    at previousEq
  have previousIs : previousEpoch = getCurrentEpoch update + 1 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]; omega)
  rw [previousIs] at previousOk
  exact heldCore_of_ok previousOk

/-- A validator that an update admits to the core has no exit at the update's input.

The update at epoch `E` reads the core of `E + 1` and writes that of `E + 2`. -/
theorem updateEntrant_unexited (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    {fork : Fork} {update after : BeaconState preset fork} {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config update pq = .ok after) :
    ∀ v ∈ updateWritten config pq update \ updateRead pq update, ∃ validator,
      update.validators.data[v.toNat]? = some validator ∧
        validator.exitEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨candidates, core, middle, coreOk, -, writtenSet, readSet⟩ :=
    update_cores lookahead computed
  obtain ⟨previousEpoch, previous, previousEpochOk, previousOk, entered⟩ :=
    computeCoreIndicesFrom_entrant_unexited coreOk
  intro v member
  rw [writtenSet, readSet previousEpochOk previousOk] at member
  obtain ⟨inCore, outside⟩ := Finset.mem_sdiff.mp member
  rcases entered v (List.mem_toFinset.mp inCore) with inPrevious | unexited
  · exact absurd (List.mem_toFinset.mpr inPrevious) outside
  · exact unexited

/-- **An update's popped stake fits what it displaces and what left its core slashed.**

A popped member is still active at the epoch the update writes.

Unslashed, it is still a candidate, so the update displaced it; slashed, it left the candidates. -/
theorem updatePopped_le {fork : Fork} (pq : .pq ≤ fork) (update : BeaconState preset fork) :
    Models.stake (effectiveBalanceNat update) (updatePopped config pq update) ≤
      coreDisplacedAt config pq update + coreDepartedSlashedAt pq update := by
  classical
  unfold coreDisplacedAt coreDepartedSlashedAt
  refine (Models.stake_mono fun v member => ?_).trans (Models.stake_union_le _ _)
  unfold updatePopped at member
  obtain ⟨dropped, validator, found, active⟩ := Finset.mem_filter.mp member
  obtain ⟨inRead, notWritten⟩ := Finset.mem_sdiff.mp dropped
  cases slashed : validator.slashed
  · -- Still a candidate: active and unslashed.
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inRead, notWritten, ?_⟩)
    simp [leftCandidates, found, active, slashed]
  · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inRead, ?_, ?_⟩)
    · simp [leftCandidates, found, slashed]
    · simp [Consensus.slashedIn, found, slashed]

/-- **A ledger's popped stake fits its displaced stake and the slashed stake that left its cores.**
-/
theorem updatePopped_sum_le {fork : Fork} (pq : .pq ≤ fork)
    (updates : List (BeaconState preset fork)) :
    (updates.map fun u => Models.stake (effectiveBalanceNat u) (updatePopped config pq u)).sum ≤
      coreDisplacedSum config pq updates + coreDepartedSlashedSum pq updates := by
  induction updates with
  | nil => simp
  | cons u rest ih =>
    simp only [List.map_cons, List.sum_cons, coreDisplacedSum, coreDepartedSlashedSum] at ih ⊢
    have := updatePopped_le (config := config) pq u
    omega

/-- **Twice a ledger's popped stake fits its opening bank, its limits and its slashed departures.**

It is `Run.CoreLedger.spent` with each popped member priced by `updatePopped_le`. -/
theorem Run.CoreLedger.popped_le {fork : Fork} {pq : .pq ≤ fork}
    {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates) :
    2 * (updates.map fun u =>
        Models.stake (effectiveBalanceNat u) (updatePopped config pq u)).sum ≤
      (source.coreEntryBalance pq).toNat + coreEntryLimitSum config updates +
        2 * coreDepartedSlashedSum pq updates := by
  have popped := updatePopped_sum_le (config := config) pq updates
  have spent := ledger.spent
  omega

/-- **An update's unslashed popped stake fits what it displaces.**

An unslashed popped member is still active at the epoch the update writes, so still a candidate.

So the update displaced it. -/
theorem updatePopped_unslashed_le {fork : Fork} (pq : .pq ≤ fork)
    (update : BeaconState preset fork) :
    Models.stake (effectiveBalanceNat update)
        ((updatePopped config pq update).filter fun v => Consensus.slashedIn update v = false) ≤
      coreDisplacedAt config pq update := by
  classical
  unfold coreDisplacedAt
  refine Models.stake_mono fun v member => ?_
  obtain ⟨popped, unslashed⟩ := Finset.mem_filter.mp member
  unfold updatePopped at popped
  obtain ⟨dropped, validator, found, active⟩ := Finset.mem_filter.mp popped
  obtain ⟨inRead, notWritten⟩ := Finset.mem_sdiff.mp dropped
  have slashed : validator.slashed = false := by simpa [Consensus.slashedIn, found] using unslashed
  refine Finset.mem_filter.mpr ⟨inRead, notWritten, ?_⟩
  simp [leftCandidates, found, active, slashed]

/-- **A ledger's unslashed popped stake, twice, and its admissions fit its bank and limits.**

Each unslashed popped member was displaced (`updatePopped_unslashed_le`).

So `Run.CoreLedger.spent` prices it at its displacement, with no slashed term. -/
theorem Run.CoreLedger.unslashedPopped_le {fork : Fork} {pq : .pq ≤ fork}
    -- A run from `source`.
    {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    -- The ledger of the core updates of that run.
    (ledger : Run.CoreLedger pq run state churn updates) :
    -- The admissions, plus twice the unslashed stake that the updates popped,
    coreAdmittedSum config pq updates +
      2 * (updates.map fun u => Models.stake (effectiveBalanceNat u)
        ((updatePopped config pq u).filter fun v => Consensus.slashedIn u v = false)).sum ≤
    -- fit the entry bank at `source` plus the entry limits of the updates.
    (source.coreEntryBalance pq).toNat + coreEntryLimitSum config updates := by
  have popped : (updates.map fun u => Models.stake (effectiveBalanceNat u)
      ((updatePopped config pq u).filter fun v => Consensus.slashedIn u v = false)).sum ≤
      coreDisplacedSum config pq updates :=
    List.sum_le_sum fun u _ => updatePopped_unslashed_le pq u
  have spent := ledger.spent
  omega

/-- From PQ, the total of a state within the sizes and the caps is at most `pinCoreTotal`.

It is `pinCoreTotal_bounds` read at a state, with its two run facts as premises. -/
theorem pinCoreTotal_bounds_of_sized {fork : Fork} {s : BeaconState preset fork}
    (caps : CapOrder preset) (fits : RingStakeFits config preset) (pq : .pq ≤ fork)
    (sized : AttestingSetsSized config s)
    (capped : ∀ v ∈ s.validators.data, v.effectiveBalance ≤ capBoundAt preset fork v)
    {total : Gwei} (ok : getTotalActiveBalance s = .ok total) :
    total.toNat ≤ (pinCoreTotal config preset).toNat := by
  obtain ⟨indices, checked, totalOk⟩ := bind_ok_iff.mp ok
  simp only [getActiveValidatorIndicesChecked, pq, ↓reduceDIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at checked
  obtain ⟨attestingSet, readOk, rfl⟩ := checked
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp totalOk
  -- The set has at most `CORE_SIZE + ORBIT_SIZE` members.
  have count : attestingSet.members.toFinset.card ≤
      config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat := by
    have length : attestingSet.members.length =
        attestingSet.core.data.size + attestingSet.orbit.data.size := by
      simp [AttestingSet.members_eq_mergeSort, List.length_mergeSort]
    have := sized pq _ _ readOk
    have := List.toFinset_card_le attestingSet.members
    omega
  -- Each member weighs at most the PQ cap.
  have weighed : ∀ index, balanceAt s index ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
    intro index
    unfold balanceAt
    cases found : s.validators.data[index]? with
    | none => simp
    | some validator =>
      have bound := UInt64.le_iff_toNat_le.mp (UInt64.le_trans
        (capped validator (Array.mem_of_getElem? found))
        (capBoundAt_le_capMaxAt caps fork validator))
      simpa [capMaxAt_of_pq pq] using bound
  have weight : Models.stake (fun index => balanceAt s index.toNat) attestingSet.members.toFinset ≤
      (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
        preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
    (Finset.sum_le_card_nsmul _ _ _ fun index _ => weighed index.toNat).trans
      (Nat.mul_le_mul_right _ count)
  have small := preset.EFFECTIVE_BALANCE_INCREMENT.toNat_lt
  have fitsWord := lt_of_le_of_lt fits (by norm_num : 2 * 10 ^ 17 < 2 ^ 64)
  rw [totalEq, pinCoreTotal, UInt64.toNat_ofNat_of_lt' (Nat.max_lt.mpr ⟨small, fitsWord⟩)]
  exact max_le_max (Nat.le_refl _) weight

/-- **The total that an update of a ledger reads is at most `pinCoreTotal`.**

The update's input follows the slot's epoch stages before the attesting-set update.

Those stages keep the sets within the sizes and each effective balance within its cap. -/
theorem Run.CoreLedger.updateTotal_le {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (fits : RingStakeFits config preset) {pq : .pq ≤ fork}
    {source state : BeaconState preset fork} (toSource : Run config checks g ⟨fork, source⟩)
    {run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates) {u : BeaconState preset fork}
    (member : u ∈ updates) :
    ∀ total, getTotalActiveBalance u = .ok total →
      total.toNat ≤ (pinCoreTotal config preset).toNat := by
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem member
  obtain ⟨mid, input, -, ⟨toMid⟩⟩ := ledger.onRun i h
  have reached := toSource.append toMid
  obtain ⟨slotRun, -, -, -, -, -, head, -⟩ := input
  have sized : AttestingSetsSized config updates[i] :=
    AttestingSetsSized.of_stagesBefore slotRun head
      (reached.attestingSetsSized_of_lt (by rw [genesis.phase0]; decide))
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  have cachedValidators : slotRun.cached.validators = mid.validators := by rw [cachedEq]
  have cachedCapped : ∀ v ∈ slotRun.cached.validators.data,
      v.effectiveBalance ≤ capBoundAt preset fork v := by
    rw [cachedValidators]
    exact reached.effectiveBalance_le_capBoundAt genesis caps raised
  have storedCached : .pq ≤ fork → ∀ v ∈ slotRun.cached.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
    rw [cachedValidators]
    exact (Run.shaped genesis caps raised reached).storedBound
  exact fun _ ok => pinCoreTotal_bounds_of_sized caps fits pq sized
    ((Internal.CapStep.epochTrace head).capped storedCached cachedCapped) ok

/-- An update's entry limit is its exit churn, at most the exit churn at a bound `T` on its total.
-/
theorem coreEntryLimitAt_le_exitCapAt (order : ExitChurnOrder config) {fork : Fork}
    (pq : .pq ≤ fork) {u : BeaconState preset fork} {T : Gwei}
    (totals : ∀ total, getTotalActiveBalance u = .ok total → total.toNat ≤ T.toNat) :
    coreEntryLimitAt config u ≤ exitCapAt config preset T := by
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  unfold coreEntryLimitAt
  split
  · rename_i limit computed
    have exit : exitChurnLimitAtFork config u = .ok limit := by
      simpa only [exitChurnLimitAtFork, gloas, ↓reduceIte, getCoreEntryChurnLimit] using computed
    exact exitChurnLimit_le_exitCapAt order totals exit
  · exact Nat.zero_le _

/-- **A ledger's entry limits sum to at most one exit churn at a ceiling `A` per update.**

`A` bounds the total at each update input of the ledger's run. -/
theorem Run.CoreLedger.limitSum_le_of_ceiling (order : ExitChurnOrder config) {fork : Fork}
    {pq : .pq ≤ fork} {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : ℕ}
    {updates : List (BeaconState preset fork)} {A : Gwei}
    (ledger : Run.CoreLedger pq run state churn updates)
    (ceiling : ∀ {mid update : BeaconState preset fork}, Run.UpdateAt run mid update →
      ∀ total, getTotalActiveBalance update = .ok total → total.toNat ≤ A.toNat) :
    coreEntryLimitSum config updates ≤ updates.length * exitCapAt config preset A := by
  have each : ∀ y ∈ updates.map (coreEntryLimitAt config), y ≤ exitCapAt config preset A := by
    intro y member
    obtain ⟨u, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, h, rfl⟩ := List.getElem_of_mem inside
    obtain ⟨mid, input, -, -⟩ := ledger.onRun i h
    exact coreEntryLimitAt_le_exitCapAt order pq (ceiling input)
  simpa using List.sum_le_length_nsmul _ _ each

/-- An update's entry limit is its exit churn, at most the exit churn at `pinCoreTotal`. -/
theorem coreEntryLimitAt_le_pinExitChurn (order : ExitChurnOrder config) {fork : Fork}
    (pq : .pq ≤ fork) {u : BeaconState preset fork}
    (totals : ∀ total, getTotalActiveBalance u = .ok total →
      total.toNat ≤ (pinCoreTotal config preset).toNat) :
    coreEntryLimitAt config u ≤ pinExitChurn config preset := by
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  unfold coreEntryLimitAt
  split
  · rename_i limit computed
    have exit : exitChurnLimitAtFork config u = .ok limit := by
      simpa only [exitChurnLimitAtFork, gloas, ↓reduceIte, getCoreEntryChurnLimit] using computed
    exact exitChurnLimit_le_exitCapAt order totals exit
  · exact Nat.zero_le _

/-- **A ledger's entry limits sum to at most one exit churn at `pinCoreTotal` per update.**

Each update's entry limit is the exit churn at its input, whose total is at most `pinCoreTotal`. -/
theorem Run.CoreLedger.limitSum_le {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) {pq : .pq ≤ fork}
    {source state : BeaconState preset fork} (toSource : Run config checks g ⟨fork, source⟩)
    {run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates) :
    coreEntryLimitSum config updates ≤ updates.length * pinExitChurn config preset := by
  have each : ∀ x ∈ updates.map (coreEntryLimitAt config), x ≤ pinExitChurn config preset := by
    intro x member
    obtain ⟨u, inside, rfl⟩ := List.mem_map.mp member
    exact coreEntryLimitAt_le_pinExitChurn order pq
      (Run.CoreLedger.updateTotal_le genesis caps raised fits toSource ledger inside)
  simpa using List.sum_le_length_nsmul _ _ each

/-- With a ring cap of at least one increment, the exit churn at `pinCoreTotal` is `exitChurnCapPq`.

Below one increment `pinCoreTotal` is the increment, so the two can differ.

An example is `CORE_SIZE + ORBIT_SIZE = 0`, `MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA = 0`, quotient 1. -/
theorem pinExitChurn_eq_exitChurnCapPq (fits : RingStakeFits config preset)
    (floor : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ ringTotalCap config preset) :
    pinExitChurn config preset = exitChurnCapPq config preset := by
  have fitsWord := lt_of_le_of_lt fits (by norm_num : 2 * 10 ^ 17 < 2 ^ 64)
  have total : (pinCoreTotal config preset).toNat = ringTotalCap config preset := by
    unfold pinCoreTotal
    have small := preset.EFFECTIVE_BALANCE_INCREMENT.toNat_lt
    rw [UInt64.toNat_ofNat_of_lt' (Nat.max_lt.mpr ⟨small, fitsWord⟩)]
    exact Nat.max_eq_right floor
  unfold pinExitChurn exitChurnCapPq roundDownToIncrement
  rw [total]

/-- The mainnet ring cap is at least one increment. -/
theorem ringTotalCap_floor_mainnet :
    Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ ringTotalCap Config.mainnet Preset.mainnet :=
  by decide

/-- The minimal ring cap is at least one increment. -/
theorem ringTotalCap_floor_minimal :
    Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ ringTotalCap Config.minimal Preset.minimal :=
  by decide

/-- An update of a ledger is the input of a successful attesting-set update. -/
theorem coreLedger_update_ok {fork : Fork} {pq : .pq ≤ fork}
    {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates) {u : BeaconState preset fork}
    (member : u ∈ updates) : ∃ after, processAttestingSetUpdate config u pq = .ok after := by
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem member
  obtain ⟨_, ⟨_, _, _, _, _, _, _, updated⟩, _, _⟩ := ledger.onRun i h
  simp only [EpochStage.action, pq, ↓reduceDIte] at updated
  exact ⟨_, liftAccessor_ok.mp updated⟩

/-- **The join side of a ledger.**

A member of a core the state holds was in one the source holds, or an update admitted it.

That update's input has no exit set for it. -/
theorem coreLedger_joined (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) {fork : Fork}
    {pq : .pq ≤ fork} {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates) {v : ValidatorIndex}
    (held : v ∈ heldCores pq state) :
    v ∈ heldCores pq source ∨ ∃ u ∈ updates, v ∈ updateWritten config pq u \ updateRead pq u ∧
      ∃ validator, u.validators.data[v.toNat]? = some validator ∧
        validator.exitEpoch = FAR_FUTURE_EPOCH := by
  rcases ledger.covered v held with old | ⟨u, member, admitted⟩
  · exact .inl old
  · obtain ⟨after, ok⟩ := coreLedger_update_ok ledger member
    exact .inr ⟨u, member, admitted, updateEntrant_unexited lookahead ok v admitted⟩

/-- A member of a core that a state holds is in its registry, when its sets read in range. -/
theorem heldCores_registered {fork : Fork} {pq : .pq ≤ fork} {state : BeaconState preset fork}
    (inRange : AttestingSetsInRange state) {v : ValidatorIndex} (held : v ∈ heldCores pq state) :
    ∃ w, state.validators.data[v.toNat]? = some w := by
  -- Each of the three held cores is a set that the state reads.
  have of_core : ∀ e, v ∈ heldCore pq state e → ∃ w, state.validators.data[v.toNat]? = some w := by
    intro e member
    unfold heldCore at member
    split at member
    · rename_i attestingSet read
      have inMembers : v ∈ attestingSet.members := by
        rw [AttestingSet.members_eq_mergeSort]
        exact (List.mergeSort_perm _ _).symm.subset
          (List.mem_append_left _ (List.mem_toFinset.mp member))
      exact ⟨_, Array.getElem?_eq_getElem (inRange pq e attestingSet read v inMembers)⟩
    · simp at member
  unfold heldCores at held
  simp only [Finset.mem_union] at held
  rcases held with (one | two) | three
  · exact of_core _ one
  · exact of_core _ two
  · exact of_core _ three

/-- From PQ, a key of an epoch's FFG voters is the key of a member of the core the state holds. -/
theorem mem_keysAt_justificationVoters {fork : Fork} (pq : .pq ≤ fork)
    {state : BeaconState preset fork} {e : Epoch} {k : BLSPubkey}
    (member : k ∈ keysAt state (justificationVoters state e)) :
    ∃ v ∈ heldCore pq state e, ∃ w, state.validators.data[v.toNat]? = some w ∧ w.pubkey = k := by
  classical
  unfold keysAt at member
  obtain ⟨v, inVoters, found⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp member)
  obtain ⟨w, read, rfl⟩ := Option.map_eq_some_iff.mp found
  unfold justificationVoters at inVoters
  simp only [pq, ↓reduceDIte] at inVoters
  unfold heldCore
  split at inVoters
  · rename_i attestingSet readOk
    rw [readOk]
    exact ⟨v, List.mem_toFinset.mpr inVoters, w, read, rfl⟩
  · simp at inVoters

/-- From PQ, the key of a member of a core the state holds is a key of that epoch's FFG voters. -/
theorem mem_keysAt_of_heldCore {fork : Fork} (pq : .pq ≤ fork)
    {state : BeaconState preset fork} {e : Epoch} {v : ValidatorIndex} {w : Validator}
    (held : v ∈ heldCore pq state e) (read : state.validators.data[v.toNat]? = some w) :
    w.pubkey ∈ keysAt state (justificationVoters state e) := by
  classical
  unfold heldCore at held
  unfold keysAt justificationVoters
  simp only [pq, ↓reduceDIte]
  split at held
  · rename_i attestingSet readOk
    rw [readOk]
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr
      ⟨v, List.mem_toFinset.mp held, by simp [read]⟩)
  · simp at held

/-- From PQ, an unslashed member of a state's next core has its key in `nextRefKeys`. -/
theorem mem_nextRefKeys_of_held {fork : Fork} (pq : .pq ≤ fork)
    {state : BeaconState preset fork} {v : ValidatorIndex} {w : Validator}
    (held : v ∈ heldCore pq state (getCurrentEpoch state + 1))
    (read : state.validators.data[v.toNat]? = some w) (unslashed : ¬ SlashedAt state w.pubkey) :
    w.pubkey ∈ nextRefKeys state := by
  classical
  unfold nextRefKeys
  exact Finset.mem_filter.mpr ⟨mem_keysAt_of_heldCore pq held read, unslashed⟩

/-- **The join side of a ledger, by key.**

A position held at the end of a run from PQ was held at the start, under the same key there.

Or an update of the run admitted it, with no exit set at that update's input. -/
theorem coreLedger_joined_key (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) {fork : Fork}
    {pq : .pq ≤ fork} {source state : BeaconState preset fork}
    {run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates) {v : ValidatorIndex} {w : Validator}
    (held : v ∈ heldCores pq state) (read : state.validators.data[v.toNat]? = some w) :
    (v ∈ heldCores pq source ∧ ∀ old, source.validators.data[v.toNat]? = some old →
        old.pubkey = w.pubkey) ∨
      ∃ u ∈ updates, v ∈ updateWritten config pq u \ updateRead pq u ∧
        ∃ validator, u.validators.data[v.toNat]? = some validator ∧
          validator.exitEpoch = FAR_FUTURE_EPOCH := by
  rcases coreLedger_joined lookahead ledger held with old | admitted
  · refine .inl ⟨old, fun old' found => ?_⟩
    -- The run keeps each position's key, since it stays at PQ.
    have kept := (validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps (.inr
      (Nat.le_trans (by decide) pq))).1
    obtain ⟨current, currentRead, key⟩ := validators_getElem?_of_validatorKeys_prefix kept found
    obtain rfl := Option.some.inj (currentRead.symm.trans read)
    exact key.symm
  · exact .inr admitted

/-- **The join side of a ledger, for an FFG voter key at the end.**

A key of the end state's current FFG voters is a held core member's key at the start.

Or an update admitted its position, with no exit set at that update's input. -/
theorem coreLedger_joined_justificationKey (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    {fork : Fork} {pq : .pq ≤ fork} {source state : BeaconState preset fork}
    {run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates) (inRange : AttestingSetsInRange source)
    {k : BLSPubkey} (member : k ∈ justificationKeys state) :
    (∃ v ∈ heldCores pq source, ∃ old, source.validators.data[v.toNat]? = some old ∧
        old.pubkey = k) ∨
      ∃ u ∈ updates, ∃ v ∈ updateWritten config pq u \ updateRead pq u,
        (∃ w, state.validators.data[v.toNat]? = some w ∧ w.pubkey = k) ∧
        ∃ validator, u.validators.data[v.toNat]? = some validator ∧
          validator.exitEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨v, inCore, w, read, key⟩ := mem_keysAt_justificationVoters pq member
  have held : v ∈ heldCores pq state := by
    unfold heldCores
    exact Finset.mem_union_left _ (Finset.mem_union_right _ inCore)
  rcases coreLedger_joined_key lookahead ledger held read with ⟨old, sameKey⟩ | admitted
  · obtain ⟨old', found⟩ := heldCores_registered inRange old
    exact .inl ⟨v, old, old', found, (sameKey old' found).trans key⟩
  · obtain ⟨u, inUpdates, entered, unexited⟩ := admitted
    exact .inr ⟨u, inUpdates, v, entered, ⟨w, read, key⟩, unexited⟩

/-- **The leave side of a ledger, for a next FFG voter key at the start.**

Take a key of the source's next FFG voters whose position the state's next core lacks.

An update dropped that position while it was active, or it is inactive at the end from then on. -/
theorem coreLedger_left_nextKey (window : RingWindow preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) {fork : Fork} {pq : .pq ≤ fork}
    {source state : BeaconState preset fork} (toSource : Run config checks g ⟨fork, source⟩)
    {run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates) {k : BLSPubkey}
    (member : k ∈ keysAt source (justificationVoters source (getCurrentEpoch source + 1))) :
    ∃ v ∈ heldCore pq source (getCurrentEpoch source + 1),
      (∃ w, source.validators.data[v.toNat]? = some w ∧ w.pubkey = k) ∧
      (v ∈ heldCore pq state (getCurrentEpoch state + 1) ∨
        ∃ i, ∃ h : i < updates.length,
          v ∈ updateRead pq updates[i] ∧ v ∉ updateWritten config pq updates[i] ∧
          ((∃ validator, updates[i].validators.data[v.toNat]? = some validator ∧
              isActiveValidator validator (getCurrentEpoch updates[i] + 2) = true) ∨
            ∀ t : Epoch, (getCurrentEpoch source).toNat + i + 2 ≤ t.toNat →
              isActiveAt state t v.toNat = false)) := by
  obtain ⟨v, start, keyed⟩ := mem_keysAt_justificationVoters pq member
  refine ⟨v, start, keyed, ?_⟩
  by_cases stays : v ∈ heldCore pq state (getCurrentEpoch state + 1)
  · exact .inl stays
  · exact .inr (Run.CoreLedger.leaves window genesis toSource ledger start stays)

/-- An activated validator with no exit is active at any epoch before `FAR_FUTURE_EPOCH`. -/
theorem isActiveAt_of_unexited {fork : Fork} {s : BeaconState preset fork} {v : Nat}
    {w : Validator} {e : Epoch} (read : s.validators.data[v]? = some w)
    (unexited : w.exitEpoch = FAR_FUTURE_EPOCH) (activated : w.activationEpoch ≤ e)
    (before : e < FAR_FUTURE_EPOCH) : isActiveAt s e v = true :=
  isActiveAt_eq_true_iff.mpr ⟨w, read, by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨activated, unexited ▸ before⟩⟩

/-- **A member still active at a later state is held there, or a given ledger popped it.**

Take a member of the source's next core that is still active at `m`, one epoch after `m`'s.

It is in `m`'s next core, or an update of the ledger dropped it while it was still active. -/
theorem held_or_popped_in (window : RingWindow preset)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    {pq : .pq ≤ fork} {source m : BeaconState preset fork}
    (toSource : Run config checks g ⟨fork, source⟩)
    {run : Run config checks ⟨fork, source⟩ ⟨fork, m⟩} {churn : ℕ}
    {updates : List (BeaconState preset fork)} (ledger : Run.CoreLedger pq run m churn updates)
    {v : ValidatorIndex} (start : v ∈ heldCore pq source (getCurrentEpoch source + 1))
    (room : (getCurrentEpoch m).toNat + 1 < 2 ^ 64)
    (active : isActiveAt m (getCurrentEpoch m + 1) v.toNat = true) :
    v ∈ heldCore pq m (getCurrentEpoch m + 1) ∨
      ∃ i, ∃ h : i < updates.length,
        v ∈ updateRead pq updates[i] ∧ v ∉ updateWritten config pq updates[i] ∧
        ∃ validator, updates[i].validators.data[v.toNat]? = some validator ∧
          isActiveValidator validator (getCurrentEpoch updates[i] + 2) = true := by
  by_cases stays : v ∈ heldCore pq m (getCurrentEpoch m + 1)
  · exact .inl stays
  right
  obtain ⟨i, h, read, notWritten, split⟩ :=
    Run.CoreLedger.leaves window genesis toSource ledger start stays
  refine ⟨i, h, read, notWritten, split.resolve_right fun inactive => ?_⟩
  -- The update ran before `m`'s epoch, so `m`'s next epoch is past the one it wrote.
  have length := ledger.length
  have late : (getCurrentEpoch source).toNat + i + 2 ≤ (getCurrentEpoch m + 1).toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt room]
    omega
  rw [inactive _ late] at active
  cases active

/-- **A member still active at a later state is held there, or was popped on the way.**

Take a member of the source's next core that is still active at `m`, one epoch after `m`'s.

It is in `m`'s next core, or an update of the run to `m` dropped it while it was still active. -/
theorem held_or_popped (window : RingWindow preset) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {source m : BeaconState preset fork}
    (toSource : Run config checks g ⟨fork, source⟩)
    (run : Run config checks ⟨fork, source⟩ ⟨fork, m⟩)
    {v : ValidatorIndex} (start : v ∈ heldCore pq source (getCurrentEpoch source + 1))
    (room : (getCurrentEpoch m).toNat + 1 < 2 ^ 64)
    (active : isActiveAt m (getCurrentEpoch m + 1) v.toNat = true) :
    v ∈ heldCore pq m (getCurrentEpoch m + 1) ∨
      ∃ updates, Run.CoreLedger pq run m (coreEntryChurnCap config preset) updates ∧
        ∃ i, ∃ h : i < updates.length,
          v ∈ updateRead pq updates[i] ∧ v ∉ updateWritten config pq updates[i] ∧
          ∃ validator, updates[i].validators.data[v.toNat]? = some validator ∧
            isActiveValidator validator (getCurrentEpoch updates[i] + 2) = true := by
  obtain ⟨updates, ledger, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis raised toSource run
  exact (held_or_popped_in window genesis toSource ledger start room active).imp_right
    fun popped => ⟨updates, ledger, popped⟩

/-- **A member of a PQ state's next core is activated by that core's epoch at any later state.**

The attesting sets of a state reached from genesis are well formed, so the member is active there.

Activity up to the state's fixed epoch is kept along the run. -/
theorem activated_of_heldCore (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {source m : BeaconState preset fork}
    (toSource : Run config checks g ⟨fork, source⟩)
    (run : Run config checks ⟨fork, source⟩ ⟨fork, m⟩)
    {v : ValidatorIndex} (start : v ∈ heldCore pq source (getCurrentEpoch source + 1))
    {w : Validator} (read : m.validators.data[v.toNat]? = some w) :
    w.activationEpoch ≤ getCurrentEpoch source + 1 := by
  have sets : AttestingSetsWellFormed source := Run.attestingSetsWellFormed window.seedRoom
    toSource (.of_lt (by rw [genesis.phase0]; decide) _)
  -- The member is in the source's next set, so it is active there at that set's epoch.
  unfold heldCore at start
  split at start
  · rename_i attestingSet readOk
    have member : v ∈ attestingSet.members := by
      rw [AttestingSet.members_eq_mergeSort, (List.mergeSort_perm _ _).mem_iff, List.mem_append]
      exact .inl (List.mem_toFinset.mp start)
    obtain ⟨old, found⟩ : ∃ old, source.validators.data[v.toNat]? = some old :=
      Option.isSome_iff_exists.mp (by
        simp [sets.inRange pq _ attestingSet readOk v member])
    have activeSource : isActiveAt source (getCurrentEpoch source + 1) v.toNat = true :=
      isActiveAt_eq_true_iff.mpr
        ⟨old, found, sets.active pq _ attestingSet readOk v member old found⟩
    -- That epoch is at most the source's fixed epoch, so the run keeps the member active there.
    have bound := getCurrentEpoch_succ_lt_farFuture twoSlots source
    have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have seed := window.seedRoom
    rw [window.lookahead] at seed
    have fixed : getCurrentEpoch source + 1 ≤ activityFixedEpoch source := by
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, UInt64.toNat_add, UInt64.toNat_one,
        Nat.mod_eq_of_lt (by omega)]
      have : (1 : UInt64).toNat = 1 := rfl
      omega
    have kept := activeKept_of_chainSteps_of_pq run.chainSteps (Nat.le_trans (by decide) pq) _
      fixed v.toNat
    obtain ⟨w', found', isActive⟩ := isActiveAt_eq_true_iff.mp (kept.trans activeSource)
    rw [read] at found'
    cases found'
    exact activationLe_of_active isActive
  · simp at start

/-- **Where a core member's departure is booked, it is held under its key, or it was popped.**

Take a member of the source's next core, with no exit at a later state `m`.

It is in `m`'s next core, and its key is a next key of `m` unless that key is slashed.

Or an update of the run to `m` popped it, so its stake is in that update's spend. -/
theorem held_or_popped_at_booking (window : RingWindow preset)
    {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {source m : BeaconState preset fork}
    (toSource : Run config checks g ⟨fork, source⟩)
    (run : Run config checks ⟨fork, source⟩ ⟨fork, m⟩)
    {v : ValidatorIndex} (start : v ∈ heldCore pq source (getCurrentEpoch source + 1))
    {w : Validator} (read : m.validators.data[v.toNat]? = some w)
    (unexited : w.exitEpoch = FAR_FUTURE_EPOCH) :
    (v ∈ heldCore pq m (getCurrentEpoch m + 1) ∧
        (¬ SlashedAt m w.pubkey → w.pubkey ∈ nextRefKeys m)) ∨
      ∃ updates, Run.CoreLedger pq run m (coreEntryChurnCap config preset) updates ∧
        ∃ i, ∃ h : i < updates.length, v ∈ updatePopped config pq updates[i] := by
  classical
  have bound := getCurrentEpoch_succ_lt_farFuture twoSlots m
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have room : (getCurrentEpoch m).toNat + 1 < 2 ^ 64 := by omega
  -- `m`'s next epoch is before the far future, so the member is active there.
  have before : getCurrentEpoch m + 1 < FAR_FUTURE_EPOCH := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt room]
    exact bound
  -- It was activated by the source's next epoch, at most `m`'s next epoch.
  have activated : w.activationEpoch ≤ getCurrentEpoch m + 1 := by
    have early := activated_of_heldCore window twoSlots genesis pq toSource run start read
    have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
    change (getCurrentEpoch source).toNat ≤ (getCurrentEpoch m).toNat at later
    have sourceBound := getCurrentEpoch_succ_lt_farFuture twoSlots source
    rw [UInt64.le_iff_toNat_le] at early ⊢
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)] at early
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt room]
    omega
  have active := isActiveAt_of_unexited read unexited activated before
  rcases held_or_popped window caps raised genesis pq toSource run start room active with
    held | ⟨updates, ledger, i, h, inRead, notWritten, validator, found, stillActive⟩
  · exact .inl ⟨held, mem_nextRefKeys_of_held pq held read⟩
  · refine .inr ⟨updates, ledger, i, h, ?_⟩
    unfold updatePopped
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨inRead, notWritten⟩,
      validator, found, stillActive⟩

/-- **A state's current core is the next core of a state one epoch before it on the run.**

No epoch transition between them writes the ring slot of the later state's epoch. -/
theorem heldCore_current_of_run (window : RingWindow preset) {fork : Fork} (pq : .pq ≤ fork)
    {z y : BeaconState preset fork} (run : Run config checks ⟨fork, z⟩ ⟨fork, y⟩)
    (next : (getCurrentEpoch y).toNat = (getCurrentEpoch z).toNat + 1) :
    heldCore pq y (getCurrentEpoch y) = heldCore pq z (getCurrentEpoch z + 1) := by
  obtain ⟨t, same, kept⟩ := runKept_of_pq (config := config) (checks := checks) pq run
  cases same
  have room : (getCurrentEpoch z).toNat + 1 < 2 ^ 64 := by
    have := (getCurrentEpoch y).toNat_lt_size
    simp only [UInt64.size] at this
    omega
  have epochEq : getCurrentEpoch y = getCurrentEpoch z + 1 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt room]
    exact next
  rw [epochEq]
  -- The slot of `z`'s next epoch is kept up to `y`, one epoch on.
  have epochNat : (getCurrentEpoch z + 1).toNat = (getCurrentEpoch z).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt room]
  exact heldCore_congr (kept.attesting pq _
    (RingApart.of_window window.lookahead window.three (by omega) (by omega)))

/-- **A member of `x`'s next core still active one epoch on is in a later state's current core.**

Take a state `y` of a tail from `x`, at least one epoch on.

The member is active, at `y`'s epoch, at the tail's last state `z` before `y`'s epoch boundary.

Then it is in `y`'s current core, or an update of a ledger of the run from `x` to `z` popped it. -/
theorem held_current_or_popped (window : RingWindow preset)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x z y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) {pre : Run config checks ⟨fork, x⟩ ⟨fork, z⟩}
    {churn : ℕ} {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq pre z churn updates)
    (rest : Run config checks ⟨fork, z⟩ ⟨fork, y⟩)
    (next : (getCurrentEpoch y).toNat = (getCurrentEpoch z).toNat + 1)
    {v : ValidatorIndex} (start : v ∈ heldCore pq x (getCurrentEpoch x + 1))
    (active : isActiveAt z (getCurrentEpoch z + 1) v.toNat = true) :
    v ∈ heldCore pq y (getCurrentEpoch y) ∨
      ∃ i, ∃ h : i < updates.length, v ∈ updatePopped config pq updates[i] := by
  have room : (getCurrentEpoch z).toNat + 1 < 2 ^ 64 := by
    have := (getCurrentEpoch y).toNat_lt_size
    simp only [UInt64.size] at this
    omega
  rcases held_or_popped_in window genesis shared ledger start room active with
    held | ⟨i, h, inRead, notWritten, validator, found, stillActive⟩
  · exact .inl (heldCore_current_of_run window pq rest next ▸ held)
  · refine .inr ⟨i, h, ?_⟩
    unfold updatePopped
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨inRead, notWritten⟩,
      validator, found, stillActive⟩

/-- **A member of `x`'s next core whose key leaves the current core was booked or popped.**

Take a state `y` of a tail from `x`, one epoch after the tail's state `z`.

Let the member's key at `y` be unslashed there and outside `y`'s current core.

Then its exit at `y` was set by the tail, lands by `y`'s epoch and was charged.

Or its exit was set at `x` and lands by `y`'s epoch, or an update of the ledger popped it. -/
theorem departed_booked_or_popped (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x z y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (pre : Run config checks ⟨fork, x⟩ ⟨fork, z⟩)
    {churn : ℕ} {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq pre z churn updates)
    (rest : Run config checks ⟨fork, z⟩ ⟨fork, y⟩)
    (next : (getCurrentEpoch y).toNat = (getCurrentEpoch z).toNat + 1)
    {v : ValidatorIndex} (start : v ∈ heldCore pq x (getCurrentEpoch x + 1))
    {old : Validator} (found : x.validators.data[v.toNat]? = some old)
    {w : Validator} (read : y.validators.data[v.toNat]? = some w)
    (departed : w.pubkey ∉ refKeys y) (unslashed : ¬ SlashedAt y w.pubkey) :
    (old.exitEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
        ∃ charge ∈ (pre.append rest).departureCharges, charge.index = v.toNat) ∨
      (old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat) ∨
      ∃ i, ∃ h : i < updates.length, v ∈ updatePopped config pq updates[i] := by
  classical
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  change (getCurrentEpoch x).toNat ≤ (getCurrentEpoch z).toNat at later
  have boundX := getCurrentEpoch_succ_lt_farFuture twoSlots x
  have boundZ := getCurrentEpoch_succ_lt_farFuture twoSlots z
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have nextNat : (getCurrentEpoch z + 1).toNat = (getCurrentEpoch z).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  by_cases active : isActiveAt z (getCurrentEpoch z + 1) v.toNat = true
  · -- Still active at `y`'s epoch at `z`: held in `y`'s current core, or popped.
    rcases held_current_or_popped window genesis pq shared ledger rest next start active with
      held | popped
    · refine absurd ?_ departed
      unfold refKeys
      exact Finset.mem_filter.mpr ⟨mem_keysAt_of_heldCore pq held read, unslashed⟩
    · exact .inr (.inr popped)
  · -- Not active then: the run to `y` keeps that, so its exit at `y` lands by `y`'s epoch.
    have seed := window.seedRoom
    rw [window.lookahead] at seed
    have fixed : getCurrentEpoch z + 1 ≤ activityFixedEpoch z := by
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, nextNat]
      have : (1 : UInt64).toNat = 1 := rfl
      omega
    have kept := activeKept_of_chainSteps_of_pq rest.chainSteps (Nat.le_trans (by decide) pq) _
      fixed v.toNat
    have inactiveY : isActiveValidator w (getCurrentEpoch z + 1) = false := by
      cases h : isActiveValidator w (getCurrentEpoch z + 1)
      · rfl
      · exact absurd (kept.symm.trans (isActiveAt_eq_true_iff.mpr ⟨w, read, h⟩)) active
    have early := activated_of_heldCore window twoSlots genesis pq shared (pre.append rest) start
      read
    have landed : w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat := by
      simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not] at inactiveY
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_one,
        Nat.mod_eq_of_lt (by omega)] at early
      rcases inactiveY with notYet | gone
      · rw [UInt64.le_iff_toNat_le, nextNat] at notYet
        omega
      · rw [UInt64.lt_iff_toNat_lt, nextNat] at gone
        omega
    have assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
      rw [far] at landed
      have := getCurrentEpoch_succ_lt_farFuture twoSlots y
      omega
    by_cases set : old.exitEpoch = FAR_FUTURE_EPOCH
    · obtain ⟨charge, charged, index, -⟩ :=
        departure_charge_of_assigned_lowered (pre.append rest) v.toNat old w found read set
          assigned
      exact .inl ⟨set, assigned, landed, charge, charged, index⟩
    · exact .inr (.inl ⟨set, landed⟩)

/-- **Within `x`'s epoch no unslashed reference key leaves the reference keys.**

A run inside one epoch writes no ring slot, so both states read the same current core.

Each of its members keeps its key along the run. -/
theorem refKeys_mem_of_sameEpoch {fork : Fork} (pq : .pq ≤ fork)
    {x y : BeaconState preset fork} (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (same : getCurrentEpoch y = getCurrentEpoch x) {k : BLSPubkey} (member : k ∈ refKeys x)
    (unslashed : ¬ SlashedAt y k) : k ∈ refKeys y := by
  classical
  obtain ⟨t, eq, kept⟩ := runKept_of_pq (config := config) (checks := checks) pq tail
  cases eq
  -- No transition lies between the two states, so the current set is kept.
  have apart : RingApart x y (getCurrentEpoch y) := fun c low high => by
    rw [same] at high
    exact absurd (UInt64.lt_of_le_of_lt low high) (UInt64.lt_irrefl _)
  have setEq := kept.attesting pq _ apart
  obtain ⟨v, held, w, found, rfl⟩ :=
    mem_keysAt_justificationVoters pq (Finset.mem_filter.mp member).1
  rw [same] at setEq
  have heldT : v ∈ heldCore pq y (getCurrentEpoch y) := by
    rw [same, heldCore_congr setEq]
    exact held
  obtain ⟨current, read, key⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps (.of_izar_le (Nat.le_trans
      (by decide) pq))).1 found
  unfold refKeys
  refine Finset.mem_filter.mpr ⟨?_, unslashed⟩
  unfold justificationKeys
  exact key ▸ mem_keysAt_of_heldCore pq heldT read

/-- **Within `x`'s epoch no unslashed reference key leaves the recent cores.**

It stays a reference key, by `refKeys_mem_of_sameEpoch`. -/
theorem refKeys_mem_recent_of_sameEpoch {fork : Fork} (pq : .pq ≤ fork)
    {x y : BeaconState preset fork} (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (same : getCurrentEpoch y = getCurrentEpoch x) {k : BLSPubkey} (member : k ∈ refKeys x)
    (unslashed : ¬ SlashedAt y k) : k ∈ recentRefKeys y :=
  refKeys_subset_recentRefKeys _ (refKeys_mem_of_sameEpoch pq tail same member unslashed)

/-- **A next key of `x` that leaves a later state's recent cores was booked, queued or popped.**

Take a state `y` of a tail from `x`, in a later epoch, where the key is unslashed.

Its member at `x` had its exit set by the tail, landing by `y`'s epoch and charged.

Or its exit was already set at `x`, landing by `y`'s epoch.

Or an update of the run from `x` to a state of the tail popped it. -/
theorem departedKey_booked_or_popped (window : RingWindow preset)
    {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (later : (getCurrentEpoch x).toNat < (getCurrentEpoch y).toNat)
    {k : BLSPubkey} (next : k ∈ nextRefKeys x)
    (departed : k ∉ recentRefKeys y) (unslashed : ¬ SlashedAt y k) :
    ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old,
      x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
      ((∃ w, y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          ∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∨
        (old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ old.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat) ∨
        ∃ (z : BeaconState preset fork) (pre : Run config checks ⟨fork, x⟩ ⟨fork, z⟩)
          (rest : Run config checks ⟨fork, z⟩ ⟨fork, y⟩), pre.append rest = tail ∧
          ∃ updates, Run.CoreLedger pq pre z (coreEntryChurnCap config preset) updates ∧
            ∃ i, ∃ h : i < updates.length, v ∈ updatePopped config pq updates[i]) := by
  classical
  -- The key is a member's key at `x`.
  obtain ⟨v, start, old, found, key⟩ :=
    mem_keysAt_justificationVoters pq (Finset.mem_filter.mp next).1
  refine ⟨v, start, old, found, key, ?_⟩
  -- The member keeps its key to `y`.
  obtain ⟨w, read, sameKey⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps (.of_izar_le (Nat.le_trans
      (by decide) pq))).1 found
  -- Split the tail at its last epoch before `y`'s.
  obtain ⟨z', pre', rest', epochZ, split⟩ :=
    Run.exists_epoch_split tail ((getCurrentEpoch y).toNat - 1)
      (by change (getCurrentEpoch x).toNat ≤ _; omega)
      (by change _ ≤ (getCurrentEpoch y).toNat; omega)
  obtain ⟨zf, z⟩ := z'
  obtain rfl : zf = fork :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps pre'.chainSteps))).trans
      (fork_eq_pq pq).symm
  have nextEpoch : (getCurrentEpoch y).toNat = (getCurrentEpoch z).toNat + 1 := by
    change (getCurrentEpoch z).toNat = _ at epochZ
    omega
  obtain ⟨updates, ledger, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis raised shared pre'
  rcases departed_booked_or_popped window twoSlots genesis pq shared pre' ledger rest'
      nextEpoch start found read
      (fun inRef => (sameKey.trans key ▸ departed) (refKeys_subset_recentRefKeys y inRef))
      (sameKey.trans key ▸ unslashed) with
    ⟨unset, assigned, landed, charge, charged, index⟩ | set | popped
  · exact .inl ⟨w, read, unset, assigned, landed, charge, split ▸ charged, index⟩
  · -- From PQ an assigned exit epoch is kept, so `x` stores the same landing.
    obtain ⟨set, landed⟩ := set
    obtain ⟨later, atY, life⟩ := (tail.registryLifecycle_of_pq (Nat.le_trans (by decide)
      pq)).validators _ old found
    rw [read] at atY
    cases atY
    exact .inr (.inl ⟨set, life.exitEpoch set ▸ landed⟩)
  · exact .inr (.inr ⟨z, pre', rest', split.symm, updates, ledger, popped⟩)

/-- **At each booking of a tail from `x`, a member of `x`'s next core is held by key or popped.**

Take a member of `x`'s next core, with its validator `old` at `x`.

Split the tail at any state `ms` where the member still has no exit.

There the member holds `old`'s key, the keys are distinct, and a held core of `ms` has the key.

Or an update of the run from `x` to `ms` popped it, so its stake is in that update's spend.

It needs no collision among the legacy keys that the run derives. -/
theorem Run.booked_held_or_popped (window : RingWindow preset)
    {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail))
    {v : ValidatorIndex} (start : v ∈ heldCore pq x (getCurrentEpoch x + 1))
    {old : Validator} (found : x.validators.data[v.toNat]? = some old)
    {ms : BeaconState preset fork} (pre : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
    (rest : Run config checks ⟨fork, ms⟩ ⟨fork, u⟩) {w : Validator}
    (split : pre.append rest = tail) (read : ms.validators.data[v.toNat]? = some w)
    (unexited : w.exitEpoch = FAR_FUTURE_EPOCH) :
    w.pubkey = old.pubkey ∧ PubkeysDistinct ms ∧
      (old.pubkey ∈ heldRefKeys ms ∨
        ∃ updates, Run.CoreLedger pq pre ms (coreEntryChurnCap config preset) updates ∧
          ∃ i, ∃ h : i < updates.length, v ∈ updatePopped config pq updates[i]) := by
  -- Distinct keys at `ms`: the run to `ms` derives a part of the legacy keys.
  have unique : PubkeysDistinct ms := by
    refine Run.pubkeysDistinct_of_noLegacyKeyCollision (shared.append pre) genesis
      (registrationsPossessed_append_of_izar shared pre (Nat.le_trans (by decide) pq) possessed)
      fun bad => ?_
    refine clear (LegacyKeyCollision.mono ?_ bad)
    rw [← split, Run.append_assoc, Run.legacyKeys_append _ rest]
    exact List.subset_append_left _ _
  -- The position keeps its key from `x` to `ms`.
  have key : w.pubkey = old.pubkey := by
    obtain ⟨current, at', same⟩ := validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_and_distinct_of_chainSteps pre.chainSteps (.of_izar_le (Nat.le_trans
        (by decide) pq))).1 found
    rw [read] at at'
    cases at'
    exact same
  refine ⟨key, unique, ?_⟩
  rcases held_or_popped_at_booking window caps raised twoSlots genesis pq shared pre start read
      unexited with ⟨held, inNext⟩ | popped
  · -- An unexited validator is unslashed, and with distinct keys the slashed key would be its.
    refine .inl (Finset.mem_union_right _
      (key ▸ inNext fun ⟨other, inList, otherKey, slashed⟩ => ?_))
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem inList
    have foundJ : ms.validators.data[j]? = some ms.validators.data.toList[j] := by
      simp [Array.getElem?_eq_getElem (by simpa using hj)]
    obtain rfl := unique.index_eq foundJ read otherKey
    rw [read] at foundJ
    cases foundJ
    exact run_slashed_exit_assigned (shared.append pre) genesis caps delay _ _ read slashed unexited
  · exact .inr popped

/-- **Booked members of `x`'s next core split into keys priced where held, and popped members.**

Take members of `x`'s next core, each with a booking charge of a tail from `x`.

Each has its key at `x`, given by `keyOf`.

The members held by key wherever their bookings can be made cost at least their least held prices.

Each other member was popped by an update of the run from `x` to some state of the tail.

It needs no collision among the legacy keys that the run derives. -/
theorem Run.bookedKeys_held_or_popped (window : RingWindow preset)
    {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail))
    (post : Finset ValidatorIndex) (core : post ⊆ heldCore pq x (getCurrentEpoch x + 1))
    (keyOf : ValidatorIndex → BLSPubkey)
    (keyed : ∀ v ∈ post, ∃ old, x.validators.data[v.toNat]? = some old ∧ old.pubkey = keyOf v)
    (booked : ValidatorIndex → ℕ) (charged : PinPostBooked config checks tail post booked) :
    ∃ held ⊆ post,
      ∑ k ∈ held.image keyOf, (minWeight tail k).getD 0 ≤ Models.stake booked held ∧
      ∀ v ∈ post \ held, ∃ (ms : BeaconState preset fork)
        (pre : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
        (rest : Run config checks ⟨fork, ms⟩ ⟨fork, u⟩), pre.append rest = tail ∧
        ∃ updates, Run.CoreLedger pq pre ms (coreEntryChurnCap config preset) updates ∧
          ∃ i, ∃ h : i < updates.length, v ∈ updatePopped config pq updates[i] := by
  classical
  -- A member is held when, at each split where it has no exit, a held core has its key.
  let held := post.filter fun v => ∀ (ms : BeaconState preset fork)
    (pre : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩) (rest : Run config checks ⟨fork, ms⟩ ⟨fork, u⟩)
    (w : Validator), pre.append rest = tail → ms.validators.data[v.toNat]? = some w →
      w.exitEpoch = FAR_FUTURE_EPOCH → keyOf v ∈ heldRefKeys ms
  -- The keys at `x` are distinct, so `keyOf` tells the members apart.
  have uniqueX : PubkeysDistinct x := by
    refine Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis possessed fun bad => ?_
    refine clear (LegacyKeyCollision.mono ?_ bad)
    rw [Run.legacyKeys_append]
    exact List.subset_append_left _ _
  have distinct : ∀ a ∈ held, ∀ b ∈ held, keyOf a = keyOf b → a = b := by
    intro a inA b inB same
    obtain ⟨oldA, foundA, keyA⟩ := keyed a (Finset.mem_filter.mp inA).1
    obtain ⟨oldB, foundB, keyB⟩ := keyed b (Finset.mem_filter.mp inB).1
    exact UInt64.toNat_inj.mp (uniqueX.index_eq foundA foundB (keyA.trans (same.trans keyB.symm)))
  refine ⟨held, Finset.filter_subset _ _, ?_, ?_⟩
  · refine minWeight_sum_le_booked tail held booked
      (fun v member => charged v (Finset.mem_filter.mp member).1) keyOf distinct ?_
    intro v member m pre rest w split read unexited
    obtain ⟨inPost, always⟩ := Finset.mem_filter.mp member
    obtain ⟨mf, ms⟩ := m
    -- The tail stays at PQ, the last fork.
    obtain rfl : mf = fork :=
      (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))).trans
        (fork_eq_pq pq).symm
    obtain ⟨old, found, oldKey⟩ := keyed v inPost
    obtain ⟨key, unique, -⟩ := Run.booked_held_or_popped window caps raised twoSlots delay genesis
      pq
      shared tail possessed clear (core inPost) found pre rest split read unexited
    exact ⟨key.trans oldKey, unique, always ms pre rest w split read unexited⟩
  · intro v member
    obtain ⟨inPost, notHeld⟩ := Finset.mem_sdiff.mp member
    simp only [held, Finset.mem_filter, not_and] at notHeld
    push Not at notHeld
    obtain ⟨ms, pre, rest, w, split, read, unexited, missing⟩ := notHeld inPost
    obtain ⟨old, found, oldKey⟩ := keyed v inPost
    obtain ⟨-, -, heldOr⟩ := Run.booked_held_or_popped window caps raised twoSlots delay genesis pq
      shared tail possessed clear (core inPost) found pre rest split read unexited
    rcases heldOr with inHeld | popped
    · exact absurd (oldKey ▸ inHeld) missing
    · exact ⟨ms, pre, rest, split, popped⟩

/-- **The exits booked from a PQ state `x` that land by a tail's end fit the window's churns.**

Take validators with no exit at `x`, each with one at the end `u` of a tail from `x`.

Each lands after the epoch of `x` plus the seed lookahead, and by the epoch of `u`.

Their booked prices fit two PQ caps and an exit and a consolidation churn per epoch past that.

Each price is a departure charge of the tail: the effective balance before the booking step.

They also fit, once, what `x`'s queues carry above the PQ churns, `pinCarryExcess`.

It is `Run.pinPostBookings_le` with the split at `x`. -/
theorem Run.windowBookings_le {g : ForkedBeaconState preset} {fork : Fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset)
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (post : Finset ValidatorIndex)
    (fresh : ∀ v ∈ post, ∃ old w, x.validators.data[v.toNat]? = some old ∧
      old.exitEpoch = FAR_FUTURE_EPOCH ∧ u.validators.data[v.toNat]? = some w ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w.exitEpoch.toNat ∧
      w.exitEpoch.toNat ≤ (getCurrentEpoch u).toNat) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      Models.stake booked post ≤ 2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        ((getCurrentEpoch u).toNat -
            ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)) *
          (pinExitChurn config preset + pinConsolidationChurn config preset) +
        pinCarryExcess (config := config) x :=
  Run.pinPostBookings_le genesis caps order (fun _ => raised (Nat.le_trans (by decide) pq)) fits pq
    shared .nil tail post fresh


/-- A member of a list of numbers is at most the list's largest member. -/
private theorem le_foldr_max : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.foldr max 0
  | [], _, mem => by simp at mem
  | b :: rest, a, mem => by
    rcases List.mem_cons.mp mem with rfl | inRest
    · exact le_max_left _ _
    · exact (le_foldr_max rest a inRest).trans (le_max_right _ _)

/-- **Each step of a PQ tail reads churns at most the PQ churns at `pinCoreTotal`.** -/
theorem Run.pinChurnRates {g : ForkedBeaconState preset} {fork : Fork}
    -- The state `g` is a genesis state, and the effective-balance caps of the preset are in order.
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The churn constants of the config are in order.
    (order : ExitChurnOrder config)
    -- A full core and orbit at the Izar maximum fit `2 * 10^17` Gwei, and the fork is PQ or later.
    (fits : RingStakeFits config preset) (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    -- A run leads from `g` to `x`, and its tail leads from `x` to `u`.
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩) :
    -- The exit churn limit at the input of each step of the tail is at most `pinExitChurn`.
    (∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ pinExitChurn config preset) ∧
    -- From Electra, the consolidation churn limit there is at most `pinConsolidationChurn`.
    ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → .pectra ≤ a.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config a.state = .ok rate →
          rate.toNat ≤ pinConsolidationChurn config preset := by
  -- Each step of the tail reads a total of at most `pinCoreTotal`.
  have stepTotals {a b : ForkedBeaconState preset} {step : Step config checks a b}
      (member : tail.Contains step) :
      ∀ total, getTotalActiveBalance a.state = .ok total →
        total.toNat ≤ (pinCoreTotal config preset).toNat := by
    obtain ⟨pre, -, -⟩ := tail.contains_split step member
    exact fun _ ok => pinCoreTotal_bounds genesis caps (fun _ => raised (Nat.le_trans (by decide)
      pq)) fits
      (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)) (shared.append pre) ok
  exact ⟨fun _ member _ computed => exitChurnLimit_le_exitCapAt order (stepTotals member) computed,
    fun _ member _ _ computed =>
      consolidationChurnLimit_le_capAt order (stepTotals member) computed⟩

/-- The open-epoch window bound for one set of positions, with each queue's carry as an argument.

A queue that opens after `c` carries at most its churn and `XE` or `XC`. -/
private theorem Run.windowExitsPartials_le_open_carry {g : ForkedBeaconState preset} {fork : Fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (exitCap consolidationCap : ℕ)
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ exitCap)
    (consolidationRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → .pectra ≤ a.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config a.state = .ok rate → rate.toNat ≤ consolidationCap)
    (c : ℕ) (start : (getCurrentEpoch x).toNat ≤ c)
    (H : ℕ) (post : Finset ValidatorIndex)
    (charged : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      c < charge.epoch ∧ charge.epoch ≤ H)
    -- Each queue that opens after `c` carries at most its churn and `XE` or `XC`.
    (XE XC : ℕ)
    (exitOpen : c < (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat →
      (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)).toNat ≤ exitCap + XE)
    (consolidationOpen : c < (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat →
      (x.consolidationBalanceToConsume (Nat.le_trans (by decide) pq)).toNat ≤
        consolidationCap + XC) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      ∃ exits : List (IndexedDepartureCall preset config),
        DepartureQueueTrace (x.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
          (u.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (u.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
        let openExit := max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat (c + 1)
        let openConsolidation :=
          max (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat (c + 1)
        let partials := exits.filter fun p =>
          p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
        let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
        Models.stake booked post + (partials.map fun p => p.call.amount.toNat).sum ≤
          max preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat largest +
            preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
            (H + 1 - openExit) * exitCap + (H + 1 - openConsolidation) * consolidationCap +
            (XE + XC) := by
  classical
  -- Each queue takes its churn per epoch, one overshoot and its carry at `x` above the PQ churn.
  set M := preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  have izarLe : config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch x).toNat :=
    UInt64.le_iff_toNat_le.mp
      (shared.izarForkEpoch_le genesis (Nat.le_trans (by decide) pq))
  obtain ⟨exitsBefore, exitsAfter, consolidations, matched, exitCases, consolidationTrace,
      exitCallRates, consolidationCallRates⟩ :=
    DirectSafety.Run.departureCallTraces_seatsLowered tail electra consolidationCap exitCap
      (fun step member => by
        obtain ⟨pre, -, -⟩ := tail.contains_split step member
        exact (Run.invariant genesis.invariant (shared.append pre)).registryIndexable)
      exitRates consolidationRates
  -- The tail stays at PQ, so one exit trace runs from `x`.
  obtain ⟨-, empty, exitTrace⟩ := exitCases.resolve_right fun ⟨early, _⟩ =>
    absurd (Nat.lt_of_lt_of_le early (Nat.le_trans (by decide) pq)) (Nat.lt_irrefl _)
  subst empty
  rw [List.append_nil] at exitCallRates matched
  -- Each key has a call of its own, which its charge matches.
  have pick : ∀ v ∈ post, ∃ y ∈ exitsBefore ++ consolidations,
      y.index = some v.toNat ∧ c < y.call.epoch.toNat ∧ y.call.epoch.toNat ≤ H ∧
      y.call.amount.toNat ≤ M ∧
      ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
        charge.amount = y.call.amount.toNat := by
    intro v member
    obtain ⟨charge, inTail, index, landed, due⟩ := charged v member
    have amount : charge.amount ≤ M := by
      have bound := charge_amount_le genesis caps (shared.append tail)
          (fun _ => raised (Nat.le_trans (by decide) pq)) charge
        (by rw [Run.departureCharges_append]; exact List.mem_append_right _ inTail)
      simpa [capMaxAt_of_pq pq] using bound
    rcases matched charge inTail with ⟨y, yIn, yIndex, yEpoch, yAmount⟩ | ⟨-, atFork⟩
    · exact ⟨y, yIn, by rw [yIndex, index], by omega, by omega, by omega,
        charge, inTail, index, yAmount.symm⟩
    · omega
  let partials := exitsBefore.filter fun p =>
    p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
  let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
  have largestLe : ∀ p ∈ partials, p.call.amount.toNat ≤ largest := fun p member =>
    le_foldr_max _ _ (List.mem_map.mpr ⟨p, member, rfl⟩)
  have inPartials : ∀ p ∈ exitsBefore, p.index.isNone = true → c < p.call.epoch.toNat →
      p.call.epoch.toNat ≤ H → p ∈ partials := fun p member none after within =>
    List.mem_filter.mpr ⟨member, by simp [none, after, within]⟩
  -- A list's sum splits by any test.
  have splitSum : ∀ (l : List (IndexedDepartureCall preset config))
      (t : IndexedDepartureCall preset config → Bool),
      (l.map fun p => p.call.amount.toNat).sum =
        ((l.filter t).map fun p => p.call.amount.toNat).sum +
          ((l.filter fun p => !t p).map fun p => p.call.amount.toNat).sum := by
    intro l t
    induction l with
    | nil => simp
    | cons a rest ih =>
      cases h : t a <;> simp [h, ih] <;> omega
  by_cases emptyPost : post = ∅
  · -- With no booking from the post set, only the partials remain, in the exit queue.
    refine ⟨fun _ => 0, by simp [emptyPost, PinPostBooked], exitsBefore, exitTrace, ?_⟩
    have bound := trace_window_selected_open_le (·.call) exitsBefore exitTrace
      (fun p => p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H) c H
      exitCap (max M largest) XE exitCallRates
      (fun p inExits chosen => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at chosen
        exact (largestLe p (inPartials p inExits chosen.1.1 chosen.1.2 chosen.2)).trans
          (le_max_right _ _))
      exitOpen
    have same : (exitsBefore.filter fun p =>
        (p.index.isNone && decide (c < p.call.epoch.toNat) && decide (p.call.epoch.toNat ≤ H)) &&
          decide (c < p.call.epoch.toNat) && decide (p.call.epoch.toNat ≤ H)) = partials := by
      apply List.filter_congr
      intro p _
      cases p.index.isNone <;> cases decide (c < p.call.epoch.toNat) <;>
        cases decide (p.call.epoch.toNat ≤ H) <;> rfl
    rw [same] at bound
    show Models.stake (fun _ => 0) post + (partials.map fun p => p.call.amount.toNat).sum ≤
      max M largest + M + (H + 1 - max (x.earliestExitEpoch electra).toNat (c + 1)) * exitCap +
      (H + 1 - max (x.earliestConsolidationEpoch electra).toNat (c + 1)) * consolidationCap +
        (XE + XC)
    simp only [emptyPost, Models.stake, Finset.sum_empty, Nat.zero_add]
    omega
  obtain ⟨v0, inPost0⟩ := Finset.ne_empty_iff_nonempty.mp emptyPost
  obtain ⟨y0, -⟩ := pick v0 inPost0
  have : Nonempty (IndexedDepartureCall preset config) := ⟨y0⟩
  choose! call callIn callIndex callAfter callWithin callAmount callCharge using pick
  refine ⟨fun v => (call v).call.amount.toNat, fun v member => ?_, exitsBefore, exitTrace, ?_⟩
  · obtain ⟨charge, inTail, index, amount⟩ := callCharge v member
    exact ⟨charge, inTail, index, amount⟩
  have injective : ∀ a ∈ post, ∀ b ∈ post, call a = call b → a = b := by
    intro a inA b inB same
    have indices :=
      (callIndex a inA).symm.trans ((congrArg (·.index) same).trans (callIndex b inB))
    exact UInt64.toNat_inj.mp (Option.some.inj indices)
  let inExit := fun v => call v ∈ exitsBefore
  set S1 := post.filter inExit
  set S2 := post.filter fun v => ¬ inExit v
  -- The exit queue: the post set's exit calls and the window's partials, selected together.
  let exitSel := fun p : IndexedDepartureCall preset config =>
    decide (p ∈ S1.image call) || (p.index.isNone && c < p.call.epoch.toNat &&
      p.call.epoch.toNat ≤ H)
  have exitBound := trace_window_selected_open_le (·.call) exitsBefore exitTrace exitSel c H
    exitCap (max M largest) XE exitCallRates
    (fun p inExits chosen => by
      simp only [exitSel, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at chosen
      rcases chosen with inImage | ⟨⟨none, after⟩, within⟩
      · obtain ⟨v, inS1, rfl⟩ := Finset.mem_image.mp inImage
        exact (callAmount v (Finset.mem_filter.mp inS1).1).trans (le_max_left _ _)
      · exact (largestLe p (inPartials p inExits none after within)).trans (le_max_right _ _))
    exitOpen
  set L := exitsBefore.filter fun p =>
    exitSel p && decide (c < p.call.epoch.toNat) && decide (p.call.epoch.toNat ≤ H)
  have splitL := splitSum L fun p => p.index.isSome
  -- The index-less selected calls are the partials.
  have partialsEq : (L.filter fun p => !p.index.isSome) = partials := by
    simp only [L, List.filter_filter]
    apply List.filter_congr
    intro p _
    cases h : p.index with
    | none =>
      simp only [h, Option.isSome_none, Bool.not_false, Option.isNone_none, Bool.true_and,
        exitSel]
      have notImage : p ∉ S1.image call := fun inImage => by
        obtain ⟨v, inS1, rfl⟩ := Finset.mem_image.mp inImage
        rw [callIndex v (Finset.mem_filter.mp inS1).1] at h
        cases h
      simp only [notImage, decide_false, Bool.false_or]
      cases decide (c < p.call.epoch.toNat) <;> cases decide (p.call.epoch.toNat ≤ H) <;> rfl
    | some i => simp
  -- The post set's exit calls are among the indexed selected calls.
  have exitPart : ∑ v ∈ S1, (call v).call.amount.toNat ≤
      ((L.filter fun p => p.index.isSome).map fun p => p.call.amount.toNat).sum := by
    rw [← Finset.sum_image (f := fun p : IndexedDepartureCall preset config =>
      p.call.amount.toNat) (fun a inA b inB same => injective a (Finset.mem_filter.mp inA).1 b
        (Finset.mem_filter.mp inB).1 same)]
    refine sum_le_list_sum _ _ (fun p : IndexedDepartureCall preset config => p.call.amount.toNat)
      fun p member => ?_
    obtain ⟨v, inS1, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨inPost, inExits⟩ := Finset.mem_filter.mp inS1
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨inExits, ?_⟩, by simp [callIndex v inPost]⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by simp only [exitSel, Bool.or_eq_true, decide_eq_true_eq]; exact .inl member,
      callAfter v inPost⟩, callWithin v inPost⟩
  -- The consolidation queue: the post set's consolidation calls, as in `Run.pinPostBookings_le`.
  have consolidationBound := trace_window_selected_open_le (·.call) consolidations
    consolidationTrace (fun p => decide (p ∈ S2.image call)) c H
    consolidationCap M XC consolidationCallRates
    (fun p _ chosen => by
      obtain ⟨v, inS2, rfl⟩ := Finset.mem_image.mp (of_decide_eq_true chosen)
      exact callAmount v (Finset.mem_filter.mp inS2).1)
    consolidationOpen
  have consolidationPart : ∑ v ∈ S2, (call v).call.amount.toNat ≤
      ((consolidations.filter fun p => decide (p ∈ S2.image call) &&
        decide (c < p.call.epoch.toNat) && decide (p.call.epoch.toNat ≤ H)).map
          fun p => p.call.amount.toNat).sum := by
    rw [← Finset.sum_image (f := fun p : IndexedDepartureCall preset config =>
      p.call.amount.toNat) (fun a inA b inB same => injective a (Finset.mem_filter.mp inA).1 b
        (Finset.mem_filter.mp inB).1 same)]
    refine sum_le_list_sum _ _ (fun p : IndexedDepartureCall preset config => p.call.amount.toNat)
      fun p member => ?_
    obtain ⟨v, inS2, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨inPost, notExit⟩ := Finset.mem_filter.mp inS2
    have inConsolidations : call v ∈ consolidations := by
      rcases List.mem_append.mp (callIn v inPost) with inExits | inC
      · exact absurd inExits notExit
      · exact inC
    refine List.mem_filter.mpr ⟨inConsolidations, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨member, callAfter v inPost⟩, callWithin v inPost⟩
  have two : Models.stake (fun v => (call v).call.amount.toNat) post =
      ∑ v ∈ S1, (call v).call.amount.toNat + ∑ v ∈ S2, (call v).call.amount.toNat :=
    (Finset.sum_filter_add_sum_filter_not post inExit _).symm
  rw [partialsEq] at splitL
  show Models.stake (fun v => (call v).call.amount.toNat) post +
      (partials.map fun p => p.call.amount.toNat).sum ≤
    max M largest + M + (H + 1 - max (x.earliestExitEpoch electra).toNat (c + 1)) * exitCap +
      (H + 1 - max (x.earliestConsolidationEpoch electra).toNat (c + 1)) * consolidationCap +
      (XE + XC)
  omega

/-- The open-epoch window bound for one set of positions, for any churns that bound the tail's.

The bookings land by any epoch `H`, which may be after the tail's end.

`Run.windowBookings_le_open` splits it into two disjoint sets and cancels the index-less calls. -/
private theorem Run.windowExitsPartials_le_open_post {g : ForkedBeaconState preset} {fork : Fork}
    -- The state `g` is a genesis state, and the effective-balance caps of the preset are in order.
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    -- A run leads from `g` to `x`, and its tail leads from `x` to `u`.
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    -- Two numbers bound the churns, one for exits and one for consolidations.
    (exitCap consolidationCap : ℕ)
    -- The exit churn limit at the input of each step of the tail is at most `exitCap`.
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, the consolidation churn limit there is at most `consolidationCap`.
    (consolidationRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → .pectra ≤ a.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config a.state = .ok rate → rate.toNat ≤ consolidationCap)
    -- The epoch `c` is at least the current epoch of `x` plus `MAX_SEED_LOOKAHEAD`.
    (c : ℕ) (start : (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat ≤ c)
    -- The window ends at epoch `H`, and `post` is a set of validators.
    (H : ℕ) (post : Finset ValidatorIndex)
    -- Each validator of `post` has a charge of the tail that lands after `c` and by `H`.
    (charged : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      c < charge.epoch ∧ charge.epoch ≤ H) :
    -- Each validator of `post` has a charge of the tail with its amount in `booked`.
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      -- There is a list `exits` of calls to the exit queue.
      ∃ exits : List (IndexedDepartureCall preset config),
        -- The calls lead in order from the exit queue of `x` to that of `u`.
        DepartureQueueTrace (x.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
          (u.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (u.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
        -- The exit queue opens at its epoch at `x`, or at `c + 1` if that is later.
        let openExit := max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat (c + 1)
        -- The consolidation queue opens at its epoch at `x`, or at `c + 1` if that is later.
        let openConsolidation :=
          max (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat (c + 1)
        -- The list `partials` holds the calls without an index that land after `c` and by `H`.
        let partials := exits.filter fun p =>
          p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
        -- The largest amount of these calls is `largest`, or 0 without a call.
        let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
        -- The booked stake of `post` plus the amounts of these calls is at most the terms below.
        Models.stake booked post + (partials.map fun p => p.call.amount.toNat).sum ≤
          -- The first terms are one Izar maximum, and the larger of it and `largest`.
          max preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat largest +
            preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
            -- Each churn bound counts once per epoch from the opening of its queue to `H`.
            (H + 1 - openExit) * exitCap + (H + 1 - openConsolidation) * consolidationCap +
            -- The last term is what the queues of `x` carry above the two bounds.
            queueCarryExcess exitCap consolidationCap x := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  -- Where `x`'s queues count, they carry a churn and their excess above it.
  have exitOpen : c < (x.earliestExitEpoch electra).toNat →
      (x.exitBalanceToConsume electra).toNat ≤ exitCap + exitCarryExcess exitCap x := fun late => by
    have opens : (getCurrentEpoch x).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        (x.earliestExitEpoch electra).toNat := by omega
    simp only [exitCarryExcess, electra, ↓reduceDIte, opens, ↓reduceIte]
    omega
  have consolidationOpen : c < (x.earliestConsolidationEpoch electra).toNat →
      (x.consolidationBalanceToConsume electra).toNat ≤
        consolidationCap + consolidationCarryExcess consolidationCap x := fun late => by
    have opens : (getCurrentEpoch x).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        (x.earliestConsolidationEpoch electra).toNat := by omega
    simp only [consolidationCarryExcess, electra, ↓reduceDIte, opens, ↓reduceIte]
    omega
  obtain ⟨booked, priced, exits, trace, ineq⟩ := Run.windowExitsPartials_le_open_carry genesis caps
    raised
    pq shared tail exitCap consolidationCap exitRates consolidationRates c (by omega) H post
    charged _ _ exitOpen consolidationOpen
  exact ⟨booked, priced, exits, trace, ineq⟩

/-- **The exits booked in a window fit each queue's churn from its opening.**

Each queue counts its churn from its stored epoch at `x` or the first landing epoch, if later.

They also fit two maximal balances and what the queues carry at `x` above the churns.

The churns bound each step's churn reads, and two disjoint charged sets share the bound. -/
theorem Run.windowBookings_le_open {g : ForkedBeaconState preset} {fork : Fork}
    -- The state `g` is a genesis state, and the effective-balance caps of the preset are in order.
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    -- A run leads from `g` to `x`, and its tail leads from `x` to `u`.
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    -- Two numbers bound the churns, one for exits and one for consolidations.
    (exitCap consolidationCap : ℕ)
    -- The exit churn limit at the input of each step of the tail is at most `exitCap`.
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, the consolidation churn limit there is at most `consolidationCap`.
    (consolidationRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → .pectra ≤ a.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config a.state = .ok rate → rate.toNat ≤ consolidationCap)
    -- The sets `one` and `two` of validators are disjoint.
    (one two : Finset ValidatorIndex) (apart : Disjoint one two)
    -- Each validator of the two sets has a charge of the tail.
    (charged : ∀ v ∈ one ∪ two, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      -- The charge lands after the current epoch of `x` plus `MAX_SEED_LOOKAHEAD`.
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
      -- It lands by the current epoch of `u`.
      charge.epoch ≤ (getCurrentEpoch u).toNat) :
    -- Each validator of `one` has a charge of the tail with its amount in `booked`.
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail one booked ∧
      -- Each validator of `two` has one too.
      PinPostBooked config checks tail two booked ∧
      -- The booked stakes of the two sets add up to that of their union.
      Models.stake booked one + Models.stake booked two = Models.stake booked (one ∪ two) ∧
      -- The epoch `c` is the current epoch of `x` plus `MAX_SEED_LOOKAHEAD`.
      let c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
      -- The epoch `H` is the current epoch of `u`.
      let H := (getCurrentEpoch u).toNat
      -- The booked stake of the union is at most the sum of the terms below.
      Models.stake booked (one ∪ two) ≤
        -- The first term is two Izar maxima.
        2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
          -- The exit bound counts once per epoch from the opening of the exit queue to `H`.
          (H + 1 - max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat (c + 1)) *
            exitCap +
          -- The consolidation bound counts once per epoch from the opening of its queue to `H`.
          (H + 1 - max (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat
            (c + 1)) * consolidationCap +
          -- The last term is what the queues of `x` carry above the two bounds.
          queueCarryExcess exitCap consolidationCap x := by
  obtain ⟨booked, priced, exits, -, ineq⟩ :=
    Run.windowExitsPartials_le_open_post genesis caps raised pq shared tail exitCap consolidationCap
      exitRates consolidationRates _ (Nat.le_refl _) (getCurrentEpoch u).toNat (one ∪ two) charged
  refine ⟨booked, fun v member => priced v (Finset.mem_union_left _ member),
    fun v member => priced v (Finset.mem_union_right _ member), ?_, ?_⟩
  · unfold Models.stake
    exact (Finset.sum_union apart).symm
  -- The trace's index-less calls cancel: their largest is at most their sum.
  have fold : ∀ l : List ℕ, l.foldr max 0 ≤ l.sum := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, List.sum_cons]
      omega
  simp only at ineq ⊢
  have largest := fold ((exits.filter fun p => p.index.isNone &&
    (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < p.call.epoch.toNat &&
    p.call.epoch.toNat ≤ (getCurrentEpoch u).toNat).map fun p => p.call.amount.toNat)
  omega

/-- **Two disjoint booked sets that land after any epoch `c` and by any epoch `H` share one bound.**

`c` is at least `x`'s epoch and lookahead, and `H` may be after the tail's end.

It is `Run.windowBookings_le_open` with the window's ends as arguments (pq-orbit-swarm task 490). -/
theorem Run.windowBookings_le_from {g : ForkedBeaconState preset} {fork : Fork}
    -- The state `g` is a genesis state, and the effective-balance caps of the preset are in order.
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    -- A run leads from `g` to `x`, and its tail leads from `x` to `u`.
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    -- Two numbers bound the churns, one for exits and one for consolidations.
    (exitCap consolidationCap : ℕ)
    -- The exit churn limit at the input of each step of the tail is at most `exitCap`.
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, the consolidation churn limit there is at most `consolidationCap`.
    (consolidationRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → .pectra ≤ a.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config a.state = .ok rate → rate.toNat ≤ consolidationCap)
    -- The epoch `c` is at least the current epoch of `x` plus `MAX_SEED_LOOKAHEAD`.
    (c : ℕ) (start : (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat ≤ c) (H : ℕ)
    -- The sets `one` and `two` of validators are disjoint.
    (one two : Finset ValidatorIndex) (apart : Disjoint one two)
    -- Each validator of the two sets has a charge of the tail that lands after `c` and by `H`.
    (charged : ∀ v ∈ one ∪ two, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      c < charge.epoch ∧ charge.epoch ≤ H) :
    -- Each validator of `one` has a charge of the tail with its amount in `booked`.
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail one booked ∧
      -- Each validator of `two` has one too.
      PinPostBooked config checks tail two booked ∧
      -- The booked stakes of the two sets add up to that of their union.
      Models.stake booked one + Models.stake booked two = Models.stake booked (one ∪ two) ∧
      -- The booked stake of the union is at most the sum of the terms below.
      Models.stake booked (one ∪ two) ≤
        -- The first term is two Izar maxima.
        2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
          -- The exit bound counts once per epoch from the opening of the exit queue to `H`.
          (H + 1 - max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat (c + 1)) *
            exitCap +
          -- The consolidation bound counts once per epoch from the opening of its queue to `H`.
          (H + 1 - max (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat
            (c + 1)) * consolidationCap +
          -- The last term is what the queues of `x` carry above the two bounds.
          queueCarryExcess exitCap consolidationCap x := by
  obtain ⟨booked, priced, exits, -, ineq⟩ :=
    Run.windowExitsPartials_le_open_post genesis caps raised pq shared tail exitCap consolidationCap
      exitRates consolidationRates c start H (one ∪ two) charged
  refine ⟨booked, fun v member => priced v (Finset.mem_union_left _ member),
    fun v member => priced v (Finset.mem_union_right _ member), ?_, ?_⟩
  · unfold Models.stake
    exact (Finset.sum_union apart).symm
  -- The trace's index-less calls cancel: their largest is at most their sum.
  have fold : ∀ l : List ℕ, l.foldr max 0 ≤ l.sum := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, List.sum_cons]
      omega
  simp only at ineq ⊢
  have largest := fold ((exits.filter fun p => p.index.isNone &&
    c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H).map fun p => p.call.amount.toNat)
  omega

/-- **Bookings that land in a window from `c` to `H` fit each queue's churn and its carry.**

`c` is at least `x`'s epoch.

Each queue that opens after `c` carries at most its churn and `XE` or `XC`.

It is `Run.windowBookings_le_from` for one set, with each queue's carry as an argument. -/
theorem Run.windowBookings_le_carry {g : ForkedBeaconState preset} {fork : Fork}
    -- The state `g` is a genesis state, and the effective-balance caps of the preset are in order.
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    -- A run leads from `g` to `x`, and its tail leads from `x` to `u`.
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    -- Two numbers bound the churns, one for exits and one for consolidations.
    (exitCap consolidationCap : ℕ)
    -- The exit churn limit at the input of each step of the tail is at most `exitCap`.
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, the consolidation churn limit there is at most `consolidationCap`.
    (consolidationRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → .pectra ≤ a.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config a.state = .ok rate → rate.toNat ≤ consolidationCap)
    -- The epoch `c` is at least the current epoch of `x`.
    (c : ℕ) (start : (getCurrentEpoch x).toNat ≤ c) (H : ℕ)
    -- The set `post` holds validators.
    (post : Finset ValidatorIndex)
    -- Each validator of `post` has a charge of the tail that lands after `c` and by `H`.
    (charged : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      c < charge.epoch ∧ charge.epoch ≤ H)
    -- Two numbers bound the carries, `XE` for the exit queue and `XC` for the consolidation queue.
    (XE XC : ℕ)
    -- If the exit queue of `x` opens after `c`, its balance left is at most `exitCap + XE`.
    (exitOpen : c < (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat →
      (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)).toNat ≤ exitCap + XE)
    -- If the consolidation queue opens after `c`, its balance is at most `consolidationCap + XC`.
    (consolidationOpen : c < (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat →
      (x.consolidationBalanceToConsume (Nat.le_trans (by decide) pq)).toNat ≤
        consolidationCap + XC) :
    -- Each validator of `post` has a charge of the tail with its amount in `booked`.
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      -- The booked stake of `post` is at most the sum of the terms below.
      Models.stake booked post ≤
        -- The first term is two Izar maxima.
        2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
          -- The exit bound counts once per epoch from the opening of the exit queue to `H`.
          (H + 1 - max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat (c + 1)) *
            exitCap +
          -- The consolidation bound counts likewise for its queue, and the two carries are added.
          (H + 1 - max (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat
            (c + 1)) * consolidationCap + (XE + XC) := by
  obtain ⟨booked, priced, exits, -, ineq⟩ :=
    Run.windowExitsPartials_le_open_carry genesis caps raised pq shared tail exitCap
      consolidationCap
      exitRates consolidationRates c start H post charged XE XC exitOpen consolidationOpen
  refine ⟨booked, priced, ?_⟩
  -- The trace's index-less calls cancel: their largest is at most their sum.
  have fold : ∀ l : List ℕ, l.foldr max 0 ≤ l.sum := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, List.sum_cons]
      omega
  simp only at ineq ⊢
  have largest := fold ((exits.filter fun p => p.index.isNone &&
    c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H).map fun p => p.call.amount.toNat)
  omega

/-- **The tail's bookings in a window, with an existential trace's partial terms, fit one churn.**

Each key has a departure charge of the tail in the window from `x`'s lookahead to `u`'s epoch.

The partial terms are the trace's index-less calls, which the statement does not tie to the run.

It is the open-epoch bound at the PQ churns, counted from the first landing epoch. -/
theorem Run.windowExitsPartials_le_of_charges {g : ForkedBeaconState preset} {fork : Fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset)
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (post : Finset ValidatorIndex)
    (charged : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
      charge.epoch ≤ (getCurrentEpoch u).toNat) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      ∃ exits : List (IndexedDepartureCall preset config),
        DepartureQueueTrace (x.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
          (u.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (u.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
        let c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
        let H := (getCurrentEpoch u).toNat
        let partials := exits.filter fun p =>
          p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
        let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
        Models.stake booked post + (partials.map fun p => p.call.amount.toNat).sum ≤
          max preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat largest +
            preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
            (H - c) * (pinExitChurn config preset + pinConsolidationChurn config preset) +
            pinCarryExcess (config := config) x := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨exitRates, consolidationRates⟩ :=
    Run.pinChurnRates genesis caps raised order fits pq shared tail
  obtain ⟨booked, priced, exits, trace, bound⟩ :=
    Run.windowExitsPartials_le_open_post genesis caps raised pq shared tail
      (pinExitChurn config preset) (pinConsolidationChurn config preset) exitRates
      consolidationRates _ (Nat.le_refl _) (getCurrentEpoch u).toNat post charged
  refine ⟨booked, priced, exits, trace, ?_⟩
  -- Each queue opens no earlier than the first landing epoch, so it counts at most `H - c`.
  have exitLe := Nat.mul_le_mul_right (pinExitChurn config preset)
    (show (getCurrentEpoch u).toNat + 1 - max (x.earliestExitEpoch electra).toNat
        ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1) ≤
      (getCurrentEpoch u).toNat - ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
      by omega)
  have consolidationLe := Nat.mul_le_mul_right (pinConsolidationChurn config preset)
    (show (getCurrentEpoch u).toNat + 1 - max (x.earliestConsolidationEpoch electra).toNat
        ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1) ≤
      (getCurrentEpoch u).toNat - ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
      by omega)
  have carry : queueCarryExcess (pinExitChurn config preset) (pinConsolidationChurn config preset)
      x = pinCarryExcess (config := config) x := rfl
  dsimp only at bound ⊢
  rw [Nat.mul_add]
  omega


/-- **The tail's bookings that land by an epoch `H` fit both PQ churns per epoch up to `H`.**

Each position has a departure charge of the tail, after `x`'s epoch and lookahead and by `H`.

`H` may be after the tail's end: a booking can land after the state that makes it.

The booked prices fit two maximal balances and what `x`'s queues carry above the churns.

The index-less calls cancel as in `Run.windowBookings_le_open`. -/
theorem Run.windowBookings_le_upTo {g : ForkedBeaconState preset} {fork : Fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset)
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (H : ℕ) (post : Finset ValidatorIndex)
    (charged : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
      charge.epoch ≤ H) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      Models.stake booked post ≤ 2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        (H - ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)) *
          (pinExitChurn config preset + pinConsolidationChurn config preset) +
        pinCarryExcess (config := config) x := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨exitRates, consolidationRates⟩ :=
    Run.pinChurnRates genesis caps raised order fits pq shared tail
  obtain ⟨booked, priced, exits, -, bound⟩ :=
    Run.windowExitsPartials_le_open_post genesis caps raised pq shared tail
      (pinExitChurn config preset) (pinConsolidationChurn config preset) exitRates
      consolidationRates _ (Nat.le_refl _) H post charged
  refine ⟨booked, priced, ?_⟩
  set c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
  -- The largest index-less call is at most their sum, so the calls cancel.
  have fold : ∀ l : List ℕ, l.foldr max 0 ≤ l.sum := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, List.sum_cons]
      omega
  have largest := fold ((exits.filter fun p => p.index.isNone && c < p.call.epoch.toNat &&
    p.call.epoch.toNat ≤ H).map fun p => p.call.amount.toNat)
  -- Each queue opens no earlier than the first landing epoch, so it counts at most `H - c`.
  have exitLe := Nat.mul_le_mul_right (pinExitChurn config preset)
    (show H + 1 - max (x.earliestExitEpoch electra).toNat (c + 1) ≤ H - c by omega)
  have consolidationLe := Nat.mul_le_mul_right (pinConsolidationChurn config preset)
    (show H + 1 - max (x.earliestConsolidationEpoch electra).toNat (c + 1) ≤ H - c by omega)
  have carry : queueCarryExcess (pinExitChurn config preset) (pinConsolidationChurn config preset)
      x = pinCarryExcess (config := config) x := rfl
  dsimp only at bound
  rw [Nat.mul_add]
  omega

/-- **The exits and the partial withdrawals booked from `x` share one exit churn in a window.**

Each key has no exit at `x` and one at `u` that lands in the window from `x` to `u`.

It is `Run.windowExitsPartials_le_of_charges`, with each key's charge read from its exit at `u`. -/
theorem Run.windowExitsPartials_le {g : ForkedBeaconState preset} {fork : Fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset)
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (post : Finset ValidatorIndex)
    (fresh : ∀ v ∈ post, ∃ old w, x.validators.data[v.toNat]? = some old ∧
      old.exitEpoch = FAR_FUTURE_EPOCH ∧ u.validators.data[v.toNat]? = some w ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w.exitEpoch.toNat ∧
      w.exitEpoch.toNat ≤ (getCurrentEpoch u).toNat) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      ∃ exits : List (IndexedDepartureCall preset config),
        DepartureQueueTrace (x.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
          (u.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (u.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
        let c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
        let H := (getCurrentEpoch u).toNat
        let partials := exits.filter fun p =>
          p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
        let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
        Models.stake booked post + (partials.map fun p => p.call.amount.toNat).sum ≤
          max preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat largest +
            preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
            (H - c) * (pinExitChurn config preset + pinConsolidationChurn config preset) +
            pinCarryExcess (config := config) x :=
  Run.windowExitsPartials_le_of_charges genesis caps raised order fits pq shared tail post
    fun v member => by
      obtain ⟨old, w, found, unset, after, finite, landed, due⟩ := fresh v member
      obtain ⟨charge, charged, index, epoch⟩ :=
        departure_charge_of_assigned_lowered tail v.toNat old w found after unset finite
      -- A charge at the Izar fork epoch lands no later than `x`, before the window.
      have izarLe : config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch x).toNat :=
        UInt64.le_iff_toNat_le.mp
          (shared.izarForkEpoch_le genesis (Nat.le_trans (by decide) pq))
      have epochEq : charge.epoch = w.exitEpoch.toNat :=
        epoch.resolve_right fun ⟨_, atFork⟩ => by
          rw [atFork] at landed
          omega
      exact ⟨charge, charged, index, by omega, by omega⟩

/-- **The window's exits from `x`'s next core, by key, against the exit and partials churn.**

Take members of `x`'s next core with no exit at `x`, each with one at a tail's end `u`.

Each lands after the epoch of `x` plus the seed lookahead, and by the epoch of `u`.

Their booked prices and the window's partial withdrawals fit `Run.windowExitsPartials_le`.

The members held by key wherever their bookings can be made cost at least their least held prices.

Each other member was popped by an update of the run from `x` to a state of the tail.

It needs no collision among the legacy keys that the run derives. -/
theorem Run.windowKeyExits_le (window : RingWindow preset) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config) (fits : RingStakeFits config preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail))
    (post : Finset ValidatorIndex) (core : post ⊆ heldCore pq x (getCurrentEpoch x + 1))
    (fresh : ∀ v ∈ post, ∃ old w, x.validators.data[v.toNat]? = some old ∧
      old.exitEpoch = FAR_FUTURE_EPOCH ∧ u.validators.data[v.toNat]? = some w ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w.exitEpoch.toNat ∧
      w.exitEpoch.toNat ≤ (getCurrentEpoch u).toNat)
    (keyOf : ValidatorIndex → BLSPubkey)
    (keyed : ∀ v ∈ post, ∃ old, x.validators.data[v.toNat]? = some old ∧ old.pubkey = keyOf v) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      (∃ exits : List (IndexedDepartureCall preset config),
        DepartureQueueTrace (x.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
          (u.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (u.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
        let c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
        let H := (getCurrentEpoch u).toNat
        let partials := exits.filter fun p =>
          p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
        let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
        Models.stake booked post + (partials.map fun p => p.call.amount.toNat).sum ≤
          max preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat largest +
            preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
            (H - c) * (pinExitChurn config preset + pinConsolidationChurn config preset) +
            pinCarryExcess (config := config) x) ∧
      ∃ held ⊆ post,
        ∑ k ∈ held.image keyOf, (minWeight tail k).getD 0 ≤ Models.stake booked held ∧
        ∀ v ∈ post \ held, ∃ (ms : BeaconState preset fork)
          (pre : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
          (rest : Run config checks ⟨fork, ms⟩ ⟨fork, u⟩), pre.append rest = tail ∧
          ∃ updates, Run.CoreLedger pq pre ms (coreEntryChurnCap config preset) updates ∧
            ∃ i, ∃ h : i < updates.length, v ∈ updatePopped config pq updates[i] := by
  obtain ⟨booked, charged, bound⟩ :=
    Run.windowExitsPartials_le genesis caps raised order fits pq shared tail post fresh
  exact ⟨booked, charged, bound, Run.bookedKeys_held_or_popped window caps raised twoSlots delay
    genesis
    pq shared tail possessed clear post core keyOf keyed booked charged⟩

/-- A reference key of a state is held there: its current core has it. -/
theorem refKeys_subset_heldRefKeys {fork : Fork} (s : BeaconState preset fork) :
    refKeys s ⊆ heldRefKeys s := by
  classical
  intro k member
  unfold refKeys at member
  refine recentRefKeys_subset_heldRefKeys s ?_
  unfold recentRefKeys
  obtain ⟨inKeys, unslashed⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ inKeys, unslashed⟩

/-- **The departures from `x`'s current core split at its next core.**

A departed reference key still in `x`'s next core is left to the window's bookings and pops.

One outside it was dropped by the update before `x`, which `openingRotation` prices at `x`.

Its least held price is at most that price, since `x` holds it. -/
theorem departed_sum_le_next {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (departed : Finset BLSPubkey) (sub : departed ⊆ refKeys x.state) :
    ∑ k ∈ departed, (minWeight tail k).getD 0 ≤
      ∑ k ∈ departed.filter (· ∈ nextRefKeys x.state), (minWeight tail k).getD 0 +
        Models.stake (effectiveWeight x.state) (refKeys x.state \ nextRefKeys x.state) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not departed (· ∈ nextRefKeys x.state)]
  refine Nat.add_le_add_left ?_ _
  unfold Models.stake
  refine (Finset.sum_le_sum fun k member => ?_).trans
    (Finset.sum_le_sum_of_subset fun k member => ?_)
  · obtain ⟨w, eq, le⟩ := minWeight_le_start tail
      (refKeys_subset_heldRefKeys _ (sub (Finset.mem_filter.mp member).1))
    rw [eq, Option.getD_some]
    exact le
  · obtain ⟨inDeparted, outside⟩ := Finset.mem_filter.mp member
    exact Finset.mem_sdiff.mpr ⟨sub inDeparted, outside⟩

/-- **Departed keys whose exits were queued at `x` cost at most the window's queued exits.**

Each is a next key of `x` whose member at `x` has an exit set there, landing by `high + 1`.

Its least held price is at most its price at `x`, which holds it. -/
theorem queued_sum_le {x y : ForkedBeaconState preset} (tail : Run config checks x y) (high : Nat)
    (queued : Finset BLSPubkey) (next : queued ⊆ nextRefKeys x.state)
    (set : ∀ k ∈ queued, ∃ old ∈ x.state.validators.data.toList, old.pubkey = k ∧
      old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ old.exitEpoch.toNat ≤ high + 1) :
    ∑ k ∈ queued, (minWeight tail k).getD 0 ≤ windowQueuedCoreExitStake x high := by
  classical
  unfold windowQueuedCoreExitStake Models.stake
  refine (Finset.sum_le_sum fun k member => ?_).trans
    (Finset.sum_le_sum_of_subset fun k member => ?_)
  · obtain ⟨w, eq, le⟩ := minWeight_le_start tail (Finset.mem_union_right _ (next member))
    rw [eq, Option.getD_some]
    exact le
  · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (next member), set k member⟩

/-- A trace of the epoch stages from a state ends at one state. -/
private theorem epochTrace_unique {config : Config} {checks : SignatureChecks}
    {fork : Fork} {stages : List EpochStage} {s t t' : BeaconState preset fork}
    (one : EpochTrace (EpochStage.action config checks) stages s t)
    (two : EpochTrace (EpochStage.action config checks) stages s t') : t = t' := by
  induction one generalizing t' with
  | nil => cases two; rfl
  | cons ok _ ih =>
    cases two with
    | cons ok' rest' =>
      rw [ok] at ok'
      cases ok'
      exact ih rest'

/-- **After an update's slot, the run holds the update's registry and its read core as current.**

The slot that runs the update ends at a state `n` of the run, one epoch after its input `m`.

The stages after the update keep the registry, so `n` holds the validators the update read.

The ring keeps the core of `m`'s next epoch to `n`, where it is current: the update's read core. -/
theorem Run.UpdateAt.post (window : RingWindow preset) {fork : Fork} (pq : .pq ≤ fork)
    {first last : ForkedBeaconState preset} {run : Run config checks first last}
    {m u : BeaconState preset fork} (input : Run.UpdateAt run m u) :
    ∃ n : BeaconState preset fork, n.validators = u.validators ∧
      (getCurrentEpoch n).toNat = (getCurrentEpoch u).toNat + 1 ∧
      heldCore pq n (getCurrentEpoch n) = updateRead pq u ∧
      ∃ (pre : Run config checks first ⟨fork, n⟩) (post : Run config checks ⟨fork, n⟩ last),
        pre.append post = run := by
  obtain ⟨epochEq, sets, -, -, -⟩ := input.facts pq
  obtain ⟨slotRun, next, computed, contains, boundary, epoched, head, updated⟩ := input
  refine ⟨slotRun.result, ?_, ?_, ?_, ?_⟩
  · -- The update and the stages after it keep the registry.
    obtain ⟨before, next', head', updated', tail⟩ := processEpoch_cut .attestingSetUpdate epoched
    obtain rfl := epochTrace_unique head head'
    rw [updated] at updated'
    cases updated'
    have edge := EpochStage.action_cases.mp updated
    simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
    have tailKeeps : slotRun.epoched.validators = next.validators :=
      tail.transport (fun (s t : BeaconState preset fork) => t.validators = s.validators)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun _ member _ _ ok => validators_of_tail member ok)
    show slotRun.epoched.validators = u.validators
    rw [tailKeeps, processAttestingSetUpdate_validators edge]
  · rw [epochEq, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_boundary slotRun.next_toNat boundary
  · -- One slot from `m` to `n`, across the epoch boundary.
    have step : Run config checks ⟨fork, m⟩ ⟨fork, slotRun.result⟩ :=
      Run.nil.snoc (Step.slot computed)
    have nextEpoch : (getCurrentEpoch slotRun.result).toNat = (getCurrentEpoch m).toNat + 1 := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_boundary slotRun.next_toNat boundary
    rw [heldCore_current_of_run window pq step nextEpoch]
    unfold updateRead
    rw [epochEq]
    exact heldCore_congr (sets _).symm
  · obtain ⟨pre, post, split⟩ := Run.contains_split run (Step.slot computed) contains
    exact ⟨pre.snoc (Step.slot computed), post, split.symm⟩

/-- **After an update's slot, the run holds the update's registry and its written core as next.**

The slot that runs the update ends at a state `n` of the run, one epoch after the update's.

The stages after the update keep the registry and the ring.

A read of the ring does not depend on the slot.

So `n` holds the validators the update read, and its next core is the core the update wrote. -/
theorem Run.UpdateAt.written {fork : Fork} (pq : .pq ≤ fork)
    {first last : ForkedBeaconState preset} {run : Run config checks first last}
    {m u : BeaconState preset fork} (input : Run.UpdateAt run m u) :
    ∃ n : BeaconState preset fork, n.validators = u.validators ∧
      (getCurrentEpoch n).toNat = (getCurrentEpoch u).toNat + 1 ∧
      heldCore pq n (getCurrentEpoch u + 2) = updateWritten config pq u ∧
      ∃ (pre : Run config checks first ⟨fork, n⟩) (post : Run config checks ⟨fork, n⟩ last),
        pre.append post = run := by
  obtain ⟨epochEq, -, -, -, -⟩ := input.facts pq
  obtain ⟨slotRun, next, computed, contains, boundary, epoched, head, updated⟩ := input
  obtain ⟨before, next', head', updated', tail⟩ := processEpoch_cut .attestingSetUpdate epoched
  obtain rfl := epochTrace_unique head head'
  rw [updated] at updated'
  cases updated'
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  refine ⟨slotRun.result, ?_, ?_, ?_, ?_⟩
  · -- The update and the stages after it keep the registry.
    have tailKeeps : slotRun.epoched.validators = next.validators :=
      tail.transport (fun (s t : BeaconState preset fork) => t.validators = s.validators)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun _ member _ _ ok => validators_of_tail member ok)
    show slotRun.epoched.validators = u.validators
    rw [tailKeeps, processAttestingSetUpdate_validators edge]
  · rw [epochEq, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_boundary slotRun.next_toNat boundary
  · -- The stages after the update keep the ring, which a read takes without the slot.
    have tailSets : SetsKept next slotRun.epoched :=
      tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
        fun k member _ _ ok => setsKept_epochStage (fun same => by
          subst same; exact absurd member (by decide)) ok
    unfold updateWritten
    rw [edge]
    exact heldCore_congr (tailSets.getAttestingSet_eq pq _)
  · obtain ⟨pre, post, split⟩ := Run.contains_split run (Step.slot computed) contains
    exact ⟨pre.snoc (Step.slot computed), post, split.symm⟩

/-- **A member that an update reads costs at least its least held price, by its key.**

Take an update of a tail from `x`, and a member of the core it reads.

Let the member's key be unslashed at the tail's end.

The run state after the update's slot holds that core as current, with the update's registry.

There the key is held, keys are distinct, and its price is the stake the update read. -/
theorem minWeight_le_updateRead (window : RingWindow preset)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail))
    {mid upd : BeaconState preset fork} (input : Run.UpdateAt tail mid upd)
    {v : ValidatorIndex} (inRead : v ∈ updateRead pq upd) {w : Validator}
    (found : upd.validators.data[v.toNat]? = some w) (unslashed : ¬ SlashedAt y w.pubkey) :
    (minWeight tail w.pubkey).getD 0 ≤ effectiveBalanceNat upd v := by
  classical
  obtain ⟨n, validatorsEq, -, coreEq, pre, post, split⟩ := Run.UpdateAt.post window pq input
  have foundN : n.validators.data[v.toNat]? = some w := by rw [validatorsEq]; exact found
  have held : v ∈ heldCore pq n (getCurrentEpoch n) := coreEq ▸ inRead
  -- Slashing persists, so the key is unslashed at `n` too.
  have unslashedN : ¬ SlashedAt n w.pubkey := fun slashed =>
    unslashed (slashedAt_forward post (.of_izar_le (Nat.le_trans (by decide) pq)) slashed)
  have recent : w.pubkey ∈ recentRefKeys n := by
    unfold recentRefKeys
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (mem_keysAt_of_heldCore pq held foundN), unslashedN⟩
  have priced := minWeight_le_of_held pre post (recentRefKeys_subset_heldRefKeys n recent)
  rw [split] at priced
  -- Distinct keys at `n`: the run to `n` derives a part of the legacy keys.
  have unique : PubkeysDistinct n := by
    refine Run.pubkeysDistinct_of_noLegacyKeyCollision (shared.append pre) genesis
      (registrationsPossessed_append_of_izar shared pre (Nat.le_trans (by decide) pq) possessed)
      fun bad => ?_
    refine clear (LegacyKeyCollision.mono ?_ bad)
    rw [← split, Run.append_assoc, Run.legacyKeys_append _ post]
    exact List.subset_append_left _ _
  rw [effectiveWeight_of_member unique (Array.mem_toList_iff.mpr (Array.mem_of_getElem? foundN))]
    at priced
  have balance : effectiveBalanceNat upd v = w.effectiveBalance.toNat := by
    simp [effectiveBalanceNat, effectiveBalanceAt, getValidator, found]
  rw [balance]
  exact priced

/-- **Departed keys popped by a ledger of the tail cost at most the ledger's popped stake.**

Each key's member was popped by an update of a ledger of the run to a state of the tail.

The keys are unslashed at the tail's end, so each costs at most what its update read.

Distinct keys name distinct members of their update, and the updates are at distinct epochs. -/
theorem popped_sum_le (window : RingWindow preset)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x z y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail))
    (pre : Run config checks ⟨fork, x⟩ ⟨fork, z⟩) (rest : Run config checks ⟨fork, z⟩ ⟨fork, y⟩)
    (split : pre.append rest = tail) {churn : ℕ} {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq pre z churn updates) (popped : Finset BLSPubkey)
    (each : ∀ k ∈ popped, ∃ u ∈ updates, ∃ v ∈ updatePopped config pq u,
      ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k)
    (unslashed : ∀ k ∈ popped, ¬ SlashedAt y k) :
    ∑ k ∈ popped, (minWeight tail k).getD 0 ≤
      (updates.map fun u =>
        Models.stake (effectiveBalanceNat u) (updatePopped config pq u)).sum := by
  classical
  rcases popped.eq_empty_or_nonempty with rfl | ⟨k0, inP0⟩
  · simp
  obtain ⟨u0, -, -, -, w0, -⟩ := each k0 inP0
  have : Nonempty (BeaconState preset fork) := ⟨u0⟩
  have : Nonempty Validator := ⟨w0⟩
  choose! upd inUpdates member inPopped validatorOf foundV keyV using each
  -- Each key costs at most its popped member's stake at its update.
  have priced : ∀ k ∈ popped,
      (minWeight tail k).getD 0 ≤ effectiveBalanceNat (upd k) (member k) := by
    intro k inP
    obtain ⟨n, hn, atN⟩ := List.getElem_of_mem (inUpdates k inP)
    obtain ⟨mid, onRun, -, -⟩ := ledger.onRun n hn
    rw [atN] at onRun
    -- The update is one of the tail's.
    have input : Run.UpdateAt tail mid (upd k) := by
      obtain ⟨slotRun, next, computed, contains, more⟩ := onRun
      exact ⟨slotRun, next, computed,
        split ▸ (Run.contains_append pre rest _).mpr (.inl contains), more⟩
    have inP' := inPopped k inP
    unfold updatePopped at inP'
    have inRead := (Finset.mem_sdiff.mp (Finset.mem_filter.mp inP').1).1
    have := minWeight_le_updateRead window genesis pq shared tail possessed clear input inRead
      (foundV k inP) (by rw [keyV k inP]; exact unslashed k inP)
    rwa [keyV k inP] at this
  -- The updates are at distinct epochs, so the list has no repeats.
  have nodup : updates.Nodup := by
    refine List.nodup_iff_injective_get.mpr fun a b same => Fin.ext ?_
    have ea := ledger.epochAt a a.isLt
    have eb := ledger.epochAt b b.isLt
    simp only [List.get_eq_getElem] at same
    rw [same] at ea
    omega
  rw [← List.sum_toFinset _ nodup]
  -- Group the keys by their update.
  rw [← Finset.sum_fiberwise_of_maps_to (s := popped) (t := updates.toFinset) (g := upd)
    (fun k inP => List.mem_toFinset.mpr (inUpdates k inP))]
  refine Finset.sum_le_sum fun u _ => ?_
  -- Within one update, distinct keys name distinct members.
  have injective : ∀ a ∈ popped.filter (fun k => upd k = u),
      ∀ b ∈ popped.filter (fun k => upd k = u), member a = member b → a = b := by
    intro a inA b inB same
    obtain ⟨inPa, ua⟩ := Finset.mem_filter.mp inA
    obtain ⟨inPb, ub⟩ := Finset.mem_filter.mp inB
    have foundA := foundV a inPa
    have foundB := foundV b inPb
    rw [ua, same] at foundA
    rw [ub, foundA] at foundB
    have same' := Option.some.inj foundB
    rw [← keyV a inPa, ← keyV b inPb, same']
  calc ∑ k ∈ popped.filter (fun k => upd k = u), (minWeight tail k).getD 0
      ≤ ∑ k ∈ popped.filter (fun k => upd k = u), effectiveBalanceNat u (member k) := by
        refine Finset.sum_le_sum fun k inK => ?_
        obtain ⟨inP, uk⟩ := Finset.mem_filter.mp inK
        exact uk ▸ priced k inP
    _ = ∑ v ∈ (popped.filter (fun k => upd k = u)).image member, effectiveBalanceNat u v :=
        (Finset.sum_image injective).symm
    _ ≤ Models.stake (effectiveBalanceNat u) (updatePopped config pq u) := by
        refine Finset.sum_le_sum_of_subset fun v inImage => ?_
        obtain ⟨k, inK, rfl⟩ := Finset.mem_image.mp inImage
        obtain ⟨inP, uk⟩ := Finset.mem_filter.mp inK
        exact uk ▸ inPopped k inP

/-- **A member of a tail's update, its key unslashed at the tail's end, is unslashed there.**

The run state after the update's slot holds the update's registry, and slashing persists. -/
theorem slashedIn_eq_false_of_update (window : RingWindow preset) {fork : Fork} (pq : .pq ≤ fork)
    {x y : BeaconState preset fork} {tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩}
    {mid u : BeaconState preset fork} (input : Run.UpdateAt tail mid u) {v : ValidatorIndex}
    {w : Validator} (found : u.validators.data[v.toNat]? = some w)
    (unslashed : ¬ SlashedAt y w.pubkey) : Consensus.slashedIn u v = false := by
  obtain ⟨n, validatorsEq, -, -, -, post, -⟩ := Run.UpdateAt.post window pq input
  cases flag : w.slashed
  · simp [Consensus.slashedIn, found, flag]
  · exfalso
    have atN : n.validators.data[v.toNat]? = some w := by rw [validatorsEq]; exact found
    exact unslashed (slashedAt_forward post (.of_izar_le (Nat.le_trans (by decide) pq))
      ⟨w, Array.mem_toList_iff.mpr (Array.mem_of_getElem? atN), rfl, flag⟩)

/-- **Departed keys popped by a ledger of the tail cost at most its unslashed popped stake.**

Each key's member was popped by an update of a ledger of the run to a state of the tail.

The keys are unslashed at the tail's end, so each costs at most what its update read.

Distinct keys name distinct members of their update, and the updates are at distinct epochs. -/
theorem popped_sum_le_unslashed (window : RingWindow preset)
    -- The state `g` is a genesis state.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x z y : BeaconState preset fork}
    -- A run from genesis to `x`, and a tail from `x` to `y`.
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    -- The registrations of the run to `x` are held by the owners of their keys.
    (possessed : shared.RegistrationsPossessed)
    -- The whole run derives no colliding legacy keys.
    (clear : NoLegacyKeyCollision (shared.append tail))
    -- The tail passes the state `z`.
    (pre : Run config checks ⟨fork, x⟩ ⟨fork, z⟩) (rest : Run config checks ⟨fork, z⟩ ⟨fork, y⟩)
    -- The ledger covers the part of the tail up to `z`.
    (split : pre.append rest = tail) {churn : ℕ} {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq pre z churn updates) (popped : Finset BLSPubkey)
    -- Each key names a member that one of its updates popped.
    (each : ∀ k ∈ popped, ∃ u ∈ updates, ∃ v ∈ updatePopped config pq u,
      ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k)
    -- No key is slashed at the end.
    (unslashed : ∀ k ∈ popped, ¬ SlashedAt y k) :
    -- The least weights of the keys on the tail cost at most the unslashed popped stake.
    ∑ k ∈ popped, (minWeight tail k).getD 0 ≤
      (updates.map fun u => Models.stake (effectiveBalanceNat u)
        ((updatePopped config pq u).filter fun v => Consensus.slashedIn u v = false)).sum := by
  classical
  rcases popped.eq_empty_or_nonempty with rfl | ⟨k0, inP0⟩
  · simp
  obtain ⟨u0, -, -, -, w0, -⟩ := each k0 inP0
  have : Nonempty (BeaconState preset fork) := ⟨u0⟩
  have : Nonempty Validator := ⟨w0⟩
  choose! upd inUpdates member inPopped validatorOf foundV keyV using each
  -- Each key costs at most its popped member's stake at its update.
  have priced : ∀ k ∈ popped,
      (minWeight tail k).getD 0 ≤ effectiveBalanceNat (upd k) (member k) := by
    intro k inP
    obtain ⟨n, hn, atN⟩ := List.getElem_of_mem (inUpdates k inP)
    obtain ⟨mid, onRun, -, -⟩ := ledger.onRun n hn
    rw [atN] at onRun
    -- The update is one of the tail's.
    have input : Run.UpdateAt tail mid (upd k) := by
      obtain ⟨slotRun, next, computed, contains, more⟩ := onRun
      exact ⟨slotRun, next, computed,
        split ▸ (Run.contains_append pre rest _).mpr (.inl contains), more⟩
    have inP' := inPopped k inP
    unfold updatePopped at inP'
    have inRead := (Finset.mem_sdiff.mp (Finset.mem_filter.mp inP').1).1
    have := minWeight_le_updateRead window genesis pq shared tail possessed clear input inRead
      (foundV k inP) (by rw [keyV k inP]; exact unslashed k inP)
    rwa [keyV k inP] at this
  -- The updates are at distinct epochs, so the list has no repeats.
  have nodup : updates.Nodup := by
    refine List.nodup_iff_injective_get.mpr fun a b same => Fin.ext ?_
    have ea := ledger.epochAt a a.isLt
    have eb := ledger.epochAt b b.isLt
    simp only [List.get_eq_getElem] at same
    rw [same] at ea
    omega
  rw [← List.sum_toFinset _ nodup]
  -- Group the keys by their update.
  rw [← Finset.sum_fiberwise_of_maps_to (s := popped) (t := updates.toFinset) (g := upd)
    (fun k inP => List.mem_toFinset.mpr (inUpdates k inP))]
  refine Finset.sum_le_sum fun u _ => ?_
  -- Within one update, distinct keys name distinct members.
  have injective : ∀ a ∈ popped.filter (fun k => upd k = u),
      ∀ b ∈ popped.filter (fun k => upd k = u), member a = member b → a = b := by
    intro a inA b inB same
    obtain ⟨inPa, ua⟩ := Finset.mem_filter.mp inA
    obtain ⟨inPb, ub⟩ := Finset.mem_filter.mp inB
    have foundA := foundV a inPa
    have foundB := foundV b inPb
    rw [ua, same] at foundA
    rw [ub, foundA] at foundB
    have same' := Option.some.inj foundB
    rw [← keyV a inPa, ← keyV b inPb, same']
  calc ∑ k ∈ popped.filter (fun k => upd k = u), (minWeight tail k).getD 0
      ≤ ∑ k ∈ popped.filter (fun k => upd k = u), effectiveBalanceNat u (member k) := by
        refine Finset.sum_le_sum fun k inK => ?_
        obtain ⟨inP, uk⟩ := Finset.mem_filter.mp inK
        exact uk ▸ priced k inP
    _ = ∑ v ∈ (popped.filter (fun k => upd k = u)).image member, effectiveBalanceNat u v :=
        (Finset.sum_image injective).symm
    _ ≤ Models.stake (effectiveBalanceNat u)
          ((updatePopped config pq u).filter fun v => Consensus.slashedIn u v = false) := by
        refine Finset.sum_le_sum_of_subset fun v inImage => ?_
        obtain ⟨k, inK, rfl⟩ := Finset.mem_image.mp inImage
        obtain ⟨inP, uk⟩ := Finset.mem_filter.mp inK
        subst uk
        refine Finset.mem_filter.mpr ⟨inPopped k inP, ?_⟩
        obtain ⟨n, hn, atN⟩ := List.getElem_of_mem (inUpdates k inP)
        obtain ⟨mid, onRun, -, -⟩ := ledger.onRun n hn
        rw [atN] at onRun
        have input : Run.UpdateAt tail mid (upd k) := by
          obtain ⟨slotRun, next, computed, contains, more⟩ := onRun
          exact ⟨slotRun, next, computed,
            split ▸ (Run.contains_append pre rest _).mpr (.inl contains), more⟩
        exact slashedIn_eq_false_of_update window pq input (foundV k inP)
          (by rw [keyV k inP]; exact unslashed k inP)

/-- **A member that an update writes costs at least its least held price, by its key.**

Take an update of a tail from `x`, and a member of the core it writes.

Let the member's key be unslashed at the tail's end.

The run state after the update's slot holds that core as next, with the update's registry.

There the key is held, keys are distinct, and its price is the stake the update read. -/
theorem minWeight_le_updateWritten (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail))
    {mid upd : BeaconState preset fork} (input : Run.UpdateAt tail mid upd)
    {v : ValidatorIndex} (inWritten : v ∈ updateWritten config pq upd) {w : Validator}
    (found : upd.validators.data[v.toNat]? = some w) (unslashed : ¬ SlashedAt y w.pubkey) :
    (minWeight tail w.pubkey).getD 0 ≤ effectiveBalanceNat upd v := by
  classical
  obtain ⟨n, validatorsEq, epochN, coreEq, pre, post, split⟩ := Run.UpdateAt.written pq input
  have foundN : n.validators.data[v.toNat]? = some w := by rw [validatorsEq]; exact found
  -- The update's epoch plus two is `n`'s next epoch.
  have bound := getCurrentEpoch_succ_lt_farFuture twoSlots n
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have epochs : getCurrentEpoch upd + 2 = getCurrentEpoch n + 1 := by
    apply UInt64.toNat_inj.mp
    have two : (2 : UInt64).toNat = 2 := rfl
    have one : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_add, UInt64.toNat_add, two, one, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have held : v ∈ heldCore pq n (getCurrentEpoch n + 1) := by
    rw [← epochs, coreEq]
    exact inWritten
  -- Slashing persists, so the key is unslashed at `n` too.
  have unslashedN : ¬ SlashedAt n w.pubkey := fun slashed =>
    unslashed (slashedAt_forward post (.of_izar_le (Nat.le_trans (by decide) pq)) slashed)
  have priced := minWeight_le_of_held pre post
    (Finset.mem_union_right _ (mem_nextRefKeys_of_held pq held foundN unslashedN))
  rw [split] at priced
  have unique : PubkeysDistinct n := by
    refine Run.pubkeysDistinct_of_noLegacyKeyCollision (shared.append pre) genesis
      (registrationsPossessed_append_of_izar shared pre (Nat.le_trans (by decide) pq) possessed)
      fun bad => ?_
    refine clear (LegacyKeyCollision.mono ?_ bad)
    rw [← split, Run.append_assoc, Run.legacyKeys_append _ post]
    exact List.subset_append_left _ _
  rw [effectiveWeight_of_member unique (Array.mem_toList_iff.mpr (Array.mem_of_getElem? foundN))]
    at priced
  have balance : effectiveBalanceNat upd v = w.effectiveBalance.toNat := by
    simp [effectiveBalanceNat, effectiveBalanceAt, getValidator, found]
  rw [balance]
  exact priced

/-- A step of a run ends no later in epochs than the run. -/
private theorem Run.contains_epoch_le {a b u v : ForkedBeaconState preset}
    {run : Run config checks a b} {step : Step config checks u v} (member : run.Contains step) :
    (getCurrentEpoch v.state).toNat ≤ (getCurrentEpoch b.state).toNat := by
  obtain ⟨-, post, -⟩ := Run.contains_split run step member
  exact UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)

/-- **A run crosses each epoch boundary in one step.**

Two steps of a run that both leave epoch `E` for epoch `E + 1` start at the same state. -/
theorem Run.crossing_unique {a b : ForkedBeaconState preset} (run : Run config checks a b)
    {s₁ t₁ s₂ t₂ : ForkedBeaconState preset} {step₁ : Step config checks s₁ t₁}
    {step₂ : Step config checks s₂ t₂} (one : run.Contains step₁) (two : run.Contains step₂)
    {E : ℕ} (from₁ : (getCurrentEpoch s₁.state).toNat = E)
    (to₁ : (getCurrentEpoch t₁.state).toNat = E + 1)
    (from₂ : (getCurrentEpoch s₂.state).toNat = E)
    (to₂ : (getCurrentEpoch t₂.state).toNat = E + 1) : s₁ = s₂ := by
  induction run with
  | nil => cases one
  | snoc pre step ih =>
    cases one with
    | last =>
      cases two with
      | last => rfl
      | earlier member =>
        have := Run.contains_epoch_le member
        omega
    | earlier member₁ =>
      cases two with
      | last =>
        have := Run.contains_epoch_le member₁
        omega
      | earlier member₂ => exact ih member₁ member₂

/-- **A run has one update input per epoch.**

Two update inputs of a run at one epoch come from its one step across that epoch's end.

That step's slot and the stages before the update are computed, so the inputs are equal. -/
theorem Run.UpdateAt.unique {fork : Fork} (pq : .pq ≤ fork) {a b : ForkedBeaconState preset}
    {run : Run config checks a b} {m m' u u' : BeaconState preset fork}
    (one : Run.UpdateAt run m u) (two : Run.UpdateAt run m' u')
    (same : getCurrentEpoch u = getCurrentEpoch u') : u = u' := by
  obtain ⟨epochU, -, -, -, -⟩ := one.facts pq
  obtain ⟨epochU', -, -, -, -⟩ := two.facts pq
  obtain ⟨slotRun, next, computed, contains, boundary, -, head, -⟩ := one
  obtain ⟨slotRun', next', computed', contains', boundary', -, head', -⟩ := two
  -- Both steps leave the epoch of the inputs for the next one.
  have crosses : ∀ {mid : BeaconState preset fork} (r : AdvanceSlotRun config checks mid),
      r.next % preset.SLOTS_PER_EPOCH = 0 →
        (getCurrentEpoch r.result).toNat = (getCurrentEpoch mid).toNat + 1 := by
    intro mid r atBoundary
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_boundary r.next_toNat atBoundary
  have epochM : (getCurrentEpoch m').toNat = (getCurrentEpoch m).toNat := by
    rw [← epochU, ← epochU', same]
  have sameMid := Run.crossing_unique run contains contains' rfl (crosses slotRun boundary)
    epochM (by rw [crosses slotRun' boundary', epochM])
  cases sameMid
  -- The slot caches the same roots, and the stages before the update are computed.
  have cachedEq : slotRun.cached = slotRun'.cached := by
    have := slotRun.cachedOk.symm.trans slotRun'.cachedOk
    exact Except.ok.inj this
  rw [cachedEq] at head
  exact epochTrace_unique head head'

/-- **A ledger of a prefix of a run names updates of a ledger of the whole run.**

Each update of the prefix's ledger is an update input of the whole run, at its epoch.

The whole run's ledger has the update input of that epoch, which is the same. -/
theorem Run.CoreLedger.mem_of_prefix {fork : Fork} {pq : .pq ≤ fork}
    {x m y : BeaconState preset fork} {pre : Run config checks ⟨fork, x⟩ ⟨fork, m⟩}
    {rest : Run config checks ⟨fork, m⟩ ⟨fork, y⟩} {tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩}
    (split : pre.append rest = tail) {churn churn' : ℕ}
    {short long : List (BeaconState preset fork)}
    (ledgerShort : Run.CoreLedger pq pre m churn short)
    (ledgerLong : Run.CoreLedger pq tail y churn' long) {u : BeaconState preset fork}
    (member : u ∈ short) : u ∈ long := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem member
  obtain ⟨mid, onRun, -, -⟩ := ledgerShort.onRun i hi
  -- The update is one of the whole run's.
  have input : Run.UpdateAt tail mid short[i] := by
    obtain ⟨slotRun, next, computed, contains, more⟩ := onRun
    exact ⟨slotRun, next, computed,
      split ▸ (Run.contains_append pre rest _).mpr (.inl contains), more⟩
  -- The whole run's ledger reaches at least as many epochs.
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  change (getCurrentEpoch m).toNat ≤ (getCurrentEpoch y).toNat at later
  have lengthShort := ledgerShort.length
  have lengthLong := ledgerLong.length
  have hj : i < long.length := by omega
  obtain ⟨mid', onRun', -, -⟩ := ledgerLong.onRun i hj
  have same := Run.UpdateAt.unique pq input onRun' (UInt64.toNat_inj.mp
    ((ledgerShort.epochAt i hi).trans (ledgerLong.epochAt i hj).symm))
  rw [same]
  exact List.getElem_mem hj

/-- A member popped by a ledger update of a run from `x` holds its key from `x` there. -/
private theorem popped_key (window : RingWindow preset) {fork : Fork} {pq : .pq ≤ fork}
    {x m : BeaconState preset fork} {pre : Run config checks ⟨fork, x⟩ ⟨fork, m⟩} {churn : ℕ}
    {updates : List (BeaconState preset fork)} (ledger : Run.CoreLedger pq pre m churn updates)
    {i : ℕ} (h : i < updates.length) {v : ValidatorIndex}
    (popped : v ∈ updatePopped config pq updates[i]) {old : Validator}
    (found : x.validators.data[v.toNat]? = some old) :
    ∃ w, updates[i].validators.data[v.toNat]? = some w ∧ w.pubkey = old.pubkey := by
  have inP := popped
  unfold updatePopped at inP
  obtain ⟨-, validator, atU, -⟩ := Finset.mem_filter.mp inP
  obtain ⟨mid, onRun, -, -⟩ := ledger.onRun i h
  obtain ⟨n, validatorsEq, -, -, toN, -, -⟩ := Run.UpdateAt.post window pq onRun
  obtain ⟨atN, readN, keyN⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps toN.chainSteps (.of_izar_le (Nat.le_trans (by
      decide) pq))).1 found
  rw [validatorsEq, atU] at readN
  cases readN
  exact ⟨validator, atU, keyN⟩

open Classical in
/-- **Departed next keys of `x` split into held bookings, queued exits and pops.**

Take a state `y` of a tail from `x`, one epoch after the tail's state `z`.

Take a ledger to `z` and a ledger of the whole tail.

Take each next key of `x` that is unslashed at `y` and outside its reference keys.

It is in one of three parts.

Booked and held: its member's exit was set by the tail, lands by `y`'s epoch, and was charged.

Wherever that booking can be made, a held core has the key.

Queued: a validator of `x` with the key has its exit set there, landing by `y`'s epoch.

Popped: an update of the tail's ledger popped a member with the key.

So the departed keys cost at most the three parts' least held prices. -/
theorem departedNext_sum_le (window : RingWindow preset) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x z y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (pre : Run config checks ⟨fork, x⟩ ⟨fork, z⟩) (rest : Run config checks ⟨fork, z⟩ ⟨fork, y⟩)
    (split : pre.append rest = tail)
    (next : (getCurrentEpoch y).toNat = (getCurrentEpoch z).toNat + 1)
    {churn : ℕ} {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq pre z churn updates)
    {churn' : ℕ} {long : List (BeaconState preset fork)}
    (ledgerTail : Run.CoreLedger pq tail y churn' long)
    (departed : Finset BLSPubkey) (sub : departed ⊆ nextRefKeys x)
    (left : ∀ k ∈ departed, k ∉ refKeys y ∧ ¬ SlashedAt y k) :
    ∑ k ∈ departed, (minWeight tail k).getD 0 ≤
      ∑ k ∈ departed.filter (fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
          x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms),
        (minWeight tail k).getD 0 +
      ∑ k ∈ departed.filter (fun k => ∃ old ∈ x.validators.data.toList, old.pubkey = k ∧
          old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ old.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat),
        (minWeight tail k).getD 0 +
      ∑ k ∈ departed.filter (fun k => ∃ u ∈ long, ∃ v ∈ updatePopped config pq u,
          ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k),
        (minWeight tail k).getD 0 := by
  classical
  set f := fun k => (minWeight tail k).getD 0
  -- Every departed key is in one of the three parts.
  refine (Finset.sum_le_sum_of_subset (t := _ ∪ _ ∪ _) fun k inD => ?_).trans
    ((Models.stake_union_le (w := f) _ _).trans
      (Nat.add_le_add_right (Models.stake_union_le (w := f) _ _) _))
  obtain ⟨notRef, unslashed⟩ := left k inD
  obtain ⟨v, start, old, found, key⟩ :=
    mem_keysAt_justificationVoters pq (Finset.mem_filter.mp (sub inD)).1
  obtain ⟨w, read, sameKey⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps (.of_izar_le (Nat.le_trans
      (by decide) pq))).1 found
  -- A member popped by a ledger of a prefix of the tail is in the popped part.
  have poppedPart : ∀ {m : BeaconState preset fork} {pre' : Run config checks ⟨fork, x⟩ ⟨fork, m⟩}
      {rest' : Run config checks ⟨fork, m⟩ ⟨fork, y⟩} (_ : pre'.append rest' = tail) {c : ℕ}
      {short : List (BeaconState preset fork)} (_ : Run.CoreLedger pq pre' m c short)
      (i : ℕ) (h : i < short.length), v ∈ updatePopped config pq short[i] →
        k ∈ departed.filter (fun k => ∃ u ∈ long, ∃ v ∈ updatePopped config pq u,
          ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k) := by
    intro m pre' rest' split' c short ledger' i h popped
    obtain ⟨validator, atU, keyU⟩ := popped_key window ledger' h popped found
    exact Finset.mem_filter.mpr ⟨inD, short[i],
      Run.CoreLedger.mem_of_prefix split' ledger' ledgerTail (List.getElem_mem h),
      v, popped, validator, atU, keyU.trans key⟩
  rcases departed_booked_or_popped window twoSlots genesis pq shared pre ledger rest next start
      found read
      (sameKey.trans key ▸ notRef)
      (sameKey.trans key ▸ unslashed) with
    ⟨unset, assigned, landed, charge, charged, index⟩ | ⟨set, landed⟩ | ⟨i, h, popped⟩
  · by_cases always : ∀ (ms : BeaconState preset fork)
        (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
        (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
        pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
          w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inD, ?_⟩))
      exact ⟨v, start, old, w, found, key, read, unset, assigned, landed,
        ⟨charge, split ▸ charged, index⟩, always⟩
    · -- At some booking the key is not held, so its member was popped before it.
      push Not at always
      obtain ⟨ms, pre', rest', w', split', read', unexited', missing⟩ := always
      rcases held_or_popped_at_booking window caps raised twoSlots genesis pq shared pre' start
        read'
          unexited' with ⟨-, inNext⟩ | ⟨short, ledger', i, h, popped⟩
      · obtain ⟨atMs, readMs, keyMs⟩ := validators_getElem?_of_validatorKeys_prefix
          (validatorKeys_prefix_and_distinct_of_chainSteps pre'.chainSteps (.of_izar_le
            (Nat.le_trans (by decide) pq))).1 found
        rw [read'] at readMs
        cases readMs
        refine absurd (Finset.mem_union_right _ ?_) missing
        rw [← key, ← keyMs]
        exact inNext fun slashed => unslashed
          (slashedAt_forward rest' (.of_izar_le (Nat.le_trans (by decide) pq)) (keyMs.trans key ▸
            slashed))
      · exact Finset.mem_union_right _ (poppedPart split' ledger' i h popped)
  · -- From PQ an assigned exit epoch is kept, so `x` stores the same landing.
    obtain ⟨later, atY, life⟩ := (tail.registryLifecycle_of_pq (Nat.le_trans (by decide)
      pq)).validators _ old found
    rw [read] at atY
    cases atY
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inD, ?_⟩))
    exact ⟨old, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), key, set,
      life.exitEpoch set ▸ landed⟩
  · exact Finset.mem_union_right _ (poppedPart split ledger i h popped)

/-- **An exit that a tail sets on a member of `x`'s next core lands after the seed lookahead.**

The member is active at `x` from its core's epoch on, with no exit there.

A tail from `x` keeps activity up to `x`'s fixed epoch, `MAX_SEED_LOOKAHEAD` after its own.

So an exit at or before that epoch would end an activity the tail keeps. -/
theorem booked_lands_late (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    {v : ValidatorIndex} (start : v ∈ heldCore pq x (getCurrentEpoch x + 1))
    {old : Validator} (found : x.validators.data[v.toNat]? = some old)
    (unset : old.exitEpoch = FAR_FUTURE_EPOCH)
    {w : Validator} (read : y.validators.data[v.toNat]? = some w)
    (assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w.exitEpoch.toNat := by
  by_contra notLate
  have activated := activated_of_heldCore window twoSlots genesis pq shared .nil start found
  have bound := getCurrentEpoch_succ_lt_farFuture twoSlots x
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have seed := window.seedRoom
  rw [window.lookahead] at seed
  have one : (1 : UInt64).toNat = 1 := rfl
  have nextNat : (getCurrentEpoch x + 1).toNat = (getCurrentEpoch x).toNat + 1 := by
    rw [UInt64.toNat_add, one, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.le_iff_toNat_le, nextNat] at activated
  -- An epoch the tail keeps, where the member is active at `x` but not at `y`.
  let e : Epoch := if w.exitEpoch ≤ getCurrentEpoch x + 1 then getCurrentEpoch x + 1
    else w.exitEpoch
  have exitSize := w.exitEpoch.toNat_lt_size
  simp only [UInt64.size] at exitSize
  have assignedNat : w.exitEpoch.toNat ≠ 2 ^ 64 - 1 := fun same =>
    assigned (UInt64.toNat_inj.mp (same.trans farNat.symm))
  -- `e` is past the exit and the core's epoch, and within the lookahead.
  have eFacts : w.exitEpoch.toNat ≤ e.toNat ∧ (getCurrentEpoch x).toNat + 1 ≤ e.toNat ∧
      e.toNat ≤ (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat ∧
      e.toNat < 2 ^ 64 - 1 := by
    simp only [e]
    split
    · rename_i le
      rw [UInt64.le_iff_toNat_le, nextNat] at le
      rw [nextNat]
      omega
    · rename_i lt
      rw [UInt64.le_iff_toNat_le, nextNat] at lt
      omega
  have fixed : e ≤ activityFixedEpoch x := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    omega
  have kept := activeKept_of_chainSteps_of_pq tail.chainSteps (Nat.le_trans (by decide) pq) e
    fixed v.toNat
  have atX : isActiveAt x e v.toNat = true := by
    refine isActiveAt_of_unexited found unset ?_ ?_
    · rw [UInt64.le_iff_toNat_le]
      omega
    · rw [UInt64.lt_iff_toNat_lt]
      omega
  have atY : isActiveAt y e v.toNat = false := by
    cases h : isActiveAt y e v.toNat
    · rfl
    · obtain ⟨w', read', active⟩ := isActiveAt_eq_true_iff.mp h
      rw [read] at read'
      cases read'
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
      have := UInt64.lt_iff_toNat_lt.mp active.2
      omega
  rw [kept, atX] at atY
  cases atY

open Classical in
/-- **The membership drift's departures fit bookings, queued exits, pops and opening rotation.**

Take the reference keys of `x` that are unslashed at `y` and outside its recent cores.

Those outside `x`'s next core cost at most their stake at `x`, part of `openingRotation`.

The rest cost at most the booked keys' least prices and the window's queued exits.

They also add the ledger's popped stake. -/
theorem departedRef_sum_le (window : RingWindow preset) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x z y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail))
    (pre : Run config checks ⟨fork, x⟩ ⟨fork, z⟩) (rest : Run config checks ⟨fork, z⟩ ⟨fork, y⟩)
    (split : pre.append rest = tail)
    (next : (getCurrentEpoch y).toNat = (getCurrentEpoch z).toNat + 1)
    {churn : ℕ} {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq pre z churn updates)
    {churn' : ℕ} {long : List (BeaconState preset fork)}
    (ledgerTail : Run.CoreLedger pq tail y churn' long)
    (high : Nat) (within : (getCurrentEpoch y).toNat ≤ high + 1) :
    ∑ k ∈ ((refKeys x).filter (¬ SlashedAt y ·)).filter (· ∉ recentRefKeys y),
        (minWeight tail k).getD 0 ≤
      ∑ k ∈ ((((refKeys x).filter (¬ SlashedAt y ·)).filter (· ∉ recentRefKeys y)).filter
          (· ∈ nextRefKeys x)).filter (fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1),
          ∃ old w, x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms),
        (minWeight tail k).getD 0 +
      windowQueuedCoreExitStake ⟨fork, x⟩ high +
      (long.map fun u =>
        Models.stake (effectiveBalanceNat u) (updatePopped config pq u)).sum +
      Models.stake (effectiveWeight x) (refKeys x \ nextRefKeys x) := by
  set D := ((refKeys x).filter (¬ SlashedAt y ·)).filter (· ∉ recentRefKeys y)
  have sub : D ⊆ refKeys x := fun k member =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).1
  have outer := departed_sum_le_next tail D sub
  have inner := departedNext_sum_le window caps raised twoSlots genesis pq shared tail pre rest
    split
    next ledger ledgerTail (D.filter (· ∈ nextRefKeys x))
    (fun k member => (Finset.mem_filter.mp member).2)
    (fun k member => by
      obtain ⟨inD, -⟩ := Finset.mem_filter.mp member
      obtain ⟨inF, notRecent⟩ := Finset.mem_filter.mp inD
      exact ⟨fun inRef => notRecent (refKeys_subset_recentRefKeys y inRef),
        (Finset.mem_filter.mp inF).2⟩)
  have queued := queued_sum_le tail high ((D.filter (· ∈ nextRefKeys x)).filter fun k =>
      ∃ old ∈ x.validators.data.toList, old.pubkey = k ∧
        old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ old.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat)
    (fun k member =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).2)
    (fun k member => by
      obtain ⟨old, inList, key, set, landed⟩ := (Finset.mem_filter.mp member).2
      exact ⟨old, inList, key, set, by omega⟩)
  have popped := popped_sum_le window genesis pq shared tail
    possessed clear tail .nil rfl ledgerTail
    ((D.filter (· ∈ nextRefKeys x)).filter fun k => ∃ u ∈ long,
      ∃ v ∈ updatePopped config pq u, ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k)
    (fun k member => (Finset.mem_filter.mp member).2)
    (fun k member => by
      have inD := (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).1
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp inD).1).2)
  dsimp only at outer
  omega


open Classical in
/-- **Departed keys booked and held at their bookings fit the window's exit churn.**

Each key's member is in `x`'s next core with no exit there, and the tail booked its exit.

The exit lands after the seed lookahead (`booked_lands_late`) and by the tail's end.

Wherever the booking can be made, a held core has the key.

Then the keys cost at most the booked prices of their members.

Those fit the window's churns, with its partials, by `Run.windowExitsPartials_le`. -/
theorem bookedHeld_sum_le (window : RingWindow preset) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config) (fits : RingStakeFits config preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) (booked : Finset BLSPubkey)
    (each : ∀ k ∈ booked, ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
      x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
      y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
      (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
      ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
        (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
        pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
          w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms) :
    ∃ (post : Finset ValidatorIndex) (price : ValidatorIndex → ℕ),
      PinPostBooked config checks tail post price ∧
      ∑ k ∈ booked, (minWeight tail k).getD 0 ≤ Models.stake price post ∧
      ∃ exits : List (IndexedDepartureCall preset config),
        DepartureQueueTrace (x.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
          (y.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (y.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
        let c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
        let H := (getCurrentEpoch y).toNat
        let partials := exits.filter fun p =>
          p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
        let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
        Models.stake price post + (partials.map fun p => p.call.amount.toNat).sum ≤
          max preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat largest +
            preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
            (H - c) * (pinExitChurn config preset + pinConsolidationChurn config preset) +
            pinCarryExcess (config := config) x := by
  classical
  -- The key that `x` holds at a position.
  let keyOf : ValidatorIndex → BLSPubkey := fun v =>
    ((x.validators.data[v.toNat]?).map (·.pubkey)).getD default
  rcases booked.eq_empty_or_nonempty with rfl | ⟨k0, inB0⟩
  · obtain ⟨price, priced, bound⟩ :=
      Run.windowExitsPartials_le genesis caps raised order fits pq shared tail ∅ (by simp)
    exact ⟨∅, price, priced, by simp, bound⟩
  obtain ⟨-, -, o0, -⟩ := each k0 inB0
  have : Nonempty Validator := ⟨o0⟩
  choose! member inCore old w found key read unset assigned landed charged always using each
  let post := booked.image member
  have keyOfMember : ∀ k ∈ booked, keyOf (member k) = k := fun k inB => by
    simp only [keyOf, found k inB, Option.map_some, Option.getD_some, key k inB]
  have imageEq : post.image keyOf = booked := by
    ext k
    simp only [post, Finset.mem_image]
    constructor
    · rintro ⟨v, ⟨k', inB, rfl⟩, rfl⟩
      rw [keyOfMember k' inB]
      exact inB
    · exact fun inB => ⟨member k, ⟨k, inB, rfl⟩, keyOfMember k inB⟩
  -- Each member's booking lands in the window.
  have fresh : ∀ v ∈ post, ∃ o w', x.validators.data[v.toNat]? = some o ∧
      o.exitEpoch = FAR_FUTURE_EPOCH ∧ y.validators.data[v.toNat]? = some w' ∧
      w'.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w'.exitEpoch.toNat ∧
      w'.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat := by
    intro v inPost
    obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp inPost
    exact ⟨old k, w k, found k inB, unset k inB, read k inB, assigned k inB,
      booked_lands_late window twoSlots genesis pq shared tail (inCore k inB) (found k inB)
        (unset k inB) (read k inB) (assigned k inB), landed k inB⟩
  obtain ⟨price, priced, bound⟩ :=
    Run.windowExitsPartials_le genesis caps raised order fits pq shared tail post fresh
  -- The keys at `x` are distinct, so `keyOf` tells the members apart.
  have uniqueX : PubkeysDistinct x := by
    refine Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis possessed fun bad => ?_
    refine clear (LegacyKeyCollision.mono ?_ bad)
    rw [Run.legacyKeys_append]
    exact List.subset_append_left _ _
  have distinct : ∀ a ∈ post, ∀ b ∈ post, keyOf a = keyOf b → a = b := by
    intro a inA b inB same
    obtain ⟨ka, inKa, rfl⟩ := Finset.mem_image.mp inA
    obtain ⟨kb, inKb, rfl⟩ := Finset.mem_image.mp inB
    rw [keyOfMember ka inKa, keyOfMember kb inKb] at same
    subst same
    rfl
  have held : ∀ v ∈ post, ∀ (m : ForkedBeaconState preset)
      (pre : Run config checks ⟨fork, x⟩ m) (rest : Run config checks m ⟨fork, y⟩)
      (w' : Validator), pre.append rest = tail → m.state.validators.data[v.toNat]? = some w' →
      w'.exitEpoch = FAR_FUTURE_EPOCH →
        w'.pubkey = keyOf v ∧ PubkeysDistinct m.state ∧ keyOf v ∈ heldRefKeys m.state := by
    intro v inPost m pre rest w' split read' unexited
    obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp inPost
    obtain ⟨mf, ms⟩ := m
    obtain rfl : mf = fork :=
      (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))).trans
        (fork_eq_pq pq).symm
    obtain ⟨atMs, readMs, keyMs⟩ := validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_and_distinct_of_chainSteps pre.chainSteps (.of_izar_le (Nat.le_trans
        (by decide) pq))).1
      (found k inB)
    rw [read'] at readMs
    cases readMs
    refine ⟨by rw [keyMs, keyOfMember k inB, key k inB], ?_, ?_⟩
    · refine Run.pubkeysDistinct_of_noLegacyKeyCollision (shared.append pre) genesis
        (registrationsPossessed_append_of_izar shared pre (Nat.le_trans (by decide) pq)
          possessed)
        fun bad => clear (LegacyKeyCollision.mono ?_ bad)
      rw [← split, Run.append_assoc, Run.legacyKeys_append _ rest]
      exact List.subset_append_left _ _
    · rw [keyOfMember k inB]
      exact always k inB ms pre rest w' split read' unexited
  have sum := minWeight_sum_le_booked tail post price priced keyOf distinct held
  rw [imageEq] at sum
  exact ⟨post, price, priced, sum, bound⟩

open Classical in
/-- **Departed keys booked and held at their bookings: their charges, and any price of them.**

Each key's member is in `x`'s next core with no exit there, and the tail booked its exit.

The exit lands after the seed lookahead (`booked_lands_late`) and by the tail's end.

Wherever the booking can be made, a held core has the key.

Then the keys cost at most the booked prices of their members.

Each member's key at `y` is booked, so other booked sets can be kept apart by key.

Any prices given by those charges bound the keys, so one window bound can price them with others. -/
theorem bookedHeld_charged (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) (booked : Finset BLSPubkey)
    (each : ∀ k ∈ booked, ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
      x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
      y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
      (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
      ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
        (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
        pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
          w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms) :
    ∃ post : Finset ValidatorIndex,
      (∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
        (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
        charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
      (∀ v ∈ post, ∃ w, y.validators.data[v.toNat]? = some w ∧ w.pubkey ∈ booked) ∧
      ∀ price : ValidatorIndex → ℕ, PinPostBooked config checks tail post price →
        ∑ k ∈ booked, (minWeight tail k).getD 0 ≤ Models.stake price post := by
  classical
  -- The key that `x` holds at a position.
  let keyOf : ValidatorIndex → BLSPubkey := fun v =>
    ((x.validators.data[v.toNat]?).map (·.pubkey)).getD default
  rcases booked.eq_empty_or_nonempty with rfl | ⟨k0, inB0⟩
  · exact ⟨∅, by simp, by simp, fun _ _ => by simp⟩
  obtain ⟨-, -, o0, -⟩ := each k0 inB0
  have : Nonempty Validator := ⟨o0⟩
  choose! member inCore old w found key read unset assigned landed charged always using each
  let post := booked.image member
  have keyOfMember : ∀ k ∈ booked, keyOf (member k) = k := fun k inB => by
    simp only [keyOf, found k inB, Option.map_some, Option.getD_some, key k inB]
  have imageEq : post.image keyOf = booked := by
    ext k
    simp only [post, Finset.mem_image]
    constructor
    · rintro ⟨v, ⟨k', inB, rfl⟩, rfl⟩
      rw [keyOfMember k' inB]
      exact inB
    · exact fun inB => ⟨member k, ⟨k, inB, rfl⟩, keyOfMember k inB⟩
  -- Each member's booking lands in the window.
  have fresh : ∀ v ∈ post, ∃ o w', x.validators.data[v.toNat]? = some o ∧
      o.exitEpoch = FAR_FUTURE_EPOCH ∧ y.validators.data[v.toNat]? = some w' ∧
      w'.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w'.exitEpoch.toNat ∧
      w'.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat := by
    intro v inPost
    obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp inPost
    exact ⟨old k, w k, found k inB, unset k inB, read k inB, assigned k inB,
      booked_lands_late window twoSlots genesis pq shared tail (inCore k inB) (found k inB)
        (unset k inB) (read k inB) (assigned k inB), landed k inB⟩
  -- Each booking is a charge of the tail in the window.
  have izarLe : config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch x).toNat :=
    UInt64.le_iff_toNat_le.mp
      (shared.izarForkEpoch_le genesis (Nat.le_trans (by decide) pq))
  have charges : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
      charge.epoch ≤ (getCurrentEpoch y).toNat := by
    intro v inPost
    obtain ⟨o, w', foundO, unsetO, readW, assignedW, lateW, landedW⟩ := fresh v inPost
    obtain ⟨charge, charged', index, epoch⟩ :=
      departure_charge_of_assigned_lowered tail v.toNat o w' foundO readW unsetO assignedW
    have epochEq : charge.epoch = w'.exitEpoch.toNat := epoch.resolve_right fun ⟨_, atFork⟩ => by
      rw [atFork] at lateW
      omega
    exact ⟨charge, charged', index, by omega, by omega⟩
  -- The keys at `x` are distinct, so `keyOf` tells the members apart.
  have uniqueX : PubkeysDistinct x := by
    refine Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis possessed fun bad => ?_
    refine clear (LegacyKeyCollision.mono ?_ bad)
    rw [Run.legacyKeys_append]
    exact List.subset_append_left _ _
  have distinct : ∀ a ∈ post, ∀ b ∈ post, keyOf a = keyOf b → a = b := by
    intro a inA b inB same
    obtain ⟨ka, inKa, rfl⟩ := Finset.mem_image.mp inA
    obtain ⟨kb, inKb, rfl⟩ := Finset.mem_image.mp inB
    rw [keyOfMember ka inKa, keyOfMember kb inKb] at same
    subst same
    rfl
  have held : ∀ v ∈ post, ∀ (m : ForkedBeaconState preset)
      (pre : Run config checks ⟨fork, x⟩ m) (rest : Run config checks m ⟨fork, y⟩)
      (w' : Validator), pre.append rest = tail → m.state.validators.data[v.toNat]? = some w' →
      w'.exitEpoch = FAR_FUTURE_EPOCH →
        w'.pubkey = keyOf v ∧ PubkeysDistinct m.state ∧ keyOf v ∈ heldRefKeys m.state := by
    intro v inPost m pre rest w' split read' unexited
    obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp inPost
    obtain ⟨mf, ms⟩ := m
    obtain rfl : mf = fork :=
      (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))).trans
        (fork_eq_pq pq).symm
    obtain ⟨atMs, readMs, keyMs⟩ := validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_and_distinct_of_chainSteps pre.chainSteps (.of_izar_le (Nat.le_trans
        (by decide) pq))).1
      (found k inB)
    rw [read'] at readMs
    cases readMs
    refine ⟨by rw [keyMs, keyOfMember k inB, key k inB], ?_, ?_⟩
    · refine Run.pubkeysDistinct_of_noLegacyKeyCollision (shared.append pre) genesis
        (registrationsPossessed_append_of_izar shared pre (Nat.le_trans (by decide) pq)
          possessed)
        fun bad => clear (LegacyKeyCollision.mono ?_ bad)
      rw [← split, Run.append_assoc, Run.legacyKeys_append _ rest]
      exact List.subset_append_left _ _
    · rw [keyOfMember k inB]
      exact always k inB ms pre rest w' split read' unexited
  -- Each member keeps its key to `y`.
  have keysY : ∀ v ∈ post, ∃ w, y.validators.data[v.toNat]? = some w ∧ w.pubkey ∈ booked := by
    intro v inPost
    obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp inPost
    obtain ⟨atY, readY, keyY⟩ := validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps (.of_izar_le (Nat.le_trans
        (by decide) pq))).1
      (found k inB)
    exact ⟨atY, readY, by rw [keyY, key k inB]; exact inB⟩
  refine ⟨post, charges, keysY, fun price priced => ?_⟩
  have sum := minWeight_sum_le_booked tail post price priced keyOf distinct held
  rw [imageEq] at sum
  exact sum

open Classical in
/-- **The membership drift's departures fit window churn, queued exits, pops and rotation.**

Take the reference keys of `x` that are unslashed at the tail's end `y`.

Keep those outside `y`'s recent cores.

They cost at most the booked prices of a set of members and the window's queued exits.

They also add the popped stake of the tail's ledger.

They add the stake of `x`'s reference keys outside its next core, as `openingRotation` does.

The booked prices, with the window's partials, fit `Run.windowExitsPartials_le`. -/
theorem departures_le (window : RingWindow preset) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config) (fits : RingStakeFits config preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail))
    {churn' : ℕ} {long : List (BeaconState preset fork)}
    (ledgerTail : Run.CoreLedger pq tail y churn' long)
    (high : Nat) (within : (getCurrentEpoch y).toNat ≤ high + 1) :
    ∃ (post : Finset ValidatorIndex) (price : ValidatorIndex → ℕ),
      PinPostBooked config checks tail post price ∧
      (∑ k ∈ ((refKeys x).filter (¬ SlashedAt y ·)).filter (· ∉ recentRefKeys y),
          (minWeight tail k).getD 0 ≤
        Models.stake price post + windowQueuedCoreExitStake ⟨fork, x⟩ high +
          (long.map fun u =>
            Models.stake (effectiveBalanceNat u) (updatePopped config pq u)).sum +
          Models.stake (effectiveWeight x) (refKeys x \ nextRefKeys x)) ∧
      ∃ exits : List (IndexedDepartureCall preset config),
        DepartureQueueTrace (x.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
          (y.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (y.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
        let c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
        let H := (getCurrentEpoch y).toNat
        let partials := exits.filter fun p =>
          p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
        let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
        Models.stake price post + (partials.map fun p => p.call.amount.toNat).sum ≤
          max preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat largest +
            preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
            (H - c) * (pinExitChurn config preset + pinConsolidationChurn config preset) +
            pinCarryExcess (config := config) x := by
  classical
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  change (getCurrentEpoch x).toNat ≤ (getCurrentEpoch y).toNat at later
  by_cases same : (getCurrentEpoch y).toNat = (getCurrentEpoch x).toNat
  · -- Within `x`'s epoch nothing departs.
    obtain ⟨price, priced, bound⟩ :=
      Run.windowExitsPartials_le genesis caps raised order fits pq shared tail ∅ (by simp)
    refine ⟨∅, price, priced, ?_, bound⟩
    have empty : ((refKeys x).filter (¬ SlashedAt y ·)).filter (· ∉ recentRefKeys y) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun k member => ?_
      obtain ⟨inF, notRecent⟩ := Finset.mem_filter.mp member
      obtain ⟨inRef, unslashed⟩ := Finset.mem_filter.mp inF
      exact notRecent (refKeys_mem_recent_of_sameEpoch pq tail (UInt64.toNat_inj.mp same)
        inRef unslashed)
    rw [empty, Finset.sum_empty]
    exact Nat.zero_le _
  -- Split the tail at its last epoch before `y`'s, with a ledger to there.
  obtain ⟨z', pre, rest, epochZ, split⟩ :=
    Run.exists_epoch_split tail ((getCurrentEpoch y).toNat - 1)
      (by change (getCurrentEpoch x).toNat ≤ _; omega)
      (by change _ ≤ (getCurrentEpoch y).toNat; omega)
  obtain ⟨zf, z⟩ := z'
  obtain rfl : zf = fork :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))).trans
      (fork_eq_pq pq).symm
  have next : (getCurrentEpoch y).toNat = (getCurrentEpoch z).toNat + 1 := by
    change (getCurrentEpoch z).toNat = _ at epochZ
    omega
  obtain ⟨updates, ledger, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis raised shared pre
  have parts := departedRef_sum_le window caps raised twoSlots genesis pq shared tail
    possessed clear pre rest
    split.symm next ledger ledgerTail high within
  obtain ⟨post, price, priced, bookedLe, bound⟩ :=
    bookedHeld_sum_le window caps raised order fits twoSlots genesis pq shared tail possessed clear
      ((((((refKeys x).filter (¬ SlashedAt y ·)).filter (· ∉ recentRefKeys y)).filter
        (· ∈ nextRefKeys x)).filter fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1),
          ∃ old w, x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          ∀ (ms : BeaconState preset _) (pre' : Run config checks ⟨_, x⟩ ⟨_, ms⟩)
            (rest' : Run config checks ⟨_, ms⟩ ⟨_, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms))
      fun k member => (Finset.mem_filter.mp member).2
  exact ⟨post, price, priced, by omega, bound⟩

/-- **Keys admitted by a ledger of the tail cost at most the ledger's admitted stake.**

Each key's member was admitted by an update of a ledger of the tail: written, not read.

The keys are unslashed at the tail's end, so each costs at most what its update read.

Distinct keys name distinct members of their update, and the updates are at distinct epochs. -/
theorem admitted_sum_le (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {updates : List (BeaconState preset fork)} (ledger : Run.CoreLedger pq tail y churn updates)
    (admitted : Finset BLSPubkey)
    (each : ∀ k ∈ admitted, ∃ u ∈ updates,
      ∃ v ∈ updateWritten config pq u \ updateRead pq u,
      ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k)
    (unslashed : ∀ k ∈ admitted, ¬ SlashedAt y k) :
    ∑ k ∈ admitted, (minWeight tail k).getD 0 ≤ coreAdmittedSum config pq updates := by
  classical
  rcases admitted.eq_empty_or_nonempty with rfl | ⟨k0, inA0⟩
  · simp
  obtain ⟨u0, -, -, -, w0, -⟩ := each k0 inA0
  have : Nonempty (BeaconState preset fork) := ⟨u0⟩
  have : Nonempty Validator := ⟨w0⟩
  choose! upd inUpdates member inAdmitted validatorOf foundV keyV using each
  -- Each key costs at most its admitted member's stake at its update.
  have priced : ∀ k ∈ admitted,
      (minWeight tail k).getD 0 ≤ effectiveBalanceNat (upd k) (member k) := by
    intro k inA
    obtain ⟨n, hn, atN⟩ := List.getElem_of_mem (inUpdates k inA)
    obtain ⟨mid, onRun, -, -⟩ := ledger.onRun n hn
    rw [atN] at onRun
    have := minWeight_le_updateWritten twoSlots genesis pq shared tail possessed clear onRun
      (Finset.mem_sdiff.mp (inAdmitted k inA)).1 (foundV k inA)
      (by rw [keyV k inA]; exact unslashed k inA)
    rwa [keyV k inA] at this
  -- The updates are at distinct epochs, so the list has no repeats.
  have nodup : updates.Nodup := by
    refine List.nodup_iff_injective_get.mpr fun a b same => Fin.ext ?_
    have ea := ledger.epochAt a a.isLt
    have eb := ledger.epochAt b b.isLt
    simp only [List.get_eq_getElem] at same
    rw [same] at ea
    omega
  unfold coreAdmittedSum
  rw [← List.sum_toFinset _ nodup]
  -- Group the keys by their update.
  rw [← Finset.sum_fiberwise_of_maps_to (s := admitted) (t := updates.toFinset) (g := upd)
    (fun k inA => List.mem_toFinset.mpr (inUpdates k inA))]
  refine Finset.sum_le_sum fun u _ => ?_
  -- Within one update, distinct keys name distinct members.
  have injective : ∀ a ∈ admitted.filter (fun k => upd k = u),
      ∀ b ∈ admitted.filter (fun k => upd k = u), member a = member b → a = b := by
    intro a inA b inB same
    obtain ⟨inAa, ua⟩ := Finset.mem_filter.mp inA
    obtain ⟨inAb, ub⟩ := Finset.mem_filter.mp inB
    have foundA := foundV a inAa
    have foundB := foundV b inAb
    rw [ua, same] at foundA
    rw [ub, foundA] at foundB
    have same' := Option.some.inj foundB
    rw [← keyV a inAa, ← keyV b inAb, same']
  calc ∑ k ∈ admitted.filter (fun k => upd k = u), (minWeight tail k).getD 0
      ≤ ∑ k ∈ admitted.filter (fun k => upd k = u), effectiveBalanceNat u (member k) := by
        refine Finset.sum_le_sum fun k inK => ?_
        obtain ⟨inA, uk⟩ := Finset.mem_filter.mp inK
        exact uk ▸ priced k inA
    _ = ∑ v ∈ (admitted.filter (fun k => upd k = u)).image member, effectiveBalanceNat u v :=
        (Finset.sum_image injective).symm
    _ ≤ coreAdmittedAt config pq u := by
        unfold coreAdmittedAt
        refine Finset.sum_le_sum_of_subset fun v inImage => ?_
        obtain ⟨k, inK, rfl⟩ := Finset.mem_image.mp inImage
        obtain ⟨inA, uk⟩ := Finset.mem_filter.mp inK
        exact uk ▸ inAdmitted k inA

/-- The core of a state's previous epoch is one of the cores it holds. -/
theorem heldCore_previous_subset {fork : Fork} (pq : .pq ≤ fork) (s : BeaconState preset fork) :
    heldCore pq s (getPreviousEpoch s) ⊆ heldCores pq s := by
  intro v member
  have previous := getPreviousEpoch_toNat s
  unfold heldCores
  by_cases zero : (getCurrentEpoch s).toNat = 0
  · have same : getPreviousEpoch s = getCurrentEpoch s := UInt64.toNat_inj.mp (by omega)
    rw [same] at member
    exact Finset.mem_union_left _ (Finset.mem_union_right _ member)
  · have same : getPreviousEpoch s = getCurrentEpoch s - 1 := by
      apply UInt64.toNat_inj.mp
      rw [previous, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        have : (1 : UInt64).toNat = 1 := rfl
        omega))]
      rfl
    rw [same] at member
    exact Finset.mem_union_left _ (Finset.mem_union_left _ member)

/-- **Within `x`'s epoch the boundary keys stay `x`'s boundary keys.**

A boundary key of the end is a key of its previous core, which `x` reads too.

Its position keeps its key along the run, and slashing persists, so the key is recent at `x`.

It is no reference key of `x`, or `refKeys_mem_of_sameEpoch` would keep it one. -/
theorem boundary_subset_of_sameEpoch {fork : Fork} (pq : .pq ≤ fork)
    {x y : BeaconState preset fork} (inRange : AttestingSetsInRange x)
    (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (same : getCurrentEpoch y = getCurrentEpoch x) :
    recentRefKeys y \ refKeys y ⊆ recentRefKeys x \ refKeys x := by
  classical
  intro k mem
  obtain ⟨recent, notRef⟩ := Finset.mem_sdiff.mp mem
  have recent' := recent
  unfold recentRefKeys at recent'
  obtain ⟨inKeys, unslashed⟩ := Finset.mem_filter.mp recent'
  have notRefX : k ∉ refKeys x := fun ref =>
    notRef (refKeys_mem_of_sameEpoch pq tail same ref unslashed)
  refine Finset.mem_sdiff.mpr ⟨?_, notRefX⟩
  rcases Finset.mem_union.mp inKeys with current | previous
  · -- A current key of `y`, unslashed there, is a reference key of `y`.
    exact absurd (Finset.mem_filter.mpr ⟨current, unslashed⟩ : k ∈ refKeys y) notRef
  -- `y`'s previous core is `x`'s, since no transition lies between them.
  obtain ⟨v, held, w, read, key⟩ := mem_keysAt_justificationVoters pq previous
  obtain ⟨t, eq, kept⟩ := runKept_of_pq (config := config) (checks := checks) pq tail
  cases eq
  have apart : RingApart x y (getPreviousEpoch y) := fun c low high => by
    rw [same] at high
    exact absurd (UInt64.lt_of_le_of_lt low high) (UInt64.lt_irrefl _)
  have previousEq : getPreviousEpoch y = getPreviousEpoch x := by
    unfold getPreviousEpoch
    rw [same]
  rw [heldCore_congr (kept.attesting pq _ apart), previousEq] at held
  obtain ⟨old, found⟩ := heldCores_registered inRange (heldCore_previous_subset pq x held)
  obtain ⟨current, readY, sameKey⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps (.of_izar_le (Nat.le_trans
      (by decide) pq))).1 found
  rw [read] at readY
  cases readY
  have oldKey : old.pubkey = k := sameKey.symm.trans key
  have unslashedX : ¬ SlashedAt x k := fun slashed =>
    unslashed (slashedAt_forward tail (.of_izar_le (Nat.le_trans (by decide) pq)) slashed)
  unfold recentRefKeys
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (oldKey ▸ mem_keysAt_of_heldCore pq held found), unslashedX⟩

/-- **A held member's key at a PQ state is one of its recent or next keys, if unslashed.**

At epoch 0 the epoch before wraps far past the ring, which holds no set with members there. -/
theorem heldCores_key_mem (window : RingWindow preset) {fork : Fork} (pq : .pq ≤ fork)
    {x : BeaconState preset fork} (sets : AttestingSetsWellFormed x) {v : ValidatorIndex}
    (heldX : v ∈ heldCores pq x) {old : Validator}
    (found : x.validators.data[v.toNat]? = some old) (unslashedX : ¬ SlashedAt x old.pubkey) :
    old.pubkey ∈ recentRefKeys x ∪ nextRefKeys x := by
  classical
  unfold heldCores at heldX
  rcases Finset.mem_union.mp heldX with early | next
  · rcases Finset.mem_union.mp early with previous | current
    · refine Finset.mem_union_left _ ?_
      unfold recentRefKeys
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, unslashedX⟩
      by_cases zero : (getCurrentEpoch x).toNat = 0
      · -- At epoch 0 the epoch before wraps far past the ring, which holds no such set.
        exfalso
        unfold heldCore at previous
        split at previous
        · rename_i attestingSet readOk
          have tagged := sets.tagged pq _ attestingSet readOk (by
            intro empty
            unfold AttestingSet.members at empty
            rw [Base.mergeSort_eq] at empty
            have := List.mem_toFinset.mp previous
            have perm := List.mergeSort_perm
              (attestingSet.core.data.toList ++ attestingSet.orbit.data.toList)
              (fun a b => decide (a ≤ b))
            rw [empty] at perm
            exact absurd (perm.symm.subset (List.mem_append_left _ this)) (by simp))
          rw [getAttestingSet_epoch readOk, window.lookahead] at tagged
          have wrap : (getCurrentEpoch x - 1).toNat = 2 ^ 64 - 1 := by
            rw [UInt64.toNat_sub, zero]
            rfl
          have : (1 : UInt64).toNat = 1 := rfl
          omega
        · simp at previous
      · have same : getCurrentEpoch x - 1 = getPreviousEpoch x := by
          apply UInt64.toNat_inj.mp
          rw [getPreviousEpoch_toNat, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
            have : (1 : UInt64).toNat = 1 := rfl
            omega))]
          rfl
        rw [same] at previous
        exact mem_keysAt_of_heldCore pq previous found
    · refine Finset.mem_union_left _ ?_
      unfold recentRefKeys
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (mem_keysAt_of_heldCore pq current found), unslashedX⟩
  · refine Finset.mem_union_right _ ?_
    unfold nextRefKeys
    exact Finset.mem_filter.mpr ⟨mem_keysAt_of_heldCore pq next found, unslashedX⟩

open Classical in
/-- **Keys that join the recent cores cost at most `x`'s other held stake and the admitted stake.**

Take the recent keys of the tail's end `y` outside `x`'s reference keys.

Each is held at `x` under the same position, in its previous or next core, priced at `x`.

Or an update of the tail's ledger admitted its position. -/
theorem joined_sum_le (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long) :
    ∑ k ∈ (recentRefKeys y).filter (· ∉ refKeys x), (minWeight tail k).getD 0 ≤
      Models.stake (effectiveWeight x) ((recentRefKeys x ∪ nextRefKeys x) \ refKeys x) +
        coreAdmittedSum config pq long := by
  classical
  have sets : AttestingSetsWellFormed x := Run.attestingSetsWellFormed window.seedRoom
    shared (.of_lt (by rw [genesis.phase0]; decide) _)
  set J := (recentRefKeys y).filter (· ∉ refKeys x)
  let A := J.filter fun k => ∃ u ∈ long, ∃ v ∈ updateWritten config pq u \ updateRead pq u,
    ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k
  let H := J.filter fun k => k ∈ (recentRefKeys x ∪ nextRefKeys x) \ refKeys x
  -- Every joined key is held at `x` outside its current core, or admitted.
  have cover : J ⊆ H ∪ A := by
    intro k inJ
    obtain ⟨inRecent, notRef⟩ := Finset.mem_filter.mp inJ
    unfold recentRefKeys at inRecent
    obtain ⟨inKeys, unslashed⟩ := Finset.mem_filter.mp inRecent
    -- The key is a member's key in `y`'s current or previous core.
    obtain ⟨v, held, w, read, key⟩ : ∃ v ∈ heldCores pq y, ∃ w,
        y.validators.data[v.toNat]? = some w ∧ w.pubkey = k := by
      rcases Finset.mem_union.mp inKeys with current | previous
      · obtain ⟨v, inCore, w, read, key⟩ := mem_keysAt_justificationVoters pq current
        exact ⟨v, Finset.mem_union_left _ (Finset.mem_union_right _ inCore), w, read, key⟩
      · obtain ⟨v, inCore, w, read, key⟩ := mem_keysAt_justificationVoters pq previous
        exact ⟨v, heldCore_previous_subset pq y inCore, w, read, key⟩
    rcases coreLedger_joined_key window.lookahead ledgerTail held read with
      ⟨heldX, sameKey⟩ | ⟨u, inLong, entered, validator, atU, -⟩
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inJ, ?_⟩)
      obtain ⟨old, found⟩ := heldCores_registered sets.inRange heldX
      have oldKey : old.pubkey = k := (sameKey old found).trans key
      -- Slashing persists, so the key is unslashed at `x` too.
      have unslashedX : ¬ SlashedAt x old.pubkey := fun slashed =>
        unslashed (slashedAt_forward tail (.of_izar_le (Nat.le_trans (by decide) pq)) (oldKey ▸
          slashed))
      exact Finset.mem_sdiff.mpr
        ⟨oldKey ▸ heldCores_key_mem window pq sets heldX found unslashedX, notRef⟩
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inJ, u, inLong, v, entered, ?_⟩)
      -- The run after the update keeps the position's key to `y`.
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem inLong
      obtain ⟨mid, onRun, -, -⟩ := ledgerTail.onRun i hi
      obtain ⟨n, validatorsEq, -, -, -, post, -⟩ := Run.UpdateAt.written pq onRun
      have atN : n.validators.data[v.toNat]? = some validator := by rw [validatorsEq]; exact atU
      obtain ⟨atY, readY, keyY⟩ := validators_getElem?_of_validatorKeys_prefix
        (validatorKeys_prefix_and_distinct_of_chainSteps post.chainSteps (.of_izar_le
          (Nat.le_trans (by decide) pq))).1 atN
      rw [read] at readY
      cases readY
      exact ⟨validator, atU, keyY.symm.trans key⟩
  have unslashedJ : ∀ k ∈ J, ¬ SlashedAt y k := fun k inJ => by
    have inRecent := (Finset.mem_filter.mp inJ).1
    unfold recentRefKeys at inRecent
    exact (Finset.mem_filter.mp inRecent).2
  have heldPart : ∑ k ∈ H, (minWeight tail k).getD 0 ≤
      Models.stake (effectiveWeight x) ((recentRefKeys x ∪ nextRefKeys x) \ refKeys x) := by
    unfold Models.stake
    refine (Finset.sum_le_sum fun k member => ?_).trans
      (Finset.sum_le_sum_of_subset fun k member => (Finset.mem_filter.mp member).2)
    obtain ⟨w, eq, le⟩ := minWeight_le_start tail
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp member).2).1
    rw [eq, Option.getD_some]
    exact le
  have admittedPart := admitted_sum_le twoSlots genesis pq shared tail possessed clear ledgerTail A
    (fun k member => (Finset.mem_filter.mp member).2)
    (fun k member => unslashedJ k (Finset.mem_filter.mp member).1)
  have split := (Finset.sum_le_sum_of_subset (f := fun k => (minWeight tail k).getD 0) cover).trans
    (Models.stake_union_le (w := fun k => (minWeight tail k).getD 0) H A)
  unfold Models.stake at split
  simp only at split
  omega

open Classical in
/-- **Keys that leave the current core by a tail's end fit bookings, exits, pops and entries.**

Take keys outside the reference keys of the tail's end `y`, unslashed there.

Those in `x`'s next core split into held bookings, queued exits and pops (`departedNext_sum_le`).

Each other key is a recent key of `x`, priced at `x`.

Or an update of the tail's ledger admitted its position. -/
theorem leaving_sum_le (window : RingWindow preset) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x z y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail))
    (pre : Run config checks ⟨fork, x⟩ ⟨fork, z⟩) (rest : Run config checks ⟨fork, z⟩ ⟨fork, y⟩)
    (split : pre.append rest = tail)
    (next : (getCurrentEpoch y).toNat = (getCurrentEpoch z).toNat + 1)
    {churn : ℕ} {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq pre z churn updates)
    {churn' : ℕ} {long : List (BeaconState preset fork)}
    (ledgerTail : Run.CoreLedger pq tail y churn' long)
    (high : Nat) (within : (getCurrentEpoch y).toNat ≤ high + 1)
    (leaving : Finset BLSPubkey)
    (left : ∀ k ∈ leaving, k ∉ refKeys y ∧ ¬ SlashedAt y k)
    (outside : ∀ k ∈ leaving, k ∉ nextRefKeys x → k ∈ recentRefKeys x ∨
      ∃ u ∈ long, ∃ v ∈ updateWritten config pq u \ updateRead pq u,
        ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k) :
    ∑ k ∈ leaving, (minWeight tail k).getD 0 ≤
      ∑ k ∈ (leaving.filter (· ∈ nextRefKeys x)).filter (fun k =>
          ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1),
          ∃ old w, x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms),
        (minWeight tail k).getD 0 +
      windowQueuedCoreExitStake ⟨fork, x⟩ high +
      (long.map fun u =>
        Models.stake (effectiveBalanceNat u) (updatePopped config pq u)).sum +
      Models.stake (effectiveWeight x) (recentRefKeys x \ nextRefKeys x) +
      coreAdmittedSum config pq long := by
  classical
  set f := fun k => (minWeight tail k).getD 0
  -- The keys in `x`'s next core, and the rest.
  have splitNext := Finset.sum_filter_add_sum_filter_not leaving (· ∈ nextRefKeys x) f
  have inner := departedNext_sum_le window caps raised twoSlots genesis pq shared tail pre rest
    split
    next ledger ledgerTail (leaving.filter (· ∈ nextRefKeys x))
    (fun k member => (Finset.mem_filter.mp member).2)
    (fun k member => left k (Finset.mem_filter.mp member).1)
  have queued := queued_sum_le tail high ((leaving.filter (· ∈ nextRefKeys x)).filter fun k =>
      ∃ old ∈ x.validators.data.toList, old.pubkey = k ∧
        old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ old.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat)
    (fun k member => (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).2)
    (fun k member => by
      obtain ⟨old, inList, key, set, landed⟩ := (Finset.mem_filter.mp member).2
      exact ⟨old, inList, key, set, by omega⟩)
  have popped := popped_sum_le window genesis pq shared tail
    possessed clear tail .nil rfl ledgerTail
    ((leaving.filter (· ∈ nextRefKeys x)).filter fun k => ∃ u ∈ long,
      ∃ v ∈ updatePopped config pq u, ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k)
    (fun k member => (Finset.mem_filter.mp member).2)
    (fun k member => (left k (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).1).2)
  -- The rest: recent keys of `x`, or admitted.
  set rest' := leaving.filter fun k => ¬ k ∈ nextRefKeys x
  let H := rest'.filter (· ∈ recentRefKeys x)
  let A := rest'.filter fun k => ∃ u ∈ long, ∃ v ∈ updateWritten config pq u \ updateRead pq u,
    ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k
  have cover : rest' ⊆ H ∪ A := by
    intro k member
    obtain ⟨inL, notNext⟩ := Finset.mem_filter.mp member
    rcases outside k inL notNext with recent | admitted
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨member, recent⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨member, admitted⟩)
  have heldPart : ∑ k ∈ H, f k ≤
      Models.stake (effectiveWeight x) (recentRefKeys x \ nextRefKeys x) := by
    unfold Models.stake
    refine (Finset.sum_le_sum fun k member => ?_).trans
      (Finset.sum_le_sum_of_subset fun k member => ?_)
    · obtain ⟨w, eq, le⟩ := minWeight_le_start tail
        (Finset.mem_union_left _ (Finset.mem_filter.mp member).2)
      simp only [f]
      rw [eq, Option.getD_some]
      exact le
    · obtain ⟨inRest, recent⟩ := Finset.mem_filter.mp member
      exact Finset.mem_sdiff.mpr ⟨recent, (Finset.mem_filter.mp inRest).2⟩
  have admittedPart := admitted_sum_le twoSlots genesis pq shared tail possessed clear ledgerTail A
    (fun k member => (Finset.mem_filter.mp member).2)
    (fun k member => (left k (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).1).2)
  have restLe := (Finset.sum_le_sum_of_subset (f := f) cover).trans
    (Models.stake_union_le (w := f) H A)
  unfold Models.stake at restLe
  simp only [f] at splitNext restLe heldPart inner queued popped admittedPart ⊢
  omega

/-- **A run that starts at Izar derives no legacy key.**

A slot derives keys only when it crosses into Izar, and a run from Izar never crosses. -/
theorem Run.legacyKeys_eq_nil_of_pq {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (pq : .pq ≤ first.fork) : run.legacyKeys = [] := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    have middle := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have notEarly : ¬ (_ < Fork.pq) := Nat.not_lt_of_le middle
    cases step <;> simp [Run.legacyKeys, Step.legacyKeys, ih, notEarly]

/-- **No legacy key collision in a prefix that reaches Izar means none in its extension.** -/
theorem noLegacyKeyCollision_append_of_pq {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) (pq : .pq ≤ x.fork)
    (clear : ¬ LegacyKeyCollision shared.legacyKeys) :
    NoLegacyKeyCollision (shared.append tail) := by
  unfold NoLegacyKeyCollision
  rw [Run.legacyKeys_append, Run.legacyKeys_eq_nil_of_pq tail pq, List.append_nil]
  exact clear

/-! ## An admitted member's departure (pq-orbit-swarm task 473) -/

/-- **Two splits of one run are ordered, with the run between them joining both.**

It is `Run.prefix_total` with the suffix equation as well. -/
theorem Run.split_order {x a b : ForkedBeaconState preset} :
    ∀ {y : ForkedBeaconState preset} (A : Run config checks x a) (B : Run config checks a y)
      (C : Run config checks x b) (D : Run config checks b y), A.append B = C.append D →
    (∃ R : Run config checks a b, A.append R = C ∧ R.append D = B) ∨
      ∃ R : Run config checks b a, C.append R = A ∧ R.append B = D
  | _, A, .nil, C, D, same => .inr ⟨D, same.symm, rfl⟩
  | _, A, .snoc B step, C, .nil, same => .inl ⟨B.snoc step, same, rfl⟩
  | _, A, .snoc B step, C, .snoc D step', same => by
    injection same with hm hl runsH stepH
    subst hm
    obtain rfl : step = step' := eq_of_heq stepH
    rcases Run.split_order A B C D (eq_of_heq runsH) with ⟨R, left, right⟩ | ⟨R, left, right⟩
    · exact .inl ⟨R, left, by rw [← right]; rfl⟩
    · exact .inr ⟨R, left, by rw [← right]; rfl⟩

/-- **An admitted member that leaves `y`'s current core was booked, or popped later.**

Take a member that the `i`-th update of the tail's ledger admits, in `y`'s current core or before.

If its key at `y` is unslashed and outside `y`'s reference keys, a later update popped it.

Otherwise the tail charged its exit in the window, and the key is held after the update. -/
theorem admitted_booked_or_popped (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    {churn : ℕ} {long : List (BeaconState preset fork)}
    (ledgerTail : Run.CoreLedger pq tail y churn long) {i : ℕ} (hi : i < long.length)
    (early : i + 1 < long.length)
    {v : ValidatorIndex} (entered : v ∈ updateWritten config pq long[i] \ updateRead pq long[i])
    {w : Validator} (read : y.validators.data[v.toNat]? = some w)
    (notRef : w.pubkey ∉ refKeys y) (unslashed : ¬ SlashedAt y w.pubkey) :
    (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
        (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
        charge.epoch ≤ (getCurrentEpoch y).toNat ∧
        ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
          (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
          pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
            w'.exitEpoch = FAR_FUTURE_EPOCH →
            (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
              w.pubkey ∈ heldRefKeys ms) ∨
      ∃ j, ∃ hj : j < long.length, i < j ∧ v ∈ updatePopped config pq long[j] := by
  classical
  by_cases poppedLater :
      ∃ j, ∃ hj : j < long.length, i < j ∧ v ∈ updatePopped config pq long[j]
  · exact .inr poppedLater
  left
  have lengthL := ledgerTail.length
  have epochI := ledgerTail.epochAt i hi
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  -- The run state after the admitting update's slot holds the written core as next.
  obtain ⟨mid, onRun, -, -⟩ := ledgerTail.onRun i hi
  obtain ⟨n, validatorsN, epochN, writtenN, preN, postN, splitN⟩ := Run.UpdateAt.written pq onRun
  -- The update's input has no exit for an entrant, and `n` holds its registry.
  obtain ⟨after, ok⟩ := coreLedger_update_ok ledgerTail (List.getElem_mem hi)
  obtain ⟨old, foundU, unset⟩ := updateEntrant_unexited window.lookahead ok v entered
  have found : n.validators.data[v.toNat]? = some old := by
    rw [validatorsN]
    exact foundU
  have boundN := getCurrentEpoch_succ_lt_farFuture twoSlots n
  have start : v ∈ heldCore pq n (getCurrentEpoch n + 1) := by
    have epochEq : getCurrentEpoch n + 1 = getCurrentEpoch long[i] + 2 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_one,
        show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [epochEq, writtenN]
    exact (Finset.mem_sdiff.mp entered).1
  have toN : Run config checks g ⟨fork, n⟩ := shared.append preN
  have beforePq : g.fork < .pq := by rw [genesis.phase0]; decide
  -- A run from `n` has a ledger, at a churn bound that every limit meets.
  have ledgerFrom : ∀ {z : BeaconState preset fork} (r : Run config checks ⟨fork, n⟩ ⟨fork, z⟩),
      ∃ updates, Run.CoreLedger pq r z UInt64.size updates := fun r =>
    Run.coreLedger window.lookahead window.three pq r (toN.attestingSetsSized_of_lt beforePq)
      (toN.attestingSetsNodup_of_lt beforePq) fun _ _ limit _ => (UInt64.toNat_lt_size limit).le
  -- A pop in the ledger of a run from `n` is a pop of the tail's ledger after the admission.
  have noPop : ∀ {z : BeaconState preset fork} (r : Run config checks ⟨fork, n⟩ ⟨fork, z⟩)
      (s : Run config checks ⟨fork, z⟩ ⟨fork, y⟩), r.append s = postN →
      ∀ {updates : List (BeaconState preset fork)}, Run.CoreLedger pq r z UInt64.size updates →
        ∀ j (hj : j < updates.length), v ∉ updatePopped config pq updates[j] := by
    intro z r s split updates ledger j hj popped
    obtain ⟨midJ, onRunJ, -, -⟩ := ledger.onRun j hj
    have input : Run.UpdateAt tail midJ updates[j] := by
      obtain ⟨slotRun, next, computed, contains, more⟩ := onRunJ
      refine ⟨slotRun, next, computed, ?_, more⟩
      rw [← splitN, ← split]
      exact (Run.contains_append preN _ _).mpr
        (.inr ((Run.contains_append r s _).mpr (.inl contains)))
    have lengthR := ledger.length
    have epochJ := ledger.epochAt j hj
    have laterZ := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps s.chainSteps)
    change (getCurrentEpoch z).toNat ≤ (getCurrentEpoch y).toNat at laterZ
    have hk : i + 1 + j < long.length := by omega
    obtain ⟨midK, onRunK, -, -⟩ := ledgerTail.onRun (i + 1 + j) hk
    have epochK := ledgerTail.epochAt (i + 1 + j) hk
    have same := Run.UpdateAt.unique pq input onRunK (UInt64.toNat_inj.mp (by omega))
    exact poppedLater ⟨i + 1 + j, hk, by omega, same ▸ popped⟩
  -- `y` is at least one epoch after `n`: split the run from `n` at `y`'s last epoch before.
  obtain ⟨z', pre', rest', epochZ, splitZ⟩ :=
    Run.exists_epoch_split postN ((getCurrentEpoch y).toNat - 1)
      (by change (getCurrentEpoch n).toNat ≤ _; omega)
      (by change _ ≤ (getCurrentEpoch y).toNat; omega)
  obtain ⟨zf, z⟩ := z'
  obtain rfl : zf = fork :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps pre'.chainSteps))).trans
      (fork_eq_pq pq).symm
  have nextEpoch : (getCurrentEpoch y).toNat = (getCurrentEpoch z).toNat + 1 := by
    change (getCurrentEpoch z).toNat = _ at epochZ
    omega
  obtain ⟨updatesZ, ledgerZ⟩ := ledgerFrom pre'
  rcases departed_booked_or_popped window twoSlots genesis pq toN pre' ledgerZ rest' nextEpoch
      start found read notRef unslashed with
    ⟨-, assigned, landed, -⟩ | ⟨set, -⟩ | ⟨j, hj, popped⟩
  rotate_left
  · exact absurd unset set
  · exact absurd popped (noPop pre' rest' splitZ.symm ledgerZ j hj)
  -- Booked: the tail charges the exit it sets, which lands after `n`'s lookahead.
  obtain ⟨charge, charged, index, epoch⟩ :=
    departure_charge_of_assigned_lowered postN v.toNat old w found read unset assigned
  have late := booked_lands_late window twoSlots genesis pq toN postN start found unset read
    assigned
  have izarLe : config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch n).toNat :=
    UInt64.le_iff_toNat_le.mp
      (toN.izarForkEpoch_le genesis (Nat.le_trans (by decide) pq))
  have epochEq : charge.epoch = w.exitEpoch.toNat := epoch.resolve_right fun ⟨_, atFork⟩ => by
    rw [atFork] at late
    omega
  have chargedTail : charge ∈ tail.departureCharges := by
    rw [← splitN, Run.departureCharges_append]
    exact List.mem_append_right _ charged
  refine ⟨charge, chargedTail, index, by omega, by omega, ?_⟩
  -- Held: at each later state with no exit, the member is in its next core, or popped.
  intro ms pre'' rest'' w' split read' unexited lateMs
  have unslashedMs : ¬ SlashedAt ms w.pubkey := fun slashed =>
    unslashed (slashedAt_forward rest'' (.of_izar_le (Nat.le_trans (by decide) pq)) slashed)
  obtain ⟨atY, readY, keyY⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps rest''.chainSteps (.of_izar_le (Nat.le_trans
      (by decide) pq))).1 read'
  rw [read] at readY
  cases readY
  rcases Run.split_order preN postN pre'' rest'' (splitN.trans split.symm) with
    ⟨R, -, joined⟩ | ⟨R, -, -⟩
  · -- `ms` comes after `n`.
    have boundMs := getCurrentEpoch_succ_lt_farFuture twoSlots ms
    have room : (getCurrentEpoch ms).toNat + 1 < 2 ^ 64 := by omega
    have activated := activated_of_heldCore window twoSlots genesis pq toN R start read'
    have laterMs := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps R.chainSteps)
    change (getCurrentEpoch n).toNat ≤ (getCurrentEpoch ms).toNat at laterMs
    have nextMs : (getCurrentEpoch ms + 1).toNat = (getCurrentEpoch ms).toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt room]
    have active : isActiveAt ms (getCurrentEpoch ms + 1) v.toNat = true := by
      refine isActiveAt_of_unexited read' unexited ?_ ?_
      · rw [UInt64.le_iff_toNat_le] at activated ⊢
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)] at activated
        omega
      · rw [UInt64.lt_iff_toNat_lt, nextMs]
        omega
    obtain ⟨updatesM, ledgerM⟩ := ledgerFrom R
    rcases held_or_popped_in window genesis toN ledgerM start room active with
      held | ⟨j, hj, inRead, notWritten, validator, foundJ, stillActive⟩
    · exact Finset.mem_union_right _
        (keyY ▸ mem_nextRefKeys_of_held pq held read' (keyY.symm ▸ unslashedMs))
    · refine absurd ?_ (noPop R rest'' joined ledgerM j hj)
      unfold updatePopped
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨inRead, notWritten⟩,
        validator, foundJ, stillActive⟩
  · -- `ms` comes before `n`, so in `n`'s epoch: no transition between them moves the ring.
    have earlierMs := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps R.chainSteps)
    change (getCurrentEpoch ms).toNat ≤ (getCurrentEpoch n).toNat at earlierMs
    have same : getCurrentEpoch ms = getCurrentEpoch n := UInt64.toNat_inj.mp (by omega)
    obtain ⟨t, eq, kept⟩ := runKept_of_pq (config := config) (checks := checks) pq R
    cases eq
    have apart : RingApart ms n (getCurrentEpoch n + 1) := fun c low high => by
      rw [same] at low
      exact absurd (UInt64.lt_of_le_of_lt low high) (UInt64.lt_irrefl _)
    have held : v ∈ heldCore pq ms (getCurrentEpoch ms + 1) := by
      rw [same, ← heldCore_congr (kept.attesting pq _ apart)]
      exact start
    exact Finset.mem_union_right _
      (keyY ▸ mem_nextRefKeys_of_held pq held read' (keyY.symm ▸ unslashedMs))

/-! ## The per-tail core membership law, drift-weighted (pq-orbit-swarm task 380) -/

/-- The core entry bank that a PQ state holds, observed there; `0` before PQ. -/
def coreEntryBankAt (x : ForkedBeaconState preset) : Nat :=
  if pq : .pq ≤ x.fork then (x.state.coreEntryBalance pq).toNat else 0

/-- The drift-weighted membership budget of a window from `x` to epoch `high + 1`.

Entries and displacements share the bank at `x` and one exit churn per epoch, at `pinCoreTotal`.

An entry counts once and a displacement twice (`Run.CoreLedger.spent`).

Departures count twice: two queue overshoots and the exit and consolidation churns per epoch.

That is `Run.windowBookings_le`.

Exits that `x` already queued and that land in the window count twice too. -/
noncomputable def coreMembershipBudgetPq (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  coreEntryBankAt x + windowEpochs x high * pinExitChurn config preset +
    2 * (2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
      windowEpochs x high * (pinExitChurn config preset + pinConsolidationChurn config preset)) +
    2 * windowQueuedCoreExitStake x high

/-- The fixed charge on mainnet is four Izar maxima, or 32,768 ETH.

Each epoch adds one exit churn for entries and twice both departure churns. -/
theorem coreMembershipBudgetPq_mainnet (x : ForkedBeaconState Preset.mainnet) (high : Nat) :
    coreMembershipBudgetPq (config := Config.mainnet) x high =
      coreEntryBankAt x + windowEpochs x high *
        (3 * pinExitChurn Config.mainnet Preset.mainnet +
          2 * pinConsolidationChurn Config.mainnet Preset.mainnet) + 32768 * 10 ^ 9 +
        2 * windowQueuedCoreExitStake x high := by
  unfold coreMembershipBudgetPq
  have : Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat = 8192 * 10 ^ 9 := by decide
  rw [this]
  ring

example (x : ForkedBeaconState Preset.mainnet) (high : Nat) (zero : windowEpochs x high = 0) :
    coreMembershipBudgetPq (config := Config.mainnet) x high =
      coreEntryBankAt x + 32768 * 10 ^ 9 + 2 * windowQueuedCoreExitStake x high := by
  rw [coreMembershipBudgetPq_mainnet, zero, Nat.zero_mul, Nat.add_zero]

/-- The first epoch in which a booking at or after `x` can land in its exit queue.

It is the later of the queue's stored epoch at `x` and `x`'s epoch plus one and the lookahead. -/
def openExitEpoch (x : ForkedBeaconState preset) : Nat :=
  if electra : .pectra ≤ x.fork then
    max (x.state.earliestExitEpoch electra).toNat
      ((getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1)
  else (getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1

/-- The first epoch in which a booking at or after `x` can land in its consolidation queue. -/
def openConsolidationEpoch (x : ForkedBeaconState preset) : Nat :=
  if electra : .pectra ≤ x.fork then
    max (x.state.earliestConsolidationEpoch electra).toNat
      ((getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1)
  else (getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1

/-- The membership budget with each departure churn counted from its queue's opening epoch.

A booking at or after `x` lands from that epoch through `high + 1`, so `high + 2 - open` epochs.

The entry term is `coreMembershipBudgetPq`'s, since core entry has no queue. -/
noncomputable def coreMembershipBudgetPqNet (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  coreEntryBankAt x + windowEpochs x high * pinExitChurn config preset +
    2 * (2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
      (high + 2 - openExitEpoch x) * pinExitChurn config preset +
      (high + 2 - openConsolidationEpoch x) * pinConsolidationChurn config preset) +
    2 * windowQueuedCoreExitStake x high

/-- **The net budget is at most the membership budget.**

Each queue opens after `x`'s epoch, so it counts at most `windowEpochs` epochs. -/
theorem coreMembershipBudgetPqNet_le (x : ForkedBeaconState preset) (high : Nat) :
    coreMembershipBudgetPqNet (config := config) x high ≤
      coreMembershipBudgetPq (config := config) x high := by
  have exitLe : high + 2 - openExitEpoch x ≤ windowEpochs x high := by
    unfold openExitEpoch windowEpochs
    split <;> omega
  have consolidationLe : high + 2 - openConsolidationEpoch x ≤ windowEpochs x high := by
    unfold openConsolidationEpoch windowEpochs
    split <;> omega
  have e := Nat.mul_le_mul_right (pinExitChurn config preset) exitLe
  have k := Nat.mul_le_mul_right (pinConsolidationChurn config preset) consolidationLe
  unfold coreMembershipBudgetPqNet coreMembershipBudgetPq
  rw [Nat.mul_add (windowEpochs x high)]
  omega

/-- **The per-tail core membership law, drift-weighted.**

Take every prefix of a tail from a PQ state `x`, up to epoch `high + 1`.

Its membership drift fits the drift-weighted budget and the opening rotation at `x`.

It adds twice what `x`'s departure queues carry above the PQ churns.

Its premises are the run's genesis, the cap order, the ring window and the churn order.

They also take the stake fit, two slots an epoch and no legacy key collision in the prefix.

The upgrade is in the prefix. -/
def CoreMembershipLawPq : Prop := ∀ {g x u : ForkedBeaconState preset}
  (shared : Run config checks g x) (tail : Run config checks x u) (high : Nat),
  Genesis (config := config) (checks := checks) g → CapOrder preset →
  (.pq ≤ x.fork → preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) →
  RingWindow preset →
  ExitChurnOrder config → RingStakeFits config preset → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  shared.RegistrationsPossessed → ¬ LegacyKeyCollision shared.legacyKeys → PqInSharedPrefix x →
  (getCurrentEpoch u.state).toNat ≤ high + 1 →
    coreMembershipDrift tail ≤
      coreMembershipBudgetPq (config := config) x high + openingRotation x +
        2 * pinCarryExcess (config := config) x.state

/-- **The per-tail core membership law at the net budget.**

It is `CoreMembershipLawPq` with each departure churn counted from its queue's opening epoch. -/
def CoreMembershipLawPqNet : Prop := ∀ {g x u : ForkedBeaconState preset}
  (shared : Run config checks g x) (tail : Run config checks x u) (high : Nat),
  Genesis (config := config) (checks := checks) g → CapOrder preset →
  (.pq ≤ x.fork → preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) →
  RingWindow preset →
  ExitChurnOrder config → RingStakeFits config preset → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  shared.RegistrationsPossessed → ¬ LegacyKeyCollision shared.legacyKeys → PqInSharedPrefix x →
  (getCurrentEpoch u.state).toNat ≤ high + 1 →
    coreMembershipDrift tail ≤
      coreMembershipBudgetPqNet (config := config) x high + openingRotation x +
        2 * pinCarryExcess (config := config) x.state

/-- The membership budget with the churns read at a ceiling `A` on the attesting stake.

It reads `exitCapAt A` for each exit churn and `consolidationCapAt A` for the consolidation one.
-/
noncomputable def coreMembershipBudgetPqAt (x : ForkedBeaconState preset) (high : Nat)
    (A : Gwei) : Nat :=
  coreEntryBankAt x + windowEpochs x high * exitCapAt config preset A +
    2 * (2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
      windowEpochs x high * (exitCapAt config preset A + consolidationCapAt config preset A)) +
    2 * windowQueuedCoreExitStake x high

/-- At the ceiling `pinCoreTotal` the budget is `coreMembershipBudgetPq`. -/
theorem coreMembershipBudgetPqAt_pinCoreTotal (x : ForkedBeaconState preset) (high : Nat) :
    coreMembershipBudgetPqAt (config := config) x high (pinCoreTotal config preset) =
      coreMembershipBudgetPq (config := config) x high := rfl

/-- `A` bounds the total active balance at every state of a tail and at every update input.

An update input follows the epoch stages before the attesting-set update.

So it need not be a tail state.
-/
def TailCeiling {x u : ForkedBeaconState preset} (tail : Run config checks x u) (A : Gwei) :
    Prop :=
  (∀ {m : ForkedBeaconState preset} (pre : Run config checks x m) (post : Run config checks m u),
    pre.append post = tail →
      ∀ total, getTotalActiveBalance m.state = .ok total → total.toNat ≤ A.toNat) ∧
  (∀ {fork : Fork} {mid update : BeaconState preset fork}, Run.UpdateAt tail mid update →
    ∀ total, getTotalActiveBalance update = .ok total → total.toNat ≤ A.toNat)

/-- Under `TailCeiling`, each tail step reads an exit churn of at most `exitCapAt A`.

It reads a consolidation churn of at most `consolidationCapAt A`. -/
theorem TailCeiling.rates (order : ExitChurnOrder config) {x u : ForkedBeaconState preset}
    -- The total active balance is at most `A` at each state and each update input of the tail.
    {tail : Run config checks x u} {A : Gwei} (ceiling : TailCeiling tail A) :
    -- The exit churn limit at the input of each step of the tail is at most `exitCapAt` of `A`.
    (∀ {a b : ForkedBeaconState preset} (step : Step config checks a b), tail.Contains step →
      ∀ rate : Gwei, exitChurnLimitAtFork config a.state = .ok rate →
        rate.toNat ≤ exitCapAt config preset A) ∧
    -- The consolidation churn limit there is at most `consolidationCapAt` of `A`.
    (∀ {a b : ForkedBeaconState preset} (step : Step config checks a b), tail.Contains step →
      ∀ rate : Gwei, getConsolidationChurnLimit config a.state = .ok rate →
        rate.toNat ≤ consolidationCapAt config preset A) := by
  have totals {a b : ForkedBeaconState preset} (step : Step config checks a b)
      (member : tail.Contains step) :
      ∀ total, getTotalActiveBalance a.state = .ok total → total.toNat ≤ A.toNat := by
    obtain ⟨pre, post, same⟩ := tail.contains_split step member
    exact ceiling.1 pre ((Run.nil.snoc step).append post)
      (by rw [same, Run.append_assoc]; rfl)
  exact ⟨fun step member _ computed => exitChurnLimit_le_exitCapAt order (totals step member)
      computed,
    fun step member _ computed => consolidationChurnLimit_le_capAt order (totals step member)
      computed⟩

/-- **The per-tail core membership law at a ceiling `A` on the attesting stake.**

It is `CoreMembershipLawPq` with the churns read at `A`, for a tail that `TailCeiling` bounds.

The queues' carried excess is read at `A` too: below `pinCoreTotal` it can exceed `pinCarryExcess`.

At `A = pinCoreTotal` it gives back `CoreMembershipLawPq`. -/
def CoreMembershipLawPqAt : Prop := ∀ {g x u : ForkedBeaconState preset}
  (shared : Run config checks g x) (tail : Run config checks x u) (high : Nat) (A : Gwei),
  Genesis (config := config) (checks := checks) g → CapOrder preset →
  (.pq ≤ x.fork → preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) →
  RingWindow preset →
  ExitChurnOrder config → RingStakeFits config preset → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  shared.RegistrationsPossessed → ¬ LegacyKeyCollision shared.legacyKeys → PqInSharedPrefix x →
  (getCurrentEpoch u.state).toNat ≤ high + 1 → TailCeiling tail A →
    coreMembershipDrift tail ≤
      coreMembershipBudgetPqAt (config := config) x high A + openingRotation x +
        2 * queueCarryExcess (exitCapAt config preset A) (consolidationCapAt config preset A)
          x.state

/-- **The last update of a ledger reads the end state's current core.**

The run state after that update's slot is in the end state's epoch.

It holds the update's read core as current, and no epoch transition lies between the two. -/
theorem Run.CoreLedger.lastRead (window : RingWindow preset) {fork : Fork} (pq : .pq ≤ fork)
    {source state : BeaconState preset fork}
    {run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates) (h : 0 < updates.length) :
    heldCore pq state (getCurrentEpoch state) =
      updateRead pq updates[updates.length - 1] := by
  obtain ⟨mid, onRun, -, -⟩ := ledger.onRun (updates.length - 1) (by omega)
  obtain ⟨n, -, epochN, coreN, -, post, -⟩ := Run.UpdateAt.post window pq onRun
  have epochU := ledger.epochAt (updates.length - 1) (by omega)
  have length := ledger.length
  have same : getCurrentEpoch state = getCurrentEpoch n :=
    UInt64.toNat_inj.mp (by omega)
  obtain ⟨t, eq, kept⟩ := runKept_of_pq (config := config) (checks := checks) pq post
  cases eq
  have apart : RingApart n state (getCurrentEpoch state) := fun c low high => by
    rw [same] at high
    exact absurd (UInt64.lt_of_le_of_lt low high) (UInt64.lt_irrefl _)
  rw [heldCore_congr (kept.attesting pq _ apart), same, coreN]

/-- **A member of a later state's previous core, not held at `x`, was admitted early enough.**

Take a state `y` of a tail from `x`, in a later epoch, and a ledger of the tail.

Take a member of `y`'s previous core that no core of `x` holds.

An update of the ledger before its last admitted it: that is task 473's `early` premise.

The ledger to `y`'s previous epoch admitted it, and its last update reads that epoch's core. -/
theorem previousCore_admitted_early (window : RingWindow preset)
    {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (later : (getCurrentEpoch x).toNat < (getCurrentEpoch y).toNat)
    {churn : ℕ} {long : List (BeaconState preset fork)}
    (ledgerTail : Run.CoreLedger pq tail y churn long) {v : ValidatorIndex}
    (previous : v ∈ heldCore pq y (getPreviousEpoch y)) (notHeld : v ∉ heldCores pq x) :
    ∃ i, ∃ hi : i < long.length, i + 1 < long.length ∧
      v ∈ updateWritten config pq long[i] \ updateRead pq long[i] := by
  -- Split the tail at its last epoch before `y`'s.
  obtain ⟨z', pre, rest, epochZ, split⟩ :=
    Run.exists_epoch_split tail ((getCurrentEpoch y).toNat - 1)
      (by change (getCurrentEpoch x).toNat ≤ _; omega)
      (by change _ ≤ (getCurrentEpoch y).toNat; omega)
  obtain ⟨zf, z⟩ := z'
  obtain rfl : zf = fork :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))).trans
      (fork_eq_pq pq).symm
  change (getCurrentEpoch z).toNat = _ at epochZ
  -- `y`'s previous core is `z`'s current core, which no transition between them writes.
  have previousEq : getPreviousEpoch y = getCurrentEpoch z :=
    UInt64.toNat_inj.mp (by rw [getPreviousEpoch_toNat]; omega)
  obtain ⟨t, eq, kept⟩ := runKept_of_pq (config := config) (checks := checks) pq rest
  cases eq
  have apart : RingApart z y (getCurrentEpoch z) :=
    RingApart.of_window window.lookahead window.three (by omega) (by omega)
  rw [previousEq, heldCore_congr (kept.attesting pq _ apart)] at previous
  -- The ledger to `z` admitted the member.
  obtain ⟨short, ledger, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis raised shared pre
  have heldZ : v ∈ heldCores pq z := by
    unfold heldCores
    exact Finset.mem_union_left _ (Finset.mem_union_right _ previous)
  rcases coreLedger_joined window.lookahead ledger heldZ with old | ⟨u, inShort, entered, -⟩
  · exact absurd old notHeld
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem inShort
  -- Not by its last update, which reads `z`'s current core.
  have notLast : j + 1 < short.length := by
    by_contra last
    have jEq : j = short.length - 1 := by omega
    subst jEq
    rw [← Run.CoreLedger.lastRead window pq ledger (by omega)] at entered
    exact (Finset.mem_sdiff.mp entered).2 previous
  -- The tail's ledger has that update at the same index.
  have lengthShort := ledger.length
  have lengthLong := ledgerTail.length
  have hi : j < long.length := by omega
  obtain ⟨mid, onRun, -, -⟩ := ledger.onRun j hj
  have input : Run.UpdateAt tail mid short[j] := by
    obtain ⟨slotRun, next, computed, contains, more⟩ := onRun
    exact ⟨slotRun, next, computed,
      split ▸ (Run.contains_append pre rest _).mpr (.inl contains), more⟩
  obtain ⟨mid', onRun', -, -⟩ := ledgerTail.onRun j hi
  have same := Run.UpdateAt.unique pq input onRun' (UInt64.toNat_inj.mp
    ((ledger.epochAt j hj).trans (ledgerTail.epochAt j hi).symm))
  exact ⟨j, hi, by omega, same ▸ entered⟩

open Classical in
/-- **The drift's departure and boundary sums are one sum over keys leaving `y`'s current core.**

The departures are `x`'s reference keys outside `y`'s recent cores.

The boundary keys are `y`'s recent keys outside its reference keys.

They are disjoint, both unslashed at `y` and outside its reference keys. -/
theorem departBoundary_sum_eq {x y : ForkedBeaconState preset} (tail : Run config checks x y) :
    ∑ k ∈ ((refKeys x.state).filter (¬ SlashedAt y.state ·)).filter (· ∉ recentRefKeys y.state),
        (minWeight tail k).getD 0 +
      ∑ k ∈ recentRefKeys y.state \ refKeys y.state, (minWeight tail k).getD 0 =
    ∑ k ∈ ((refKeys x.state).filter (¬ SlashedAt y.state ·)).filter
        (· ∉ recentRefKeys y.state) ∪ (recentRefKeys y.state \ refKeys y.state),
      (minWeight tail k).getD 0 := by
  refine (Finset.sum_union ?_).symm
  refine Finset.disjoint_left.mpr fun k inD inB => ?_
  exact (Finset.mem_filter.mp inD).2 (Finset.mem_sdiff.mp inB).1

open Classical in
/-- Each key of the departure and boundary union is outside `y`'s reference keys and unslashed. -/
theorem departBoundary_left {x y : ForkedBeaconState preset} {k : BLSPubkey}
    (member : k ∈ ((refKeys x.state).filter (¬ SlashedAt y.state ·)).filter
        (· ∉ recentRefKeys y.state) ∪ (recentRefKeys y.state \ refKeys y.state)) :
    k ∉ refKeys y.state ∧ ¬ SlashedAt y.state k := by
  rcases Finset.mem_union.mp member with inD | inB
  · obtain ⟨inF, notRecent⟩ := Finset.mem_filter.mp inD
    exact ⟨fun inRef => notRecent (refKeys_subset_recentRefKeys _ inRef),
      (Finset.mem_filter.mp inF).2⟩
  · obtain ⟨inRecent, notRef⟩ := Finset.mem_sdiff.mp inB
    unfold recentRefKeys at inRecent
    exact ⟨notRef, (Finset.mem_filter.mp inRecent).2⟩

/-- **A step of a tail that sets an exit unset at an update input comes after that update.**

Take an update of the tail whose input `u` has a member with no exit.

A step of the tail from `m` that sets that member's exit starts in a later epoch than `u`.

The run state `n` after the update's slot holds `u`'s registry, so the exit is unset there.

A step before `n` would leave it set at `n`, since exits are never unset from PQ. -/
theorem Run.UpdateAt.setExit_later (window : RingWindow preset) {fork : Fork} (pq : .pq ≤ fork)
    {x y : BeaconState preset fork} {tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩}
    {mid u : BeaconState preset fork} (input : Run.UpdateAt tail mid u) {i : ℕ} {wu : Validator}
    (atU : u.validators.data[i]? = some wu) (unsetU : wu.exitEpoch = FAR_FUTURE_EPOCH)
    {m a : ForkedBeaconState preset} (pre : Run config checks ⟨fork, x⟩ m)
    (step : Step config checks m a) (rest : Run config checks a ⟨fork, y⟩)
    (split : (pre.snoc step).append rest = tail) {wa : Validator}
    (atA : a.state.validators.data[i]? = some wa) (setA : wa.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    (getCurrentEpoch u).toNat < (getCurrentEpoch m.state).toNat := by
  obtain ⟨n, validatorsEq, epochN, -, preN, postN, splitN⟩ := Run.UpdateAt.post window pq input
  have atN : n.validators.data[i]? = some wu := by rw [validatorsEq]; exact atU
  rcases Run.split_order (pre.snoc step) rest preN postN (split.trans splitN.symm) with
    ⟨R, -, -⟩ | ⟨R, joined, -⟩
  · -- The step comes before `n`: the exit it sets stays set there.
    have aPq : .pq ≤ a.fork := Nat.le_trans pq (fork_le_of_chainSteps (pre.snoc step).chainSteps)
    obtain ⟨later, atN', life⟩ := (R.registryLifecycle_of_pq (Nat.le_trans (by decide)
      aPq)).validators _ wa atA
    rw [atN] at atN'
    cases atN'
    exact absurd ((life.exitEpoch setA).symm.trans unsetU) setA
  · -- `n` comes before the step's end; it is the step's end or before its start.
    cases R with
    | nil =>
      rw [atN] at atA
      cases atA
      exact absurd unsetU setA
    | snoc R' step' =>
      injection joined with hm hl runsH stepH
      subst hm
      have := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps R'.chainSteps)
      change (getCurrentEpoch n).toNat ≤ _ at this
      omega

/-- **An admitted member's key is held where its charging step starts.**

Take a member that the `i`-th update of the tail's ledger admits, with task 473's booked case.

The member has no exit at the update's input (`updateEntrant_unexited`).

So any step of the tail that sets its exit starts after the update's epoch.

That is `Run.UpdateAt.setExit_later`, and the held clause applies there.

Its key there is its key at `y`, and keys there are distinct. -/
theorem admitted_held_at_step (window : RingWindow preset)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail))
    {churn : ℕ} {long : List (BeaconState preset fork)}
    (ledgerTail : Run.CoreLedger pq tail y churn long) {i : ℕ} (hi : i < long.length)
    {v : ValidatorIndex} (entered : v ∈ updateWritten config pq long[i] \ updateRead pq long[i])
    {wy : Validator} (read : y.validators.data[v.toNat]? = some wy)
    (heldAfter : ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
      (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
      pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
        w'.exitEpoch = FAR_FUTURE_EPOCH →
        (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
          wy.pubkey ∈ heldRefKeys ms)
    (m a : ForkedBeaconState preset) (pre : Run config checks ⟨fork, x⟩ m)
    (step : Step config checks m a) (rest : Run config checks a ⟨fork, y⟩) (w w' : Validator)
    (split : (pre.snoc step).append rest = tail) (atM : m.state.validators.data[v.toNat]? = some w)
    (unexited : w.exitEpoch = FAR_FUTURE_EPOCH) (atA : a.state.validators.data[v.toNat]? = some w')
    (setA : w'.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    w.pubkey = wy.pubkey ∧ PubkeysDistinct m.state ∧ wy.pubkey ∈ heldRefKeys m.state := by
  obtain ⟨mf, ms⟩ := m
  have forkEq : mf = fork :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))).trans
      (fork_eq_pq pq).symm
  subst forkEq
  -- The member has no exit at the update's input.
  obtain ⟨after, computed⟩ := coreLedger_update_ok ledgerTail (List.getElem_mem hi)
  obtain ⟨wu, atU, unsetU⟩ := updateEntrant_unexited window.lookahead computed v entered
  obtain ⟨mid, onRun, -, -⟩ := ledgerTail.onRun i hi
  have later := Run.UpdateAt.setExit_later window pq onRun atU unsetU pre step rest split atA setA
  -- The position keeps its key from `ms` to `y`.
  let restRun := (Run.nil.snoc step).append rest
  have splitM : pre.append restRun = tail := by rw [← split, Run.snoc_append_eq]
  obtain ⟨current, readY, key⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps restRun.chainSteps (.of_izar_le (Nat.le_trans
      (by decide) pq))).1 atM
  rw [read] at readY
  cases readY
  refine ⟨key.symm, ?_, heldAfter ms pre restRun w splitM atM unexited later⟩
  refine Run.pubkeysDistinct_of_noLegacyKeyCollision (shared.append pre) genesis
    (registrationsPossessed_append_of_izar shared pre (Nat.le_trans (by decide) pq) possessed)
    fun bad => ?_
  refine clear (LegacyKeyCollision.mono ?_ bad)
  rw [← splitM, Run.append_assoc, Run.legacyKeys_append _ restRun]
  exact List.subset_append_left _ _

/-- **Admitted members booked in the window cost at most their booked prices, by key.**

Take positions that updates of the tail's ledger admitted.

Each is booked by the tail's charges and held after its update: task 473's booked case.

Their keys at the tail's end have least held prices at most their booked prices.

Any prices given by the tail's charges bound them, so one window bound can price them with others.

`Run.windowExitsPartials_le_of_charges` bounds them. -/
theorem admittedBooked_sum_le (window : RingWindow preset)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail))
    {churn : ℕ} {long : List (BeaconState preset fork)}
    (ledgerTail : Run.CoreLedger pq tail y churn long) (post : Finset ValidatorIndex)
    (keyOf : ValidatorIndex → BLSPubkey)
    (each : ∀ v ∈ post, ∃ i, ∃ hi : i < long.length,
      v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
      ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = keyOf v ∧
      (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
      ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
        (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
        pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
          w'.exitEpoch = FAR_FUTURE_EPOCH →
          (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
            wy.pubkey ∈ heldRefKeys ms) :
    ∀ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked →
      ∑ k ∈ post.image keyOf, (minWeight tail k).getD 0 ≤ Models.stake booked post := by
  classical
  -- The keys at `y` are distinct, so `keyOf` tells the positions apart.
  have uniqueY : PubkeysDistinct y :=
    Run.pubkeysDistinct_of_noLegacyKeyCollision (shared.append tail) genesis
      (registrationsPossessed_append_of_izar shared tail (Nat.le_trans (by decide) pq) possessed)
      clear
  have distinct : ∀ a ∈ post, ∀ b ∈ post, keyOf a = keyOf b → a = b := by
    intro a inA b inB same
    obtain ⟨-, -, -, wa, readA, keyA, -⟩ := each a inA
    obtain ⟨-, -, -, wb, readB, keyB, -⟩ := each b inB
    exact UInt64.toNat_inj.mp (uniqueY.index_eq readA readB (keyA.trans (same.trans keyB.symm)))
  intro booked bookedOk
  refine minWeight_sum_le_booked_at_step tail post booked bookedOk keyOf distinct ?_
  intro v member m a pre step rest w w' split atM unexited atA setA
  obtain ⟨i, hi, entered, wy, read, key, -, heldAfter⟩ := each v member
  obtain ⟨mf, ms⟩ := m
  have forkEq : mf = fork :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))).trans
      (fork_eq_pq pq).symm
  subst forkEq
  obtain ⟨sameKey, unique, inHeld⟩ := admitted_held_at_step window genesis pq shared tail
    possessed clear
    ledgerTail hi entered read heldAfter ⟨_, ms⟩ a pre step rest w w' split atM unexited atA setA
  exact ⟨sameKey.trans key, unique, key ▸ inHeld⟩

/-- **Two disjoint booked sets share one window bound.**

It bounds the tail's bookings, by `Run.windowExitsPartials_le_of_charges` on the union.

It adds partial terms of an existential trace that the statement does not tie to the run.

Each part keeps the union's prices, and their stakes add to the union's. -/
theorem Run.windowExitsPartials_le_of_two {g : ForkedBeaconState preset} {fork : Fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (one two : Finset ValidatorIndex) (apart : Disjoint one two)
    (charged : ∀ v ∈ one ∪ two, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
      charge.epoch ≤ (getCurrentEpoch u).toNat) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail one booked ∧
      PinPostBooked config checks tail two booked ∧
      Models.stake booked one + Models.stake booked two = Models.stake booked (one ∪ two) ∧
      ∃ exits : List (IndexedDepartureCall preset config),
        DepartureQueueTrace (x.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (x.exitBalanceToConsume (Nat.le_trans (by decide) pq)) (exits.map (·.call))
          (u.earliestExitEpoch (Nat.le_trans (by decide) pq))
          (u.exitBalanceToConsume (Nat.le_trans (by decide) pq)) ∧
        let c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
        let H := (getCurrentEpoch u).toNat
        let partials := exits.filter fun p =>
          p.index.isNone && c < p.call.epoch.toNat && p.call.epoch.toNat ≤ H
        let largest := (partials.map fun p => p.call.amount.toNat).foldr max 0
        Models.stake booked (one ∪ two) + (partials.map fun p => p.call.amount.toNat).sum ≤
          max preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat largest +
            preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
            (H - c) * (pinExitChurn config preset + pinConsolidationChurn config preset) +
            pinCarryExcess (config := config) x := by
  obtain ⟨booked, priced, bound⟩ :=
    Run.windowExitsPartials_le_of_charges genesis caps raised order fits pq shared tail (one ∪ two)
      charged
  refine ⟨booked, fun v member => priced v (Finset.mem_union_left _ member),
    fun v member => priced v (Finset.mem_union_right _ member), ?_, bound⟩
  unfold Models.stake
  exact (Finset.sum_union apart).symm

/-- **A boundary key of `y` that `x` did not hold was admitted early, then booked or popped.**

Take a recent key of `y` outside its reference keys, and no recent or next key of `x`.

Its position is in `y`'s previous core.

So an update `i` of the tail's ledger with `i + 1 < long.length` admitted it.

That is `previousCore_admitted_early`.

Then task 473 gives its booking, held after the update, or a later update popped it. -/
theorem boundaryAdmitted_cases (window : RingWindow preset) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    {churn : ℕ} {long : List (BeaconState preset fork)}
    (ledgerTail : Run.CoreLedger pq tail y churn long) {k : BLSPubkey}
    (boundary : k ∈ recentRefKeys y \ refKeys y) (fresh : k ∉ recentRefKeys x ∪ nextRefKeys x) :
    (∃ v i, ∃ hi : i < long.length,
      v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
      ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
      (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
        (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
        charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
      ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
        (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
        pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
          w'.exitEpoch = FAR_FUTURE_EPOCH →
          (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
            wy.pubkey ∈ heldRefKeys ms) ∨
      ∃ u ∈ long, ∃ v ∈ updatePopped config pq u,
        ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k := by
  classical
  obtain ⟨inRecent, notRef⟩ := Finset.mem_sdiff.mp boundary
  have unslashed : ¬ SlashedAt y k := by
    unfold recentRefKeys at inRecent
    exact (Finset.mem_filter.mp inRecent).2
  have sets : AttestingSetsWellFormed x := Run.attestingSetsWellFormed window.seedRoom
    shared (.of_lt (by rw [genesis.phase0]; decide) _)
  -- The key is not a current key of `y`, so it is a previous one.
  have inPrevious : k ∈ keysAt y (justificationVoters y (getPreviousEpoch y)) := by
    unfold recentRefKeys at inRecent
    rcases Finset.mem_union.mp (Finset.mem_filter.mp inRecent).1 with current | previous
    · exact absurd (by unfold refKeys; exact Finset.mem_filter.mpr ⟨current, unslashed⟩) notRef
    · exact previous
  obtain ⟨v, inCore, wy, read, key⟩ := mem_keysAt_justificationVoters pq inPrevious
  -- `x` holds no position of the key, else the key would be one of `x`'s.
  have notHeld : v ∉ heldCores pq x := fun held => by
    obtain ⟨old, found⟩ := heldCores_registered sets.inRange held
    obtain ⟨current, readY, sameKey⟩ := validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps (.of_izar_le (Nat.le_trans
        (by decide) pq))).1 found
    rw [read] at readY
    cases readY
    have oldKey : old.pubkey = k := sameKey.symm.trans key
    have unslashedX : ¬ SlashedAt x old.pubkey := fun slashed =>
      unslashed (slashedAt_forward tail (.of_izar_le (Nat.le_trans (by decide) pq)) (oldKey ▸
        slashed))
    exact fresh (oldKey ▸ heldCores_key_mem window pq sets held found unslashedX)
  -- `y` is in a later epoch: `x`'s own epoch keeps its previous core, which `x` holds.
  have later : (getCurrentEpoch x).toNat < (getCurrentEpoch y).toNat := by
    by_contra notLater
    have same : getCurrentEpoch y = getCurrentEpoch x := UInt64.toNat_inj.mp (by
      have := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
      change (getCurrentEpoch x).toNat ≤ (getCurrentEpoch y).toNat at this
      omega)
    obtain ⟨t, eq, kept⟩ := runKept_of_pq (config := config) (checks := checks) pq tail
    cases eq
    have apart : RingApart x y (getPreviousEpoch y) := fun c low high => by
      rw [same] at high
      exact absurd (UInt64.lt_of_le_of_lt low high) (UInt64.lt_irrefl _)
    rw [heldCore_congr (kept.attesting pq _ apart)] at inCore
    have previousEq : getPreviousEpoch y = getPreviousEpoch x := by
      unfold getPreviousEpoch
      rw [same]
    rw [previousEq] at inCore
    exact notHeld (heldCore_previous_subset pq x inCore)
  obtain ⟨i, hi, early, entered⟩ :=
    previousCore_admitted_early window caps raised genesis pq shared tail later ledgerTail inCore
      notHeld
  rcases admitted_booked_or_popped window twoSlots genesis pq shared tail ledgerTail hi early
      entered read (key ▸ notRef) (key ▸ unslashed) with
    ⟨charge, charged, index, low, high, heldAfter⟩ | ⟨j, hj, -, popped⟩
  · exact .inl ⟨v, i, hi, entered, wy, read, key, ⟨charge, charged, index, low, high⟩,
      heldAfter⟩
  · -- The popped member holds the key at its update, which the run after the update keeps.
    refine .inr ⟨long[j], List.getElem_mem hj, v, popped, ?_⟩
    have inP := popped
    unfold updatePopped at inP
    obtain ⟨-, validator, atU, -⟩ := Finset.mem_filter.mp inP
    obtain ⟨mid, onRun, -, -⟩ := ledgerTail.onRun j hj
    obtain ⟨n, validatorsEq, -, -, -, post, -⟩ := Run.UpdateAt.written pq onRun
    have atN : n.validators.data[v.toNat]? = some validator := by rw [validatorsEq]; exact atU
    obtain ⟨atY, readY, keyY⟩ := validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_and_distinct_of_chainSteps post.chainSteps (.of_izar_le (Nat.le_trans
        (by decide) pq))).1 atN
    rw [read] at readY
    cases readY
    exact ⟨validator, atU, keyY.symm.trans key⟩

/-- **Positions whose keys lie in disjoint key sets are disjoint.**

The per-tail law reads this for the two booked sets.

Bookings from `x`'s next core have next keys of `x`.

Admitted bookings have keys outside `x`'s recent and next keys. -/
theorem disjoint_of_keys {post one : Finset ValidatorIndex} {keys keys' : Finset BLSPubkey}
    (keyOf : ValidatorIndex → BLSPubkey) (inKeys : ∀ v ∈ post, keyOf v ∈ keys)
    (inKeys' : ∀ v ∈ one, keyOf v ∈ keys') (apart : Disjoint keys keys') : Disjoint post one :=
  Finset.disjoint_left.mpr fun v inPost inOne =>
    Finset.disjoint_left.mp apart (inKeys v inPost) (inKeys' v inOne)

open Classical in
/-- **Leaving keys split into `x`'s next keys, `x`'s other recent keys, and admitted keys.**

Take keys outside `y`'s reference keys, each a next or recent key of `x` or a boundary key of `y`.

Those in `x`'s next core stay as a sum, for `departedNext_sum_le`.

Other recent keys of `x` cost at most their stake at `x`.

The rest are boundary keys that `x` did not hold.

Each is booked in the window or popped, by `boundaryAdmitted_cases`. -/
theorem leavingAdmitted_sum_le (window : RingWindow preset) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    {churn : ℕ} {long : List (BeaconState preset fork)}
    (ledgerTail : Run.CoreLedger pq tail y churn long) (leaving : Finset BLSPubkey)
    (kinds : ∀ k ∈ leaving, k ∈ nextRefKeys x ∨ k ∈ recentRefKeys x ∨
      k ∈ recentRefKeys y \ refKeys y) :
    ∑ k ∈ leaving, (minWeight tail k).getD 0 ≤
      ∑ k ∈ leaving.filter (· ∈ nextRefKeys x), (minWeight tail k).getD 0 +
      Models.stake (effectiveWeight x) (recentRefKeys x \ nextRefKeys x) +
      ∑ k ∈ leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ v i, ∃ hi : i < long.length,
          v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
          ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
            (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
            charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH →
              (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
                wy.pubkey ∈ heldRefKeys ms), (minWeight tail k).getD 0 +
      ∑ k ∈ leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ u ∈ long, ∃ v ∈ updatePopped config pq u,
          ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k),
        (minWeight tail k).getD 0 := by
  classical
  set f := fun k => (minWeight tail k).getD 0
  let N := leaving.filter (· ∈ nextRefKeys x)
  let R := leaving.filter fun k => k ∉ nextRefKeys x ∧ k ∈ recentRefKeys x
  let B := leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ v i, ∃ hi : i < long.length,
          v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
          ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
            (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
            charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH →
              (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
                wy.pubkey ∈ heldRefKeys ms)
  let P := leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ u ∈ long, ∃ v ∈ updatePopped config pq u,
          ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k)
  have cover : leaving ⊆ N ∪ R ∪ B ∪ P := by
    intro k inL
    by_cases next : k ∈ nextRefKeys x
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨inL, next⟩)))
    by_cases recent : k ∈ recentRefKeys x
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨inL, next, recent⟩)))
    have boundary : k ∈ recentRefKeys y \ refKeys y :=
      ((kinds k inL).resolve_left next).resolve_left recent
    have fresh : k ∉ recentRefKeys x ∪ nextRefKeys x := fun member =>
      (Finset.mem_union.mp member).elim recent next
    rcases boundaryAdmitted_cases window caps raised twoSlots genesis pq shared tail ledgerTail
        boundary fresh with booked | popped
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨inL, next, booked⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inL, next, popped⟩)
  have recentPart : ∑ k ∈ R, f k ≤
      Models.stake (effectiveWeight x) (recentRefKeys x \ nextRefKeys x) := by
    unfold Models.stake
    refine (Finset.sum_le_sum fun k member => ?_).trans
      (Finset.sum_le_sum_of_subset fun k member => ?_)
    · obtain ⟨w, eq, le⟩ := minWeight_le_start tail
        (Finset.mem_union_left _ (Finset.mem_filter.mp member).2.2)
      simp only [f]
      rw [eq, Option.getD_some]
      exact le
    · obtain ⟨-, notNext, recent⟩ := Finset.mem_filter.mp member
      exact Finset.mem_sdiff.mpr ⟨recent, notNext⟩
  have split := (Finset.sum_le_sum_of_subset (f := f) cover).trans
    ((Models.stake_union_le (w := f) _ P).trans (Nat.add_le_add_right
      ((Models.stake_union_le (w := f) _ B).trans (Nat.add_le_add_right
        (Models.stake_union_le (w := f) N R) _)) _))
  unfold Models.stake at split
  simp only [f] at split recentPart
  show ∑ k ∈ leaving, (minWeight tail k).getD 0 ≤
    ∑ k ∈ N, (minWeight tail k).getD 0 +
      Models.stake (effectiveWeight x) (recentRefKeys x \ nextRefKeys x) +
      ∑ k ∈ B, (minWeight tail k).getD 0 + ∑ k ∈ P, (minWeight tail k).getD 0
  omega


open Classical in
/-- **The leaving part of the membership drift is twice one sum over leaving keys.**

The departed reference keys of `x` and the boundary keys of `y` are disjoint.

Each of them is a recent key of `x` or a boundary key of `y`, as `leavingAdmitted_sum_le` asks. -/
theorem leaveDrift_eq {x y : ForkedBeaconState preset} (tail : Run config checks x y) :
    2 * (∑ k ∈ ((refKeys x.state).filter (¬ SlashedAt y.state ·)).filter
        (· ∉ recentRefKeys y.state), (minWeight tail k).getD 0) +
      2 * (∑ k ∈ recentRefKeys y.state \ refKeys y.state, (minWeight tail k).getD 0) =
      2 * ∑ k ∈ ((refKeys x.state).filter (¬ SlashedAt y.state ·)).filter
          (· ∉ recentRefKeys y.state) ∪ (recentRefKeys y.state \ refKeys y.state),
        (minWeight tail k).getD 0 ∧
    ∀ k ∈ ((refKeys x.state).filter (¬ SlashedAt y.state ·)).filter
          (· ∉ recentRefKeys y.state) ∪ (recentRefKeys y.state \ refKeys y.state),
      k ∈ recentRefKeys x.state ∨ k ∈ recentRefKeys y.state \ refKeys y.state := by
  refine ⟨?_, fun k mem => ?_⟩
  · -- A departed key is no recent key of `y`; a boundary key is one.
    rw [Finset.sum_union, Nat.mul_add]
    exact Finset.disjoint_left.mpr fun k dep bnd =>
      (Finset.mem_filter.mp dep).2 (Finset.mem_sdiff.mp bnd).1
  · rcases Finset.mem_union.mp mem with dep | bnd
    · exact .inl (refKeys_subset_recentRefKeys _
        (Finset.mem_filter.mp (Finset.mem_filter.mp dep).1).1)
    · exact .inr bnd

open Classical in
/-- **The held joins of a tail fit `x`'s boundary stake and its next keys off its current core.**

The keys that `joined_sum_le` prices at `x` are boundary keys or other next keys of `x`.

Both stakes are parts of `openingRotation x`. -/
theorem joinedHeld_le (x : ForkedBeaconState preset) :
    Models.stake (effectiveWeight x.state)
        ((recentRefKeys x.state ∪ nextRefKeys x.state) \ refKeys x.state) ≤
      boundaryStake x +
        Models.stake (effectiveWeight x.state) (nextRefKeys x.state \ refKeys x.state) := by
  rw [Finset.union_sdiff_distrib]
  exact Models.stake_union_le _ _

open Classical in
/-- **The membership drift of a tail splits into its leaving keys, opening terms and admissions.**

The leaving keys are the departed reference keys of `x` and the boundary keys of `y`.

They count twice, as one sum, for `leavingAdmitted_sum_le`.

The joins cost `x`'s boundary stake, its next keys off its current core, and the admitted stake. -/
theorem coreMembershipDrift_le_parts (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long) :
    coreMembershipDrift tail ≤
      2 * ∑ k ∈ ((refKeys x).filter (¬ SlashedAt y ·)).filter (· ∉ recentRefKeys y) ∪
          (recentRefKeys y \ refKeys y), (minWeight tail k).getD 0 +
        boundaryStake ⟨fork, x⟩ + Models.stake (effectiveWeight x) (nextRefKeys x \ refKeys x) +
        coreAdmittedSum config pq long := by
  have leave := (leaveDrift_eq tail).1
  have join := joined_sum_le window twoSlots genesis pq shared tail possessed clear ledgerTail
  have held := joinedHeld_le ⟨fork, x⟩
  unfold coreMembershipDrift
  simp only at leave held ⊢
  omega

open Classical in
/-- **A tail's membership drift fits the opening rotation, the admissions and three leaving sums.**

The leaving keys are the departed reference keys of `x` and the boundary keys of `y`.

Twice their sum splits by `leavingAdmitted_sum_le`.

The recent keys of `x` off its next core are reference keys off it or boundary keys of `x`.

With the joins, `x`'s boundary stake counts three times, as in `openingRotation x`. -/
theorem coreMembershipDrift_le_opening (window : RingWindow preset)
    {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    (leaving : Finset BLSPubkey)
    (hl : leaving = ((refKeys x).filter (¬ SlashedAt y ·)).filter (· ∉ recentRefKeys y) ∪
      (recentRefKeys y \ refKeys y)) :
    coreMembershipDrift tail ≤
      2 * (∑ k ∈ leaving.filter (· ∈ nextRefKeys x), (minWeight tail k).getD 0 +
      ∑ k ∈ leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ v i, ∃ hi : i < long.length,
            v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
            ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
            (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
              (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
              charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
            ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
              (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
              pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
                w'.exitEpoch = FAR_FUTURE_EPOCH →
                (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
                  wy.pubkey ∈ heldRefKeys ms), (minWeight tail k).getD 0 +
        ∑ k ∈ leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ u ∈ long,
            ∃ v ∈ updatePopped config pq u,
            ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k),
          (minWeight tail k).getD 0) +
        openingRotation ⟨fork, x⟩ + coreAdmittedSum config pq long := by
  have parts := coreMembershipDrift_le_parts window twoSlots genesis pq shared tail possessed clear
    ledgerTail
  have kinds : ∀ k ∈ leaving, k ∈ nextRefKeys x ∨ k ∈ recentRefKeys x ∨
      k ∈ recentRefKeys y \ refKeys y := fun k mem => by
    subst hl
    exact .inr ((leaveDrift_eq tail).2 k mem)
  have split := leavingAdmitted_sum_le window caps raised twoSlots genesis pq shared tail ledgerTail
    leaving kinds
  -- A recent key of `x` off its next core is a reference key off it, or a boundary key.
  have recent : Models.stake (effectiveWeight x) (recentRefKeys x \ nextRefKeys x) ≤
      Models.stake (effectiveWeight x) (refKeys x \ nextRefKeys x) + boundaryStake ⟨fork, x⟩ := by
    refine (Models.stake_mono fun k mem => ?_).trans (Models.stake_union_le _ _)
    obtain ⟨inRecent, notNext⟩ := Finset.mem_sdiff.mp mem
    by_cases ref : k ∈ refKeys x
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ref, notNext⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨inRecent, ref⟩)
  subst hl
  unfold openingRotation
  simp only at parts recent ⊢
  omega

open Classical in
/-- **Every leaving key is unslashed at the tail's end and outside its reference keys.**

A departed reference key of `x` is unslashed at `y` and no recent key of `y`.

A boundary key of `y` is a recent key of `y`, so it is unslashed there.

So the leaving keys in `x`'s next core meet the premise of `departedNext_sum_le`. -/
theorem leaving_left {x y : ForkedBeaconState preset} :
    ∀ k ∈ ((refKeys x.state).filter (¬ SlashedAt y.state ·)).filter
          (· ∉ recentRefKeys y.state) ∪ (recentRefKeys y.state \ refKeys y.state),
      k ∉ refKeys y.state ∧ ¬ SlashedAt y.state k := by
  intro k mem
  rcases Finset.mem_union.mp mem with dep | bnd
  · obtain ⟨inRef, notRecent⟩ := Finset.mem_filter.mp dep
    exact ⟨fun ref => notRecent (refKeys_subset_recentRefKeys _ ref),
      (Finset.mem_filter.mp inRef).2⟩
  · obtain ⟨recent, notRef⟩ := Finset.mem_sdiff.mp bnd
    unfold recentRefKeys at recent
    exact ⟨notRef, (Finset.mem_filter.mp recent).2⟩

open Classical in
/-- **The leaving keys in `x`'s next core split into held bookings, queued exits and pops.**

Take a tail whose end `y` is in a later epoch than `x`.

Split it at `y`'s previous epoch and take the ledger to that split from genesis.

The leaving keys meet `departedNext_sum_le` by `leaving_left`. -/
theorem nextLeaving_sum_le (window : RingWindow preset) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (later : (getCurrentEpoch x).toNat < (getCurrentEpoch y).toNat)
    {churn : ℕ} {long : List (BeaconState preset fork)}
    (ledgerTail : Run.CoreLedger pq tail y churn long) (leaving : Finset BLSPubkey)
    (hl : leaving = ((refKeys x).filter (¬ SlashedAt y ·)).filter (· ∉ recentRefKeys y) ∪
      (recentRefKeys y \ refKeys y)) :
    ∑ k ∈ leaving.filter (· ∈ nextRefKeys x), (minWeight tail k).getD 0 ≤
      ∑ k ∈ (leaving.filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
          x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms),
        (minWeight tail k).getD 0 +
      ∑ k ∈ (leaving.filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ old ∈ x.validators.data.toList, old.pubkey = k ∧
          old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ old.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat),
        (minWeight tail k).getD 0 +
      ∑ k ∈ (leaving.filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ u ∈ long, ∃ v ∈ updatePopped config pq u,
          ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k),
        (minWeight tail k).getD 0 := by
  -- Split the tail at its last epoch before `y`'s.
  obtain ⟨z', pre, rest, epochZ, split⟩ :=
    Run.exists_epoch_split tail ((getCurrentEpoch y).toNat - 1)
      (by change (getCurrentEpoch x).toNat ≤ _; omega)
      (by change _ ≤ (getCurrentEpoch y).toNat; omega)
  obtain ⟨zf, z⟩ := z'
  obtain rfl : zf = fork :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))).trans
      (fork_eq_pq pq).symm
  change (getCurrentEpoch z).toNat = _ at epochZ
  obtain ⟨short, ledger, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis raised shared pre
  exact departedNext_sum_le window caps raised twoSlots genesis pq shared tail pre rest split.symm
    (by omega) ledger ledgerTail _ (fun k mem => (Finset.mem_filter.mp mem).2)
    (fun k mem => by
      subst hl
      exact leaving_left (x := ⟨_, x⟩) (y := ⟨_, y⟩) k (Finset.mem_filter.mp mem).1)

open Classical in
/-- **Within `x`'s epoch a tail's membership drift fits the opening rotation and the admissions.**

No unslashed reference key of `x` leaves the recent cores, so nothing departs.

The end's boundary keys are `x`'s, priced at `x`: twice `x`'s boundary stake.

The joins add that stake once more, `x`'s next keys off its current core and the admissions. -/
theorem coreMembershipDrift_le_of_sameEpoch (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    (same : getCurrentEpoch y = getCurrentEpoch x) :
    coreMembershipDrift tail ≤ openingRotation ⟨fork, x⟩ + coreAdmittedSum config pq long := by
  classical
  have sets : AttestingSetsWellFormed x := Run.attestingSetsWellFormed window.seedRoom
    shared (.of_lt (by rw [genesis.phase0]; decide) _)
  have join := joined_sum_le window twoSlots genesis pq shared tail possessed clear ledgerTail
  have held := joinedHeld_le ⟨fork, x⟩
  -- Nothing departs.
  have empty : ((refKeys x).filter (¬ SlashedAt y ·)).filter (· ∉ recentRefKeys y) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun k member => ?_
    obtain ⟨inF, notRecent⟩ := Finset.mem_filter.mp member
    obtain ⟨inRef, unslashed⟩ := Finset.mem_filter.mp inF
    exact notRecent (refKeys_mem_recent_of_sameEpoch pq tail same inRef unslashed)
  -- The boundary keys of `y` are `x`'s, each at most its price at `x`.
  have boundary : ∑ k ∈ recentRefKeys y \ refKeys y, (minWeight tail k).getD 0 ≤
      boundaryStake ⟨fork, x⟩ := by
    unfold boundaryStake Models.stake
    refine (Finset.sum_le_sum fun k member => ?_).trans
      (Finset.sum_le_sum_of_subset (boundary_subset_of_sameEpoch pq sets.inRange tail same))
    obtain ⟨w, eq, le⟩ := minWeight_le_start tail (recentRefKeys_subset_heldRefKeys _
      (Finset.mem_sdiff.mp (boundary_subset_of_sameEpoch pq sets.inRange tail same member)).1)
    rw [eq, Option.getD_some]
    exact le
  unfold coreMembershipDrift openingRotation
  simp only at held boundary ⊢
  rw [empty, Finset.sum_empty]
  omega

open Classical in
/-- **The popped leaving keys, in `x`'s next core or not, cost at most the unslashed pops.**

Both popped parts read the tail's own ledger, and they split by `x`'s next keys.

Leaving keys are unslashed at the end, so `popped_sum_le_unslashed` prices both parts at once. -/
theorem leavingPopped_le (window : RingWindow preset)
    -- The state `g` is a genesis state.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    -- A run from genesis to `x`, and a tail from `x` to `y`.
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    -- The registrations of the run to `x` are held by the owners of their keys.
    (possessed : shared.RegistrationsPossessed)
    -- The whole run derives no colliding legacy keys.
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    -- The leaving keys are in one of two groups.
    --
    -- They are unslashed reference keys of `x` and not recent at `y`, or recent at `y` only.
    (leaving : Finset BLSPubkey)
    (hl : leaving = ((refKeys x).filter (¬ SlashedAt y ·)).filter (· ∉ recentRefKeys y) ∪
      (recentRefKeys y \ refKeys y)) :
    -- The popped leaving keys that are in the next core of `x`,
    ∑ k ∈ (leaving.filter (· ∈ nextRefKeys x)).filter (fun k => ∃ u ∈ long,
        ∃ v ∈ updatePopped config pq u, ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k),
      (minWeight tail k).getD 0 +
    -- and those that are not,
    ∑ k ∈ leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ u ∈ long,
        ∃ v ∈ updatePopped config pq u, ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k),
      (minWeight tail k).getD 0 ≤
      -- cost at most the unslashed popped stake.
      (long.map fun u => Models.stake (effectiveBalanceNat u)
        ((updatePopped config pq u).filter fun v => Consensus.slashedIn u v = false)).sum := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k inN inP =>
    (Finset.mem_filter.mp inP).2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp inN).1).2)]
  refine popped_sum_le_unslashed window genesis pq shared tail
    possessed clear tail .nil rfl ledgerTail _
    (fun k mem => ?_) (fun k mem => ?_)
  · rcases Finset.mem_union.mp mem with inN | inP
    · exact (Finset.mem_filter.mp inN).2
    · exact (Finset.mem_filter.mp inP).2.2
  · have inL : k ∈ leaving := by
      rcases Finset.mem_union.mp mem with inN | inP
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp inN).1).1
      · exact (Finset.mem_filter.mp inP).1
    subst hl
    exact (leaving_left (x := ⟨_, x⟩) (y := ⟨_, y⟩) k inL).2

open Classical in
/-- **The two booked leaving parts share one window bound, at any churns that bound the tail.**

`exitCap` and `consolidationCap` bound each tail step's churn reads.

One `Run.windowBookings_le_open` call prices both parts.

Each queue opens after the seed lookahead, so it counts at most the window's epochs after it. -/
theorem leavingBooked_le_caps (window : RingWindow preset) {fork : Fork} (caps : CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The state `g` is a genesis state built from deposits.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    -- A run leads from `g` to `x`, and its tail leads from `x` to `y`.
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : shared.RegistrationsPossessed)
    -- No two BLS keys of the whole run derive one legacy key at the upgrade.
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    -- The core updates of the tail have the inputs `long`, with the churn `churn`.
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    -- Take a set `leaving` of keys, and a bound on each of the two churns.
    (leaving : Finset BLSPubkey) (exitCap consolidationCap : ℕ)
    -- The exit churn limit at the input of each step of the tail is at most `exitCap`.
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, the consolidation churn limit there is at most `consolidationCap`.
    (consolidationRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → .pectra ≤ a.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config a.state = .ok rate → rate.toNat ≤ consolidationCap) :
      -- The first sum is over the leaving keys that are unslashed keys of the next core of `x`.
      ∑ k ∈ (leaving.filter (· ∈ nextRefKeys x)).filter
        -- The core that `x` holds for the next epoch has a validator `v` with the key.
        (fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
          -- The registry of `x` holds `v` with that key.
          x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          -- The registry of `y` holds `v` too, and at `x` its exit is not assigned.
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          -- At `y` its exit is assigned, and is at most the current epoch of `y`.
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          -- The tail has a departure charge for `v`.
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          -- Take any state `ms` of the tail.
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            -- If `v` has no assigned exit there, the unslashed held cores of `ms` have the key.
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms),
        -- Each key counts its least effective balance over the states of the tail that hold it.
        (minWeight tail k).getD 0 +
      -- The second sum is over the leaving keys outside that core, for an update input `long[i]`.
      ∑ k ∈ leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ v i, ∃ hi : i < long.length,
          -- The update writes `v` into its core, and the core that it reads does not have `v`.
          v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
          -- The registry of `y` holds `v` with the key.
          ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
          -- The tail has a departure charge for `v`.
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
            -- That charge lands after the current epoch of `x` plus `MAX_SEED_LOOKAHEAD`.
            (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
            -- It lands by the current epoch of `y`.
            charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
          -- Take any state `ms` of the tail.
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            -- Assume that the exit of `v` is not assigned there, and that `ms` is in a later epoch.
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH →
              (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
                -- Then the unslashed held cores of `ms` have the key.
                wy.pubkey ∈ heldRefKeys ms), (minWeight tail k).getD 0 ≤
      -- The two sums are at most two Izar maxima plus the terms below.
      2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        -- Both churn bounds count once per epoch of the window.
        ((getCurrentEpoch y).toNat - ((getCurrentEpoch x).toNat +
          preset.MAX_SEED_LOOKAHEAD.toNat)) *
          (exitCap + consolidationCap) +
        -- The last term is what the queues of `x` carry above the two bounds.
        queueCarryExcess exitCap consolidationCap x := by
  classical
  set HB := (leaving.filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
          x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms) with hHB
  set B := leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ v i, ∃ hi : i < long.length,
          v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
          ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
            (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
            charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH →
              (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
                wy.pubkey ∈ heldRefKeys ms) with hB
  -- The held bookings: positions charged in the window, keyed into `HB`.
  obtain ⟨post1, charged1, keys1, bound1⟩ := bookedHeld_charged window twoSlots genesis pq
    shared tail possessed clear HB fun k mem => (Finset.mem_filter.mp mem).2
  -- The window bookings: one admitted position for each key of `B`.
  let keyOf : ValidatorIndex → BLSPubkey := fun v =>
    ((y.validators.data[v.toNat]?).map (·.pubkey)).getD default
  have eachB := fun k (mem : k ∈ B) => (Finset.mem_filter.mp mem).2.2
  choose! vOf iOf hiOf entered wy read key charge held using eachB
  let post2 := B.image vOf
  have keyOfV : ∀ k ∈ B, keyOf (vOf k) = k := fun k mem => by
    simp only [keyOf, read k mem, Option.map_some, Option.getD_some, key k mem]
  have imageEq : post2.image keyOf = B := by
    ext k
    simp only [post2, Finset.mem_image]
    constructor
    · rintro ⟨v, ⟨k', mem, rfl⟩, rfl⟩
      rw [keyOfV k' mem]
      exact mem
    · exact fun mem => ⟨vOf k, ⟨k, mem, rfl⟩, keyOfV k mem⟩
  have each2 : ∀ v ∈ post2, ∃ i, ∃ hi : i < long.length,
      v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
      ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = keyOf v ∧
      (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
      ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
        (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
        pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
          w'.exitEpoch = FAR_FUTURE_EPOCH →
          (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
            wy.pubkey ∈ heldRefKeys ms := by
    intro v mem
    obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨c, inC, index, -⟩ := charge k inB
    exact ⟨iOf k, hiOf k inB, entered k inB, wy k inB, read k inB,
      (key k inB).trans (keyOfV k inB).symm, ⟨c, inC, index⟩, held k inB⟩
  have bound2 := admittedBooked_sum_le window genesis pq shared tail
    possessed clear ledgerTail post2
    keyOf each2
  rw [imageEq] at bound2
  -- The two sets are apart: their keys are in `x`'s next core or not.
  have apart : Disjoint post1 post2 := by
    refine disjoint_of_keys keyOf (keys := HB) (keys' := B) (fun v mem => ?_) (fun v mem => ?_)
      (Finset.disjoint_left.mpr fun k inHB inB =>
        (Finset.mem_filter.mp inB).2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp inHB).1).2)
    · obtain ⟨w, readW, inHB⟩ := keys1 v mem
      simp only [keyOf, readW, Option.map_some, Option.getD_some]
      exact inHB
    · obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp mem
      rw [keyOfV k inB]
      exact inB
  have charged : ∀ v ∈ post1 ∪ post2, ∃ c ∈ tail.departureCharges, c.index = v.toNat ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < c.epoch ∧
      c.epoch ≤ (getCurrentEpoch y).toNat := by
    intro v mem
    rcases Finset.mem_union.mp mem with one | two
    · exact charged1 v one
    · obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp two
      exact charge k inB
  obtain ⟨booked, ok1, ok2, sumEq, ineq⟩ :=
    Run.windowBookings_le_open genesis caps raised pq shared tail exitCap consolidationCap
      exitRates consolidationRates post1 post2 apart charged
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  -- Each queue opens no earlier than the first landing epoch, so it counts at most `H - c`.
  have exitLe := Nat.mul_le_mul_right exitCap
    (show (getCurrentEpoch y).toNat + 1 - max (x.earliestExitEpoch electra).toNat
        ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1) ≤
      (getCurrentEpoch y).toNat - ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
      by omega)
  have consolidationLe := Nat.mul_le_mul_right consolidationCap
    (show (getCurrentEpoch y).toNat + 1 - max (x.earliestConsolidationEpoch electra).toNat
        ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1) ≤
      (getCurrentEpoch y).toNat - ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
      by omega)
  have le1 := bound1 booked ok1
  have le2 := bound2 booked ok2
  simp only at ineq
  rw [Nat.mul_add]
  omega


open Classical in
/-- **The two booked leaving parts share one window bound, each queue from its opening epoch.**

The held bookings of `x`'s next keys and the other window bookings are charged in the window.

They are apart by key, so one `Run.windowBookings_le_open` call prices both. -/
theorem leavingBooked_le_open (window : RingWindow preset) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config) (fits : RingStakeFits config preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    (leaving : Finset BLSPubkey) :
      ∑ k ∈ (leaving.filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
          x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms),
        (minWeight tail k).getD 0 +
      ∑ k ∈ leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ v i, ∃ hi : i < long.length,
          v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
          ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
            (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
            charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH →
              (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
                wy.pubkey ∈ heldRefKeys ms), (minWeight tail k).getD 0 ≤
      2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        ((getCurrentEpoch y).toNat + 1 -
          max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat
            ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1)) *
          pinExitChurn config preset +
        ((getCurrentEpoch y).toNat + 1 -
          max (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat
            ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1)) *
          pinConsolidationChurn config preset +
        pinCarryExcess (config := config) x := by
  classical
  set HB := (leaving.filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
          x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms) with hHB
  set B := leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ v i, ∃ hi : i < long.length,
          v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
          ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
            (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
            charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH →
              (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
                wy.pubkey ∈ heldRefKeys ms) with hB
  -- The held bookings: positions charged in the window, keyed into `HB`.
  obtain ⟨post1, charged1, keys1, bound1⟩ := bookedHeld_charged window twoSlots genesis pq
    shared tail possessed clear HB fun k mem => (Finset.mem_filter.mp mem).2
  -- The window bookings: one admitted position for each key of `B`.
  let keyOf : ValidatorIndex → BLSPubkey := fun v =>
    ((y.validators.data[v.toNat]?).map (·.pubkey)).getD default
  have eachB := fun k (mem : k ∈ B) => (Finset.mem_filter.mp mem).2.2
  choose! vOf iOf hiOf entered wy read key charge held using eachB
  let post2 := B.image vOf
  have keyOfV : ∀ k ∈ B, keyOf (vOf k) = k := fun k mem => by
    simp only [keyOf, read k mem, Option.map_some, Option.getD_some, key k mem]
  have imageEq : post2.image keyOf = B := by
    ext k
    simp only [post2, Finset.mem_image]
    constructor
    · rintro ⟨v, ⟨k', mem, rfl⟩, rfl⟩
      rw [keyOfV k' mem]
      exact mem
    · exact fun mem => ⟨vOf k, ⟨k, mem, rfl⟩, keyOfV k mem⟩
  have each2 : ∀ v ∈ post2, ∃ i, ∃ hi : i < long.length,
      v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
      ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = keyOf v ∧
      (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
      ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
        (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
        pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
          w'.exitEpoch = FAR_FUTURE_EPOCH →
          (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
            wy.pubkey ∈ heldRefKeys ms := by
    intro v mem
    obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨c, inC, index, -⟩ := charge k inB
    exact ⟨iOf k, hiOf k inB, entered k inB, wy k inB, read k inB,
      (key k inB).trans (keyOfV k inB).symm, ⟨c, inC, index⟩, held k inB⟩
  have bound2 := admittedBooked_sum_le window genesis pq shared tail
    possessed clear ledgerTail post2
    keyOf each2
  rw [imageEq] at bound2
  -- The two sets are apart: their keys are in `x`'s next core or not.
  have apart : Disjoint post1 post2 := by
    refine disjoint_of_keys keyOf (keys := HB) (keys' := B) (fun v mem => ?_) (fun v mem => ?_)
      (Finset.disjoint_left.mpr fun k inHB inB =>
        (Finset.mem_filter.mp inB).2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp inHB).1).2)
    · obtain ⟨w, readW, inHB⟩ := keys1 v mem
      simp only [keyOf, readW, Option.map_some, Option.getD_some]
      exact inHB
    · obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp mem
      rw [keyOfV k inB]
      exact inB
  have charged : ∀ v ∈ post1 ∪ post2, ∃ c ∈ tail.departureCharges, c.index = v.toNat ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < c.epoch ∧
      c.epoch ≤ (getCurrentEpoch y).toNat := by
    intro v mem
    rcases Finset.mem_union.mp mem with one | two
    · exact charged1 v one
    · obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp two
      exact charge k inB
  obtain ⟨exitRates, consolidationRates⟩ :=
    Run.pinChurnRates genesis caps raised order fits pq shared tail
  obtain ⟨booked, ok1, ok2, sumEq, ineq⟩ :=
    Run.windowBookings_le_open genesis caps raised pq shared tail (pinExitChurn config preset)
      (pinConsolidationChurn config preset) exitRates consolidationRates post1 post2 apart
      charged
  have le1 := bound1 booked ok1
  have le2 := bound2 booked ok2
  simp only at ineq
  have carry : queueCarryExcess (pinExitChurn config preset) (pinConsolidationChurn config preset)
      x = pinCarryExcess (config := config) x := rfl
  omega

open Classical in
/-- **The two booked leaving parts share one window bound.**

The held bookings of `x`'s next keys and the other window bookings are charged in the window.

The booked stake fits two maximal balances, the window's churn and `x`'s carried excess.

It is `leavingBooked_le_open`, since each queue opens after `x`'s epoch plus the seed lookahead. -/
theorem leavingBooked_le (window : RingWindow preset) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config) (fits : RingStakeFits config preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    (leaving : Finset BLSPubkey) :
      ∑ k ∈ (leaving.filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
          x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms),
        (minWeight tail k).getD 0 +
      ∑ k ∈ leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ v i, ∃ hi : i < long.length,
          v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
          ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
            (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
            charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH →
              (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
                wy.pubkey ∈ heldRefKeys ms), (minWeight tail k).getD 0 ≤
      2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        ((getCurrentEpoch y).toNat - ((getCurrentEpoch x).toNat +
          preset.MAX_SEED_LOOKAHEAD.toNat)) *
          (pinExitChurn config preset + pinConsolidationChurn config preset) +
        pinCarryExcess (config := config) x := by
  have bound := leavingBooked_le_open window caps raised order fits twoSlots genesis pq shared tail
    possessed clear
    ledgerTail leaving
  have exitLe := Nat.mul_le_mul_right (pinExitChurn config preset)
    (show (getCurrentEpoch y).toNat + 1 -
        max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat
          ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1) ≤
      (getCurrentEpoch y).toNat - ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
      by omega)
  have consolidationLe := Nat.mul_le_mul_right (pinConsolidationChurn config preset)
    (show (getCurrentEpoch y).toNat + 1 -
        max (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat
          ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1) ≤
      (getCurrentEpoch y).toNat - ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
      by omega)
  rw [Nat.mul_add]
  omega

/-- **A tail's admissions and twice its unslashed pops fit the budget's entry term.**

That is the entry bank at `x` and one exit churn at `pinCoreTotal` per epoch of the window.

`Run.CoreLedger.unslashedPopped_le` and `Run.CoreLedger.limitSum_le` give it.

The ledger has one update per epoch crossed. -/
theorem Run.CoreLedger.entries_le_budget {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g) {fork : Fork} (caps : CapOrder preset)
    -- From Izar the largest effective balance is at least the one of Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The churn constants of the configuration are ordered.
    (order : ExitChurnOrder config)
    -- A full core and a full orbit at the largest effective balance fit the bound of the ring.
    (fits : RingStakeFits config preset) {pq : .pq ≤ fork}
    -- A run from genesis to `x`, and a tail from `x` to `y`.
    {x y : BeaconState preset fork} (shared : Run config checks g ⟨fork, x⟩)
    {tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩} {churn : ℕ}
    -- The ledger of the core updates of the tail.
    {long : List (BeaconState preset fork)} (ledger : Run.CoreLedger pq tail y churn long)
    -- The tail ends by the epoch after `high`.
    (high : Nat) (within : (getCurrentEpoch y).toNat ≤ high + 1) :
    -- The admissions, plus twice the unslashed popped stake,
    coreAdmittedSum config pq long +
      2 * (long.map fun u => Models.stake (effectiveBalanceNat u)
        ((updatePopped config pq u).filter fun v => Consensus.slashedIn u v = false)).sum ≤
    -- fit the entry bank at `x` plus one exit churn per epoch of the window.
    coreEntryBankAt ⟨fork, x⟩ + windowEpochs ⟨fork, x⟩ high * pinExitChurn config preset := by
  have spent := Run.CoreLedger.unslashedPopped_le (config := config) ledger
  have limits := Run.CoreLedger.limitSum_le genesis caps raised order fits shared ledger
  have length := ledger.length
  have bank : coreEntryBankAt ⟨fork, x⟩ = (x.coreEntryBalance pq).toNat := by
    unfold coreEntryBankAt
    exact dite_eq_left pq
  have epochs : long.length ≤ windowEpochs ⟨fork, x⟩ high := by
    unfold windowEpochs
    change long.length ≤ high + 1 - (getCurrentEpoch x).toNat
    omega
  have scaled := Nat.mul_le_mul_right (pinExitChurn config preset) epochs
  rw [bank]
  omega

open Classical in
/-- **In a later epoch than `x`, a tail's membership drift fits the net budget.**

`coreMembershipDrift_le_opening` leaves twice the next, booked and popped leaving sums.

The next ones split by `nextLeaving_sum_le`; their queued part is in `windowQueuedCoreExitStake`.

The two booked parts share one window bound, `leavingBooked_le_open`, from each queue's opening.

The two popped parts and the admissions fit the entry term, by `entries_le_budget`. -/
theorem coreMembershipDrift_le_of_later_net (window : RingWindow preset)
    {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config) (fits : RingStakeFits config preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    (high : Nat) (within : (getCurrentEpoch y).toNat ≤ high + 1)
    (later : (getCurrentEpoch x).toNat < (getCurrentEpoch y).toNat) :
    coreMembershipDrift tail ≤
      coreMembershipBudgetPqNet (config := config) ⟨fork, x⟩ high + openingRotation ⟨fork, x⟩ +
        2 * pinCarryExcess (config := config) x := by
  classical
  set leaving := ((refKeys x).filter (¬ SlashedAt y ·)).filter (· ∉ recentRefKeys y) ∪
    (recentRefKeys y \ refKeys y) with hl
  have opening := coreMembershipDrift_le_opening window caps raised twoSlots genesis pq shared tail
    possessed clear ledgerTail leaving hl
  have next := nextLeaving_sum_le window caps raised twoSlots genesis pq shared tail later
    ledgerTail
    leaving hl
  have booked := leavingBooked_le_open window caps raised order fits twoSlots genesis pq shared tail
    possessed clear
    ledgerTail leaving
  have popped := leavingPopped_le window genesis pq shared tail
    possessed clear ledgerTail leaving hl
  have entries := Run.CoreLedger.entries_le_budget genesis caps raised order fits shared ledgerTail
    high within
  have queued := queued_sum_le tail high ((leaving.filter (· ∈ nextRefKeys x)).filter
      (fun k => ∃ old ∈ x.validators.data.toList, old.pubkey = k ∧
        old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ old.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat))
    (fun k mem =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2)
    (fun k mem => by
      obtain ⟨old, inX, key, set, landed⟩ := (Finset.mem_filter.mp mem).2
      exact ⟨old, inX, key, set, by omega⟩)
  -- Each queue's epochs from its opening to `y` are at most its epochs to `high + 1`.
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  have exitLe := Nat.mul_le_mul_right (pinExitChurn config preset)
    (show (getCurrentEpoch y).toNat + 1 - max (x.earliestExitEpoch electra).toNat
        ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1) ≤
      high + 2 - openExitEpoch ⟨fork, x⟩ by
        unfold openExitEpoch
        simp only [electra, ↓reduceDIte]
        omega)
  have consolidationLe := Nat.mul_le_mul_right (pinConsolidationChurn config preset)
    (show (getCurrentEpoch y).toNat + 1 - max (x.earliestConsolidationEpoch electra).toNat
        ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1) ≤
      high + 2 - openConsolidationEpoch ⟨fork, x⟩ by
        unfold openConsolidationEpoch
        simp only [electra, ↓reduceDIte]
        omega)
  unfold coreMembershipBudgetPqNet
  omega

/-- **In a later epoch than `x`, a tail's membership drift fits the drift-weighted budget.**

It is `coreMembershipDrift_le_of_later_net` and `coreMembershipBudgetPqNet_le`. -/
theorem coreMembershipDrift_le_of_later (window : RingWindow preset)
    {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config) (fits : RingStakeFits config preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    (high : Nat) (within : (getCurrentEpoch y).toNat ≤ high + 1)
    (later : (getCurrentEpoch x).toNat < (getCurrentEpoch y).toNat) :
    coreMembershipDrift tail ≤
      coreMembershipBudgetPq (config := config) ⟨fork, x⟩ high + openingRotation ⟨fork, x⟩ +
        2 * pinCarryExcess (config := config) x :=
  (coreMembershipDrift_le_of_later_net window caps raised order fits twoSlots genesis pq shared tail
    possessed clear
    ledgerTail high within later).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (coreMembershipBudgetPqNet_le _ high) _) _)

/-- **The per-tail core membership law holds at the net budget.**

The upgrade is in the shared prefix, so the tail stays in `x`'s PQ fork.

Its ledger comes from genesis.

Within `x`'s epoch the drift fits the opening rotation and the admissions, inside the entry term.

In a later epoch it is `coreMembershipDrift_le_of_later_net`. -/
theorem coreMembershipLawPqNet :
    CoreMembershipLawPqNet (preset := preset) (config := config) (checks := checks) := by
  intro g x u shared tail high genesis caps raised window order fits twoSlots
    possessed clearShared upgraded within
  obtain ⟨fork, x⟩ := x
  obtain ⟨uf, u⟩ := u
  have pq : .pq ≤ fork := upgraded
  obtain rfl : uf = fork :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps))).trans
      (fork_eq_pq pq).symm
  have clear := noLegacyKeyCollision_append_of_pq shared tail (Nat.le_trans (by decide) pq)
    clearShared
  obtain ⟨long, ledgerTail, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis raised shared tail
  change (getCurrentEpoch u).toNat ≤ high + 1 at within
  have order' := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  change (getCurrentEpoch x).toNat ≤ (getCurrentEpoch u).toNat at order'
  by_cases same : (getCurrentEpoch u).toNat = (getCurrentEpoch x).toNat
  · have drift := coreMembershipDrift_le_of_sameEpoch window twoSlots genesis pq shared tail
      possessed clear ledgerTail (UInt64.toNat_inj.mp same)
    have entries := Run.CoreLedger.entries_le_budget genesis caps raised order fits shared
      ledgerTail
      high within
    -- The entry bound names `x` by a nested fork projection; the goal names it by `uf`.
    dsimp only at entries
    unfold coreMembershipBudgetPqNet
    omega
  · exact coreMembershipDrift_le_of_later_net window caps raised order fits twoSlots genesis pq
      shared tail possessed clear ledgerTail high within (by omega)

/-- **The per-tail core membership law holds.**

It is `coreMembershipLawPqNet` and `coreMembershipBudgetPqNet_le`. -/
theorem coreMembershipLawPq :
    CoreMembershipLawPq (preset := preset) (config := config) (checks := checks) :=
  fun shared tail high genesis caps raised window order fits twoSlots possessed clear upgraded
      within =>
    (coreMembershipLawPqNet shared tail high genesis caps raised window order fits twoSlots
      possessed clear upgraded
      within).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (coreMembershipBudgetPqNet_le _ high) _) _)

/-- **A tail's admissions and twice its unslashed pops fit the entry term at a ceiling `A`.**

`A` bounds the total at each update input of the tail. -/
theorem Run.CoreLedger.entries_le_budgetAt
    -- The churn constants of the configuration are ordered.
    (order : ExitChurnOrder config) {fork : Fork}
    {pq : .pq ≤ fork} {x y : BeaconState preset fork}
    {tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩} {churn : ℕ}
    -- The ledger of the core updates of the tail.
    {long : List (BeaconState preset fork)} (ledger : Run.CoreLedger pq tail y churn long)
    -- The tail ends by the epoch after `high`.
    (high : Nat) (within : (getCurrentEpoch y).toNat ≤ high + 1) {A : Gwei}
    -- The total at each update input of the tail is at most `A`.
    (ceiling : TailCeiling tail A) :
    -- The admissions, plus twice the unslashed popped stake,
    coreAdmittedSum config pq long +
      2 * (long.map fun u => Models.stake (effectiveBalanceNat u)
        ((updatePopped config pq u).filter fun v => Consensus.slashedIn u v = false)).sum ≤
    -- fit the entry bank at `x` plus one exit churn at `A` per epoch of the window.
    coreEntryBankAt ⟨fork, x⟩ + windowEpochs ⟨fork, x⟩ high * exitCapAt config preset A := by
  have spent := Run.CoreLedger.unslashedPopped_le (config := config) ledger
  have limits := Run.CoreLedger.limitSum_le_of_ceiling order ledger ceiling.2
  have length := ledger.length
  have bank : coreEntryBankAt ⟨fork, x⟩ = (x.coreEntryBalance pq).toNat := by
    unfold coreEntryBankAt
    exact dite_eq_left pq
  have epochs : long.length ≤ windowEpochs ⟨fork, x⟩ high := by
    unfold windowEpochs
    change long.length ≤ high + 1 - (getCurrentEpoch x).toNat
    omega
  have scaled := Nat.mul_le_mul_right (exitCapAt config preset A) epochs
  rw [bank]
  omega

open Classical in
/-- **In a later epoch than `x`, a tail's membership drift fits the budget at a ceiling `A`.**

`coreMembershipDrift_le_opening` leaves twice the next, booked and popped leaving sums.

The next ones split by `nextLeaving_sum_le`; their queued part is in `windowQueuedCoreExitStake`.

The two booked parts share one window bound, `leavingBooked_le_caps`, at the churns at `A`.

`TailCeiling.rates` bounds the churn reads there, and the window is at most `windowEpochs`.

The two popped parts and the admissions fit the entry term, by `entries_le_budgetAt`. -/
theorem coreMembershipDrift_le_of_laterAt (window : RingWindow preset)
    {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    (high : Nat) (within : (getCurrentEpoch y).toNat ≤ high + 1)
    (later : (getCurrentEpoch x).toNat < (getCurrentEpoch y).toNat) {A : Gwei}
    (ceiling : TailCeiling tail A) :
    coreMembershipDrift tail ≤
      coreMembershipBudgetPqAt (config := config) ⟨fork, x⟩ high A + openingRotation ⟨fork, x⟩ +
        2 * queueCarryExcess (exitCapAt config preset A) (consolidationCapAt config preset A)
          x := by
  classical
  set leaving := ((refKeys x).filter (¬ SlashedAt y ·)).filter (· ∉ recentRefKeys y) ∪
    (recentRefKeys y \ refKeys y) with hl
  have opening := coreMembershipDrift_le_opening window caps raised twoSlots genesis pq shared tail
    possessed clear ledgerTail leaving hl
  have next := nextLeaving_sum_le window caps raised twoSlots genesis pq shared tail later
    ledgerTail
    leaving hl
  have booked := leavingBooked_le_caps window caps raised twoSlots genesis pq shared tail possessed
    clear
    ledgerTail leaving (exitCapAt config preset A) (consolidationCapAt config preset A)
    ((ceiling.rates order).1) (fun step member _ => (ceiling.rates order).2 step member)
  have popped := leavingPopped_le window genesis pq shared tail
    possessed clear ledgerTail leaving hl
  have entries := Run.CoreLedger.entries_le_budgetAt order ledgerTail high within ceiling
  have queued := queued_sum_le tail high ((leaving.filter (· ∈ nextRefKeys x)).filter
      (fun k => ∃ old ∈ x.validators.data.toList, old.pubkey = k ∧
        old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ old.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat))
    (fun k mem =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2)
    (fun k mem => by
      obtain ⟨old, inX, key, set, landed⟩ := (Finset.mem_filter.mp mem).2
      exact ⟨old, inX, key, set, by omega⟩)
  -- The window from the seed lookahead to `y` is at most `windowEpochs`.
  have length : (getCurrentEpoch y).toNat - ((getCurrentEpoch x).toNat +
      preset.MAX_SEED_LOOKAHEAD.toNat) ≤ windowEpochs ⟨fork, x⟩ high := by
    unfold windowEpochs
    change _ ≤ high + 1 - (getCurrentEpoch x).toNat
    omega
  have scaled := Nat.mul_le_mul_right
    (exitCapAt config preset A + consolidationCapAt config preset A) length
  unfold coreMembershipBudgetPqAt
  omega

/-- **The per-tail core membership law at a ceiling `A` holds.**

It is `coreMembershipLawPq`'s proof with `TailCeiling` in place of the bounds at `pinCoreTotal`. -/
theorem coreMembershipLawPqAt :
    CoreMembershipLawPqAt (preset := preset) (config := config) (checks := checks) := by
  intro g x u shared tail high A genesis caps raised window order _fits twoSlots
    possessed clearShared upgraded
    within ceiling
  obtain ⟨fork, x⟩ := x
  obtain ⟨uf, u⟩ := u
  have pq : .pq ≤ fork := upgraded
  obtain rfl : uf = fork :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps))).trans
      (fork_eq_pq pq).symm
  have clear := noLegacyKeyCollision_append_of_pq shared tail (Nat.le_trans (by decide) pq)
    clearShared
  obtain ⟨long, ledgerTail, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis raised shared tail
  change (getCurrentEpoch u).toNat ≤ high + 1 at within
  have order' := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  change (getCurrentEpoch x).toNat ≤ (getCurrentEpoch u).toNat at order'
  by_cases same : (getCurrentEpoch u).toNat = (getCurrentEpoch x).toNat
  · have drift := coreMembershipDrift_le_of_sameEpoch window twoSlots genesis pq shared tail
      possessed clear ledgerTail (UInt64.toNat_inj.mp same)
    have entries := Run.CoreLedger.entries_le_budgetAt order ledgerTail high within ceiling
    unfold coreMembershipBudgetPqAt
    omega
  · exact coreMembershipDrift_le_of_laterAt window caps raised order twoSlots genesis pq shared tail
      possessed clear ledgerTail high within (by omega) ceiling

/-- **A tail from a PQ state of a run from genesis stays under `pinCoreTotal`.**

Each tail state is a run state, so `pinCoreTotal_bounds` bounds its total.

Each update input follows the slot's epoch stages before the attesting-set update.

Those stages keep the sets within the sizes and each effective balance within its cap. -/
theorem tailCeiling_pinCoreTotal {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (fits : RingStakeFits config preset) (pq : .pq ≤ x.fork)
    (shared : Run config checks g x) (tail : Run config checks x u) :
    TailCeiling tail (pinCoreTotal config preset) := by
  refine ⟨fun pre _ _ total ok => pinCoreTotal_bounds genesis caps (fun _ => raised (Nat.le_trans
    (by decide) pq)) fits
    (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)) (shared.append pre) ok, ?_⟩
  intro fork mid update input
  have input' := input
  obtain ⟨slotRun, -, computed, member, -, -, head, -⟩ := input'
  obtain ⟨pre, -, -⟩ := tail.contains_split _ member
  have reached := shared.append pre
  have pqMid : .pq ≤ fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have rz : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR :=
    raised (Nat.le_trans (by decide) pq)
  have sized : AttestingSetsSized config update :=
    AttestingSetsSized.of_stagesBefore slotRun head
      (reached.attestingSetsSized_of_lt (by rw [genesis.phase0]; decide))
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  have cachedValidators : slotRun.cached.validators = mid.validators := by rw [cachedEq]
  have cachedCapped : ∀ v ∈ slotRun.cached.validators.data,
      v.effectiveBalance ≤ capBoundAt preset fork v := by
    rw [cachedValidators]
    exact reached.effectiveBalance_le_capBoundAt genesis caps (fun _ => rz)
  have storedCached : .pq ≤ fork → ∀ v ∈ slotRun.cached.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
    rw [cachedValidators]
    exact (Run.shaped genesis caps (fun _ => rz) reached).storedBound
  exact fun _ ok => pinCoreTotal_bounds_of_sized caps fits pqMid sized
    ((Internal.CapStep.epochTrace head).capped storedCached cachedCapped) ok

/-- `A` bounds each prefix of a tail that ends by epoch `high + 1`, as `TailCeiling` reads it. -/
def WindowCeiling {x u : ForkedBeaconState preset} (tail : Run config checks x u) (high : Nat)
    (A : Gwei) : Prop :=
  ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m) (post : Run config checks m u),
    pre.append post = tail → (getCurrentEpoch m.state).toNat ≤ high + 1 → TailCeiling pre A

/-- On a run from genesis through a PQ state `x`, `pinCoreTotal` bounds every window of a tail. -/
theorem windowCeiling_pinCoreTotal {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (fits : RingStakeFits config preset) (pq : .pq ≤ x.fork)
    (shared : Run config checks g x) (tail : Run config checks x u) (high : Nat) :
    WindowCeiling tail high (pinCoreTotal config preset) :=
  fun pre _ _ _ => tailCeiling_pinCoreTotal genesis caps raised fits pq shared pre

/-- **At `A = pinCoreTotal` the law at a ceiling gives back `CoreMembershipLawPq`.**

`tailCeiling_pinCoreTotal` meets the ceiling; the budget and the carry are the existing ones. -/
theorem coreMembershipLawPq_of_lawPqAt
    (law : CoreMembershipLawPqAt (preset := preset) (config := config) (checks := checks)) :
    CoreMembershipLawPq (preset := preset) (config := config) (checks := checks) := by
  intro g x u shared tail high genesis caps raised window order fits twoSlots
    possessed clearShared upgraded within
  exact law shared tail high (pinCoreTotal config preset) genesis caps raised window order fits
    twoSlots
    possessed clearShared upgraded within
    (tailCeiling_pinCoreTotal genesis caps raised fits upgraded shared tail)


/-! ## The membership law over the voting drift, with an extra booked set (pq-orbit-swarm task 490)

The voting drift (`votingDrift`) leaves out the losses of a set `acc` of keys.

It also leaves out the boundary charge of the keys of `acc` outside a voter set `V`.

Its membership part is the membership drift over the leaving keys outside those.

The bookings that it does not spend are free for another booked set of an extension of the tail.
-/

open Classical in
/-- The leaving keys that the voting drift charges at a tail's end `y`.

They are the departed reference keys of `x` outside `acc`.

With them are the boundary keys of `y`, less the keys of `acc` that are not in `V`. -/
noncomputable def votingLeaving (acc V : Finset BLSPubkey) (x y : ForkedBeaconState preset) :
    Finset BLSPubkey :=
  (((refKeys x.state \ acc).filter (¬ SlashedAt y.state ·)).filter
      (· ∉ recentRefKeys y.state)) ∪
    ((recentRefKeys y.state \ refKeys y.state) \ (acc \ V))

open Classical in
/-- The membership part of the voting drift of a tail, at the least held prices.

The voting leaving keys count twice.

The recent voters at the end outside `x`'s reference keys count once. -/
noncomputable def votingMembershipDrift (acc V : Finset BLSPubkey) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) : Nat :=
  2 * (∑ k ∈ votingLeaving acc V x y, (minWeight tail k).getD 0) +
    ∑ k ∈ (recentRefKeys y.state).filter (· ∉ refKeys x.state), (minWeight tail k).getD 0

open Classical in
/-- The voting leaving keys are among the leaving keys of the membership drift. -/
theorem votingLeaving_subset (acc V : Finset BLSPubkey) (x y : ForkedBeaconState preset) :
    votingLeaving acc V x y ⊆
      ((refKeys x.state).filter (¬ SlashedAt y.state ·)).filter (· ∉ recentRefKeys y.state) ∪
        (recentRefKeys y.state \ refKeys y.state) := by
  intro k mem
  rcases Finset.mem_union.mp mem with dep | bnd
  · obtain ⟨inF, notRecent⟩ := Finset.mem_filter.mp dep
    obtain ⟨inD, unslashed⟩ := Finset.mem_filter.mp inF
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp inD).1, unslashed⟩, notRecent⟩)
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp bnd).1

open Classical in
/-- **The voting drift at a tail's end is at most its membership part and the balance drift.**

As in `stateDrift_le_coreMembershipDrift_add`, a leaving key's weight at `x` is split.

It is its least held price and its fall to it.

A boundary key's weight at the end is its least price and its rise. -/
theorem votingDrift_le_membership_add (acc V : Finset BLSPubkey) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) :
    votingDrift acc V x y ≤ votingMembershipDrift acc V tail + coreBalanceDrift tail := by
  classical
  -- A key of the loss sum is a reference key of `x` unslashed at `y`.
  have lossSub : (refKeys x.state \ acc).filter (¬ SlashedAt y.state ·) ⊆
      (refKeys x.state).filter (¬ SlashedAt y.state ·) := fun k mem => by
    obtain ⟨inD, unslashed⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp inD).1, unslashed⟩
  have loss : (∑ k ∈ (refKeys x.state \ acc).filter (¬ SlashedAt y.state ·),
      (effectiveWeight x.state k -
        Models.supported (recentRefKeys y.state) (effectiveWeight y.state) k)) ≤
      (∑ k ∈ (refKeys x.state).filter (¬ SlashedAt y.state ·),
        (effectiveWeight x.state k - (minWeight tail k).getD 0)) +
      ∑ k ∈ ((refKeys x.state \ acc).filter (¬ SlashedAt y.state ·)).filter
        (· ∉ recentRefKeys y.state), (minWeight tail k).getD 0 := by
    refine le_trans ?_ (Nat.add_le_add_right
      (Finset.sum_le_sum_of_subset_of_nonneg lossSub (fun _ _ _ => Nat.zero_le _)) _)
    rw [Finset.sum_filter (· ∉ recentRefKeys y.state), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases recent : k ∈ recentRefKeys y.state
    · have least := minWeight_le_end tail (recentRefKeys_subset_heldRefKeys _ recent)
      simp only [Models.supported, recent, ite_true, not_true_eq_false, ite_false]
      omega
    · simp only [Models.supported, recent, ite_false, not_false_eq_true, ite_true]
      omega
  -- A charged boundary key's weight is its least price and its rise from it.
  have bndSub : (recentRefKeys y.state \ refKeys y.state) \ (acc \ V) ⊆
      recentRefKeys y.state \ refKeys y.state := Finset.sdiff_subset
  have boundary : Models.stake (effectiveWeight y.state)
      ((recentRefKeys y.state \ refKeys y.state) \ (acc \ V)) ≤
      (∑ k ∈ (recentRefKeys y.state \ refKeys y.state) \ (acc \ V), (minWeight tail k).getD 0) +
      ∑ k ∈ recentRefKeys y.state \ refKeys y.state,
        (effectiveWeight y.state k - (minWeight tail k).getD 0) := by
    refine le_trans ?_ (Nat.add_le_add_left
      (Finset.sum_le_sum_of_subset_of_nonneg bndSub (fun _ _ _ => Nat.zero_le _)) _)
    unfold Models.stake
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => by omega
  -- A recent voter at `y` from the reference set rises from at least its least price.
  have gain : (∑ k ∈ recentRefKeys y.state, (effectiveWeight y.state k -
      Models.supported (refKeys x.state) (effectiveWeight x.state) k)) ≤
      (∑ k ∈ recentRefKeys y.state,
        (effectiveWeight y.state k - (minWeight tail k).getD 0)) +
      ∑ k ∈ (recentRefKeys y.state).filter (· ∉ refKeys x.state), (minWeight tail k).getD 0 := by
    rw [Finset.sum_filter (· ∉ refKeys x.state), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases reference : k ∈ refKeys x.state
    · obtain ⟨w, eq, le⟩ := minWeight_le_start tail
        (recentRefKeys_subset_heldRefKeys _ (refKeys_subset_recentRefKeys _ reference))
      simp only [Models.supported, reference, ite_true, not_true_eq_false, ite_false, eq,
        Option.getD_some]
      omega
    · simp only [Models.supported, reference, ite_false, not_false_eq_true, ite_true]
      omega
  -- The two leaving parts are disjoint: a departed key is no recent key of `y`.
  have apart : Disjoint
      (((refKeys x.state \ acc).filter (¬ SlashedAt y.state ·)).filter (· ∉ recentRefKeys y.state))
      ((recentRefKeys y.state \ refKeys y.state) \ (acc \ V)) :=
    Finset.disjoint_left.mpr fun k dep bnd =>
      (Finset.mem_filter.mp dep).2 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp bnd).1).1
  have leaveEq := Finset.sum_union apart (f := fun k => (minWeight tail k).getD 0)
  unfold votingDrift votingMembershipDrift votingLeaving coreBalanceDrift
  rw [leaveEq]
  omega


open Classical in
/-- **The voting membership drift fits the opening rotation, the admissions and three sums.**

It is `coreMembershipDrift_le_opening` over the voting leaving keys.

They are among the leaving keys of the membership drift (`votingLeaving_subset`). -/
theorem votingMembershipDrift_le_opening (window : RingWindow preset)
    {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    (acc V : Finset BLSPubkey) :
    votingMembershipDrift acc V tail ≤
      2 * (∑ k ∈ (votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩).filter (· ∈ nextRefKeys x),
          (minWeight tail k).getD 0 +
      ∑ k ∈ (votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩).filter (fun k => k ∉ nextRefKeys x ∧
            ∃ v i, ∃ hi : i < long.length,
            v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
            ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
            (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
              (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
              charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
            ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
              (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
              pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
                w'.exitEpoch = FAR_FUTURE_EPOCH →
                (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
                  wy.pubkey ∈ heldRefKeys ms), (minWeight tail k).getD 0 +
        ∑ k ∈ (votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩).filter (fun k => k ∉ nextRefKeys x ∧
            ∃ u ∈ long, ∃ v ∈ updatePopped config pq u,
            ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k),
          (minWeight tail k).getD 0) +
        openingRotation ⟨fork, x⟩ + coreAdmittedSum config pq long := by
  have join := joined_sum_le window twoSlots genesis pq shared tail possessed clear ledgerTail
  have held := joinedHeld_le ⟨fork, x⟩
  have kinds : ∀ k ∈ votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩, k ∈ nextRefKeys x ∨
      k ∈ recentRefKeys x ∨ k ∈ recentRefKeys y \ refKeys y := fun k mem =>
    .inr ((leaveDrift_eq tail).2 k (votingLeaving_subset acc V ⟨fork, x⟩ ⟨fork, y⟩ mem))
  have split := leavingAdmitted_sum_le window caps raised twoSlots genesis pq shared tail ledgerTail
    (votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩) kinds
  have recent : Models.stake (effectiveWeight x) (recentRefKeys x \ nextRefKeys x) ≤
      Models.stake (effectiveWeight x) (refKeys x \ nextRefKeys x) + boundaryStake ⟨fork, x⟩ := by
    refine (Models.stake_mono fun k mem => ?_).trans (Models.stake_union_le _ _)
    obtain ⟨inRecent, notNext⟩ := Finset.mem_sdiff.mp mem
    by_cases ref : k ∈ refKeys x
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ref, notNext⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨inRecent, ref⟩)
  unfold votingMembershipDrift openingRotation
  simp only at held recent join ⊢
  omega

open Classical in
/-- **The voting leaving keys in `x`'s next core split into held bookings, queued exits and pops.**

It is `nextLeaving_sum_le` over the voting leaving keys. -/
theorem votingNextLeaving_sum_le (window : RingWindow preset) {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (later : (getCurrentEpoch x).toNat < (getCurrentEpoch y).toNat)
    {churn : ℕ} {long : List (BeaconState preset fork)}
    (ledgerTail : Run.CoreLedger pq tail y churn long) (acc V : Finset BLSPubkey) :
    ∑ k ∈ (votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩).filter (· ∈ nextRefKeys x),
        (minWeight tail k).getD 0 ≤
      ∑ k ∈ ((votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩).filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
          x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms),
        (minWeight tail k).getD 0 +
      ∑ k ∈ ((votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩).filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ old ∈ x.validators.data.toList, old.pubkey = k ∧
          old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ old.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat),
        (minWeight tail k).getD 0 +
      ∑ k ∈ ((votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩).filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ u ∈ long, ∃ v ∈ updatePopped config pq u,
          ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k),
        (minWeight tail k).getD 0 := by
  obtain ⟨z', pre, rest, epochZ, split⟩ :=
    Run.exists_epoch_split tail ((getCurrentEpoch y).toNat - 1)
      (by change (getCurrentEpoch x).toNat ≤ _; omega)
      (by change _ ≤ (getCurrentEpoch y).toNat; omega)
  obtain ⟨zf, z⟩ := z'
  obtain rfl : zf = fork :=
    (fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))).trans
      (fork_eq_pq pq).symm
  change (getCurrentEpoch z).toNat = _ at epochZ
  obtain ⟨short, ledger, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis raised shared pre
  exact departedNext_sum_le window caps raised twoSlots genesis pq shared tail pre rest split.symm
    (by omega) ledger ledgerTail _ (fun k mem => (Finset.mem_filter.mp mem).2)
    (fun k mem => leaving_left (x := ⟨_, x⟩) (y := ⟨_, y⟩) k
      (votingLeaving_subset acc V _ _ (Finset.mem_filter.mp mem).1))

open Classical in
/-- **The popped voting leaving keys cost at most the unslashed pops.**

It is `leavingPopped_le` over the voting leaving keys. -/
theorem votingLeavingPopped_le (window : RingWindow preset)
    -- The state `g` is a genesis state.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
    (pq : .pq ≤ fork) {x y : BeaconState preset fork}
    -- A run from genesis to `x`, and a tail from `x` to `y`.
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    -- The registrations of the run to `x` are held by the owners of their keys.
    (possessed : shared.RegistrationsPossessed)
    -- The whole run derives no colliding legacy keys.
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    -- The two key sets by which `votingLeaving` picks its keys.
    (acc V : Finset BLSPubkey) :
    -- The popped ones that are in the next core of `x`,
    ∑ k ∈ ((votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩).filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ u ∈ long, ∃ v ∈ updatePopped config pq u,
          ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k),
      (minWeight tail k).getD 0 +
    -- and those that are not,
    ∑ k ∈ (votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩).filter (fun k => k ∉ nextRefKeys x ∧
        ∃ u ∈ long, ∃ v ∈ updatePopped config pq u,
          ∃ w, u.validators.data[v.toNat]? = some w ∧ w.pubkey = k),
      (minWeight tail k).getD 0 ≤
      -- cost at most the unslashed popped stake.
      (long.map fun u => Models.stake (effectiveBalanceNat u)
        ((updatePopped config pq u).filter fun v => Consensus.slashedIn u v = false)).sum := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k inN inP =>
    (Finset.mem_filter.mp inP).2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp inN).1).2)]
  refine popped_sum_le_unslashed window genesis pq shared tail
    possessed clear tail .nil rfl ledgerTail _
    (fun k mem => ?_) (fun k mem => ?_)
  · rcases Finset.mem_union.mp mem with inN | inP
    · exact (Finset.mem_filter.mp inN).2
    · exact (Finset.mem_filter.mp inP).2.2
  · have inL : k ∈ votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩ := by
      rcases Finset.mem_union.mp mem with inN | inP
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp inN).1).1
      · exact (Finset.mem_filter.mp inP).1
    exact (leaving_left (x := ⟨_, x⟩) (y := ⟨_, y⟩) k (votingLeaving_subset acc V _ _ inL)).2


open Classical in
/-- **The booked leaving parts and a disjoint booked set of an extension share one window bound.**

The extra positions are booked on the tail extended by `rest`, after `x`'s lookahead and by `H`.

None is a leaving key's position whose charge lands by the tail's end, so the three sets are apart.

The churns are any that bound the extended tail's reads, as in `leavingBooked_le_caps`.

This is `leavingBooked_le_open` with the extra set (pq-orbit-swarm task 490). -/
theorem leavingBooked_le_open_with (window : RingWindow preset) {fork : Fork} (caps :
  CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The state `g` is a genesis state built from deposits.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) {x y z : BeaconState preset fork}
    -- A run leads from `g` to `x`, and its tail leads from `x` to `y`.
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    -- A further run leads from `y` to `z`.
    (rest : Run config checks ⟨fork, y⟩ ⟨fork, z⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : shared.RegistrationsPossessed)
    -- No two BLS keys of the run from `g` to `y` derive one legacy key at the upgrade.
    (clear : NoLegacyKeyCollision (shared.append tail)) {churn : ℕ}
    -- The core updates of the tail have the inputs `long`, with the churn `churn`.
    {long : List (BeaconState preset fork)} (ledgerTail : Run.CoreLedger pq tail y churn long)
    -- Take a set `leaving` of keys, and a bound on each of the two churns.
    (leaving : Finset BLSPubkey) (exitCap consolidationCap : ℕ)
    -- The exit churn limit at the input of each step from `x` to `z` is at most `exitCap`.
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      (tail.append rest).Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ exitCap)
    -- From Electra, the consolidation churn limit there is at most `consolidationCap`.
    (consolidationRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      (tail.append rest).Contains step → .pectra ≤ a.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config a.state = .ok rate → rate.toNat ≤ consolidationCap)
    -- The current epoch of `y` is at most `H`, and `extra` is a set of validators.
    (H : ℕ) (within : (getCurrentEpoch y).toNat ≤ H) (extra : Finset ValidatorIndex)
    -- Each validator of `extra` has a charge on the run from `x` to `z`.
    (chargedExtra : ∀ v ∈ extra, ∃ c ∈ (tail.append rest).departureCharges,
      -- The charge lands after the current epoch of `x` plus `MAX_SEED_LOOKAHEAD`.
      c.index = v.toNat ∧ (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < c.epoch ∧
      -- It lands by `H`.
      c.epoch ≤ H)
    -- Assume that the tail has a charge for a validator of `extra` by the current epoch of `y`.
    (apartExtra : ∀ v ∈ extra, ∀ c ∈ tail.departureCharges, c.index = v.toNat →
      c.epoch ≤ (getCurrentEpoch y).toNat → ∀ w, y.validators.data[v.toNat]? = some w →
        -- Then its key at `y` is not in `leaving`.
        w.pubkey ∉ leaving) :
    -- Each validator of `extra` has a charge from `x` to `z` with its amount in `booked`.
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks (tail.append rest) extra booked ∧
      -- The first sum is over the leaving keys that are unslashed keys of the next core of `x`.
      ∑ k ∈ (leaving.filter (· ∈ nextRefKeys x)).filter
        -- The core that `x` holds for the next epoch has a validator `v` with the key.
        (fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
          -- The registry of `x` holds `v` with that key.
          x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          -- The registry of `y` holds `v` too, and at `x` its exit is not assigned.
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          -- At `y` its exit is assigned, and is at most the current epoch of `y`.
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          -- The tail has a departure charge for `v`.
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          -- Take any state `ms` of the tail.
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            -- If `v` has no assigned exit there, the unslashed held cores of `ms` have the key.
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms),
        -- Each key counts its least effective balance over the states of the tail that hold it.
        (minWeight tail k).getD 0 +
      -- The second sum is over the leaving keys outside that core, for an update input `long[i]`.
      ∑ k ∈ leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ v i, ∃ hi : i < long.length,
          -- The update writes `v` into its core, and the core that it reads does not have `v`.
          v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
          -- The registry of `y` holds `v` with the key.
          ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
          -- The tail has a departure charge for `v`.
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
            -- That charge lands after the current epoch of `x` plus `MAX_SEED_LOOKAHEAD`.
            (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
            -- It lands by the current epoch of `y`.
            charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
          -- Take any state `ms` of the tail.
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            -- Assume that the exit of `v` is not assigned there, and that `ms` is in a later epoch.
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH →
              (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
                -- Then the unslashed held cores of `ms` have the key.
                wy.pubkey ∈ heldRefKeys ms), (minWeight tail k).getD 0 +
        -- The two sums plus the booked stake of `extra` are at most the terms below.
        Models.stake booked extra ≤
      -- The first term is two Izar maxima.
      2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        -- The exit bound counts once per epoch from the opening of the exit queue to `H`.
        (H + 1 - max (x.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat
          ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1)) * exitCap +
        -- The consolidation bound counts once per epoch from the opening of its queue to `H`.
        (H + 1 - max (x.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat
          ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1)) * consolidationCap +
        -- The last term is what the queues of `x` carry above the two bounds.
        queueCarryExcess exitCap consolidationCap x := by
  classical
  set HB := (leaving.filter (· ∈ nextRefKeys x)).filter
        (fun k => ∃ v ∈ heldCore pq x (getCurrentEpoch x + 1), ∃ old w,
          x.validators.data[v.toNat]? = some old ∧ old.pubkey = k ∧
          y.validators.data[v.toNat]? = some w ∧ old.exitEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ w.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH → k ∈ heldRefKeys ms) with hHB
  set B := leaving.filter (fun k => k ∉ nextRefKeys x ∧ ∃ v i, ∃ hi : i < long.length,
          v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
          ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = k ∧
          (∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
            (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
            charge.epoch ≤ (getCurrentEpoch y).toNat) ∧
          ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
            (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
            pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
              w'.exitEpoch = FAR_FUTURE_EPOCH →
              (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
                wy.pubkey ∈ heldRefKeys ms) with hB
  -- The held bookings: positions charged in the window, keyed into `HB`.
  obtain ⟨post1, charged1, keys1, bound1⟩ := bookedHeld_charged window twoSlots genesis pq
    shared tail possessed clear HB fun k mem => (Finset.mem_filter.mp mem).2
  -- The window bookings: one admitted position for each key of `B`.
  let keyOf : ValidatorIndex → BLSPubkey := fun v =>
    ((y.validators.data[v.toNat]?).map (·.pubkey)).getD default
  have eachB := fun k (mem : k ∈ B) => (Finset.mem_filter.mp mem).2.2
  choose! vOf iOf hiOf entered wy read key charge held using eachB
  let post2 := B.image vOf
  have keyOfV : ∀ k ∈ B, keyOf (vOf k) = k := fun k mem => by
    simp only [keyOf, read k mem, Option.map_some, Option.getD_some, key k mem]
  have imageEq : post2.image keyOf = B := by
    ext k
    simp only [post2, Finset.mem_image]
    constructor
    · rintro ⟨v, ⟨k', mem, rfl⟩, rfl⟩
      rw [keyOfV k' mem]
      exact mem
    · exact fun mem => ⟨vOf k, ⟨k, mem, rfl⟩, keyOfV k mem⟩
  have each2 : ∀ v ∈ post2, ∃ i, ∃ hi : i < long.length,
      v ∈ updateWritten config pq long[i] \ updateRead pq long[i] ∧
      ∃ wy, y.validators.data[v.toNat]? = some wy ∧ wy.pubkey = keyOf v ∧
      (∃ charge ∈ tail.departureCharges, charge.index = v.toNat) ∧
      ∀ (ms : BeaconState preset fork) (pre' : Run config checks ⟨fork, x⟩ ⟨fork, ms⟩)
        (rest' : Run config checks ⟨fork, ms⟩ ⟨fork, y⟩) (w' : Validator),
        pre'.append rest' = tail → ms.validators.data[v.toNat]? = some w' →
          w'.exitEpoch = FAR_FUTURE_EPOCH →
          (getCurrentEpoch long[i]).toNat < (getCurrentEpoch ms).toNat →
            wy.pubkey ∈ heldRefKeys ms := by
    intro v mem
    obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨c, inC, index, -⟩ := charge k inB
    exact ⟨iOf k, hiOf k inB, entered k inB, wy k inB, read k inB,
      (key k inB).trans (keyOfV k inB).symm, ⟨c, inC, index⟩, held k inB⟩
  have bound2 := admittedBooked_sum_le window genesis pq shared tail
    possessed clear ledgerTail post2
    keyOf each2
  rw [imageEq] at bound2
  -- The two sets are apart: their keys are in `x`'s next core or not.
  have apart : Disjoint post1 post2 := by
    refine disjoint_of_keys keyOf (keys := HB) (keys' := B) (fun v mem => ?_) (fun v mem => ?_)
      (Finset.disjoint_left.mpr fun k inHB inB =>
        (Finset.mem_filter.mp inB).2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp inHB).1).2)
    · obtain ⟨w, readW, inHB⟩ := keys1 v mem
      simp only [keyOf, readW, Option.map_some, Option.getD_some]
      exact inHB
    · obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp mem
      rw [keyOfV k inB]
      exact inB
  have charged : ∀ v ∈ post1 ∪ post2, ∃ c ∈ tail.departureCharges, c.index = v.toNat ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < c.epoch ∧
      c.epoch ≤ (getCurrentEpoch y).toNat := by
    intro v mem
    rcases Finset.mem_union.mp mem with one | two
    · exact charged1 v one
    · obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp two
      exact charge k inB
  -- The extra set is apart from both: its positions are no leaving key's charged by `y`.
  have inFull : ∀ c ∈ tail.departureCharges, c ∈ (tail.append rest).departureCharges :=
    fun c mem => by rw [Run.departureCharges_append]; exact List.mem_append_left _ mem
  have apartE : Disjoint (post1 ∪ post2) extra := by
    refine Finset.disjoint_left.mpr fun v mem inE => ?_
    rcases Finset.mem_union.mp mem with one | two
    · obtain ⟨c, inC, index, -, due⟩ := charged1 v one
      obtain ⟨w, readW, inHB⟩ := keys1 v one
      exact apartExtra v inE c inC index due w readW
        (Finset.mem_filter.mp (Finset.mem_filter.mp inHB).1).1
    · obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp two
      obtain ⟨c, inC, index, -, due⟩ := charge k inB
      exact apartExtra _ inE c inC index due _ (read k inB)
        (by rw [key k inB]; exact (Finset.mem_filter.mp inB).1)
  have chargedAll : ∀ v ∈ (post1 ∪ post2) ∪ extra, ∃ c ∈ (tail.append rest).departureCharges,
      c.index = v.toNat ∧ (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < c.epoch ∧
      c.epoch ≤ H := by
    intro v mem
    rcases Finset.mem_union.mp mem with old | inE
    · obtain ⟨c, inC, index, after, due⟩ := charged v old
      exact ⟨c, inFull c inC, index, after, by omega⟩
    · exact chargedExtra v inE
  obtain ⟨booked, okOld, okE, sumEq, ineq⟩ :=
    Run.windowBookings_le_from genesis caps raised pq shared (tail.append rest) exitCap
      consolidationCap
      exitRates consolidationRates _ (Nat.le_refl _) H (post1 ∪ post2) extra apartE chargedAll
  -- A price booked on the extension is the one booked on the tail: each position has one charge.
  have nodup := departureCharges_run_indices (tail.append rest)
  have back : ∀ post : Finset ValidatorIndex, post ⊆ post1 ∪ post2 →
      (∀ v ∈ post, ∃ c ∈ tail.departureCharges, c.index = v.toNat) →
      PinPostBooked config checks tail post booked := by
    intro post sub each v mem
    obtain ⟨c, inC, index⟩ := each v mem
    obtain ⟨c', inC', index', amount⟩ := okOld v (sub mem)
    have same : c' = c := List.inj_on_of_nodup_map nodup inC' (inFull c inC)
      (index'.trans index.symm)
    exact ⟨c, inC, index, same ▸ amount⟩
  have le1 := bound1 booked (back post1 Finset.subset_union_left fun v mem => by
    obtain ⟨c, inC, index, -⟩ := charged1 v mem
    exact ⟨c, inC, index⟩)
  have le2 := bound2 booked (back post2 Finset.subset_union_right fun v mem => by
    obtain ⟨k, inB, rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨c, inC, index, -⟩ := charge k inB
    exact ⟨c, inC, index⟩)
  have split12 : Models.stake booked (post1 ∪ post2) =
      Models.stake booked post1 + Models.stake booked post2 := Finset.sum_union apart
  refine ⟨booked, okE, ?_⟩
  omega


open Classical in
/-- The voting membership drift is at most the membership drift: its leaving keys are fewer. -/
theorem votingMembershipDrift_le (acc V : Finset BLSPubkey) {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) :
    votingMembershipDrift acc V tail ≤ coreMembershipDrift tail := by
  have leave := (leaveDrift_eq tail).1
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (votingLeaving_subset acc V x y)
    (f := fun k => (minWeight tail k).getD 0) (fun _ _ _ => Nat.zero_le _)
  unfold votingMembershipDrift coreMembershipDrift
  omega

open Classical in
/-- **The membership law over the voting drift, with an extra booked set of an extension.**

Take a prefix `tail` of a run from `x`, extended by `rest`.

Take a set `extra` of positions that the extended run books after `x`'s lookahead, by `high + 1`.

No position of `extra` is a voting leaving key's with a charge landing by the prefix's end.

Then the voting membership drift and twice the extra booked stake fit the net budget.

The extra bookings share the window's departure churns with the leaving keys' bookings. -/
theorem votingMembershipDrift_le_with (window : RingWindow preset)
    {fork : Fork} (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (order : ExitChurnOrder config) (fits : RingStakeFits config preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pq : .pq ≤ fork) {x y z : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (rest : Run config checks ⟨fork, y⟩ ⟨fork, z⟩)
    (possessed : shared.RegistrationsPossessed)
    (clear : NoLegacyKeyCollision (shared.append tail))
    (high : Nat) (within : (getCurrentEpoch y).toNat ≤ high + 1) (acc V : Finset BLSPubkey)
    (extra : Finset ValidatorIndex)
    (chargedExtra : ∀ v ∈ extra, ∃ c ∈ (tail.append rest).departureCharges,
      c.index = v.toNat ∧ (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < c.epoch ∧
      c.epoch ≤ high + 1)
    (apartExtra : ∀ v ∈ extra, ∀ c ∈ tail.departureCharges, c.index = v.toNat →
      c.epoch ≤ (getCurrentEpoch y).toNat → ∀ w, y.validators.data[v.toNat]? = some w →
        w.pubkey ∉ votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks (tail.append rest) extra booked ∧
      votingMembershipDrift acc V tail + 2 * Models.stake booked extra ≤
        coreMembershipBudgetPqNet (config := config) ⟨fork, x⟩ high + openingRotation ⟨fork, x⟩ +
          2 * pinCarryExcess (config := config) x := by
  classical
  obtain ⟨long, ledgerTail, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis raised shared tail
  obtain ⟨exitRates, consolidationRates⟩ :=
    Run.pinChurnRates genesis caps raised order fits pq shared (tail.append rest)
  have entries := Run.CoreLedger.entries_le_budget genesis caps raised order fits shared ledgerTail
    high within
  have carry : queueCarryExcess (pinExitChurn config preset) (pinConsolidationChurn config preset)
      x = pinCarryExcess (config := config) x := rfl
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  have exitEq : high + 1 + 1 - max (x.earliestExitEpoch electra).toNat
      ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1) =
      high + 2 - openExitEpoch ⟨fork, x⟩ := by
    unfold openExitEpoch
    simp only [electra, ↓reduceDIte]
  have consolidationEq : high + 1 + 1 - max (x.earliestConsolidationEpoch electra).toNat
      ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1) =
      high + 2 - openConsolidationEpoch ⟨fork, x⟩ := by
    unfold openConsolidationEpoch
    simp only [electra, ↓reduceDIte]
  have order' := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  change (getCurrentEpoch x).toNat ≤ (getCurrentEpoch y).toNat at order'
  by_cases same : (getCurrentEpoch y).toNat = (getCurrentEpoch x).toNat
  · -- Within `x`'s epoch nothing departs, and the extra set takes the departure churns alone.
    have drift := coreMembershipDrift_le_of_sameEpoch window twoSlots genesis pq shared tail
      possessed clear ledgerTail (UInt64.toNat_inj.mp same)
    have voting := votingMembershipDrift_le acc V tail
    obtain ⟨booked, -, okE, sumEq, ineq⟩ :=
      Run.windowBookings_le_from genesis caps raised pq shared (tail.append rest)
        (pinExitChurn config preset) (pinConsolidationChurn config preset) exitRates
        consolidationRates _ (Nat.le_refl _) (high + 1) ∅ extra (Finset.disjoint_empty_left _)
        (fun v mem => chargedExtra v (by simpa using mem))
    refine ⟨booked, okE, ?_⟩
    simp only [Finset.empty_union, Models.stake, Finset.sum_empty, Nat.zero_add] at sumEq ineq ⊢
    rw [exitEq, consolidationEq, carry] at ineq
    unfold coreMembershipBudgetPqNet
    omega
  have later : (getCurrentEpoch x).toNat < (getCurrentEpoch y).toNat := by omega
  have opening := votingMembershipDrift_le_opening window caps raised twoSlots genesis pq shared
    tail
    possessed clear ledgerTail acc V
  have next := votingNextLeaving_sum_le window caps raised twoSlots genesis pq shared tail later
    ledgerTail acc V
  have popped := votingLeavingPopped_le window genesis pq shared tail
    possessed clear ledgerTail acc V
  obtain ⟨booked, okE, bookedLe⟩ := leavingBooked_le_open_with window caps raised twoSlots genesis
    pq
    shared tail rest possessed clear ledgerTail (votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩)
    (pinExitChurn config preset) (pinConsolidationChurn config preset) exitRates
    consolidationRates (high + 1) within extra chargedExtra apartExtra
  have queued := queued_sum_le tail high
    (((votingLeaving acc V ⟨fork, x⟩ ⟨fork, y⟩).filter (· ∈ nextRefKeys x)).filter
      (fun k => ∃ old ∈ x.validators.data.toList, old.pubkey = k ∧
        old.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ old.exitEpoch.toNat ≤ (getCurrentEpoch y).toNat))
    (fun k mem =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2)
    (fun k mem => by
      obtain ⟨old, inX, key, set, landed⟩ := (Finset.mem_filter.mp mem).2
      exact ⟨old, inX, key, set, by omega⟩)
  refine ⟨booked, okE, ?_⟩
  rw [exitEq, consolidationEq, carry] at bookedLe
  unfold coreMembershipBudgetPqNet
  omega

end EthLib.Consensus.DirectSafety
