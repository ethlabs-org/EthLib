module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.DriftBoundPq
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointMembership

/-!
# The exits that land in a window from PQ

The membership law prices each key at its least held price on a tail, `minWeight`.

A key held at any state of a tail is priced at most at its effective balance there.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Uint64 Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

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

/-- The stake of a list's members is at most the sum over the list. -/
private theorem stake_toFinset_le {w : ValidatorIndex → ℕ} :
    ∀ list : List ValidatorIndex, Models.stake w list.toFinset ≤ (list.map w).sum
  | [] => by simp [Models.stake]
  | a :: rest => by
    have rest' := stake_toFinset_le (w := w) rest
    unfold Models.stake at rest' ⊢
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases member : a ∈ rest.toFinset
    · rw [Finset.insert_eq_of_mem member]
      omega
    · rw [Finset.sum_insert member]
      omega

/-- A stake of a set within a list's members is at most the list's sum. -/
private theorem stake_le_sum_of_subset {w : ValidatorIndex → ℕ} {s : Finset ValidatorIndex}
    {l : List ValidatorIndex} (inside : ∀ v ∈ s, v ∈ l) : Models.stake w s ≤ (l.map w).sum :=
  (Models.stake_mono fun v member => List.mem_toFinset.mpr (inside v member)).trans
    (stake_toFinset_le l)

/-- **The leave law and the spend of one update, in the ledger's sets** (5f07d0fe8).

A member that the update drops was displaced, or is inactive at the epoch it writes.

Its entrants, twice its displaced members and the carry it keeps fit the carry it reads and churn.
-/
theorem updateLeaves (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    {fork : Fork} {update after : BeaconState preset fork} {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config update pq = .ok after) :
    ∃ displaced : Finset ValidatorIndex,
      displaced ⊆ updateRead pq update \ updateWritten config pq update ∧
      (∀ v ∈ updateRead pq update \ updateWritten config pq update, v ∈ displaced ∨
        ¬ ∃ validator, update.validators.data[v.toNat]? = some validator ∧
          isActiveValidator validator (getCurrentEpoch update + 2) = true) ∧
      ∀ churn, getCoreEntryChurnLimit config update = .ok churn →
        Models.stake (effectiveBalanceNat update)
            (updateWritten config pq update \ updateRead pq update) +
          2 * Models.stake (effectiveBalanceNat update) displaced +
          (after.coreEntryBalance pq).toNat ≤
        (update.coreEntryBalance pq).toNat + churn.toNat := by
  classical
  obtain ⟨candidates, core, middle, coreOk, carry, writtenSet, readSet⟩ :=
    update_cores lookahead computed
  obtain ⟨previousEpoch', previous', displaced, admitted, previousEpochOk', previousOk', leaves,
    displacedIn, -, -, coreFrom, spends⟩ := computeCoreIndicesFrom_leaves coreOk
  rw [writtenSet, readSet previousEpochOk' previousOk']
  refine ⟨displaced.toFinset, fun v member => ?_, fun v member => ?_, fun churn churnOk => ?_⟩
  · obtain ⟨inPrevious, outside⟩ := displacedIn v (List.mem_toFinset.mp member)
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr inPrevious,
      fun inCore => outside (List.mem_toFinset.mp inCore)⟩
  · obtain ⟨inPrevious, outside⟩ := Finset.mem_sdiff.mp member
    rcases leaves v (List.mem_toFinset.mp inPrevious) (fun inCore =>
      outside (List.mem_toFinset.mpr inCore)) with popped | inactive
    · exact .inl (List.mem_toFinset.mpr popped)
    · exact .inr inactive
  -- Admitted stake within the entrants' sum, displaced stake within the popped members' sum.
  have admittedLe : Models.stake (effectiveBalanceNat update)
      (core.toFinset \ previous'.core.data.toList.toFinset) ≤
      (admitted.map (effectiveBalanceNat update)).sum := by
    refine stake_le_sum_of_subset fun v member => ?_
    obtain ⟨inCore, outside⟩ := Finset.mem_sdiff.mp member
    rcases coreFrom v (List.mem_toFinset.mp inCore) with entered | old
    · exact entered
    · exact absurd (List.mem_toFinset.mpr old) outside
  have displacedLe : Models.stake (effectiveBalanceNat update) displaced.toFinset ≤
      (displaced.map (effectiveBalanceNat update)).sum :=
    stake_le_sum_of_subset fun v member => List.mem_toFinset.mp member
  rw [carry]
  rcases spends with ⟨rfl, rfl, same⟩ | ⟨churn', churnOk', spent⟩
  · simp only [List.map_nil, List.sum_nil] at admittedLe displacedLe
    rw [same]
    omega
  · obtain rfl : churn = churn' := Except.ok.inj (churnOk.symm.trans churnOk')
    omega

/-- The members an update drops that are still active at the epoch it writes: those it popped. -/
noncomputable def updatePopped (config : Config) {fork : Fork} (pq : .pq ≤ fork)
    (update : BeaconState preset fork) : Finset ValidatorIndex := by
  classical
  exact (updateRead pq update \ updateWritten config pq update).filter fun v =>
    ∃ validator, update.validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator (getCurrentEpoch update + 2) = true

/-- An update's entrants, twice its popped members and the carry it keeps fit its carry and churn.
-/
theorem updatePopped_spend (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    {fork : Fork} {update after : BeaconState preset fork} {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config update pq = .ok after) {churn : Gwei}
    (churnOk : getCoreEntryChurnLimit config update = .ok churn) :
    Models.stake (effectiveBalanceNat update)
        (updateWritten config pq update \ updateRead pq update) +
      2 * Models.stake (effectiveBalanceNat update) (updatePopped config pq update) +
      (after.coreEntryBalance pq).toNat ≤
    (update.coreEntryBalance pq).toNat + churn.toNat := by
  classical
  obtain ⟨displaced, -, leaves, spend⟩ := updateLeaves lookahead computed
  -- A popped member is displaced, since it is still active.
  have popped : Models.stake (effectiveBalanceNat update) (updatePopped config pq update) ≤
      Models.stake (effectiveBalanceNat update) displaced := by
    refine Models.stake_mono fun v member => ?_
    unfold updatePopped at member
    obtain ⟨dropped, isActive⟩ := Finset.mem_filter.mp member
    exact (leaves v dropped).resolve_right (not_not.mpr isActive)
  have := spend churn churnOk
  omega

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
      have inMembers : v ∈ attestingSet.members :=
        (List.mergeSort_perm _ _).symm.subset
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
    have kept := (validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps (.inr pq)).1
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

/-- **A member still active at a later state is held there, or was popped on the way.**

Take a member of the source's next core that is still active at `m`, one epoch after `m`'s.

It is in `m`'s next core, or an update of the run to `m` dropped it while it was still active. -/
theorem held_or_popped (window : RingWindow preset) (caps : CapOrder preset)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g) {fork : Fork}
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
  by_cases stays : v ∈ heldCore pq m (getCurrentEpoch m + 1)
  · exact .inl stays
  right
  obtain ⟨updates, ledger, -⟩ :=
    Run.coreLedger_of_genesis caps window.lookahead window.three pq genesis toSource run
  refine ⟨updates, ledger, ?_⟩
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

/-- **The exits booked from a PQ state `x` that land by a tail's end fit the window's churns.**

Take validators with no exit at `x`, each with one at the end `u` of a tail from `x`.

Each lands after the epoch of `x` plus the seed lookahead, and by the epoch of `u`.

Their booked prices fit two PQ caps and an exit and a consolidation churn per epoch past that.

Each price is a departure charge of the tail: the effective balance before the booking step.

It is `Run.pinPostBookings_le` under `PinUpgradeCarries`, pending pq-orbit-swarm task 437.

That premise is false at ordinary churn; task 437 replaces it with a carry term charged once. -/
theorem Run.windowBookings_le {g : ForkedBeaconState preset} {fork : Fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset) (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) (upgrade : PinUpgradeCarries config checks g)
    (pq : .pq ≤ fork) {x u : BeaconState preset fork}
    (shared : Run config checks g ⟨fork, x⟩) (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩)
    (post : Finset ValidatorIndex)
    (fresh : ∀ v ∈ post, ∃ old w, x.validators.data[v.toNat]? = some old ∧
      old.exitEpoch = FAR_FUTURE_EPOCH ∧ u.validators.data[v.toNat]? = some w ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w.exitEpoch.toNat ∧
      w.exitEpoch.toNat ≤ (getCurrentEpoch u).toNat) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      Models.stake booked post ≤ 2 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
        ((getCurrentEpoch u).toNat -
            ((getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)) *
          (pinExitChurn config preset + pinConsolidationChurn config preset) :=
  Run.pinPostBookings_le genesis caps order fits
    (PinInheritedCarries.of_upgrade genesis caps order fits upgrade) pq shared tail post fresh

end EthLib.Consensus.DirectSafety
