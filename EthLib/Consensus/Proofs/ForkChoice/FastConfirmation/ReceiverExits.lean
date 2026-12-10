module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
-- The proofs read `VoterTotalRead`, which holds at once before PQ.
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import EthLib.Consensus.Proofs.ForkChoice.CommitteeAgreement
import EthLib.Consensus.Proofs.ForkChoice.StoreRuns
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.AttestingSetsSized

/-!
# The exits that a near receiver's window can see

A fast confirmation reads its stake from a checkpoint state, the source.

A receiver near the call reads the committees of an epoch at most three epochs after the source.

The stake that leaves the active set by then must fit the near exit reserve of the source.

Each member of a shorter window of a receiver above the parent is held by the source.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- Active stake of the source state already scheduled to leave within `epochs` epochs.

It counts each voter active at the current epoch `c` whose exit is assigned, not far.

The exit must satisfy `c < exit ≤ c + epochs`, and each voter counts its effective balance.

From PQ a voter is a member of the attesting set of `c` (r832).

Take a validator active at the source, and a run from the source that keeps its active indices.

A run of covered blocks does that before PQ.

An exit that the run places lands at least `MAX_SEED_LOOKAHEAD + 1` epochs after the source's.

So within `epochs ≤ MAX_SEED_LOOKAHEAD` epochs no other active validator exits.

**It bounds the scheduled exits only, a smaller quantity than all voter departures.**

From PQ a voter can also leave a later attesting set with no exit, when the orbit is redrawn.

The control `review/pq-ring-receiver-exits` shows it (form #13/7570172559, r830, r832). -/
def exitReserveWithin (source : BeaconState preset fork) (epochs : ℕ) : ℕ :=
  stake (fun v => balanceAt source v.toNat)
    {v ∈ activeVoters source | (source.validators.data[v.toNat]?).any fun validator =>
      validator.exitEpoch != FAR_FUTURE_EPOCH &&
        decide ((getCurrentEpoch source).toNat < validator.exitEpoch.toNat) &&
        decide (validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs)}

/-- The base value of a bound on the reserve over `epochs` epochs, at a total active balance,
from Gloas, for a source at `fork`.

It holds the churn of the window and one overshoot per queue. An overshoot is one departure, of at
most the largest effective balance at the fork, `capMaxAt`: `MAX_EFFECTIVE_BALANCE_ELECTRA`
before PQ, and `MAX_EFFECTIVE_BALANCE_PQ` from PQ.

From Electra, `Run.exitReserveWithin_le` bounds the reserve by it plus further terms.

They are the exits assigned before Electra, and a rise `R` per validator of the window.

From PQ they also hold one restart of the exit queue at the upgrade. -/
def exitReserveBoundWithin (config : Config) (p : Preset) (fork : Fork) (total : Gwei)
    (epochs : ℕ) : ℕ :=
  -- Each epoch adds the exit churn and the consolidation churn of that balance.
  --
  -- Two largest effective balances cover the exit and the consolidation that overshoot their churn.
  epochs * ((roundToIncrement p (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
      (total / config.CHURN_LIMIT_QUOTIENT_GLOAS))).toNat +
    (roundToIncrement p (total / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT)).toNat) +
  2 * (capMaxAt p fork).toNat

/-- On mainnet before PQ, with 16384 seats of 2048 ETH, the base value over three epochs is
8704 ETH.

That is three epochs of 1024 ETH of exit churn and 512 ETH of consolidation churn, then 4096 ETH.
It is a known answer for the formula, not a proved cap on the reserve. -/
theorem exitReserveBoundWithin_mainnet :
    exitReserveBoundWithin Config.mainnet Preset.mainnet .glamsterdam (16384 * 2048 * 10 ^ 9) 3 =
      8704 * 10 ^ 9 := by
  decide

/-- On mainnet from PQ, at the same total, the base value over three epochs is 20992 ETH.

The churn is the same; the two overshoots are 8192 ETH each. -/
theorem exitReserveBoundWithin_mainnet_pq :
    exitReserveBoundWithin Config.mainnet Preset.mainnet .pq (16384 * 2048 * 10 ^ 9) 3 =
      20992 * 10 ^ 9 := by
  decide

/-- Active stake of the source state already scheduled to leave within three epochs. -/
abbrev exitReserveNear (source : BeaconState preset fork) : ℕ :=
  exitReserveWithin source 3

/-- Stake active at the source and outside the active indices of a near epoch fits the reserve.

The later state must have the source's active indices at that epoch, as a run keeps them.

It holds before PQ. -/
private theorem exitStake_le_exitReserveNear {source later : BeaconState preset fork}
    (before : fork < .pq) (within : source.RegistryWithinLimit)
    -- The epoch is from the source's epoch to three epochs after it.
    {epoch : Epoch} (low : getCurrentEpoch source ≤ epoch)
    (high : epoch.toNat ≤ (getCurrentEpoch source).toNat + 3)
    -- The epoch is before the far future, as a window's epoch with an end slot is.
    (notFar : epoch.toNat < FAR_FUTURE_EPOCH.toNat)
    (same : getActiveValidatorIndices later epoch = getActiveValidatorIndices source epoch) :
    stake (fun v => balanceAt source v.toNat)
        {v ∈ activeVoters source | v ∉ getActiveValidatorIndices later epoch} ≤
      exitReserveNear source := by
  apply stake_mono
  intro v member
  rw [Finset.mem_filter] at member ⊢
  obtain ⟨active, absent⟩ := member
  refine ⟨active, ?_⟩
  rw [same] at absent
  unfold activeVoters at active
  rw [List.mem_toFinset,
    mem_getActiveValidatorIndices within (AttestingSetsInRange.of_lt before source)] at active
  obtain ⟨validator, found, current⟩ := active
  -- The validator attests at the source's epoch but not at the near epoch.
  have gone : isAttestingAtFork source v validator epoch = false := by
    cases now : isAttestingAtFork source v validator epoch
    · rfl
    · exact absurd ((mem_getActiveValidatorIndices within
        (AttestingSetsInRange.of_lt before source)).mpr ⟨validator, found, now⟩) absent
  rw [UInt64.le_iff_toNat_le] at low
  have pq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  -- Before PQ its exit is due by the near epoch, after the current one, so it is assigned.
  simp only [isAttestingAtFork, pq, ↓reduceDIte, isActiveValidator, Bool.and_eq_true,
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt] at current gone
  have exitLe : validator.exitEpoch.toNat ≤ epoch.toNat := by omega
  have assigned : validator.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
    rw [far] at exitLe
    omega
  simp only [found, Option.any_some, Bool.and_eq_true, bne_iff_ne, ne_eq, assigned,
    not_false_eq_true, decide_eq_true_eq, true_and]
  omega

/-- A head state with the source's active indices omits at most the near reserve per epoch.

Each full epoch of the window must lie between the source's epoch and three epochs after it, and
the head state must have the source's active indices there.

The committees of a full epoch hold every active index of the head state.

So each omitted source validator is not active there, and the near reserve bounds their stake. -/
private theorem windowExitBoundWith_of_sameIndices {config : Config} (store : Store preset fork)
    (source : BeaconState preset fork) (head : Root) (first last : Slot)
    {headState : BeaconState preset fork} (before : fork < .pq)
    (within : source.RegistryWithinLimit) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (headOk : store.blockState head = .ok headState)
    (near : ∀ (epoch : Epoch) (epochStart next epochEnd : Slot),
      computeStartSlotAtEpoch preset epoch = .ok epochStart →
      addChecked epochStart preset.SLOTS_PER_EPOCH = .ok next →
      subChecked next 1 = .ok epochEnd → first ≤ epochStart → epochEnd ≤ last →
      getCurrentEpoch source ≤ epoch ∧ epoch.toNat ≤ (getCurrentEpoch source).toNat + 3 ∧
        getActiveValidatorIndices headState epoch = getActiveValidatorIndices source epoch) :
    WindowExitBoundWith (config := config) store source head first last
      (exitReserveNear source) := by
  -- Before PQ only the full-epoch clause is asked; the PQ clause holds vacuously.
  refine ⟨fun _ => ?_, fun pq => absurd pq (Nat.not_le_of_lt before)⟩
  intro epoch epochStart next epochEnd members startOk nextOk endOk firstLe lastLe membersOk
  obtain ⟨low, high, same⟩ :=
    near epoch epochStart next epochEnd startOk nextOk endOk firstLe lastLe
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have nextNat := (addChecked_ok_iff.mp nextOk)
  -- The epoch's next slot fits 64 bits, so the epoch is before the far future.
  have notFar : epoch.toNat < FAR_FUTURE_EPOCH.toNat := by
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have := nextNat.1
    rw [startNat] at this
    have : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + 1 ≤ 2 ^ 64 - 1 := by
      have := Nat.mul_le_mul_left epoch.toNat positive
      omega
    rw [far]
    have := Nat.le_mul_of_pos_right epoch.toNat positive
    omega
  refine Nat.le_trans (stake_mono ?_)
    (exitStake_le_exitReserveNear before within low high notFar same)
  intro v member
  simp only [Finset.mem_filter] at member ⊢
  refine ⟨member.1, fun active => ?_⟩
  · -- The window's slots cover the whole epoch, so its committees hold the active validator.
    have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    have nextNat := (addChecked_ok_iff.mp nextOk).2
    have endNat := (subChecked_ok_iff.mp endOk)
    simp only [UInt64.toNat_one] at endNat
    exact member.2 (Store.mem_getCommitteesBetweenSlots_of_active (store := store) before
      positive membersOk headOk (by omega) (by rw [Nat.add_one_mul]; omega) active)

/-- From PQ a successful read of a slot's committees has a shuffling source.

Each committee of the slot below the source's count of committees per slot reads there. -/
private theorem exists_slotShufflingSource_committees {config : Config}
    {store : Store preset fork} {head : Root} {slot : Slot}
    {members : Std.TreeSet ValidatorIndex} (pq : .pq ≤ fork)
    (computed : store.getSlotCommittee config head slot = .ok members) :
    ∃ shuffled, store.SlotShufflingSource config head slot shuffled ∧
      ∀ index : ℕ, index < (getCommitteeCountPerSlot shuffled
        (computeEpochAtSlot preset slot)).toNat →
        ∃ committee, getBeaconCommittee shuffled slot index.toUInt64 = .ok committee := by
  unfold Store.getSlotCommittee at computed
  simp only [pq, ↓reduceIte, bind_ok_iff] at computed
  obtain ⟨ancestor, ancestorOk, source, stateOk, branch⟩ := computed
  -- The committees of the fold read, in the state it reads them in.
  have fold : ∀ shuffled : BeaconState preset fork,
      (∃ count, getCommitteeCountPerSlotChecked shuffled (computeEpochAtSlot preset slot) =
          .ok count ∧
        List.foldlM (fun (participants : Std.TreeSet ValidatorIndex) (index : Nat) => do
            let committee ← (getBeaconCommittee shuffled slot index.toUInt64).mapError
              ForkChoiceError.accessor
            pure (Array.foldl (fun x1 x2 => x1.insert x2) participants committee))
          ∅ (List.range count.toNat) = (.ok members : Except ForkChoiceError _)) →
      ∀ index : ℕ, index < (getCommitteeCountPerSlot shuffled
        (computeEpochAtSlot preset slot)).toNat →
        ∃ committee, getBeaconCommittee shuffled slot index.toUInt64 = .ok committee := by
    rintro shuffled ⟨count, countOk, folded⟩ index below
    obtain rfl := getCommitteeCountPerSlotChecked_ok countOk
    exact foldlM_forall_of_ok
      (P := fun index : Nat => ∃ committee, getBeaconCommittee shuffled slot
        index.toUInt64 = .ok committee)
      (fun _ _ _ stepOk => by
        obtain ⟨committee, committeeOk, -⟩ := bind_ok_iff.mp stepOk
        exact ⟨committee, mapError_ok_iff.mp committeeOk⟩)
      _ _ _ folded index (List.mem_range.mpr below)
  split at branch
  · rename_i behind
    simp only [bind_ok_iff] at branch
    obtain ⟨start, startOk, shuffled, processed, count, countOk, folded⟩ := branch
    exact ⟨shuffled, ⟨ancestor, source, ancestorOk, stateOk,
      .inr ⟨behind, start, mapError_ok_iff.mp startOk, mapError_ok_iff.mp processed⟩⟩,
      fold shuffled ⟨count, mapError_ok_iff.mp countOk, folded⟩⟩
  · rename_i notBehind
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at branch
    obtain ⟨shuffled, rfl, count, countOk, folded⟩ := branch
    exact ⟨source, ⟨ancestor, source, ancestorOk, stateOk, .inl ⟨notBehind, rfl⟩⟩,
      fold source ⟨count, mapError_ok_iff.mp countOk, folded⟩⟩

/-- From PQ a range that holds every slot of an epoch holds each attester of that epoch.

The attesters are the active indices of a state `reference` at the epoch.

Every slot of the epoch in the range reads its committees from a shuffling source.

Each such source must agree with `reference` on the count of committees per slot at the epoch.

It must also agree on the committees.

That is the PQ form of `Store.mem_getCommitteesBetweenSlots_of_active`.

A run from the source to each slot's shuffling source gives the agreement. -/
theorem Store.mem_getCommitteesBetweenSlots_of_attesting {config : Config}
    {store : Store preset fork} {head : Root} {startSlot endSlot : Slot}
    {participants : Std.TreeSet ValidatorIndex} {reference : BeaconState preset fork}
    {epoch : Epoch} {validator : ValidatorIndex} (pq : .pq ≤ fork)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (computed : store.getCommitteesBetweenSlots config head startSlot endSlot = .ok participants)
    (low : startSlot.toNat ≤ epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (high : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ endSlot.toNat + 1)
    (agree : ∀ (slot : Slot) (shuffled : BeaconState preset fork),
      startSlot ≤ slot → slot ≤ endSlot → computeEpochAtSlot preset slot = epoch →
      store.SlotShufflingSource config head slot shuffled →
      getCommitteeCountPerSlot shuffled epoch = getCommitteeCountPerSlot reference epoch ∧
        ∀ index, getBeaconCommittee shuffled slot index = getBeaconCommittee reference slot index)
    (active : validator ∈ getActiveValidatorIndices reference epoch) :
    validator ∈ participants := by
  have endLt := endSlot.toNat_lt
  -- A slot of the range is in the epoch exactly when its number divided by the length is it.
  have epochOf : ∀ slot : Slot, (computeEpochAtSlot preset slot).toNat =
      slot.toNat / preset.SLOTS_PER_EPOCH.toNat := fun slot => by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- The last slot of the epoch is in the range.
  let lastSlot : Slot := UInt64.ofNat (epoch.toNat * preset.SLOTS_PER_EPOCH.toNat +
    (preset.SLOTS_PER_EPOCH.toNat - 1))
  have lastNat : lastSlot.toNat = epoch.toNat * preset.SLOTS_PER_EPOCH.toNat +
      (preset.SLOTS_PER_EPOCH.toNat - 1) := by
    simp only [lastSlot, UInt64.toNat_ofNat']
    apply Nat.mod_eq_of_lt
    rw [Nat.succ_mul] at high
    omega
  have lastEpoch : computeEpochAtSlot preset lastSlot = epoch := by
    apply UInt64.toNat_inj.mp
    rw [epochOf, lastNat, Nat.mul_comm, Nat.mul_add_div positive,
      Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have lastPlace : (lastSlot % preset.SLOTS_PER_EPOCH).toNat =
      preset.SLOTS_PER_EPOCH.toNat - 1 := by
    rw [UInt64.toNat_mod, lastNat, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have lastLow : startSlot ≤ lastSlot := UInt64.le_iff_toNat_le.mpr (by rw [lastNat]; omega)
  have lastHigh : lastSlot ≤ endSlot := by
    rw [UInt64.le_iff_toNat_le, lastNat]
    rw [Nat.succ_mul] at high
    omega
  -- The rule read every committee of that slot in its source, which agrees with the reference.
  obtain ⟨members, membersOk⟩ :=
    Store.getSlotCommittee_ok_of_getCommitteesBetweenSlots computed lastLow lastHigh
  obtain ⟨lastSource, lastSourceOk, lastRead⟩ :=
    exists_slotShufflingSource_committees pq membersOk
  obtain ⟨sameCount, sameCommittees⟩ := agree lastSlot lastSource lastLow lastHigh lastEpoch
    lastSourceOk
  rw [lastEpoch, sameCount] at lastRead
  have perPos := UInt64.le_iff_toNat_le.mp (one_le_getCommitteeCountPerSlot reference epoch)
  obtain ⟨committee, committeeOk⟩ :=
    lastRead ((getCommitteeCountPerSlot reference epoch).toNat - 1)
      (by simp only [UInt64.toNat_one] at perPos; omega)
  rw [sameCommittees] at committeeOk
  -- Its checked cut gives the bound on the active validators times the committees.
  obtain ⟨active', shuffled, shuffleOk⟩ := attesterShuffle_ok_of_getBeaconCommittee committeeOk
  have indicesFit := getActiveValidatorIndicesChecked_of_attesterShuffle shuffleOk
  obtain ⟨seed, position, count, seedOk, positionEq, countEq, cut⟩ :=
    getBeaconCommittee_ok committeeOk
  rw [lastEpoch] at indicesFit seedOk positionEq countEq cut
  simp only [computeCommittee, bind_ok_iff] at cut
  obtain ⟨permuted, permutedOk, sliced⟩ := cut
  have bound := fits_of_shuffledCommittee sliced
  simp only [List.size_toArray] at bound
  have countLt := (getCommitteeCountPerSlot reference epoch).toNat_lt
  rw [positionEq, lastPlace, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega)] at bound
  -- The last position plus one is the count of committees of the epoch.
  have fits : (getActiveValidatorIndices reference epoch).length *
      ((getCommitteeCountPerSlot reference epoch).toNat * preset.SLOTS_PER_EPOCH.toNat) <
        2 ^ 64 := by
    simp only [UInt64.toNat_one] at perPos
    obtain ⟨s, hs⟩ : ∃ s, preset.SLOTS_PER_EPOCH.toNat = s + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos positive).symm⟩
    obtain ⟨c, hc⟩ : ∃ c, (getCommitteeCountPerSlot reference epoch).toNat = c + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos perPos).symm⟩
    rw [hs, hc, Nat.add_sub_cancel, Nat.add_sub_cancel] at bound
    rw [hs, hc]
    have same : s * (c + 1) + c + 1 = (c + 1) * (s + 1) := by
      rw [Nat.mul_comm s, Nat.mul_succ]
      omega
    rw [← same]
    exact bound
  -- So the active validators number below `2^64`, and the shuffle bounds them by `2^40`.
  have lengthLt : (getActiveValidatorIndices reference epoch).length < 2 ^ 64 := by
    simp only [UInt64.toNat_one] at perPos
    have countPos : 1 ≤ (getCommitteeCountPerSlot reference epoch).toNat *
        preset.SLOTS_PER_EPOCH.toNat := Nat.mul_pos perPos positive
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ countPos) fits
  have small := (computeShuffledPermutation_ok permutedOk).1
  simp only [List.size_toArray, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lengthLt] at small
  have slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 := by omega
  -- The committees of the epoch hold the validator, at a slot of the epoch.
  obtain ⟨slot, index, found, slotEpoch, below, foundOk, member⟩ :=
    exists_mem_getBeaconCommittee indicesFit seedOk (by
      intro zero
      rw [zero] at positive
      simp at positive) slotsFit small fits active
  have slotNat := congrArg UInt64.toNat slotEpoch
  rw [epochOf] at slotNat
  have slotLow : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat := by
    rw [← slotNat]
    exact Nat.div_mul_le_self _ _
  have slotHigh : slot.toNat < (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat := by
    rw [← slotNat]
    exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) positive
  have inLow : startSlot ≤ slot := UInt64.le_iff_toNat_le.mpr (by omega)
  have inHigh : slot ≤ endSlot := UInt64.le_iff_toNat_le.mpr (by omega)
  -- That slot reads its committees in its own source, which agrees with the reference.
  obtain ⟨slotMembers, slotMembersOk⟩ :=
    Store.getSlotCommittee_ok_of_getCommitteesBetweenSlots computed inLow inHigh
  obtain ⟨slotSource, slotSourceOk, -⟩ := exists_slotShufflingSource_committees pq slotMembersOk
  obtain ⟨slotCount, slotCommittees⟩ := agree slot slotSource inLow inHigh slotEpoch slotSourceOk
  refine Store.mem_getCommitteesBetweenSlots_of_pq pq computed inLow inHigh slotSourceOk ?_
    (by rw [slotCommittees]; exact foundOk) member
  rw [slotEpoch, slotCount]
  exact below

/-- Every member of a successful slot committee is an active index of the head state at that slot.
-/
private theorem attesting_of_slotCommittee {config : Config} {store : Store preset fork}
    {head : Root} {slot : Slot} {state : BeaconState preset fork}
    {members : Std.TreeSet ValidatorIndex} (before : fork < .pq)
    (held : store.blockState head = .ok state)
    (read : store.getSlotCommittee config head slot = .ok members) :
    ∀ v ∈ members, v ∈ getActiveValidatorIndices state (computeEpochAtSlot preset slot) := by
  have late : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [Store.getSlotCommittee, late, ↓reduceIte] at read
  -- Before PQ the shuffle comes from the head's state, and the committee count reads first.
  obtain ⟨source, sourceOk, read⟩ := bind_ok_iff.mp read
  rw [held] at sourceOk
  cases sourceOk
  obtain ⟨count, -, read⟩ := bind_ok_iff.mp read
  apply foldlM_ok_invariant
    (fun set => ∀ v ∈ set, v ∈ getActiveValidatorIndices state (computeEpochAtSlot preset slot))
    (fun set index next old step => ?_) (by simp) read
  obtain ⟨committee, computed, result⟩ := bind_ok_iff.mp step
  cases result
  -- A member of the new set is an old member or a member of the committee.
  intro v member
  rcases mem_array_foldl_insert.mp member with previous | seated
  · exact old v previous
  · exact mem_getActiveValidatorIndices_of_getBeaconCommittee (mapError_ok_iff.mp computed) seated

/-- A window member is an active index of the held head state at the epoch of one of the window's
slots.

From PQ that is the attesting set, which `active_at_slot_of_committeeWindow` does not read. -/
private theorem attesting_at_slot_of_committeeWindow {config : Config}
    {store : Store preset fork} {head : Root} {first last : Slot}
    {state : BeaconState preset fork} {members : Std.TreeSet ValidatorIndex}
    (before : fork < .pq) (held : store.blockState head = .ok state)
    (read : store.getCommitteesBetweenSlots config head first last = .ok members) :
    ∀ v ∈ members, ∃ slot, first ≤ slot ∧ slot ≤ last ∧
      v ∈ getActiveValidatorIndices state (computeEpochAtSlot preset slot) := by
  simp only [Store.getCommitteesBetweenSlots, bind_ok_iff, mapError_ok_iff] at read
  obtain ⟨after, afterOk, folded⟩ := read
  intro v member
  rcases (mem_foldlM_committees_iff folded).mp member with
    empty | ⟨offset, range, set, read, inside⟩
  · simp at empty
  · obtain ⟨low, high⟩ := (exists_offset_eq_iff afterOk).mp ⟨offset, range, rfl⟩
    exact ⟨_, low, high, attesting_of_slotCommittee before held read v inside⟩

/-- From PQ a store reads the voters of a state in two ways.

When the state is more than one epoch behind the store, they are the core of its set.

Otherwise they are its sets of its epoch and the next. -/
theorem getForkChoiceIndices_cases {config : Config} {store : Store preset fork} (pq : .pq ≤ fork)
    {s : BeaconState preset fork} {indices : List ValidatorIndex}
    (read : store.getForkChoiceIndices config s pq = .ok indices) :
    ∃ next storeEpoch, addChecked (getCurrentEpoch s) 1 = .ok next ∧
      store.getCurrentStoreEpoch config = .ok storeEpoch ∧
      ((next < storeEpoch ∧ ∃ set, getAttestingSet s pq (getCurrentEpoch s) = .ok set ∧
          indices = set.core.data.toList) ∨
        (¬ next < storeEpoch ∧ ∀ v, v ∈ indices ↔
          (v ∈ getActiveValidatorIndices s (getCurrentEpoch s) ∨
            v ∈ getActiveValidatorIndices s next))) := by
  unfold EthLib.Consensus.Store.getForkChoiceIndices at read
  simp only [bind_ok_iff, mapError_ok_iff] at read
  obtain ⟨next, nextOk, storeEpoch, storeEpochOk, rest⟩ := read
  refine ⟨next, storeEpoch, nextOk, storeEpochOk, ?_⟩
  split at rest
  · rename_i stale
    simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨set, setOk, rfl⟩ := rest
    exact .inl ⟨stale, set, setOk, rfl⟩
  · rename_i fresh
    simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨current, currentOk, later, laterOk, rfl⟩ := rest
    refine .inr ⟨fresh, fun v => ?_⟩
    rw [List.mem_eraseDups, (List.mergeSort_perm _ _).mem_iff, List.mem_append,
      getActiveValidatorIndicesChecked_ok currentOk, getActiveValidatorIndicesChecked_ok laterOk]

/-- From PQ every voter that a store reads in a source is one of its window voters.

A stale source reads its core of `c`, and a fresh one its sets of `c` and `c + 1`. -/
theorem mem_windowVoters_of_getForkChoiceIndices {config : Config} {store : Store preset fork}
    (pq : .pq ≤ fork) {source : BeaconState preset fork} {indices : List ValidatorIndex}
    (read : store.getForkChoiceIndices config source pq = .ok indices) {v : ValidatorIndex}
    (member : v ∈ indices) : v ∈ windowVoters source := by
  obtain ⟨next, storeEpoch, nextOk, -, read'⟩ := getForkChoiceIndices_cases pq read
  have nextEq : next = getCurrentEpoch source + 1 := by
    obtain ⟨fits, sum⟩ := addChecked_ok_iff.mp nextOk
    simp only [UInt64.toNat_one] at fits sum
    exact UInt64.toNat_inj.mp (by
      rw [sum, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt fits])
  subst nextEq
  rcases read' with ⟨-, set, setOk, rfl⟩ | ⟨-, mem⟩
  · exact Finset.mem_union_left _
      (List.mem_toFinset.mpr ((mem_getActiveValidatorIndices_of_held pq setOk).mpr (.inl member)))
  · rcases (mem v).mp member with now | later
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr now)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr later)

/-- A window exit bound holds for every larger reserve. -/
theorem WindowExitBoundWith.mono {config : Config} {store : Store preset fork}
    {source : BeaconState preset fork} {head : Root} {first last : Slot} {reserve larger : ℕ}
    (bound : WindowExitBoundWith (config := config) store source head first last reserve)
    (le : reserve ≤ larger) :
    WindowExitBoundWith (config := config) store source head first last larger :=
  ⟨fun before epoch epochStart next epochEnd members startOk nextOk endOk firstLe lastLe read =>
      (bound.1 before epoch epochStart next epochEnd members startOk nextOk endOk firstLe lastLe
        read).trans le,
    fun pq finish window members firstLe finishLe windowOk membersOk covered =>
      (bound.2 pq finish window members firstLe finishLe windowOk membersOk covered).trans le⟩

/-- **From PQ a window omits at most `nonExitOmitted` of its counted members past a whole epoch.**

The reference of a whole epoch of the window is the shuffling source of its first slot.

A run reaches it from the source, and it is at that epoch, from `c + 1` to `c + 3`.

Each slot of the epoch reads its committees in a source that agrees with it.

The prefix's committees then hold the reference's set of the epoch.

A counted member that the prefix lacks is a window voter outside that set.

`Run.windowOmittedAt_le_nonExitOmitted` bounds those.

The pre-PQ clause holds vacuously. -/
private theorem windowExitBoundWith_of_pq {config : Config} {checks : SignatureChecks}
    (store : Store preset fork) (source : BeaconState preset fork) (head : Root) (first last : Slot)
    (pq : .pq ≤ fork) (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (nextHeld : ∃ next, getAttestingSet source pq (getCurrentEpoch source + 1) = .ok next)
    (room : (getCurrentEpoch source).toNat + 3 < 2 ^ 64)
    {opening churn departed fall : ℕ}
    (openings : RunCoreOpeningWithin config checks source opening)
    (churns : RunCoreChurnWithin config checks source churn)
    (departs : RunCoreDepartedWithin config checks source departed)
    (falls : RunUpdateFallWithin config checks source fall)
    (near : ∀ (epoch : Epoch) (start : Slot) (reference : BeaconState preset fork),
      first.toNat ≤ epoch.toNat * preset.SLOTS_PER_EPOCH.toNat →
      (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ last.toNat + 1 →
      computeStartSlotAtEpoch preset epoch = .ok start →
      store.SlotShufflingSource config head start reference →
        Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, reference⟩) ∧
        getCurrentEpoch reference = epoch ∧
        (getCurrentEpoch source).toNat + 1 ≤ epoch.toNat ∧
        epoch.toNat ≤ (getCurrentEpoch source).toNat + 3 ∧
        ∀ (slot : Slot) (shuffled : BeaconState preset fork),
          computeEpochAtSlot preset slot = epoch →
          store.SlotShufflingSource config head slot shuffled →
          getCommitteeCountPerSlot shuffled epoch = getCommitteeCountPerSlot reference epoch ∧
            ∀ index, getBeaconCommittee shuffled slot index =
              getBeaconCommittee reference slot index) :
    WindowExitBoundWith (config := config) store source head first last
      (nonExitOmitted source opening churn departed fall) := by
  refine ⟨fun before => absurd pq (Nat.not_le_of_lt before), fun _ => ?_⟩
  intro finish window members firstLe finishLe windowOk membersOk covered
  simp only [isFullValidatorSetCovered, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq, decide_eq_true_eq] at covered
  obtain ⟨afterFirst, afterFirstOk, lastOfFirst, lastOfFirstOk, afterEnd, afterEndOk, lt⟩ :=
    covered
  have afterFirstNat := (addChecked_ok_iff.mp afterFirstOk).2
  have lastOfFirstNat := subChecked_ok_iff.mp lastOfFirstOk
  have afterEndNat := (addChecked_ok_iff.mp afterEndOk).2
  simp only [UInt64.toNat_one] at lastOfFirstNat afterEndNat
  have finishLe' := UInt64.le_iff_toNat_le.mp finishLe
  -- The whole epoch is the epoch of the prefix's slot `first + P - 1`.
  let epoch := computeEpochAtSlot preset lastOfFirst
  have epochNat : epoch.toNat = lastOfFirst.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [epoch, computeEpochAtSlot, UInt64.toNat_div]
  have low : first.toNat ≤ epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    have split := Nat.div_add_mod lastOfFirst.toNat preset.SLOTS_PER_EPOCH.toNat
    have small := Nat.mod_lt lastOfFirst.toNat positive
    rw [epochNat, Nat.mul_comm]
    omega
  have high : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ finish.toNat + 1 := by
    have below := UInt64.lt_iff_toNat_lt.mp lt
    simp only [computeEpochAtSlot, UInt64.toNat_div] at below
    rw [afterEndNat] at below
    rw [epochNat]
    exact (Nat.le_div_iff_mul_le positive).mp below
  -- The epoch's first slot reads its committees in a source, the reference.
  have fits : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    have := finish.toNat_lt
    rw [Nat.succ_mul] at high
    omega
  have startOk : computeStartSlotAtEpoch preset epoch =
      .ok (UInt64.ofNat (epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)) :=
    computeStartSlotAtEpoch_ok_iff.mpr ⟨fits, by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]⟩
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  obtain ⟨startMembers, startRead⟩ := Store.getSlotCommittee_ok_of_getCommitteesBetweenSlots
    membersOk (slot := UInt64.ofNat (epoch.toNat * preset.SLOTS_PER_EPOCH.toNat))
    (UInt64.le_iff_toNat_le.mpr (by omega))
    (UInt64.le_iff_toNat_le.mpr (by rw [Nat.succ_mul] at high; omega))
  obtain ⟨reference, referenceOk, -⟩ := exists_slotShufflingSource_committees pq startRead
  obtain ⟨⟨run⟩, atReference, lowEpoch, highEpoch, agree⟩ :=
    near epoch _ reference low (by omega) startOk referenceOk
  refine Nat.le_trans (stake_mono (w := fun v : ValidatorIndex => balanceAt source v.toNat)
    (T := {v ∈ windowVoters source | v ∉ getActiveValidatorIndices reference epoch}) ?_)
    (Run.windowOmittedAt_le_nonExitOmitted lookahead three pq run nextHeld atReference lowEpoch
      highEpoch room openings churns departs falls)
  -- A counted member that the prefix lacks is a window voter outside the reference's set.
  intro v member
  rw [Finset.mem_sdiff, Store.mem_countedMembers, Store.mem_countedMembers] at member
  obtain ⟨⟨-, held, voter⟩, notCounted⟩ := member
  obtain ⟨indices, read, inside⟩ := voter pq
  refine Finset.mem_filter.mpr ⟨mem_windowVoters_of_getForkChoiceIndices pq read inside,
    fun active => notCounted ⟨?_, held, voter⟩⟩
  exact Store.mem_getCommitteesBetweenSlots_of_attesting pq positive membersOk low high
    (fun slot shuffled _ _ inEpoch sourceOk => agree slot shuffled inEpoch sourceOk) active

/-- From PQ a state lists at most twice the attesting-set limit as active at an epoch. -/
private theorem length_getActiveValidatorIndices_le (pq : .pq ≤ fork)
    (state : BeaconState preset fork) (epoch : Epoch) :
    (getActiveValidatorIndices state epoch).length ≤ 2 * preset.ATTESTING_SET_LIMIT.toNat := by
  unfold getActiveValidatorIndices
  simp only [pq, ↓reduceDIte]
  split
  · rename_i attestingSet _
    rw [AttestingSet.members, (List.mergeSort_perm _ _).length_eq, List.length_append,
      Array.length_toList, Array.length_toList]
    have := attestingSet.core.bound
    have := attestingSet.orbit.bound
    omega
  · simp

/-- From PQ a store reads the voters of a state that holds the window of its epoch.

The epoch's successor must fit 64 bits, and the store must read its current slot. -/
private theorem getForkChoiceIndices_exists_of_ring {config : Config} {store : Store preset fork}
    (pq : .pq ≤ fork) {source : BeaconState preset fork}
    (ring : RingHolds source (getCurrentEpoch source).toNat)
    (room : (getCurrentEpoch source).toNat + 1 < 2 ^ 64) {current : Slot}
    (currentOk : store.getCurrentSlot config = .ok current) :
    ∃ voters, store.getForkChoiceIndices config source pq = .ok voters := by
  have nextOk : addChecked (getCurrentEpoch source) 1 = .ok (getCurrentEpoch source + 1) :=
    addChecked_ok_iff.mpr ⟨by simpa using room, by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt room]⟩
  have nextNat : (getCurrentEpoch source + 1).toNat = (getCurrentEpoch source).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt room]
  obtain ⟨now, nowOk⟩ := (ring pq (getCurrentEpoch source)).mpr ⟨by omega, by omega⟩
  obtain ⟨next, nextSetOk⟩ := (ring pq (getCurrentEpoch source + 1)).mpr
    ⟨by omega, by omega⟩
  unfold Store.getForkChoiceIndices
  simp only [Store.getCurrentStoreEpoch, currentOk, nextOk, getActiveValidatorIndicesChecked, pq,
    ↓reduceDIte, nowOk, nextSetOk, Except.mapError, bind, Except.bind, pure, Except.pure]
  split <;> exact ⟨_, rfl⟩

/-- The balance source of a call is a checkpoint on the parent's chain, recent for the parent.

The checkpoint block is the parent's ancestor at the start of the checkpoint's epoch.

The checkpoint's epoch is at most two epochs before the parent's, and not after it.

It is a fact about the call, which the near exit bound of its receivers reads. -/
def SourceOnParentChain (store : Store preset fork) (checkpoint : Checkpoint)
    (parentRoot : Root) (parent : BeaconBlock preset fork) : Prop :=
  checkpoint.epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat ∧
    (computeEpochAtSlot preset parent.slot).toNat ≤ checkpoint.epoch.toNat + 2 ∧
    store.getCheckpointBlock parentRoot checkpoint.epoch = .ok checkpoint.root

variable {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A receiver's head above the parent has a state that the call's source runs on to.

The source is at the checkpoint's epoch.

The caller's and the receiver's stores must agree on their blocks. -/
private theorem Execution.headRun_of_sourceOnParentChain {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {u w : ValidatorIndex} (caller : u ∈ J) (receiver : w ∈ J) {n k : ℕ}
    (same : ∀ (r : Root) left right, ((e.world n).state u).blocks[r]? = some left →
      ((e.world k).state w).blocks[r]? = some right → left = right)
    {checkpoint : Checkpoint} {source : BeaconState preset fork} {parentRoot : Root}
    {parent : BeaconBlock preset fork}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    (parentOk : ((e.world n).state u).block parentRoot = .ok parent)
    (onChain : SourceOnParentChain ((e.world n).state u) checkpoint parentRoot parent)
    {head : ForkChoiceNode}
    (descends : ((e.world k).state w).isAncestor head ⟨parentRoot, .pending⟩ = .ok true) :
    ∃ headState, ((e.world k).state w).blockStates[head.root]? = some headState ∧
      RunKept source headState ∧ getCurrentEpoch source = checkpoint.epoch ∧
      ((e.world k).state w).getCheckpointBlock head.root checkpoint.epoch = .ok checkpoint.root ∧
      ∃ base boundary, ((e.world k).state w).blockStates[checkpoint.root]? = some base ∧
        computeStartSlotAtEpoch preset checkpoint.epoch = .ok boundary ∧
        lookaheadState config checks base boundary = .ok source := by
  have reached (a : ValidatorIndex) (honest : a ∈ J) (i : ℕ) :=
    e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) i a honest
  have forward := e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) k w receiver
  obtain ⟨parentLow, -, callerRead⟩ := onChain
  have callerParent := Store.block_ok_iff.mp parentOk
  -- The caller's checkpoint block, at or before the first slot of the checkpoint's epoch.
  obtain ⟨boundary, checkpointBlock, boundaryOk, checkpointFound, checkpointLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock callerRead
  have boundaryLe : boundary ≤ parent.slot :=
    computeStartSlotAtEpoch_le_of_epoch_le boundaryOk parentLow
  -- The receiver holds the parent as the caller does.
  have receiverParent : ((e.world k).state w).blocks[parentRoot]? = some parent := by
    have read := descends
    simp only [Store.isAncestor, bind_ok_iff] at read
    obtain ⟨held, heldOk, -⟩ := read
    have heldFound := Store.block_ok_iff.mp heldOk
    rw [same _ parent held callerParent heldFound]
    exact heldFound
  obtain ⟨headBlock, headFound, parentLeHead⟩ := Store.slot_le_of_isAncestor receiverParent descends
  -- The receiver's head reads the same checkpoint block.
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans ((reached u caller n).anchorSlot_le (UInt64.le_of_eq anchorSlot)
      checkpointFound) checkpointLe
  have receiverRead := Store.getCheckpointBlock_of_same_blocks (reached w receiver k) same
    boundaryOk aboveAnchor ⟨parent, receiverParent⟩ callerRead
  have headRead := Store.getCheckpointBlock_of_isAncestor receiverParent descends
    boundaryOk boundaryLe receiverRead
  -- The block states of the checkpoint block and of the head.
  obtain ⟨-, receiverCheckpoint, -, receiverCheckpointFound, -, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock headRead
  obtain ⟨base, baseFound, -, -⟩ :=
    (reached w receiver k).blockStatesFromParents receiverCheckpointFound
  obtain ⟨headState, headStateFound, -, -⟩ :=
    (reached w receiver k).blockStatesFromParents headFound
  -- In the receiver's store, the checkpoint block's state runs on to the head's state.
  obtain ⟨boundaryState, boundaryStateOk, run⟩ := forward.relation_of_checkpointPrefix RunKept
    RunKept.refl (fun one two => one.trans two) (fun ok => runKept_stateTransition ok)
    (fun slots bound ok => runKept_of_processSlots_of_stateTransition slots bound ok)
    (UInt64.le_of_eq anchorSlot) headRead headFound boundaryOk
    (UInt64.le_trans boundaryLe parentLeHead) baseFound headStateFound
  -- In the caller's store, the source is the same state processed with the same checks.
  obtain ⟨callerBase, slot, callerBaseFound, slotOk, sourceComputed⟩ :=
    e.checkpointStates_fixedChecks anchored start caller (Store.checkpointState_ok_iff.mp sourceOk)
  rw [boundaryOk, Except.ok.injEq] at slotOk
  subst slot
  have sameBase : callerBase = base :=
    e.blockStates_eq anchored (start u caller) (start w receiver) same
      callerBaseFound baseFound
  subst sameBase
  have sameSource : boundaryState = source :=
    Except.ok.inj (boundaryStateOk.symm.trans sourceComputed)
  subst sameSource
  -- The source is at the first slot of the checkpoint's epoch.
  have baseSlot := (reached u caller n).blockState_slot_eq anchorSlot checkpointFound
    callerBaseFound
  have sourceSlot := lookaheadState_slot (baseSlot ▸ checkpointLe) sourceComputed
  refine ⟨headState, headStateFound, run, ?_, headRead, _, _, baseFound, boundaryOk,
    sourceComputed⟩
  rw [getCurrentEpoch, sourceSlot]
  exact computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive)
    boundaryOk

/-- The near exit bound of a call, from the call's source on the parent's chain, before PQ.

Each full epoch of a near receiver's window omits some active source stake.

That omitted stake is at most the near exit reserve.

The alternative is a block collision between two honest stores by the horizon. -/
theorem Execution.receiverWindowExitsNear_of_sourceOnParentChain
    {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor's invariant; no step of the proof reads it since the ring port.
    (_sound : Invariant anchorState)
    -- From PQ an orbit redraw drops attesters with no exit, so the bound holds before PQ.
    (before : fork < .pq)
    -- The bound needs a seed lookahead of at least three.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (fixedWindow : preset.SeedLookaheadAtLeastThree)
    {time : ℕ} {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    (callerTime : (e.world n).time ≤ time) {checkpoint : Checkpoint}
    {source : BeaconState preset fork} {block parent : BeaconBlock preset fork} {first : Slot}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    -- The source state's registry is within the limit.
    --
    -- From Gloas the type of the registry does not give it.
    (within : source.RegistryWithinLimit)
    (parentOk : ((e.world n).state u).block block.parentRoot = .ok parent)
    (firstOk : addChecked parent.slot 1 = .ok first)
    -- The bound needs a checkpoint at most two epochs before the parent.
    (onChain : SourceOnParentChain ((e.world n).state u) checkpoint block.parentRoot parent)
    (parentCovers : HonestHeadsCover (e := e) block.parentRoot (e.world n).time (time + 1)) :
    ReceiverWindowExitsNearWith (e := e) (computeEpochAtSlot preset parent.slot) source first
        (e.world n).time time (exitReserveNear source) ∨
      HonestCollision (e := e) time := by
  -- The honest stores by the horizon agree on their blocks, or two of them collide.
  rcases e.blocksAgree_or_collision time with agree | collision
  swap
  · exact .inr collision
  left
  intro w receiver k head current finish receiverEpoch lowK highK upToDate headOk currentOk
    finishOk epochOk nearParent
  have same : ∀ (r : Root) left right, ((e.world n).state u).blocks[r]? = some left →
      ((e.world k).state w).blocks[r]? = some right → left = right :=
    agree u caller w receiver n k callerTime highK
  have parentLow := onChain.1
  have parentHigh := onChain.2.1
  have parentEpochNat : (computeEpochAtSlot preset parent.slot).toNat =
      parent.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- The receiver's head descends from the parent.
  have descends : ((e.world k).state w).isAncestor head ⟨block.parentRoot, .pending⟩ = .ok true :=
    parentCovers _ lowK (by omega) w receiver k head rfl upToDate headOk
  obtain ⟨headState, headStateFound, run, sourceEpoch, -⟩ :=
    e.headRun_of_sourceOnParentChain anchored start anchorSlot positive caller
      receiver same sourceOk parentOk onChain descends
  -- The head state is at or before the receiver's current slot.
  have headLe := (e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) k w
    receiver).forwardReachable.slot_le_of_blockState_of_getCurrentSlot headStateFound currentOk
  refine windowExitBoundWith_of_sameIndices _ source head.root first finish before within
    positive (Store.blockState_ok_iff.mpr headStateFound) ?_
  -- A full epoch of the window is after the parent's epoch and before the receiver's.
  intro epoch epochStart next epochEnd startOk nextOk endOk firstLe lastLe
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  have endNat := subChecked_ok_iff.mp endOk
  have firstNat := (addChecked_ok_iff.mp firstOk).2
  have finishNat := subChecked_ok_iff.mp finishOk
  simp only [UInt64.toNat_one] at endNat firstNat finishNat
  have firstLe' := UInt64.le_iff_toNat_le.mp firstLe
  have lastLe' := UInt64.le_iff_toNat_le.mp lastLe
  have receiverNat : receiverEpoch.toNat = current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [Store.getCurrentStoreEpoch_eq currentOk epochOk]
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- The epoch starts after the parent's slot, so it is after the parent's epoch.
  have afterParent : (computeEpochAtSlot preset parent.slot).toNat < epoch.toNat := by
    rw [parentEpochNat]
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    omega
  -- The epoch ends before the receiver's slot, so it is before the receiver's epoch.
  have beforeReceiver : epoch.toNat + 1 ≤ receiverEpoch.toNat := by
    rw [receiverNat]
    apply (Nat.le_div_iff_mul_le positive).mpr
    rw [Nat.succ_mul]
    omega
  -- The head state is at most at the receiver's epoch, one epoch after the window's epoch.
  have headEpoch : (getCurrentEpoch headState).toNat ≤ receiverEpoch.toNat := by
    rw [receiverNat, getCurrentEpoch_toNat]
    exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp headLe)
  have low : getCurrentEpoch source ≤ epoch := by
    rw [sourceEpoch, UInt64.le_iff_toNat_le]
    omega
  have high : epoch.toNat ≤ (getCurrentEpoch source).toNat + 3 := by
    rw [sourceEpoch]
    omega
  -- The seed lookahead fixes the source's activity up to the epoch.
  have fixed : epoch ≤ activityFixedEpoch source := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := epoch.toNat_lt
    have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := fixedWindow
    omega
  exact ⟨low, high, (run.activeIndices fixed fun pq => absurd pq (Nat.not_le_of_lt before)).1⟩

/-- **The near exit bound of a call from PQ, from the call's source on the parent's chain.**

Past a whole epoch, a near receiver's window omits at most `nonExitOmitted` of counted members.

That epoch is the one after the parent's, at most three epochs after the source's.

Its reference is the head's checkpoint state there, which the source runs on to.

Every slot of the epoch reads its committees in a source that agrees with that state.

The alternative is a block collision between two honest stores by the horizon. -/
theorem Execution.receiverWindowExitsNear_of_sourceOnParentChain_of_pq
    {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (pq : .pq ≤ fork)
    -- The rule reads committees with the real signature checks, which the stores must run.
    (bls : checks = .bls)
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (window : RingWindow preset)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes is longer than the minimum lookahead plus one epoch.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The anchor state holds the window of its epoch, so each checkpoint state holds its own.
    (anchorRing : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    {time : ℕ} {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    (callerTime : (e.world n).time ≤ time) {checkpoint : Checkpoint}
    {source : BeaconState preset fork} {block parent : BeaconBlock preset fork} {first : Slot}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    (parentOk : ((e.world n).state u).block block.parentRoot = .ok parent)
    (firstOk : addChecked parent.slot 1 = .ok first)
    -- The bound needs a checkpoint at most two epochs before the parent.
    (onChain : SourceOnParentChain ((e.world n).state u) checkpoint block.parentRoot parent)
    (parentCovers : HonestHeadsCover (e := e) block.parentRoot (e.world n).time (time + 1))
    -- The window's epochs fit 64 bits, which no other premise gives.
    --
    -- The call step's context does not hold it either.
    --
    -- A caller gets it from `HonestStoreEpochsBounded horizon` and `horizon.toNat + 3 < 2 ^ 64`.
    (room : checkpoint.epoch.toNat + 3 < 2 ^ 64)
    {opening churn departed fall : ℕ}
    (openings : RunCoreOpeningWithin config checks source opening)
    (churns : RunCoreChurnWithin config checks source churn)
    (departs : RunCoreDepartedWithin config checks source departed)
    (falls : RunUpdateFallWithin config checks source fall) :
    ReceiverWindowExitsNearWith (e := e) (computeEpochAtSlot preset parent.slot) source first
        (e.world n).time time (nonExitOmitted source opening churn departed fall) ∨
      HonestCollision (e := e) time := by
  subst bls
  -- The honest stores by the horizon agree on their blocks, or two of them collide.
  rcases e.blocksAgree_or_collision time with agree | collision
  swap
  · exact .inr collision
  left
  intro w receiver k head current finish receiverEpoch lowK highK upToDate headOk currentOk
    finishOk epochOk nearParent
  have same : ∀ (r : Root) left right, ((e.world n).state u).blocks[r]? = some left →
      ((e.world k).state w).blocks[r]? = some right → left = right :=
    agree u caller w receiver n k callerTime highK
  have parentLow := onChain.1
  have parentHigh := onChain.2.1
  have parentEpochNat : (computeEpochAtSlot preset parent.slot).toNat =
      parent.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- The receiver's head descends from the parent.
  have descends : ((e.world k).state w).isAncestor head ⟨block.parentRoot, .pending⟩ = .ok true :=
    parentCovers _ lowK (by omega) w receiver k head rfl upToDate headOk
  obtain ⟨-, -, -, sourceEpoch, headRead, base, boundary, baseFound, boundaryOk, sourceComputed⟩ :=
    e.headRun_of_sourceOnParentChain anchored start anchorSlot positive caller
      receiver same sourceOk parentOk onChain descends
  have forward := e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) k w receiver
  -- The source holds the window of its epoch, so its set of `c + 1`.
  have sourceRing := (e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored)
    n u caller).ringHolds_of_checkpointState window anchorRing
    (Store.checkpointState_ok_iff.mp sourceOk)
  have nextHeld : ∃ next, getAttestingSet source pq (getCurrentEpoch source + 1) = .ok next := by
    have next : (getCurrentEpoch source + 1).toNat = (getCurrentEpoch source).toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by rw [sourceEpoch]; omega)]
    exact (sourceRing pq _).mpr ⟨by omega, by omega⟩
  refine windowExitBoundWith_of_pq _ source head.root first finish pq lookahead three positive
    nextHeld (by rw [sourceEpoch]; omega) openings churns departs falls ?_
  intro epoch epochStart reference firstLe lastLe startOk referenceOk
  have firstNat := (addChecked_ok_iff.mp firstOk).2
  have finishNat := subChecked_ok_iff.mp finishOk
  simp only [UInt64.toNat_one] at firstNat finishNat
  have receiverNat : receiverEpoch.toNat = current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [Store.getCurrentStoreEpoch_eq currentOk epochOk]
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  -- The epoch starts after the parent's slot, so it is after the parent's epoch.
  have afterParent : (computeEpochAtSlot preset parent.slot).toNat < epoch.toNat := by
    rw [parentEpochNat]
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    omega
  -- The epoch ends before the receiver's slot, so it is before the receiver's epoch.
  have beforeReceiver : epoch.toNat + 1 ≤ receiverEpoch.toNat := by
    rw [receiverNat]
    apply (Nat.le_div_iff_mul_le positive).mpr
    omega
  have lowEpoch : (getCurrentEpoch source).toNat + 1 ≤ epoch.toNat := by
    rw [sourceEpoch]
    omega
  have highEpoch : epoch.toNat ≤ (getCurrentEpoch source).toNat + 3 := by
    rw [sourceEpoch]
    omega
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have inEpoch : computeEpochAtSlot preset epochStart = epoch :=
    computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive) startOk
  -- The reference is the head's ancestor at the epoch's start, processed to the start if older.
  obtain ⟨ancestor, ancestorState, ancestorOk, ancestorStateOk, read⟩ := referenceOk
  have target : ((e.world k).state w).getCheckpointBlock head.root epoch = .ok ancestor.root := by
    simp [Store.getCheckpointBlock, startOk, ancestorOk, Except.mapError, bind, Except.bind,
      pure, Except.pure]
  have ancestorFound := Store.blockState_ok_iff.mp ancestorStateOk
  obtain ⟨ancestorBlock, ancestorBlockFound, ancestorLe⟩ := Store.getAncestor_le ancestorOk
  have ancestorSlot := forward.reachable.blockState_slot_eq anchorSlot ancestorBlockFound
    ancestorFound
  have epochOf : ∀ slot : Slot, (computeEpochAtSlot preset slot).toNat =
      slot.toNat / preset.SLOTS_PER_EPOCH.toNat := fun slot => by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  obtain ⟨lookOk, atStart, reach⟩ : lookaheadState config .bls ancestorState epochStart =
      .ok reference ∧ reference.slot = epochStart ∧ (reference = ancestorState ∨
        ∃ slot, processSlots config .bls ancestorState slot = .ok reference) := by
    rcases read with ⟨notBehind, itself⟩ | ⟨behind, start', start'Ok, processed⟩
    · -- An ancestor in the epoch or later is at the start, and is the reference itself.
      rw [inEpoch, getCurrentEpoch, UInt64.lt_iff_toNat_lt, epochOf] at notBehind
      have atLeast := (Nat.le_div_iff_mul_le positive).mp (Nat.le_of_not_lt notBehind)
      have le := UInt64.le_iff_toNat_le.mp ancestorLe
      have atStart : ancestorState.slot = epochStart :=
        UInt64.toNat_inj.mp (by rw [ancestorSlot] at atLeast ⊢; omega)
      refine ⟨?_, itself ▸ atStart, .inl itself⟩
      simp [lookaheadState, atStart, itself, pure, Except.pure]
    · rw [inEpoch, startOk, Except.ok.injEq] at start'Ok
      subst start'Ok
      have slots := processSlots_slot processed
      exact ⟨by simp [lookaheadState, slots.1, processed, Except.mapError], slots.2,
        .inr ⟨_, processed⟩⟩
  have atReference : getCurrentEpoch reference = epoch := by
    rw [getCurrentEpoch, atStart, inEpoch]
  -- The source runs on to the reference, since the reference's chain reads its checkpoint.
  have checkpointLe : checkpoint.epoch ≤ epoch := by
    rw [UInt64.le_iff_toNat_le, ← sourceEpoch]
    omega
  have readSource : ((e.world k).state w).getCheckpointBlock ancestor.root checkpoint.epoch =
      .ok checkpoint.root := by
    rw [← Store.getCheckpointBlock_trans target checkpointLe]
    exact headRead
  have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
  obtain ⟨middle, middleOk, runsTo⟩ := lookahead_runsTo anchorSlot forward boundaryOk baseFound
    ancestorFound readSource reach (UInt64.le_iff_toNat_le.mpr (by
      rw [atStart, startNat, boundaryNat]
      exact Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp checkpointLe)))
  rw [sourceComputed, Except.ok.injEq] at middleOk
  subst middleOk
  -- PQ is the last fork, so the run reaches the reference.
  have last : config.nextFork fork = none := by
    cases fork <;> first | rfl | exact absurd pq (by decide)
  refine ⟨runsTo.2 (by simp [last]), atReference, lowEpoch, highEpoch, ?_⟩
  -- Each slot of the epoch reads its committees in a source that agrees with the reference.
  intro slot shuffled slotEpoch shuffledOk
  obtain ⟨kept, count⟩ := forward.committeesKept_of_slotShufflingSource_of_lookahead
    (UInt64.le_of_eq anchorSlot) window maxLookahead ring (checkpoint := ⟨epoch, ancestor.root⟩)
    target slotEpoch ancestorFound startOk lookOk shuffledOk
  exact ⟨count, fun index => kept slot index slotEpoch⟩

/-- Before PQ, a call's later windows read its source, which is on the parent's chain.

The alternative is a block collision between two honest stores by the horizon. -/
theorem Execution.sourceWindowReadsAbove_of_sourceOnParentChain
    {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor's invariant; no step of the proof reads it since the ring port.
    (_sound : Invariant anchorState)
    -- From PQ the source does not hold the sets two epochs ahead, so this holds before PQ.
    (before : fork < .pq)
    -- The members' activity needs a seed lookahead of at least three.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (fixedWindow : preset.SeedLookaheadAtLeastThree)
    {time : ℕ} {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    (callerTime : (e.world n).time ≤ time) {checkpoint : Checkpoint}
    {source : BeaconState preset fork} {parentRoot : Root} {parent : BeaconBlock preset fork}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    -- The source state's registry is within the limit.
    (within : source.RegistryWithinLimit)
    (parentOk : ((e.world n).state u).block parentRoot = .ok parent)
    (onChain : SourceOnParentChain ((e.world n).state u) checkpoint parentRoot parent)
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) time) :
    SourceWindowReadsAbove (e := e) parentRoot parent n time source ∨
      HonestCollision (e := e) time := by
  -- The honest stores by the horizon agree on their blocks, or two of them collide.
  rcases e.blocksAgree_or_collision time with agree | collision
  swap
  · exact .inr collision
  left
  intro w receiver k head state current first finish maximum lowK highK headOk descends currentOk
    firstOk finishOk stateOk read
  obtain ⟨headState, headStateFound, run, sourceEpoch, -⟩ :=
    e.headRun_of_sourceOnParentChain anchored start anchorSlot positive caller
      receiver (agree u caller w receiver n k callerTime highK) sourceOk parentOk onChain descends
  -- The head state is at or before the receiver's current slot.
  have headLe := (e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) k w
    receiver).forwardReachable.slot_le_of_blockState_of_getCurrentSlot headStateFound currentOk
  -- A window that covers a whole epoch weighs the source's total active stake.
  --
  -- The stake ceiling keeps that total within 64 bits.
  have stakeBound := ceiling u caller n checkpoint source callerTime sourceOk
  obtain ⟨total, totalOk⟩ := getTotalActiveBalance_exists_of_lt before within
    (by change _ ≤ _ at stakeBound; omega)
  refine Store.computeCommitteeWeightBetweenSlots_exists_of_read read totalOk ?_
    (by unfold Store.VoterTotalRead; exact fun pq => absurd pq (Nat.not_le_of_lt before))
  -- A shorter window reads each member in the source.
  --
  -- Each member is active in the head state at the epoch of one of the window's slots.
  intro uncovered participants windowOk v member
  obtain ⟨slot, slotLow, slotLe, active⟩ := attesting_at_slot_of_committeeWindow before
    (Store.blockState_ok_iff.mpr headStateFound) windowOk v member
  -- That epoch is at most the epoch after the parent's, at most three epochs after the source.
  --
  -- The head state is at most one epoch after it.
  --
  -- So the head state has the source's active indices there, and the source holds the member.
  have near : computeEpochAtSlot preset slot ≤ activityFixedEpoch source ∧
      (getCurrentEpoch headState).toNat ≤ (computeEpochAtSlot preset slot).toNat + 2 := by
    simp only [isFullValidatorSetCovered, bind_ok_iff, mapError_ok_iff] at uncovered
    obtain ⟨afterFirst, afterFirstOk, lastOfFirst, lastOfFirstOk, afterEnd, afterEndOk, later⟩ :=
      uncovered
    -- The window ends no later than the epoch of the slot before the epoch after its start.
    have notLater : (afterEnd / preset.SLOTS_PER_EPOCH).toNat ≤
        (lastOfFirst / preset.SLOTS_PER_EPOCH).toNat := by
      simpa [pure, Except.pure, computeEpochAtSlot, UInt64.lt_iff_toNat_lt] using later
    rw [UInt64.toNat_div, UInt64.toNat_div] at notLater
    have afterFirstNat := (addChecked_ok_iff.mp afterFirstOk).2
    have lastOfFirstNat := (subChecked_ok_iff.mp lastOfFirstOk).2
    have afterEndNat := (addChecked_ok_iff.mp afterEndOk).2
    have firstNat := (addChecked_ok_iff.mp firstOk).2
    simp only [UInt64.toNat_one] at lastOfFirstNat afterEndNat firstNat
    -- That epoch is the one after the parent's.
    have lastOfFirstEq : lastOfFirst.toNat = parent.slot.toNat + preset.SLOTS_PER_EPOCH.toNat := by
      omega
    rw [lastOfFirstEq, Nat.add_div_right _ positive] at notLater
    have slotEpoch : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
        afterEnd.toNat / preset.SLOTS_PER_EPOCH.toNat :=
      Nat.div_le_div_right (by have := UInt64.le_iff_toNat_le.mp slotLe; omega)
    have parentHigh := onChain.2.1
    have epochBound := (computeEpochAtSlot preset slot).toNat_lt
    -- The window ends at the slot before the current one, so the head is no later.
    have finishNat := subChecked_ok_iff.mp finishOk
    simp only [UInt64.toNat_one] at finishNat
    have headNat := UInt64.le_iff_toNat_le.mp headLe
    have lowNat := UInt64.le_iff_toNat_le.mp slotLow
    have headEpoch : (getCurrentEpoch headState).toNat ≤
        current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      rw [getCurrentEpoch_toNat]
      exact Nat.div_le_div_right headNat
    have slotParent : parent.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
        slot.toNat / preset.SLOTS_PER_EPOCH.toNat :=
      Nat.div_le_div_right (by omega)
    have currentLe : current.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
        afterEnd.toNat / preset.SLOTS_PER_EPOCH.toNat :=
      Nat.div_le_div_right (by omega)
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, sourceEpoch]
    simp only [computeEpochAtSlot, UInt64.toNat_div] at parentHigh epochBound ⊢
    have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := fixedWindow
    omega
  rw [(run.activeIndices near.1 fun pq => absurd pq (Nat.not_le_of_lt before)).1] at active
  have inside :=
    lt_size_of_mem_getActiveValidatorIndices (AttestingSetsInRange.of_lt before source) active
  exact ⟨_, validatorAt_ok_iff.mpr (Array.getElem?_eq_getElem inside)⟩



/-- From PQ an honest checkpoint state follows by a run from the start of the anchor's run.

It runs to the anchor, to its checkpoint block's state, then by its lookahead.

PQ is the last fork, so no upgrade interrupts the run. -/
private theorem Execution.run_of_checkpointState {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) {g : ForkedBeaconState preset}
    (pre : Run config checks g ⟨fork, anchorState⟩) (pq : .pq ≤ fork) {u : ValidatorIndex}
    (caller : u ∈ J) {n : ℕ} {checkpoint : Checkpoint} {source : BeaconState preset fork}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source) :
    Nonempty (Run config checks g ⟨fork, source⟩) := by
  have last : config.nextFork fork = none := by
    cases fork <;> first | rfl | exact absurd pq (by decide)
  obtain ⟨base, slot, baseFound, -, sourceComputed⟩ :=
    e.checkpointStates_fixedChecks anchored start caller (Store.checkpointState_ok_iff.mp sourceOk)
  have forward := e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) n u caller
  obtain ⟨toBase⟩ := forward.reachable.nonempty_run_of_blockState forward.blockStatesFromParents
    (fun next member => by simp [last] at member) baseFound
  obtain ⟨toSource⟩ := (RunsTo.ofReach (checks := checks) (reach_of_lookahead sourceComputed)).2
    (by simp [last])
  exact ⟨(pre.append toBase).append toSource⟩

/-- On mainnet four full attesting sets at the PQ cap fit 64 bits. -/
theorem windowVoterStakeFits_mainnet :
    4 * Preset.mainnet.ATTESTING_SET_LIMIT.toNat * Preset.mainnet.MAX_EFFECTIVE_BALANCE_PQ.toNat <
      2 ^ 64 := by
  decide

/-- On minimal four full attesting sets at the PQ cap fit 64 bits. -/
theorem windowVoterStakeFits_minimal :
    4 * Preset.minimal.ATTESTING_SET_LIMIT.toNat * Preset.minimal.MAX_EFFECTIVE_BALANCE_PQ.toNat <
      2 ^ 64 := by
  decide

/-- **From PQ, a call's later windows read its source.**

From PQ the weight of a window reads the source only for its voters and their total.

The committees are the receiver's own read, and the voters read in the source's sets.

The source holds the window of its epoch, so the voters read in a fresh or a stale receiver.

They are window voters of the source, so they number at most four set limits.

Their effective balances are within the PQ cap, so their total fits 64 bits.

The source need not be on the parent's chain, and no stake ceiling is assumed. -/
theorem Execution.sourceWindowReadsAbove_of_sourceOnParentChain_of_pq
    {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor state follows from genesis by a run.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (pq : .pq ≤ fork) (window : RingWindow preset) (caps : CapOrder preset)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- An epoch has at least two slots, so each epoch's successor fits 64 bits.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Four full sets at the PQ cap fit 64 bits, as on mainnet and minimal.
    (fits : 4 * preset.ATTESTING_SET_LIMIT.toNat * preset.MAX_EFFECTIVE_BALANCE_PQ.toNat <
      2 ^ 64)
    {time : ℕ} {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ} {checkpoint : Checkpoint}
    {source : BeaconState preset fork} {parentRoot : Root} {parent : BeaconBlock preset fork}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source) :
    SourceWindowReadsAbove (e := e) parentRoot parent n time source ∨
      HonestCollision (e := e) time := by
  left
  have genesisBefore : g.fork < .pq := by
    rw [genesis.phase0]
    decide
  -- The source follows from genesis: to the anchor, to its block's state, then by its lookahead.
  obtain ⟨full⟩ := e.run_of_checkpointState anchored start pre pq caller sourceOk
  have ring : RingHolds source (getCurrentEpoch source).toNat :=
    full.ringHolds window.1 window.2 (.of_lt genesisBefore _ _)
  have sets : AttestingSetsWellFormed source :=
    AttestingSetsWellFormed.of_run_of_lt lookahead full genesisBefore
  -- Each validator of the source has at most the PQ cap.
  have capped : ∀ index, balanceAt source index ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
    intro index
    unfold balanceAt
    cases found : source.validators.data[index]? with
    | none => simp
    | some validator =>
      have bound := UInt64.le_iff_toNat_le.mp
        (full.effectiveBalance_capped genesis caps validator (Array.mem_of_getElem? found))
      simpa [capMaxAt, pq] using bound
  have room : (getCurrentEpoch source).toNat + 1 < 2 ^ 64 := by
    rw [getCurrentEpoch_toNat]
    have := source.slot.toNat_lt
    have := Nat.div_le_div_left twoSlots (by omega : 0 < 2) (a := source.slot.toNat)
    omega
  intro w receiver k head state current first finish maximum lowK highK headOk descends currentOk
    firstOk finishOk stateOk read
  refine Store.computeCommitteeWeightBetweenSlots_exists_of_read_with read
    (fun before => absurd pq (Nat.not_le_of_lt before))
    (fun before => absurd pq (Nat.not_le_of_lt before)) ?_
  intro _ _ participants _
  obtain ⟨voters, votersOk⟩ := getForkChoiceIndices_exists_of_ring pq ring room currentOk
  -- The counted members are window voters of the source.
  have inWindow : ∀ v ∈ participants.toList.filter (voters.contains ·), v ∈ windowVoters source :=
    fun v member => mem_windowVoters_of_getForkChoiceIndices pq votersOk
      (List.elem_iff.mp (List.mem_filter.mp member).2)
  -- A window voter is a member of the source's set of `c` or `c + 1`, so in the registry.
  have nextNat : (getCurrentEpoch source + 1).toNat = (getCurrentEpoch source).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt room]
  have inside : ∀ v ∈ windowVoters source, v.toNat < source.validators.data.size := by
    intro v member
    rcases Finset.mem_union.mp member with now | later
    · obtain ⟨set, setOk⟩ := (ring pq (getCurrentEpoch source)).mpr ⟨by omega, by omega⟩
      have listed := List.mem_toFinset.mp now
      simp only [getActiveValidatorIndices, pq, ↓reduceDIte, setOk] at listed
      exact sets.inRange pq _ set setOk v listed
    · obtain ⟨set, setOk⟩ := (ring pq (getCurrentEpoch source + 1)).mpr ⟨by omega, by omega⟩
      have listed := List.mem_toFinset.mp later
      simp only [getActiveValidatorIndices, pq, ↓reduceDIte, setOk] at listed
      exact sets.inRange pq _ set setOk v listed
  -- The window voters number at most four set limits, each at most the PQ cap.
  have small : stake (fun v => balanceAt source v.toNat) (windowVoters source) < 2 ^ 64 := by
    have count : (windowVoters source).card ≤ 4 * preset.ATTESTING_SET_LIMIT.toNat := by
      simp only [windowVoters, sourceVoters]
      refine (Finset.card_union_le _ _).trans ?_
      have := (List.toFinset_card_le
        (getActiveValidatorIndices source (getCurrentEpoch source))).trans
        (length_getActiveValidatorIndices_le pq source _)
      have := (List.toFinset_card_le
        (getActiveValidatorIndices source (getCurrentEpoch source + 1))).trans
        (length_getActiveValidatorIndices_le pq source _)
      omega
    have sum : stake (fun v => balanceAt source v.toNat) (windowVoters source) ≤
        (windowVoters source).card * preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
      unfold stake
      exact (Finset.sum_le_sum fun v _ => capped v.toNat).trans_eq
        (Finset.sum_const_nat fun _ _ => rfl)
    have := Nat.mul_le_mul_right preset.MAX_EFFECTIVE_BALANCE_PQ.toNat count
    omega
  have bounded : stake (fun v => balanceAt source v.toNat)
      (participants.toList.filter (voters.contains ·)).toFinset < 2 ^ 64 :=
    lt_of_le_of_lt (stake_mono fun v member => inWindow v (List.mem_toFinset.mp member)) small
  let value := max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    (stake (fun v => balanceAt source v.toNat)
      (participants.toList.filter (voters.contains ·)).toFinset)
  have valueFits : value < 2 ^ 64 := max_lt preset.EFFECTIVE_BALANCE_INCREMENT.toNat_lt bounded
  exact ⟨voters, value.toUInt64, votersOk, getTotalBalance_ok_iff_stake.mpr
    ⟨fun v member => inside v (inWindow v member), bounded, UInt64.toNat_ofNat_of_lt' valueFits⟩⟩

/-- On mainnet a full core and a full orbit at the PQ cap weigh at most `2 * 10 ^ 17`. -/
theorem setStakeFits_mainnet :
    (Config.mainnet.CORE_SIZE.toNat + Config.mainnet.ORBIT_SIZE.toNat) *
      Preset.mainnet.MAX_EFFECTIVE_BALANCE_PQ.toNat ≤ 2 * 10 ^ 17 := by
  decide

/-- **From PQ the FC chain's stake ceiling holds on every honest checkpoint state.**

The active validators of the state's epoch are its attesting set's core and orbit.

Every state reached from genesis keeps them within `CORE_SIZE` and `ORBIT_SIZE`.

That is `Run.attestingSetsSized`, and each validator stays within `MAX_EFFECTIVE_BALANCE_PQ`.

On mainnet that is about `6.7 * 10 ^ 16`, below the cap of `2 * 10 ^ 17` (`setStakeFits_mainnet`).
-/
theorem Execution.checkpointStakeCeiling_of_pq {anchor : Store preset fork}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor state follows from genesis by a run.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    (pq : .pq ≤ fork) (caps : CapOrder preset) {cap : ℕ}
    -- A full core and a full orbit at the PQ cap fit the cap, as on mainnet.
    (fits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_PQ.toNat ≤ cap) (time : ℕ) :
    CheckpointStakeCeiling (e := e) cap time := by
  have genesisBefore : g.fork < .pq := by
    rw [genesis.phase0]
    decide
  intro w receiver k checkpoint state _ stateOk
  obtain ⟨full⟩ := e.run_of_checkpointState anchored start pre pq receiver stateOk
  have sized := full.attestingSetsSized_of_lt genesisBefore
  -- Each validator of the state has at most the PQ cap.
  have capped : ∀ index, balanceAt state index ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
    intro index
    unfold balanceAt
    cases found : state.validators.data[index]? with
    | none => simp
    | some validator =>
      have bound := UInt64.le_iff_toNat_le.mp
        (full.effectiveBalance_capped genesis caps validator (Array.mem_of_getElem? found))
      simpa [capMaxAt, pq] using bound
  unfold ActiveStakeAtMost
  -- The active validators are the set's members, at most a full core and a full orbit.
  have count : (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset.card ≤
      config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat := by
    refine (List.toFinset_card_le _).trans ?_
    unfold getActiveValidatorIndices
    simp only [pq, ↓reduceDIte]
    split
    · rename_i attestingSet read
      obtain ⟨core, orbit⟩ := sized pq _ attestingSet read
      rw [AttestingSet.members, (List.mergeSort_perm _ _).length_eq, List.length_append,
        Array.length_toList, Array.length_toList]
      omega
    · simp
  have sum : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset.card *
        preset.MAX_EFFECTIVE_BALANCE_PQ.toNat :=
    (Finset.sum_le_sum fun v _ => capped v.toNat).trans_eq (Finset.sum_const_nat fun _ _ => rfl)
  exact sum.trans ((Nat.mul_le_mul_right _ count).trans fits)

end EthLib.Consensus.Models.Network
