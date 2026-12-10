module

public import EthLib.Consensus.Proofs.Transition.Totality.PqDepositQueue
public import EthLib.Consensus.Proofs.Transition.AttesterRecords
import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
import EthLib.Consensus.Proofs.Transition.PqSeatWrites
import Batteries.Data.UInt
import EthLib.Base.Proofs.FilterM
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Proofs: the PQ registry updates of an epoch succeed under bounds

From PQ the registry updates prune the attester records, run the Electra pass with activation
epoch 0, give the seats to the top seat candidates, and exit the unseated entrants.

Each newcomer books its seat balance in the consolidation churn, which moves its cursor. The
seat steps keep the attesting set of the current epoch, so every booking reads the same churn.

The step succeeds under the bounds of the Electra pass, records that follow activation, matched
balances below `2^63`, and a headroom of that cursor over the effective balances and the balances.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- The marked sum reads only the effective balances. -/
private theorem sumMarked_congr_effective {a b : Array Validator}
    (same : a.map (·.effectiveBalance) = b.map (·.effectiveBalance)) (marks : Array Bool) :
    sumMarked a marks = sumMarked b marks := by
  have size : a.size = b.size := by simpa using congrArg Array.size same
  have read : ∀ j : Nat, (a[j]?).map (fun v : Validator => v.effectiveBalance.toNat) =
      (b[j]?).map (fun v : Validator => v.effectiveBalance.toNat) := by
    intro j
    have := congrArg (·[j]?) same
    simp only [Array.getElem?_map] at this
    have := congrArg (Option.map UInt64.toNat) this
    simpa [Option.map_map, Function.comp_def] using this
  rw [sumMarked_eq_sum, sumMarked_eq_sum, size]
  simp only [read]

/-- From PQ, the churn of consolidations reads the attesting set and the effective balances. -/
private theorem consolidationChurn_of_attesting {config : Config} {s t : BeaconState preset fork}
    (pq : .pq ≤ fork) (slot : t.slot = s.slot)
    (effective : t.validators.data.map (·.effectiveBalance) =
      s.validators.data.map (·.effectiveBalance))
    (attesting : ∀ i, isAttestingValidator t pq i (getCurrentEpoch s) =
      isAttestingValidator s pq i (getCurrentEpoch s))
    {churn : Gwei} (churnOk : getConsolidationChurnLimit config s = .ok churn) :
    getConsolidationChurnLimit config t = .ok churn := by
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  have size : t.validators.data.size = s.validators.data.size := by
    simpa using congrArg Array.size effective
  have total : ∀ T, getTotalActiveBalance s = .ok T → getTotalActiveBalance t = .ok T := by
    intro T ok
    have read := getTotalActiveBalance_ok ok
    have members : ∀ i, i ∈ getActiveValidatorIndices t (getCurrentEpoch t) ↔
        i ∈ getActiveValidatorIndices s (getCurrentEpoch s) := by
      intro i
      rw [mem_getActiveValidatorIndices_pq pq, mem_getActiveValidatorIndices_pq pq, epoch,
        attesting]
    rw [← getTotalBalance_congr members] at read
    obtain ⟨inside, fits, rfl⟩ := getTotalBalance_ok_iff.mp read
    have marks := sumMarked_congr_effective effective
      (markIndices s.validators.data.size (getActiveValidatorIndices t (getCurrentEpoch t)))
    unfold getTotalActiveBalance
    simp only [getActiveValidatorIndicesChecked, pq, ↓reduceIte, bind, Except.bind]
    refine getTotalBalance_ok_iff.mpr ⟨fun i m => size ▸ inside i m, ?_, ?_⟩
    · rw [size, marks]; exact fits
    · rw [size, marks]
  unfold getConsolidationChurnLimit at churnOk ⊢
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  simp only [gloas, ↓reduceIte, bind, Except.bind] at churnOk ⊢
  split at churnOk
  · cases churnOk
  rename_i T ok
  rw [total T ok]
  exact churnOk

/-- A write to the first record of a validator that keeps the validator of each record changes
only that validator's first record. -/
private theorem find?_modify_first {f : AttesterRecord → AttesterRecord}
    (keep : ∀ r, (f r).validatorIndex = r.validatorIndex) {replaced : ValidatorIndex} :
    ∀ {l : List AttesterRecord} {k : Nat},
      l.findIdx? (·.validatorIndex == replaced) = some k → ∀ i : ValidatorIndex,
      (l.modify k f).find? (·.validatorIndex == i) =
        if i = replaced then (l.find? (·.validatorIndex == i)).map f
        else l.find? (·.validatorIndex == i)
  | [], _, h, _ => by simp at h
  | x :: xs, k, h, i => by
    rw [List.findIdx?_cons] at h
    by_cases hx : x.validatorIndex = replaced
    · simp only [hx, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      rw [List.modify_zero_cons]
      by_cases hi : i = replaced
      · subst hi
        simp [keep, hx]
      · have : x.validatorIndex ≠ i := hx ▸ Ne.symm hi
        simp [keep, this, hi]
    · simp only [hx, beq_iff_eq, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨k', h', rfl⟩ := h
      rw [List.modify_succ_cons]
      by_cases hxi : x.validatorIndex = i
      · have : i ≠ replaced := hxi ▸ hx
        simp [hxi, this]
      · have hb : (x.validatorIndex == i) = false := by simpa using hxi
        simp only [List.find?_cons, hb, find?_modify_first keep h' i]

/-- A validator changed at most in its activation epoch, from `FAR_FUTURE_EPOCH` to an epoch after
`epoch`, is active at `epoch` exactly when it was. -/
private theorem isActiveValidator_booked {v w : Validator} {epoch : Epoch}
    (rest : { w with activationEpoch := v.activationEpoch } = v)
    (change : w.activationEpoch = v.activationEpoch ∨
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ epoch < w.activationEpoch) :
    isActiveValidator w epoch = isActiveValidator v epoch := by
  have exit : w.exitEpoch = v.exitEpoch := by rw [← rest]
  rcases change with same | ⟨far, later⟩
  · simp only [isActiveValidator, same, exit]
  · have notW : ¬w.activationEpoch ≤ epoch := UInt64.not_le.mpr later
    have notV : ¬v.activationEpoch ≤ epoch := by
      rw [far]
      intro le
      have := UInt64.le_iff_toNat_le.mp le
      have := UInt64.lt_iff_toNat_lt.mp later
      have := w.activationEpoch.toNat_lt
      simp [FAR_FUTURE_EPOCH] at *
      omega
    simp [isActiveValidator, notW, notV]

/-- From PQ, joining the attesting set keeps who attests at the current epoch. -/
private theorem attesting_moveToAttestingSet {config : Config} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {balance : Gwei} {e : Epoch}
    (computed : moveToAttestingSet config s pq index balance = .ok (t, e)) (i : ValidatorIndex) :
    isAttestingValidator t pq i (getCurrentEpoch s) =
      isAttestingValidator s pq i (getCurrentEpoch s) := by
  obtain ⟨bound, -, size, each⟩ := moveToAttestingSet_activation computed
  have records := (moveToAttestingSet_writes computed).2
  have later : getCurrentEpoch s < e := UInt64.lt_iff_toNat_lt.mpr (by omega)
  unfold isAttestingValidator getAttesterRecord?
  rw [records, Array.find?_push]
  cases read : s.validators.data[i.toNat]? with
  | none =>
    have : t.validators.data[i.toNat]? = none := by
      rw [Array.getElem?_eq_none_iff] at read ⊢
      omega
    rw [this]
    cases (Array.find? _ _).or _ <;> cases Array.find? _ _ <;> rfl
  | some v =>
    obtain ⟨w, found, rest, change⟩ := each i.toNat v read
    rw [found]
    have active := isActiveValidator_booked (epoch := getCurrentEpoch s) rest
      (change.imp_right fun ⟨far, booked⟩ => ⟨far, booked ▸ later⟩)
    cases old : Array.find? (fun r => r.validatorIndex == i) (s.attesterRecords pq).data with
    | some r => simp only [Option.some_or, active]
    | none =>
      have notLe : ¬e ≤ getCurrentEpoch s := UInt64.not_le.mpr later
      cases hb : index == i
      · simp
      · simp [notLe]

/-- A seat step keeps the slot, the balances, and each validator up to its activation epoch. -/
private structure SeatStep (s t : BeaconState preset fork) : Prop where
  slot : t.slot = s.slot
  balances : t.balances = s.balances
  size : t.validators.data.size = s.validators.data.size
  same : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ { w with activationEpoch := v.activationEpoch } = v

private theorem SeatStep.refl (s : BeaconState preset fork) : SeatStep s s :=
  ⟨rfl, rfl, rfl, fun _ v read => ⟨v, read, rfl⟩⟩

private theorem SeatStep.trans {s m t : BeaconState preset fork} (one : SeatStep s m)
    (two : SeatStep m t) : SeatStep s t := by
  refine ⟨two.slot.trans one.slot, two.balances.trans one.balances, two.size.trans one.size,
    fun i v read => ?_⟩
  obtain ⟨w, mid, wv⟩ := one.same i v read
  obtain ⟨u, last, uw⟩ := two.same i w mid
  refine ⟨u, last, ?_⟩
  rw [← wv]
  cases u; cases w; simp_all

private theorem SeatStep.of_records (s : BeaconState preset fork) (records) :
    SeatStep s { s with attesterRecords := records } :=
  ⟨rfl, rfl, rfl, fun _ v read => ⟨v, read, rfl⟩⟩

/-- A seat step keeps the effective balances. -/
private theorem SeatStep.effective {s t : BeaconState preset fork} (step : SeatStep s t) :
    t.validators.data.map (·.effectiveBalance) = s.validators.data.map (·.effectiveBalance) := by
  apply Array.ext (by simp only [Array.size_map]; exact step.size)
  intro j inT inS
  simp only [Array.size_map] at inT inS
  obtain ⟨w, read, wv⟩ := step.same j _ (Array.getElem?_eq_getElem inS)
  rw [Array.getElem?_eq_getElem inT, Option.some.injEq] at read
  rw [Array.getElem_map, Array.getElem_map, read]
  conv => rhs; rw [← wv]

/-- A seat step keeps the seat balance of every validator. -/
private theorem SeatStep.seat {s t : BeaconState preset fork} (step : SeatStep s t)
    (j : ValidatorIndex) : getSeatEffectiveBalance t j = getSeatEffectiveBalance s j := by
  unfold getSeatEffectiveBalance getValidator getBalance
  rw [step.balances]
  cases read : s.validators.data[j.toNat]? with
  | none =>
    have : t.validators.data[j.toNat]? = none := by
      rw [Array.getElem?_eq_none_iff] at read ⊢
      rw [step.size]; exact read
    simp [this]
  | some v =>
    obtain ⟨w, found, wv⟩ := step.same _ v read
    rw [found, ← wv]
    rfl

/-- Joining the attesting set is a seat step. -/
private theorem seatStep_moveToAttestingSet {config : Config} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {balance : Gwei} {e : Epoch}
    (computed : moveToAttestingSet config s pq index balance = .ok (t, e)) : SeatStep s t := by
  obtain ⟨-, slot, size, each⟩ := moveToAttestingSet_activation computed
  refine ⟨slot, ?_, size, fun i v read => let ⟨w, r, wv, _⟩ := each i v read; ⟨w, r, wv⟩⟩
  unfold moveToAttestingSet at computed
  obtain ⟨⟨mid, _⟩, booked, run⟩ := bind_ok_iff.mp computed
  have first := (computeConsolidationEpochAndUpdateChurn_earliest booked).2.2
  dsimp only at run
  obtain ⟨_, _, run⟩ := bind_ok_iff.mp run
  split at run
  · obtain ⟨_, set, run⟩ := bind_ok_iff.mp run
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, _⟩ := run
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact first
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, _⟩ := run
    exact first

/-- Joining the attesting set leaves the first record of every other validator. -/
private theorem record_moveToAttestingSet {config : Config} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {balance : Gwei} {e : Epoch}
    (computed : moveToAttestingSet config s pq index balance = .ok (t, e)) {j : ValidatorIndex}
    (other : j ≠ index) : getAttesterRecord? t pq j = getAttesterRecord? s pq j := by
  unfold getAttesterRecord?
  rw [(moveToAttestingSet_writes computed).2, Array.find?_push]
  have : (index == j) = false := by simpa using Ne.symm other
  cases Array.find? _ _ <;> simp [this]

/-- A replacement of an attesting validator by one with no record books like a seat, and keeps
who attests at the current epoch: the replaced validator attests until the booked epoch. -/
private theorem replaceAttestingValidator_step {config : Config} {s : BeaconState preset fork}
    (pq : .pq ≤ fork) {electra : .pectra ≤ fork} {replaced index : ValidatorIndex}
    {first churn amount : UInt64} {remaining : Nat}
    (attesting : isAttestingValidator s pq replaced (getCurrentEpoch s) = true)
    (fresh : getAttesterRecord? s pq index = none)
    (start : computeActivationExitEpoch preset (getCurrentEpoch s) = .ok first)
    (churnOk : getConsolidationChurnLimit config s = .ok churn)
    (inside : index.toNat < s.validators.data.size) (positive : 0 < churn.toNat)
    (room : (max (s.earliestConsolidationEpoch electra) first).toNat +
      amount.toNat / churn.toNat + 1 + remaining < 2 ^ 64)
    (balanceRoom : amount.toNat + churn.toNat ≤ 2 ^ 64) :
    ∃ t, replaceAttestingValidator config s pq replaced index amount = .ok t ∧
      (max (t.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64 ∧
      SeatStep s t ∧ (∀ i, isAttestingValidator t pq i (getCurrentEpoch s) =
        isAttestingValidator s pq i (getCurrentEpoch s)) ∧
      ∀ j, j ≠ index → j ≠ replaced → getAttesterRecord? t pq j = getAttesterRecord? s pq j := by
  obtain ⟨moved, e, movedOk, booked, later, fits⟩ :=
    PqDeposits.moveToAttestingSet_total pq (electra := electra) start churnOk inside positive
      room balanceRoom
  have att1 := attesting_moveToAttestingSet movedOk
  have step1 := seatStep_moveToAttestingSet movedOk
  have records := (moveToAttestingSet_writes movedOk).2
  have bound := (moveToAttestingSet_activation movedOk).1
  have epoch : getCurrentEpoch moved = getCurrentEpoch s := by
    simp only [getCurrentEpoch, step1.slot]
  have after : getCurrentEpoch s < e := UInt64.lt_iff_toNat_lt.mpr (by omega)
  -- The entering validator's first record is the new one.
  have entering : getAttesterRecord? moved pq index = some ⟨index, e, FAR_FUTURE_EPOCH⟩ := by
    unfold getAttesterRecord? at fresh ⊢
    rw [records, Array.find?_push, fresh]
    simp
  -- The replaced validator attests, so it has a first record.
  have still : isAttestingValidator moved pq replaced (getCurrentEpoch s) = true := by
    rw [att1]; exact attesting
  obtain ⟨r, v, found, read, active, low, high⟩ :=
    (isAttestingValidator_eq_true_iff pq).mp still
  have exists_ : ((moved.attesterRecords pq).data.findIdx?
      (·.validatorIndex == replaced)).isSome := by
    rw [Array.findIdx?_isSome, Array.any_eq_true]
    unfold getAttesterRecord? at found
    obtain ⟨i, bound', eq⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some found)
    exact ⟨i, bound', by
      rw [eq]; exact Array.find?_some (p := fun x : AttesterRecord => x.validatorIndex == replaced)
        found⟩
  obtain ⟨position, located⟩ := Option.isSome_iff_exists.mp exists_
  unfold replaceAttestingValidator
  simp only [movedOk, entering, located, bind, Except.bind, pure, Except.pure]
  have listed : List.findIdx? (·.validatorIndex == replaced)
      (moved.attesterRecords pq).data.toList = some position := by
    rw [← List.findIdx?_toArray, Array.toArray_toList]; exact located
  refine ⟨_, rfl, ?_, step1.trans (SeatStep.of_records moved _), fun i => ?_,
    fun j other notR => ?_⟩
  · change (max (moved.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64
    rw [booked, UInt64.toNat_max, Nat.max_eq_left (UInt64.le_iff_toNat_le.mp later)]
    exact fits
  · rw [← att1 i]
    have modified := find?_modify_first
      (f := fun record : AttesterRecord =>
        { record with attesterExitEpoch := e }) (fun _ => rfl) listed i
    unfold isAttestingValidator getAttesterRecord?
    simp only
    rw [← Array.find?_toList, Array.toList_modify, modified, Array.find?_toList]
    by_cases same : i = replaced
    · subst same
      unfold getAttesterRecord? at found
      simp only [↓reduceIte, found, Option.map_some, read]
      simp [active, low, high, after]
    · simp only [same, ↓reduceIte]
  · have modified := find?_modify_first
      (f := fun record : AttesterRecord =>
        { record with attesterExitEpoch := e }) (fun _ => rfl) listed j
    rw [← record_moveToAttestingSet movedOk other]
    unfold getAttesterRecord?
    simp only
    rw [← Array.find?_toList, Array.toList_modify, modified, Array.find?_toList]
    simp only [notR, ↓reduceIte]

/-- The seats that a list of newcomers takes, one after another. -/
private abbrev seatMoves (config : Config) (pq : .pq ≤ fork) (L : List ValidatorIndex)
    (s : BeaconState preset fork) : Except AccessorError (BeaconState preset fork) :=
  L.foldlM (init := s) fun state index => do
    let seatBalance ← getSeatEffectiveBalance state index
    return (← moveToAttestingSet config state pq index seatBalance).1

/-- Newcomers with no record take free seats, each booking its seat balance, with room left. -/
private theorem seatMoves_total {config : Config} {u : BeaconState preset fork} (pq : .pq ≤ fork)
    {electra : .pectra ≤ fork} {first churn : UInt64}
    (start : computeActivationExitEpoch preset (getCurrentEpoch u) = .ok first)
    (churnOk : getConsolidationChurnLimit config u = .ok churn) (positive : 0 < churn.toNat)
    (seat : ValidatorIndex → Gwei)
    (seatOk : ∀ i : ValidatorIndex, i.toNat < u.validators.data.size →
      getSeatEffectiveBalance u i = .ok (seat i))
    (rooms : ∀ i : ValidatorIndex, i.toNat < u.validators.data.size →
      (seat i).toNat + churn.toNat ≤ 2 ^ 64) :
    ∀ (L : List ValidatorIndex) (s : BeaconState preset fork) (R : Nat), SeatStep u s →
      (∀ i, isAttestingValidator s pq i (getCurrentEpoch u) =
        isAttestingValidator u pq i (getCurrentEpoch u)) →
      L.Nodup → (∀ i ∈ L, i.toNat < u.validators.data.size ∧ getAttesterRecord? s pq i = none) →
      (max (s.earliestConsolidationEpoch electra) first).toNat +
        (L.map fun i => (seat i).toNat / churn.toNat + 1).sum + R < 2 ^ 64 →
      ∃ t, seatMoves config pq L s = .ok t ∧ SeatStep u t ∧
        (∀ i, isAttestingValidator t pq i (getCurrentEpoch u) =
          isAttestingValidator u pq i (getCurrentEpoch u)) ∧
        (∀ j, j ∉ L → getAttesterRecord? t pq j = getAttesterRecord? s pq j) ∧
        (max (t.earliestConsolidationEpoch electra) first).toNat + R < 2 ^ 64
  | [], s, R, step, att, _, _, room => ⟨s, rfl, step, att, fun _ _ => rfl, by simpa using room⟩
  | i :: L, s, R, step, att, nodup, fresh, room => by
    obtain ⟨inside, -⟩ := fresh i List.mem_cons_self
    have epoch : getCurrentEpoch s = getCurrentEpoch u := by
      simp only [getCurrentEpoch, step.slot]
    have churnS : getConsolidationChurnLimit config s = .ok churn :=
      consolidationChurn_of_attesting pq step.slot step.effective (epoch ▸ att) churnOk
    have seatS : getSeatEffectiveBalance s i = .ok (seat i) := by
      rw [step.seat]; exact seatOk i inside
    simp only [List.map_cons, List.sum_cons] at room
    obtain ⟨moved, e, movedOk, booked, later, fits⟩ :=
      PqDeposits.moveToAttestingSet_total pq (electra := electra) (remaining :=
        (L.map fun i => (seat i).toNat / churn.toNat + 1).sum + R) (epoch ▸ start) churnS
        (step.size ▸ inside) positive (by omega) (rooms i inside)
    have stepM := step.trans (seatStep_moveToAttestingSet movedOk)
    have attM : ∀ j, isAttestingValidator moved pq j (getCurrentEpoch u) =
        isAttestingValidator u pq j (getCurrentEpoch u) := fun j => by
      rw [← att j, ← epoch]; exact attesting_moveToAttestingSet movedOk j
    have nodup' := List.nodup_cons.mp nodup
    have freshM : ∀ j ∈ L, j.toNat < u.validators.data.size ∧
        getAttesterRecord? moved pq j = none := fun j member => by
      obtain ⟨inJ, noneJ⟩ := fresh j (List.mem_cons_of_mem _ member)
      refine ⟨inJ, ?_⟩
      rw [record_moveToAttestingSet movedOk (fun same => nodup'.1 (same ▸ member))]
      exact noneJ
    obtain ⟨t, rest, stepT, attT, recT, roomT⟩ := seatMoves_total pq start churnOk positive seat
      seatOk rooms L moved R stepM attM nodup'.2 freshM
      (by rw [booked, UInt64.toNat_max, Nat.max_eq_left (UInt64.le_iff_toNat_le.mp later)]
          omega)
    refine ⟨t, ?_, stepT, attT, fun j out => ?_, roomT⟩
    · simp only [seatMoves, List.foldlM_cons, seatS, movedOk, bind, Except.bind, pure,
        Except.pure]
      exact rest
    · have notL : j ∉ L := fun m => out (List.mem_cons_of_mem _ m)
      have other : j ≠ i := fun same => out (same ▸ List.mem_cons_self)
      rw [recT j notL, record_moveToAttestingSet movedOk other]

/-- The replacements that a list of newcomers makes, each in place of its displaced holder. -/
private abbrev seatReplaces (config : Config) (pq : .pq ≤ fork)
    (L : List (ValidatorIndex × ValidatorIndex)) (s : BeaconState preset fork) :
    Except AccessorError (BeaconState preset fork) :=
  L.foldlM (init := s) fun state (index, replaced) => do
    let seatBalance ← getSeatEffectiveBalance state index
    replaceAttestingValidator config state pq replaced index seatBalance

/-- Newcomers with no record replace attesting holders, each booking its seat balance, with room
left. -/
private theorem seatReplaces_total {config : Config} {u : BeaconState preset fork} (pq : .pq ≤ fork)
    {electra : .pectra ≤ fork} {first churn : UInt64}
    (start : computeActivationExitEpoch preset (getCurrentEpoch u) = .ok first)
    (churnOk : getConsolidationChurnLimit config u = .ok churn) (positive : 0 < churn.toNat)
    (seat : ValidatorIndex → Gwei)
    (seatOk : ∀ i : ValidatorIndex, i.toNat < u.validators.data.size →
      getSeatEffectiveBalance u i = .ok (seat i))
    (rooms : ∀ i : ValidatorIndex, i.toNat < u.validators.data.size →
      (seat i).toNat + churn.toNat ≤ 2 ^ 64) :
    ∀ (L : List (ValidatorIndex × ValidatorIndex)) (s : BeaconState preset fork) (R : Nat),
      SeatStep u s →
      (∀ i, isAttestingValidator s pq i (getCurrentEpoch u) =
        isAttestingValidator u pq i (getCurrentEpoch u)) →
      (L.map Prod.fst).Nodup → (∀ p ∈ L, ∀ q ∈ L, q.1 ≠ p.2) →
      (∀ p ∈ L, p.1.toNat < u.validators.data.size ∧ getAttesterRecord? s pq p.1 = none ∧
        isAttestingValidator u pq p.2 (getCurrentEpoch u) = true) →
      (max (s.earliestConsolidationEpoch electra) first).toNat +
        (L.map fun p => (seat p.1).toNat / churn.toNat + 1).sum + R < 2 ^ 64 →
      ∃ t, seatReplaces config pq L s = .ok t ∧ SeatStep u t ∧
        (max (t.earliestConsolidationEpoch electra) first).toNat + R < 2 ^ 64
  | [], s, R, step, _, _, _, _, room => ⟨s, rfl, step, by simpa using room⟩
  | (i, d) :: L, s, R, step, att, nodup, apart, fresh, room => by
    obtain ⟨inside, noRecord, attD⟩ := fresh (i, d) List.mem_cons_self
    have epoch : getCurrentEpoch s = getCurrentEpoch u := by
      simp only [getCurrentEpoch, step.slot]
    have churnS : getConsolidationChurnLimit config s = .ok churn :=
      consolidationChurn_of_attesting pq step.slot step.effective (epoch ▸ att) churnOk
    have seatS : getSeatEffectiveBalance s i = .ok (seat i) := by
      rw [step.seat]; exact seatOk i inside
    simp only [List.map_cons, List.sum_cons] at room
    obtain ⟨t1, replacedOk, roomT1, step1, att1, rec1⟩ :=
      replaceAttestingValidator_step pq (electra := electra) (remaining :=
        (L.map fun p => (seat p.1).toNat / churn.toNat + 1).sum + R)
        (by rw [epoch, att d]; exact attD) noRecord (epoch ▸ start) churnS
        (step.size ▸ inside) positive (by omega) (rooms i inside)
    have stepT := step.trans step1
    have attT : ∀ j, isAttestingValidator t1 pq j (getCurrentEpoch u) =
        isAttestingValidator u pq j (getCurrentEpoch u) := fun j => by
      rw [← att j, ← epoch]; exact att1 j
    have nodup' := List.nodup_cons.mp (by simpa using nodup : (i :: L.map Prod.fst).Nodup)
    obtain ⟨t, rest, stepF, roomF⟩ := seatReplaces_total pq (electra := electra) start churnOk
      positive seat seatOk
      rooms L t1 R stepT attT nodup'.2
      (fun p mp q mq => apart p (List.mem_cons_of_mem _ mp) q (List.mem_cons_of_mem _ mq))
      (fun p member => by
        obtain ⟨inP, noneP, attP⟩ := fresh p (List.mem_cons_of_mem _ member)
        refine ⟨inP, ?_, attP⟩
        have other : p.1 ≠ i := fun same =>
          nodup'.1 (same ▸ List.mem_map_of_mem (f := Prod.fst) member)
        have notD : p.1 ≠ d := apart (i, d) List.mem_cons_self p (List.mem_cons_of_mem _ member)
        rw [rec1 p.1 other notD]
        exact noneP)
      (by omega)
    refine ⟨t, ?_, stepF, roomF⟩
    simp only [seatReplaces, List.foldlM_cons, seatS, replacedOk, bind, Except.bind]
    exact rest

/-- Each item that a successful `filterMapM` keeps is the image of an item of its list. -/
private theorem mem_of_filterMapM_ok' {α β ε : Type} {f : α → Except ε (Option β)} :
    ∀ {l : List α} {out : List β}, l.filterMapM f = .ok out →
      ∀ y ∈ out, ∃ x ∈ l, f x = .ok (some y)
  | [], out, ok => by
    simp only [List.filterMapM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    simp
  | x :: l, out, ok => by
    rw [List.filterMapM_cons, bind_ok_iff] at ok
    obtain ⟨image, first, ok⟩ := ok
    intro y member
    cases image with
    | none =>
      obtain ⟨x', m, fx⟩ := mem_of_filterMapM_ok' ok y member
      exact ⟨x', List.mem_cons_of_mem _ m, fx⟩
    | some z =>
      simp only at ok
      obtain ⟨tail, tailOk, done⟩ := bind_ok_iff.mp ok
      simp only [pure, Except.pure, Except.ok.injEq] at done
      subst done
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨x, List.mem_cons_self, first⟩
      · obtain ⟨x', m, fx⟩ := mem_of_filterMapM_ok' tailOk y member
        exact ⟨x', List.mem_cons_of_mem _ m, fx⟩

/-- The first items of a zip are a sublist of the first list. -/
private theorem map_fst_zip_sublist {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β), ((l₁.zip l₂).map Prod.fst).Sublist l₁
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, _ :: bs => by
    simpa using (map_fst_zip_sublist as bs).cons_cons a

/-- The newcomers of the seat updates: the top candidates that hold no seat. -/
private abbrev newcomers (config : Config) (u : BeaconState preset fork) (pq : .pq ≤ fork) :
    List ValidatorIndex :=
  (getTopSeatCandidates config u pq).filter (!(getSeatHolders u pq).contains ·)

/-- The newcomers of a registry with 64-bit positions are distinct and inside the registry. -/
private theorem newcomers_nodup {config : Config} {u : BeaconState preset fork} {pq : .pq ≤ fork}
    (indexable : u.validators.data.size ≤ 2 ^ 64) :
    (newcomers config u pq).Nodup ∧
      ∀ n ∈ newcomers config u pq, n.toNat < u.validators.data.size := by
  unfold newcomers getTopSeatCandidates
  dsimp only
  refine ⟨List.Nodup.filter _ (List.Nodup.sublist (List.take_sublist _ _) ?_), fun n member => ?_⟩
  · refine (List.mergeSort_perm _ _).nodup_iff.mpr (List.Nodup.filter _ ?_)
    refine List.Nodup.map_on (fun i hi j hj same => ?_) List.nodup_range
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    have := congrArg UInt64.toNat same
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at this
    exact this
  · have := List.mem_of_mem_take (List.mem_filter.mp member).1
    rw [List.mem_mergeSort, List.mem_filter, List.mem_map] at this
    obtain ⟨⟨i, hi, rfl⟩, -⟩ := this
    have hi' := List.mem_range.mp hi
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    exact hi'

/-- When the records follow activation, a newcomer has no record. -/
private theorem newcomers_fresh {config : Config} {u : BeaconState preset fork} {pq : .pq ≤ fork}
    (held : RecordsFollowActivation u pq) (live : getCurrentEpoch u < FAR_FUTURE_EPOCH)
    {n : ValidatorIndex} (member : n ∈ newcomers config u pq) :
    getAttesterRecord? u pq n = none := by
  cases found : getAttesterRecord? u pq n with
  | none => rfl
  | some r =>
    exfalso
    have inIdx := mem_getAttesterIndices_of_getAttesterRecord? found
    rw [List.mem_filter] at member
    obtain ⟨top, notHolder⟩ := member
    have notHolder : n ∉ getSeatHolders u pq := by simpa using notHolder
    have holder : hasSeat u pq n = true → n ∈ getSeatHolders u pq := fun seat => by
      unfold getSeatHolders
      exact List.mem_filter.mpr ⟨inIdx, seat⟩
    have cand : isSeatCandidate u pq n = true := by
      unfold getTopSeatCandidates at top
      dsimp only at top
      have := List.mem_of_mem_take top
      rw [List.mem_mergeSort, List.mem_filter] at this
      exact this.2
    unfold isSeatCandidate at cand
    split at cand
    · simp at cand
    rename_i v read
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at cand
    obtain ⟨⟨exitFar, -⟩, (seat | refill) | ⟨-, eligible⟩⟩ := cand
    · exact notHolder (holder seat)
    · unfold isRefillCandidate at refill
      rw [read] at refill
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at refill
      have : (getAttesterIndices u pq).contains n = true := List.contains_iff_mem.mpr inIdx
      simp_all
    · unfold isEligibleForActivation at eligible
      simp only [Bool.and_eq_true, beq_iff_eq] at eligible
      have rIn : r ∈ records u pq := by
        unfold getAttesterRecord? at found
        exact Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
      have named : r.validatorIndex = n := by
        unfold getAttesterRecord? at found
        simpa using Array.find?_some found
      obtain ⟨w, read', far⟩ := held r rIn
      rw [named, read, Option.some.injEq] at read'
      subst read'
      have seated := (far eligible.2).2
      apply notHolder (holder ?_)
      unfold hasSeat
      rw [found, read]
      simp [seated, exitFar, live]

/-- From PQ the seat updates succeed when the cursor has room for the seat balance of each
newcomer, with records that follow activation; they keep the reserve on the cursor. -/
private theorem processSeatUpdates_total {config : Config} {u : BeaconState preset fork}
    (pq : .pq ≤ fork) {electra : .pectra ≤ fork} {first churn : UInt64} {remaining : Nat}
    (held : RecordsFollowActivation u pq) (indexable : u.validators.data.size ≤ 2 ^ 64)
    (live : getCurrentEpoch u < FAR_FUTURE_EPOCH)
    (start : computeActivationExitEpoch preset (getCurrentEpoch u) = .ok first)
    (churnOk : getConsolidationChurnLimit config u = .ok churn)
    (seat : ValidatorIndex → Gwei)
    (seatOk : ∀ i : ValidatorIndex, i.toNat < u.validators.data.size →
      getSeatEffectiveBalance u i = .ok (seat i))
    (rooms : ∀ i : ValidatorIndex, i.toNat < u.validators.data.size →
      (seat i).toNat + churn.toNat ≤ 2 ^ 64)
    (reserve : (max (u.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64)
    (room : preset.MIN_ACTIVATION_BALANCE < churn →
      (max (u.earliestConsolidationEpoch electra) first).toNat +
        ((newcomers config u pq).map fun i => (seat i).toNat / churn.toNat + 1).sum +
          remaining < 2 ^ 64) :
    ∃ t, processSeatUpdates config u pq = .ok t ∧
      (max (t.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64 ∧
      SeatStep u t := by
  unfold processSeatUpdates
  rw [churnOk]
  simp only [bind, Except.bind]
  split
  · exact ⟨u, rfl, reserve, .refl u⟩
  rename_i enabled
  have above := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp enabled)
  have positive : 0 < churn.toNat := by omega
  have fits := room (UInt64.not_le.mp enabled)
  -- Each holder outside the top names a validator, so the displaced holders read.
  obtain ⟨outside, outsideOk⟩ := filterMapM_ok_of_forall
    (f := fun index : ValidatorIndex => (do
      let v ← getValidator u index
      if (v.exitEpoch == FAR_FUTURE_EPOCH && isAttestingValidator u pq index
          (getCurrentEpoch u)) = true then
        pure (some (v.effectiveBalance, index))
      else pure none : Except AccessorError (Option (Gwei × ValidatorIndex))))
    (l := (getSeatHolders u pq).filter (!(getTopSeatCandidates config u pq).contains ·))
    (fun index member => by
      have seated := (List.mem_filter.mp (List.mem_filter.mp member).1).2
      unfold hasSeat at seated
      split at seated
      · rename_i r v _ read
        cases h : (v.exitEpoch == FAR_FUTURE_EPOCH &&
            isAttestingValidator u pq index (getCurrentEpoch u))
        · exact ⟨none, by simp [getValidator, read, bind, Except.bind, h, pure, Except.pure]⟩
        · exact ⟨some (v.effectiveBalance, index), by
            simp [getValidator, read, bind, Except.bind, h, pure, Except.pure]⟩
      · simp at seated)
  have outsideOk' := outsideOk
  simp only [bind, Except.bind] at outsideOk'
  rw [outsideOk']
  dsimp only
  obtain ⟨nodup, inside⟩ := newcomers_nodup (config := config) (pq := pq) indexable
  let free := config.MAX_ACTIVE_VALIDATORS.toNat -
    min (getSeatHolders u pq).length config.MAX_ACTIVE_VALIDATORS.toNat
  let displaced := (outside.mergeSort fun x y =>
    decide (x.1 < y.1) || x.1 == y.1 && decide (y.2 ≤ x.2)).map (·.2)
  let pairs := ((newcomers config u pq).drop free).zip displaced
  have split := List.take_append_drop free (newcomers config u pq)
  have sums : (((newcomers config u pq).take free).map
      fun i => (seat i).toNat / churn.toNat + 1).sum +
      (((newcomers config u pq).drop free).map fun i => (seat i).toNat / churn.toNat + 1).sum =
      ((newcomers config u pq).map fun i => (seat i).toNat / churn.toNat + 1).sum := by
    rw [← List.sum_append, ← List.map_append, split]
  have zipped : (pairs.map fun p => (seat p.1).toNat / churn.toNat + 1).sum ≤
      (((newcomers config u pq).drop free).map
        fun i => (seat i).toNat / churn.toNat + 1).sum := by
    have : pairs.map (fun p => (seat p.1).toNat / churn.toNat + 1) =
        (pairs.map Prod.fst).map fun i => (seat i).toNat / churn.toNat + 1 := by
      simp [List.map_map, Function.comp_def]
    rw [this]
    apply List.Sublist.sum_le_sum ?_ (fun _ _ => Nat.zero_le _)
    exact (map_fst_zip_sublist ..).map _
  have apartND := (List.nodup_append.mp (split ▸ nodup))
  obtain ⟨moved, movesOk, stepM, attM, recM, roomM⟩ := seatMoves_total pq (electra := electra)
    start churnOk positive seat seatOk rooms ((newcomers config u pq).take free) u
    ((pairs.map fun p => (seat p.1).toNat / churn.toNat + 1).sum + remaining) (.refl u)
    (fun _ => rfl)
    (nodup.sublist (List.take_sublist _ _))
    (fun i member => ⟨inside i (List.mem_of_mem_take member),
      newcomers_fresh held live (List.mem_of_mem_take member)⟩)
    (by omega)
  have displacedHolder : ∀ d ∈ displaced, d ∈ getSeatHolders u pq ∧
      isAttestingValidator u pq d (getCurrentEpoch u) = true := by
    intro d member
    obtain ⟨e, inSorted, rfl⟩ := List.mem_map.mp member
    rw [List.mem_mergeSort] at inSorted
    obtain ⟨x, inHolders, fx⟩ := mem_of_filterMapM_ok' outsideOk e inSorted
    obtain ⟨v, -, fx⟩ := bind_ok_iff.mp fx
    split at fx
    · rename_i cond
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at fx
      subst fx
      simp only [Bool.and_eq_true] at cond
      exact ⟨(List.mem_filter.mp inHolders).1, cond.2⟩
    · simp [pure, Except.pure] at fx
  obtain ⟨t, replacesOk, stepT, roomT⟩ := seatReplaces_total pq (electra := electra) start
    churnOk positive seat seatOk rooms pairs moved remaining stepM attM
    ((nodup.sublist (List.drop_sublist _ _)).sublist (map_fst_zip_sublist ..) |> fun h => h)
    (fun p mp q mq same => by
      have newQ := List.mem_of_mem_drop (List.of_mem_zip mq).1
      have holder := (displacedHolder p.2 (List.of_mem_zip mp).2).1
      rw [List.mem_filter, same, List.contains_iff_mem.mpr holder] at newQ
      simp at newQ)
    (fun p member => by
      have dropIn := (List.of_mem_zip member).1
      refine ⟨inside _ (List.mem_of_mem_drop dropIn), ?_,
        (displacedHolder p.2 (List.of_mem_zip member).2).2⟩
      rw [recM p.1 (fun taken => apartND.2.2 _ taken _ dropIn rfl)]
      exact newcomers_fresh held live (List.mem_of_mem_drop dropIn))
    (by omega)
  have movesOk' := movesOk
  simp only [seatMoves, newcomers, free, bind, Except.bind] at movesOk'
  have replacesOk' := replacesOk
  simp only [seatReplaces, pairs, displaced, newcomers, free, bind, Except.bind] at replacesOk'
  refine ⟨t, ?_, roomT, stepT⟩
  simp only [movesOk']
  exact replacesOk'

/-- From PQ the prune of the attester records succeeds when every record names a validator of
the registry. It writes only the records, and the records then still follow activation. -/
private theorem pruneAttesterRecords_total {s : BeaconState preset fork} {pq : .pq ≤ fork}
    (held : RecordsFollowActivation s pq) :
    ∃ t, pruneAttesterRecords s pq = .ok t ∧ SeatStep s t ∧
      t.earliestConsolidationEpoch = s.earliestConsolidationEpoch ∧
      t.validators = s.validators ∧ RecordsFollowActivation t pq := by
  let test := fun record : AttesterRecord =>
    (if record.attesterExitEpoch ≤ getPreviousEpoch s then pure false else do
      let validator ← getValidator s record.validatorIndex
      pure (decide (getPreviousEpoch s < validator.exitEpoch)) : Except AccessorError Bool)
  obtain ⟨out, ok⟩ := Base.filterM_exists_ok (test := test)
    (list := (s.attesterRecords pq).data.toList) (fun r member => by
      obtain ⟨v, read, -⟩ := held r member
      by_cases expired : r.attesterExitEpoch ≤ getPreviousEpoch s
      · exact ⟨false, by simp [test, expired, pure, Except.pure]⟩
      · exact ⟨decide (getPreviousEpoch s < v.exitEpoch), by
          simp [test, expired, getValidator, read, bind, Except.bind, pure, Except.pure]⟩)
  have listed : Array.toList <$> (s.attesterRecords pq).data.filterM test = .ok out := by
    rw [Array.toList_filterM]; exact ok
  obtain ⟨kept, filtered⟩ : ∃ kept, (s.attesterRecords pq).data.filterM test = .ok kept := by
    cases h : (s.attesterRecords pq).data.filterM test with
    | error e => rw [h] at listed; cases listed
    | ok k => exact ⟨k, rfl⟩
  obtain ⟨t, pruned⟩ : ∃ t, pruneAttesterRecords s pq = .ok t := by
    unfold pruneAttesterRecords
    simp only [test, bind, Except.bind] at filtered
    simp only [bind, Except.bind]
    rw [filtered]
    exact ⟨_, rfl⟩
  obtain ⟨sub, -, earliest, slot, validators⟩ := pruneAttesterRecords_records pruned
  obtain ⟨records, rfl⟩ := pruneAttesterRecords_eq pruned
  exact ⟨_, pruned, SeatStep.of_records s records, earliest, validators,
    held.of_kept (.of_data (congrArg (·.data) validators)) fun r member => sub.subset member⟩

/-- The exits of the unseated entrants succeed under two bounds.

The current epoch plus the withdrawability delay fits, and every position fits 64 bits.

They keep the slot, the balances, the effective balances and the cursor. -/
private theorem exitUnseatedEntrants_total {config : Config} {s : BeaconState preset fork}
    {pq : .pq ≤ fork} (within : s.RegistryWithinLimit)
    (delay : (getCurrentEpoch s).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64) :
    ∃ t, exitUnseatedEntrants config s pq = .ok t ∧ t.slot = s.slot ∧ t.balances = s.balances ∧
      t.validators.data.map (·.effectiveBalance) =
        s.validators.data.map (·.effectiveBalance) ∧
      t.earliestConsolidationEpoch = s.earliestConsolidationEpoch := by
  let Keep := fun a b : BeaconState preset fork => b.slot = a.slot ∧ b.balances = a.balances ∧
    b.validators.data.map (·.effectiveBalance) = a.validators.data.map (·.effectiveBalance) ∧
    b.earliestConsolidationEpoch = a.earliestConsolidationEpoch ∧
    b.validators.data.size = a.validators.data.size
  have sum : addChecked (getCurrentEpoch s) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
      .ok (getCurrentEpoch s + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY) := addChecked_of_lt delay
  have small : s.validators.data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt within preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  -- A fold whose every step keeps `Keep` and the size keeps them.
  have all : ∀ (f : BeaconState preset fork → Nat → Except AccessorError (BeaconState preset fork)),
      (∀ a n, Keep s a → n < a.validators.data.size → ∃ t, f a n = .ok t ∧ Keep s t) →
      ∀ (L : List Nat) (a : BeaconState preset fork), Keep s a →
        (∀ n ∈ L, n < a.validators.data.size) → ∃ t, L.foldlM f a = .ok t ∧ Keep s t := by
    intro f step L
    induction L with
    | nil => exact fun a keep _ => ⟨a, rfl, keep⟩
    | cons n L ih =>
      intro a keep inside
      obtain ⟨b, ok, keepB⟩ := step a n keep (inside n List.mem_cons_self)
      have sizeB : b.validators.data.size = a.validators.data.size :=
        keepB.2.2.2.2.trans keep.2.2.2.2.symm
      obtain ⟨t, ok', keepT⟩ := ih b keepB (fun m mm => by
        rw [sizeB]; exact inside m (List.mem_cons_of_mem _ mm))
      exact ⟨t, by rw [List.foldlM_cons, ok]; exact ok', keepT⟩
  unfold exitUnseatedEntrants
  refine (all (fun state position => do
      let validator ← getValidatorAt state position
      if validator.exitEpoch != FAR_FUTURE_EPOCH then return state
      let unregistered ← if validator.activationEpoch == FAR_FUTURE_EPOCH then do
          let index ← liftArith (ofNatChecked position)
          pure !(isRegisteredValidator state pq index)
        else pure false
      if unregistered || isEligibleForActivation state validator then
        let withdrawableEpoch ← liftArith
          (addChecked (getCurrentEpoch s) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY)
        state.setValidatorAt position
          { validator with exitEpoch := getCurrentEpoch s, withdrawableEpoch }
      else return state) ?_ _ s ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun n m => List.mem_range.mp m)).elim
    fun t ⟨ok, keep⟩ => ⟨t, ok, keep.1, keep.2.1, keep.2.2.1, keep.2.2.2.1⟩
  intro a n keep nIn
  have nSmall : n < 2 ^ 64 := by
    have := keep.2.2.2.2
    omega
  have index : ofNatChecked n = .ok n.toUInt64 := by
    have some : Base.Uint64.ofNat? n = some n.toUInt64 :=
      Base.Uint64.ofNat?_eq_some_iff.mpr (by simp; exact (Nat.mod_eq_of_lt nSmall).symm)
    simp [ofNatChecked, some]
  obtain ⟨v, read⟩ : ∃ v, getValidatorAt a n = .ok v :=
    ⟨_, getValidatorAt_eq_ok_iff.mpr (Array.getElem?_eq_getElem nIn)⟩
  have at_ := getValidatorAt_eq_ok_iff.mp read
  -- The step either keeps the state or writes the exit of the validator at `n`.
  let e := getCurrentEpoch s
  let d := config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY
  let w : Validator := { v with exitEpoch := e, withdrawableEpoch := e + d }
  have set : a.setValidatorAt n w = .ok (a.putValidator n nIn w) := by
    simp [BeaconState.setValidatorAt, nIn]
  have keep' : Keep s (a.putValidator n nIn w) := by
    obtain ⟨k1, k2, k3, k4, k5⟩ := keep
    refine ⟨k1, k2, ?_, k4, by simp [BeaconState.putValidator, k5]⟩
    rw [← k3]
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
    apply Array.ext (by simp)
    intro j h1 h2
    simp only [Array.getElem_map, Array.getElem_set]
    split
    · subst_vars
      rw [Array.getElem?_eq_getElem nIn, Option.some.injEq] at at_
      rw [at_]
    · rfl
  have set' := set
  simp only [w, e, d] at set'
  simp only [read, bind, Except.bind, pure, Except.pure, liftArith, Except.mapError, index, sum]
  split
  · exact ⟨a, rfl, keep⟩
  split <;> split
  all_goals first
    | exact ⟨_, set', keep'⟩
    | exact ⟨a, rfl, keep⟩

/-- A sum over distinct positions below `n` is at most the sum over all of them. -/
private theorem sum_le_range_of_nodup {g : Nat → Nat} {L : List Nat} {n : Nat} (nodup : L.Nodup)
    (inside : ∀ x ∈ L, x < n) : (L.map g).sum ≤ ((List.range n).map g).sum := by
  obtain ⟨l, perm, sub⟩ := List.subperm_of_subset nodup
    (fun x m => List.mem_range.mpr (inside x m))
  rw [← (perm.map g).sum_nat]
  exact (sub.map g).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- The sum over the positions of a list reads each item once. -/
private theorem sum_range_getElem? {α : Type} (f : α → Nat) :
    ∀ l : List α, ((List.range l.length).map fun j => (l[j]?.map f).getD 0).sum =
      (l.map f).sum
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.sum_cons, List.map_cons, Function.comp_def, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    rw [sum_range_getElem? f l]

/-- A seat balance is at most the larger of the effective balance and the balance. -/
private theorem getSeatEffectiveBalance_le {s : BeaconState preset fork} {i : ValidatorIndex}
    {seat : Gwei} (computed : getSeatEffectiveBalance s i = .ok seat) :
    ∃ v balance, s.validators.data[i.toNat]? = some v ∧ s.balances.data[i.toNat]? = some balance ∧
      seat.toNat ≤ max v.effectiveBalance.toNat balance.toNat := by
  unfold getSeatEffectiveBalance at computed
  obtain ⟨v, found, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨balance, held, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  refine ⟨v, balance, getValidator_eq_ok_iff.mp found, getBalance_eq_ok_iff.mp held, ?_⟩
  have rounded : (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤
      balance.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (Base.Uint64.mod_le _ _)]
    exact Nat.sub_le _ _
  have low := UInt64.le_iff_toNat_le.mp (Std.min_le_left
    (a := balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT)
    (b := withdrawalMaxEffectiveBalance preset fork v))
  rw [UInt64.toNat_max]
  omega

/-- Bookings at a rate above `m` cost at most the sum of their bids over `m + 1`, plus their count.
-/
private theorem bookings_le {rate m : Nat} (above : m < rate) (bid : ValidatorIndex → Nat) :
    ∀ l : List ValidatorIndex, (l.map fun i => bid i / rate + 1).sum ≤
      (l.map bid).sum / (m + 1) + l.length
  | [] => by simp
  | i :: l => by
    have tail := bookings_le above bid l
    have one := Nat.div_le_div_left (a := bid i) (show m + 1 ≤ rate by omega) (by omega)
    have split := Nat.div_add_div_le_add_div (x := bid i) (y := (l.map bid).sum) (z := m + 1)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- One entry of the Electra pass keeps the consolidation cursor. -/
private theorem updateRegistryEntryElectra_cursor {config : Config} {activationEpoch : Epoch}
    {s t : BeaconState preset fork} {index : Nat}
    (computed : updateRegistryEntryElectra config activationEpoch s index = .ok t) :
    t.earliestConsolidationEpoch = s.earliestConsolidationEpoch := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, set⟩ := computed
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    rfl
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok exited
    · rfl
    · obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
      obtain ⟨_, rfl⟩ := setValidator_ok set
      rfl
  split at computed
  · rw [liftAccessor_ok] at computed
    obtain ⟨_, rfl⟩ := setValidatorAt_ok computed
    rfl
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ rfl

/-- From PQ, the registry updates succeed under the bounds of the Electra pass.

They are that pass alone, with the activation epoch 0; the seat pass is the `.seats` stage.

They keep the slot, the balances, the effective balances and the consolidation cursor.

The records follow activation after them when they did before. -/
theorem processRegistryUpdates_total_of_pq {config : Config}
    (state : BeaconState preset fork) (pq : .pq ≤ fork)
    -- The churn quotient of exits is not 0.
    (quotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0)
    -- The bounds of the Electra pass.
    (within : state.RegistryWithinLimit)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    (ceiling : Nat)
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    (queued : (state.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat ≤ ceiling)
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    (room : ceiling + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1)
    (carried : (state.exitBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
      3 * exitChurnCeiling config state < 2 ^ 64)
    -- The effective balances fit in 64 bits.
    (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ after, processRegistryUpdates config state = .ok after ∧
      after.slot = state.slot ∧ after.balances = state.balances ∧
      after.validators.data.map (·.effectiveBalance) =
        state.validators.data.map (·.effectiveBalance) ∧
      after.earliestConsolidationEpoch = state.earliestConsolidationEpoch ∧
      (RecordsFollowActivation state pq → RecordsFollowActivation after pq) := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨after, pass, -, -, -, slot, balances, effective⟩ :=
    foldlM_updateRegistryEntryElectra_total state electra 0
      (by simp only [gloas, ↓reduceIte]; exact quotient) within summed increment minimum maximum
      ceiling first queued exits room carried
  have passStep : ActivityStep state after :=
    foldlM_ok_rel ActivityStep ActivityStep.refl (fun one two => one.trans two)
      (fun _ _ _ ok => .of_updateRegistryEntryElectra pq ok) pass
  have cursor : after.earliestConsolidationEpoch = state.earliestConsolidationEpoch :=
    foldlM_ok_rel (fun a b : BeaconState preset fork =>
        b.earliestConsolidationEpoch = a.earliestConsolidationEpoch)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => updateRegistryEntryElectra_cursor ok) pass
  refine ⟨after, ?_, slot, balances, effective, cursor, fun held =>
    held.of_kept passStep.kept fun r member => by
      simpa [Consensus.records, passStep.records] using member⟩
  simpa only [processRegistryUpdates, pq, ↓reduceIte] using pass

/-- From PQ, the seat pass succeeds under a headroom of the consolidation cursor.

It is the `.seats` stage: the prune, the seat updates, then the exits of unseated entrants.

The records follow activation, so the prune reads only validators of the registry.

For the same reason the newcomers have no record.

Each seat books its seat balance, at most the effective balance plus the balance.

The headroom of the consolidation cursor covers those bids and a reserve. -/
theorem seatPass_total_of_pq {config : Config}
    (state : BeaconState preset fork) (pq : .pq ≤ fork)
    -- The churn quotient of consolidations is not 0.
    (consolidation : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (within : state.RegistryWithinLimit)
    -- The effective balances plus one increment, times three, fit in 64 bits.
    (tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state) < 2 ^ 64)
    -- The current epoch plus the withdrawability delay fits in 64 bits.
    (delay : (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64)
    -- The current epoch is before the far future.
    (live : getCurrentEpoch state < FAR_FUTURE_EPOCH)
    -- Each attester record names a validator, and follows its activation.
    (held : RecordsFollowActivation state pq)
    -- Each validator has a balance, and the balances sum to less than `2^63`.
    (matched : BalancesMatch state) (funded : balanceSum state < 2 ^ 63)
    -- The first epoch that an activation can take.
    {firstEpoch : Epoch}
    (start : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok firstEpoch)
    -- The cursor leaves room for one booking per open seat, the sum of their bids and a reserve.
    {remaining : Nat}
    (headroom : (max (state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
      firstEpoch).toNat + (effectiveBalanceSum state + balanceSum state) /
        (preset.MIN_ACTIVATION_BALANCE.toNat + 1) +
        min config.MAX_ACTIVE_VALIDATORS.toNat state.validators.data.size + remaining <
          2 ^ 64) :
    ∃ pruned seated after, pruneAttesterRecords state pq = .ok pruned ∧
      processSeatUpdates config pruned pq = .ok seated ∧
      exitUnseatedEntrants config seated pq = .ok after ∧
      after.slot = state.slot ∧ after.balances = state.balances ∧
      after.validators.data.map (·.effectiveBalance) =
        state.validators.data.map (·.effectiveBalance) ∧
      -- The reserve is left on the cursor.
      (max (after.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)) firstEpoch).toNat +
        remaining < 2 ^ 64 := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have summed : effectiveBalanceSum state < 2 ^ 64 := by omega
  replace headroom : (max (state.earliestConsolidationEpoch electra) firstEpoch).toNat +
      (effectiveBalanceSum state + balanceSum state) / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) +
        min config.MAX_ACTIVE_VALIDATORS.toNat state.validators.data.size + remaining < 2 ^ 64 :=
    headroom
  -- The prune writes only the records.
  obtain ⟨updated, prunedOk, -, cursor1, validatorsP, heldU⟩ := pruneAttesterRecords_total held
  obtain ⟨records, hupd⟩ := pruneAttesterRecords_eq prunedOk
  have slot1 : updated.slot = state.slot := by rw [hupd]
  have balances1 : updated.balances = state.balances := by rw [hupd]
  have effective1 : updated.validators.data.map (·.effectiveBalance) =
      state.validators.data.map (·.effectiveBalance) := by rw [validatorsP]
  have sum1 : effectiveBalanceSum updated = effectiveBalanceSum state := by
    unfold effectiveBalanceSum
    have := congrArg (fun data => (data.toList.map UInt64.toNat).sum) effective1
    simpa [List.map_map, Function.comp_def] using this
  have bsum1 : balanceSum updated = balanceSum state := by
    unfold balanceSum; rw [balances1]
  have size1 : updated.validators.data.size = state.validators.data.size := by
    simpa using congrArg Array.size effective1
  have matched1 : BalancesMatch updated := by
    unfold BalancesMatch at matched ⊢; rw [balances1, size1]; exact matched
  have epoch1 : getCurrentEpoch updated = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot1]
  have within1 : updated.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit at within ⊢
    rw [size1]
    exact within
  -- The churn of the seats is at most the increment plus the effective balances.
  obtain ⟨churn, total, churnOk, totalOk, churnLe⟩ :=
    PqDeposits.consolidationChurn_total pq consolidation within1 (by rw [sum1]; exact summed)
  obtain ⟨total', totalOk', -, floor⟩ :=
    getTotalActiveBalance_exists_ok within1 (by rw [sum1]; exact summed)
  rw [totalOk] at totalOk'
  cases totalOk'
  have totalLe : total.toNat ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
      effectiveBalanceSum state := by
    rcases floor with same | le
    · rw [same]; omega
    · rw [sum1] at le; omega
  -- The seat balance of each validator, and the bound on it by its balances.
  let seat := fun i : ValidatorIndex => (getSeatEffectiveBalance updated i).toOption.getD 0
  let part := fun j : Nat =>
    (updated.validators.data[j]?.map (·.effectiveBalance.toNat)).getD 0 +
      (updated.balances.data[j]?.map UInt64.toNat).getD 0
  have parts : ((List.range updated.validators.data.size).map part).sum =
      effectiveBalanceSum state + balanceSum state := by
    rw [List.sum_map_add, ← sum1, ← bsum1]
    unfold effectiveBalanceSum balanceSum
    have sizes : updated.balances.data.size = updated.validators.data.size := matched1
    rw [← sum_range_getElem? (fun v : Validator => v.effectiveBalance.toNat)
      updated.validators.data.toList,
      ← sum_range_getElem? UInt64.toNat updated.balances.data.toList]
    simp only [Array.length_toList, Array.getElem?_toList, sizes]
  have seatOk : ∀ i : ValidatorIndex, i.toNat < updated.validators.data.size →
      getSeatEffectiveBalance updated i = .ok (seat i) ∧
        (seat i).toNat ≤ part i.toNat ∧
        (seat i).toNat ≤ max (effectiveBalanceSum state) (balanceSum state) := by
    intro i inside
    have bal : i.toNat < updated.balances.data.size := by
      have : updated.balances.data.size = updated.validators.data.size := matched1
      omega
    have computed : getSeatEffectiveBalance updated i = .ok
        (max updated.validators.data[i.toNat].effectiveBalance
          (min (updated.balances.data[i.toNat] -
            updated.balances.data[i.toNat] % preset.EFFECTIVE_BALANCE_INCREMENT)
            (withdrawalMaxEffectiveBalance preset fork updated.validators.data[i.toNat]))) := by
      simp [getSeatEffectiveBalance, getValidator, getBalance, inside, bal, bind, Except.bind,
        pure, Except.pure]
    have value : seat i = max updated.validators.data[i.toNat].effectiveBalance
        (min (updated.balances.data[i.toNat] -
          updated.balances.data[i.toNat] % preset.EFFECTIVE_BALANCE_INCREMENT)
          (withdrawalMaxEffectiveBalance preset fork updated.validators.data[i.toNat])) := by
      simp only [seat, computed]; rfl
    refine ⟨value ▸ computed, ?_, ?_⟩
    · obtain ⟨v, b, read, readB, le⟩ := getSeatEffectiveBalance_le (value ▸ computed)
      simp only [part, read, readB, Option.map_some, Option.getD_some]
      omega
    · obtain ⟨v, b, read, readB, le⟩ := getSeatEffectiveBalance_le (value ▸ computed)
      have sizes : updated.balances.data.size = updated.validators.data.size := matched1
      have effOne := sum_le_range_of_nodup
        (g := fun j => (updated.validators.data[j]?.map (·.effectiveBalance.toNat)).getD 0)
        (L := [i.toNat]) (n := updated.validators.data.size) (by simp) (by simpa using inside)
      have balOne := sum_le_range_of_nodup
        (g := fun j => (updated.balances.data[j]?.map UInt64.toNat).getD 0)
        (L := [i.toNat]) (n := updated.validators.data.size) (by simp) (by simpa using inside)
      rw [← sizes] at balOne
      have effAll := sum_range_getElem? (fun v : Validator => v.effectiveBalance.toNat)
        updated.validators.data.toList
      have balAll := sum_range_getElem? UInt64.toNat updated.balances.data.toList
      simp only [Array.length_toList, Array.getElem?_toList] at effAll balAll
      have effSum1 : (updated.validators.data.toList.map (·.effectiveBalance.toNat)).sum =
          effectiveBalanceSum state := sum1
      have balSum1 : (updated.balances.data.toList.map UInt64.toNat).sum = balanceSum state :=
        bsum1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        read, readB, Option.map_some, Option.getD_some, effAll, balAll, effSum1,
        balSum1] at effOne balOne
      omega
  -- The newcomers are distinct positions, at most one per open seat.
  obtain ⟨nodup, inside⟩ := newcomers_nodup (config := config) (pq := pq)
    (u := updated) (by unfold BeaconState.RegistryWithinLimit at within1
                       exact Nat.le_of_lt (Nat.lt_of_le_of_lt within1
                         preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt))
  have nodupNat : ((newcomers config updated pq).map UInt64.toNat).Nodup := by
    refine List.Nodup.map_on (fun a ma b mb same => ?_) nodup
    exact UInt64.toNat_inj.mp same
  have bidsLe : ((newcomers config updated pq).map fun i => (seat i).toNat).sum ≤
      effectiveBalanceSum state + balanceSum state := by
    have each : ((newcomers config updated pq).map fun i => (seat i).toNat).sum ≤
        (((newcomers config updated pq).map UInt64.toNat).map part).sum := by
      rw [List.map_map]
      apply List.sum_le_sum
      intro i member
      exact (seatOk i (inside i member)).2.1
    rw [← parts]
    exact each.trans (sum_le_range_of_nodup nodupNat (fun x m => by
      obtain ⟨i, mi, rfl⟩ := List.mem_map.mp m
      exact inside i mi))
  have countLe : (newcomers config updated pq).length ≤
      min config.MAX_ACTIVE_VALIDATORS.toNat state.validators.data.size := by
    refine Nat.le_min.mpr ⟨?_, ?_⟩
    · unfold newcomers getTopSeatCandidates
      dsimp only
      exact (List.length_filter_le _ _).trans ((List.length_take_le _ _).trans (Nat.sub_le _ _))
    · rw [← size1]
      have := (List.subperm_of_subset nodupNat (fun x m => by
        obtain ⟨i, mi, rfl⟩ := List.mem_map.mp m
        exact List.mem_range.mpr (inside i mi))).length_le
      simpa using this
  -- The seat updates, the exits of unseated entrants, and the frames.
  replace live : getCurrentEpoch updated < FAR_FUTURE_EPOCH := by
    rw [epoch1]
    exact live
  obtain ⟨seated, seatedOk, seatedRoom, seatedStep⟩ := processSeatUpdates_total pq
    (electra := electra) (remaining := remaining) heldU (by
      unfold BeaconState.RegistryWithinLimit at within1
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt within1 preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt))
    live (by rw [epoch1]; exact start) churnOk seat (fun i m => (seatOk i m).1)
    (fun i m => by have := (seatOk i m).2.2; omega)
    (by
      rw [cursor1]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.le_add_right_of_le (Nat.le_add_right _ _)) _) headroom)
    (fun above => by
      have aboveNat := UInt64.lt_iff_toNat_lt.mp above
      have cost := bookings_le aboveNat (fun i => (seat i).toNat) (newcomers config updated pq)
      have quotientLe := Nat.div_le_div_right
        (c := preset.MIN_ACTIVATION_BALANCE.toNat + 1) bidsLe
      rw [cursor1]
      omega)
  have withinSeated : seated.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit at within1 ⊢
    rw [seatedStep.size]
    exact within1
  have delaySeated : (getCurrentEpoch seated).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 := by
    have : getCurrentEpoch seated = getCurrentEpoch state := by
      simp only [getCurrentEpoch, seatedStep.slot, slot1]
    rw [this]; exact delay
  obtain ⟨after, exitedOk, slot3, balances3, effective3, cursor3⟩ :=
    exitUnseatedEntrants_total (config := config) (pq := pq) withinSeated delaySeated
  exact ⟨updated, seated, after, prunedOk, seatedOk, exitedOk,
    by rw [slot3, seatedStep.slot, slot1], by rw [balances3, seatedStep.balances, balances1],
    by rw [effective3, seatedStep.effective, effective1], by rw [cursor3]; exact seatedRoom⟩

end EthLib.Consensus
