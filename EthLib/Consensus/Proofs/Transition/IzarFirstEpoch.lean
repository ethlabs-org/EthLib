module

public import EthLib.Consensus.Churn
public import EthLib.Consensus.Proofs.Transition.IzarFirstEpoch.Reference
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.UpgradeExitsPq
public import EthLib.Consensus.Transition.EpochJustification
import Batteries.Data.UInt
import EthLib.Base.Proofs.List
import EthLib.Consensus.Proofs.CoreRank
import EthLib.Consensus.Proofs.Proposers
import EthLib.Consensus.Proofs.ShufflePermutation
import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.IzarConsolidations
import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
import EthLib.Consensus.Proofs.Transition.IzarValidators
import EthLib.Consensus.Proofs.Transition.RingHolds
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.Transition.RunKept
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.UpgradeAttestingSets

/-!
# The first Izar epoch is the one that the Heze state determines

`upgradeToIzar1880` gives the values that `IzarFirstEpoch/Reference.lean` computes from `pre`.

They are the registry, the attesting sets, the committees and the totals of EIP-8558.

Write `E` for the upgrade epoch, the current epoch of the Heze state `pre`.
-/

@[expose] public section

namespace EthLib.Consensus.IzarFirstEpoch

open Base Uint64

variable {preset : Preset}

/-! ## The registry after the upgrade -/

variable {config : Config} {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}

/-- The last applied registration of the loop is the last of the filtered list. -/
private theorem lastAppliedRegistration_eq {slot : Slot} {regs : List ValidatorPQRegistration}
    {i : Nat} (start : Option ValidatorPQRegistration) :
    lastAppliedRegistration slot regs start i =
      ((regs.filter fun r => decide (r.slot.toNat ≤ slot.toNat) &&
        r.validatorIndex == r.targetIndex && r.validatorIndex.toNat == i).getLast?).or start := by
  induction regs generalizing start with
  | nil => simp [lastAppliedRegistration]
  | cons r rest ih =>
    have step : lastAppliedRegistration slot (r :: rest) start i =
        lastAppliedRegistration slot rest
          (if isAppliedRegistration slot r && r.validatorIndex.toNat == i then some r
            else start) i := rfl
    have test : (isAppliedRegistration slot r && r.validatorIndex.toNat == i) =
        (decide (r.slot.toNat ≤ slot.toNat) && r.validatorIndex == r.targetIndex &&
          r.validatorIndex.toNat == i) := by
      simp only [isAppliedRegistration, UInt64.le_iff_toNat_le]
    rw [step, test, ih, List.filter_cons]
    split
    · rw [List.getLast?_cons]
      cases (rest.filter _).getLast? <;> simp
    · rfl

/-- The upgraded record of validator `i`. -/
private theorem upgradedRecord {slot : Slot}
    -- The slot is the first of the finalized epoch.
    (slotOk : computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch = .ok slot)
    (i : Nat) (v : Validator) :
    -- The record `w` is the one that the upgrade builds before the consolidations.
    let w := IzarUpgrade.record (upgradedIzarValidator preset LegacyKeccak.computeLegacyXmssPubkey
      LegacyKeccak.computeLegacyVrfRoot
      (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR)
      (lastAppliedRegistration slot (pre.validatorPqRegistrations (by decide)).data.toList
        none i) v)
    -- Its key and its threshold are those of the reference, and it keeps the rest.
    w.xmssPubkey = xmssPubkey pre i v ∧ w.maxEffectiveBalance = maxEffectiveBalance pre i v ∧
      w.activationEpoch = v.activationEpoch ∧ w.slashed = v.slashed ∧
      w.exitEpoch = v.exitEpoch ∧ w.effectiveBalance = v.effectiveBalance := by
  have finalized : slot.toNat = finalizedSlot pre := (computeStartSlotAtEpoch_ok_iff.mp slotOk).2
  have held : lastAppliedRegistration slot (pre.validatorPqRegistrations (by decide)).data.toList
      none i = registration pre i := by
    rw [lastAppliedRegistration_eq, Option.or_none, registration, finalized]
  dsimp only
  rw [held]
  unfold xmssPubkey maxEffectiveBalance upgradedIzarValidator
  cases registration pre i with
  | none => simp only [IzarUpgrade.record, izarValidatorOfLegacy, and_self]
  | some r =>
    simp only [IzarUpgrade.record, izarValidatorOfLegacy, izarSweepThreshold,
      upgradeSweepThreshold, Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, and_self]

/-- The pairs that the upgrade considers are those of the reference. -/
private theorem consolidationPairs_eq {pairs : List (ValidatorIndex × ValidatorIndex)}
    (ok : consolidationPairs pre = .ok pairs) : pairs = consolidations pre := by
  unfold consolidationPairs at ok
  obtain ⟨second, secondOk, ok⟩ := bind_ok_iff.mp ok
  cases ok
  unfold consolidations pendingConsolidationPairs
  congr 1
  obtain ⟨each, rfl⟩ := filterMapM_except_ok secondOk
  refine filterMap_congr fun r member => ?_
  have step := each r member
  generalize exceptValue _ r = value at step ⊢
  change _ = if r.slot.toNat ≤ finalizedSlot pre ∧ _ then _ else _
  unfold finalizedSlot
  split at step
  · rename_i early
    simp only [bind_ok_iff, getValidator] at step
    obtain ⟨exit, ⟨old, read, exitEq⟩, step⟩ := step
    cases exitEq
    split at read
    · rename_i found
      cases read
      simp only [found, Option.map_some, Option.some.injEq, early, true_and, ne_eq,
        not_false_eq_true]
      exact (Except.ok.inj step).symm
    · cases read
  · rename_i other
    cases step
    rw [ite_eq_right fun all => other ⟨all.1, all.2.1⟩]

/-- The balance that a state holds at each position, 0 past the end. -/
private def balances {fork : Fork} (s : BeaconState preset fork) (i : Nat) : Nat :=
  ((s.balances.data[i]?).map (·.toNat)).getD 0

private theorem balances_putBalance {fork : Fork} {s : BeaconState preset fork} {i : Nat}
    (inside : i < s.balances.data.size) (b : Gwei) :
    balances (s.putBalance i inside b) = fun j => if j = i then b.toNat else balances s j := by
  funext j
  by_cases same : j = i
  · subst same
    simp [balances, BeaconState.putBalance, inside]
  · simp [balances, BeaconState.putBalance, same, Array.getElem?_set_ne inside (Ne.symm same)]

/-- One consolidation of the upgrade moves the balance that the reference moves. -/
private theorem applyConsolidation_eq {s t : BeaconState preset .pq}
    {source target : ValidatorIndex} {cap : Gwei}
    -- The threshold that the step reads for the target is `cap`.
    (capOk : ∀ {c}, (do return (← getValidator s target).maxEffectiveBalance :
      Except AccessorError Gwei) = .ok c → c = cap)
    -- The threshold of the reference is `cap` too.
    (capEq : ((pre.validators.data[target.toNat]?).map
      (maxEffectiveBalance pre target.toNat ·)).getD 0 = cap)
    -- The step takes `s` to `t`.
    (ok : EthLib.Consensus.applyConsolidation pre
      (fun s i => return (← getValidator s i).maxEffectiveBalance) s source target = .ok t) :
    -- The balances move as in the reference.
    balances t = applyConsolidation pre (balances s) (source, target) := by
  simp only [EthLib.Consensus.applyConsolidation] at ok
  obtain ⟨c, cOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨held, heldOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨from', fromOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨locked, lockedOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨lowered, lowerOk, raiseOk⟩ := bind_ok_iff.mp ok
  obtain rfl := capOk cOk
  have reads : ∀ {i : ValidatorIndex} {b : Gwei}, getBalance s i = .ok b →
      balances s i.toNat = b.toNat := by
    intro i b read
    unfold getBalance at read
    split at read
    · rename_i found
      cases read
      simp [balances, found]
    · cases read
  have lockedEq : locked.toNat = pendingToWithdraw pre source := by
    rw [(getPendingBalanceToWithdraw_ok_iff.mp lockedOk).2]
    rfl
  obtain ⟨sourceIn, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowerOk
  obtain ⟨targetIn, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp raiseOk
  have sourceRead : (s.balances.data[source.toNat]).toNat = balances s source.toNat := by
    simp [balances, Array.getElem?_eq_getElem sourceIn]
  have amountEq : (min (saturatingSub c held) (saturatingSub from' locked)).toNat =
      min (c.toNat - balances s target.toNat)
        (balances s source.toNat - pendingToWithdraw pre source) := by
    rw [UInt64.toNat_min, toNat_saturatingSub, toNat_saturatingSub, ← reads heldOk,
      ← reads fromOk, lockedEq]
  have loweredEq := balances_putBalance sourceIn (saturatingSub s.balances.data[source.toNat]
    (min (saturatingSub c held) (saturatingSub from' locked)))
  have targetRead := congrFun loweredEq target.toNat
  conv at targetRead => lhs; unfold balances
  rw [Array.getElem?_eq_getElem targetIn, Option.map_some, Option.getD_some] at targetRead
  unfold applyConsolidation
  dsimp only
  rw [capEq, balances_putBalance, toNat_add_of_lt fits, targetRead, loweredEq,
    toNat_saturatingSub, sourceRead, amountEq]
  funext i
  by_cases same : target.toNat = source.toNat
  · by_cases here : i = source.toNat <;> simp [same, here]
  · by_cases atTarget : i = target.toNat
    · simp [atTarget, same]
    · by_cases here : i = source.toNat
      · simp [here, Ne.symm same]
      · simp [here, atTarget]

/-- The whole step of the consolidations moves balances as the reference does. -/
private theorem processConsolidations_eq {slot : Slot}
    -- The slot is the first of the finalized epoch.
    (slotOk : computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch = .ok slot)
    {vs : Array IzarValidator}
    -- The conversion of the registry gives `vs`.
    (converted : upgradeValidatorsToIzar LegacyKeccak.computeLegacyXmssPubkey
      LegacyKeccak.computeLegacyVrfRoot
      (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR) pre = .ok vs)
    -- The state `s` has that registry.
    {s t : BeaconState preset .pq} (registry : s.validators.data = vs.map IzarUpgrade.record)
    -- It has the balances of `pre`.
    (start : s.balances.data = pre.balances.data)
    -- The consolidations take `s` to `t`.
    (ok : processConsolidations pre (getCurrentEpoch pre) (fun s i => do
      let v ← getValidator s i
      return {
        activationEpoch := v.activationEpoch
        slashed := v.slashed
        exitEpoch := v.exitEpoch
        legacy := IzarUpgrade.legacy (← getValidator pre i) v })
      (fun s i => return (← getValidator s i).maxEffectiveBalance) s = .ok t) :
    -- They change only the balances, to those of the reference.
    t = { s with balances := t.balances } ∧ balances t = balance pre := by
  unfold processConsolidations at ok
  obtain ⟨pairs, pairsOk, fold⟩ := bind_ok_iff.mp ok
  rw [consolidationPairs_eq pairsOk] at fold
  unfold processConsolidationsWith at fold
  -- The record of an index in a state with the registry of `s`.
  have record : ∀ {a : BeaconState preset .pq} {i : ValidatorIndex} {w : Validator},
      a.validators = s.validators → getValidator a i = .ok w →
        ∃ v, pre.validators.data[i.toNat]? = some v ∧ w.xmssPubkey = xmssPubkey pre i.toNat v ∧
          w.maxEffectiveBalance = maxEffectiveBalance pre i.toNat v ∧
          w.activationEpoch = v.activationEpoch ∧ w.slashed = v.slashed ∧
          w.exitEpoch = v.exitEpoch := by
    intro a i w same read
    unfold getValidator at read
    rw [same, registry, Array.getElem?_map] at read
    obtain ⟨slot', slotOk', each⟩ := upgradeValidatorsToIzar_getElem? converted
    cases slotOk.symm.trans slotOk'
    rw [each] at read
    cases found : pre.validators.data[i.toNat]? with
    | none => simp [found] at read
    | some v =>
      simp only [found, Option.map_some, Except.ok.injEq] at read
      obtain ⟨key, cap, active, flag, exit, -⟩ := upgradedRecord slotOk i.toNat v
      subst read
      exact ⟨v, rfl, key, cap, active, flag, exit⟩
  suffices run : ∀ {pairs : List (ValidatorIndex × ValidatorIndex)} {a b : BeaconState preset .pq},
      a.validators = s.validators → pairs.foldlM (init := a) (fun post (source, target) => do
        let x ← (do
          let v ← getValidator post source
          return ⟨v.activationEpoch, v.slashed, v.exitEpoch,
            IzarUpgrade.legacy (← getValidator pre source) v⟩ :
              Except AccessorError ConsolidationParty)
        let y ← (do
          let v ← getValidator post target
          return ⟨v.activationEpoch, v.slashed, v.exitEpoch,
            IzarUpgrade.legacy (← getValidator pre target) v⟩ :
              Except AccessorError ConsolidationParty)
        if EthLib.Consensus.isValidConsolidation (getCurrentEpoch pre) x y then
          EthLib.Consensus.applyConsolidation pre
            (fun s i => return (← getValidator s i).maxEffectiveBalance) post source target
        else return post) = .ok b →
      b = { a with balances := b.balances } ∧
        balances b = ((pairs.filter fun (s, t) => isValidConsolidation pre s t).foldl
          (applyConsolidation pre) (balances a)) by
    obtain ⟨frame, final⟩ := run rfl fold
    refine ⟨frame, final.trans ?_⟩
    unfold balance balances
    rw [start]
  intro pairs
  induction pairs with
  | nil =>
    intro a b _ fold
    cases fold
    exact ⟨rfl, rfl⟩
  | cons pair rest ih =>
    obtain ⟨source, target⟩ := pair
    intro a b same fold
    rw [List.foldlM_cons] at fold
    obtain ⟨next, step, fold⟩ := bind_ok_iff.mp fold
    obtain ⟨x, xOk, step⟩ := bind_ok_iff.mp step
    obtain ⟨y, yOk, step⟩ := bind_ok_iff.mp step
    obtain ⟨sw, sRead, xOk⟩ := bind_ok_iff.mp xOk
    obtain ⟨so, soRead, xOk⟩ := bind_ok_iff.mp xOk
    obtain ⟨tw, tRead, yOk⟩ := bind_ok_iff.mp yOk
    obtain ⟨to', toRead, yOk⟩ := bind_ok_iff.mp yOk
    cases xOk
    cases yOk
    obtain ⟨sv, sFound, -, -, sActive, sFlag, -⟩ := record same sRead
    obtain ⟨tv, tFound, tKey, tCap, -, -, tExit⟩ := record same tRead
    have toEq : to' = tv := by
      unfold getValidator at toRead
      rw [tFound] at toRead
      exact (Except.ok.inj toRead).symm
    subst toEq
    have valid : EthLib.Consensus.isValidConsolidation (getCurrentEpoch pre)
        ⟨sw.activationEpoch, sw.slashed, sw.exitEpoch, IzarUpgrade.legacy so sw⟩
        ⟨tw.activationEpoch, tw.slashed, tw.exitEpoch, IzarUpgrade.legacy to' tw⟩ =
          isValidConsolidation pre source target := by
      unfold isValidConsolidation EthLib.Consensus.isValidConsolidation
      simp only [sFound, tFound, sActive, sFlag, tExit, IzarUpgrade.legacy, tKey, isLegacy]
      congr 3
      rw [Bool.eq_iff_iff]
      simp
    rw [valid] at step
    have stepped : next = { a with balances := next.balances } ∧ balances next =
        if isValidConsolidation pre source target then
          applyConsolidation pre (balances a) (source, target) else balances a := by
      split at step
      · rename_i holds
        rw [ite_eq_left holds]
        refine ⟨?_, (applyConsolidation_eq (cap := tw.maxEffectiveBalance) ?_ ?_ step)⟩
        · simp only [EthLib.Consensus.applyConsolidation, bind_ok_iff] at step
          obtain ⟨_, -, _, -, _, -, _, -, _, lowered, raised⟩ := step
          obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
          obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
          rfl
        · intro c cOk
          rw [tRead] at cOk
          exact (Except.ok.inj cOk).symm
        · simp [tFound, tCap]
      · rename_i fails
        rw [ite_eq_right fails]
        cases step
        exact ⟨rfl, rfl⟩
    obtain ⟨frame, amounts⟩ := stepped
    have sameNext : next.validators = s.validators := by
      rw [frame]
      exact same
    obtain ⟨frame', amounts'⟩ := ih sameNext fold
    refine ⟨?_, ?_⟩
    · rw [frame', frame]
    · rw [amounts', amounts, List.filter_cons]
      split <;> rfl

/-- **The registry of the first Izar epoch.** It is the reference registry of the Heze state. -/
theorem registry (ok : upgradeToIzar1880 config pre = .ok post) :
    -- The upgrade keeps the slot, the RANDAO mixes and the number of validators.
    post.slot = pre.slot ∧ post.randaoMixes = pre.randaoMixes ∧
    post.validators.data.size = pre.validators.data.size ∧
    -- Each validator `v` of `pre` has a record `w` and a balance `b` after the upgrade.
    ∀ i v, pre.validators.data[i]? = some v → ∃ w b,
      post.validators.data[i]? = some w ∧ post.balances.data[i]? = some b ∧
      -- The key and the sweep threshold come from its last applied registration, if any.
      w.xmssPubkey = xmssPubkey pre i v ∧ w.maxEffectiveBalance = maxEffectiveBalance pre i v ∧
      -- The activation epoch and the slashed flag stay.
      w.activationEpoch = v.activationEpoch ∧ w.slashed = v.slashed ∧
      -- A legacy validator exits at the upgrade epoch at the latest.
      --
      -- A slashed one, or one withdrawable before that epoch, keeps its exit epoch.
      w.exitEpoch = exitEpoch pre i v ∧
      -- The balance follows the consolidations, and the effective balance follows the balance.
      w.effectiveBalance.toNat = effectiveBalance pre i v ∧ b.toNat = balance pre i := by
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨epoch, epochOk, vs, vsOk, ⟨builders, payments, withdrawals⟩, -, first, firstOk, moved,
    movedOk, pending, -, partials, -, exited, exitedOk, updated, updatedOk, sets, setsOk,
    lookahead, -, window, -, rfl⟩ := ok
  have current : epoch = getCurrentEpoch pre := by
    simp only [liftArith, mapError_ok_iff] at epochOk
    exact UInt64.toNat_inj.mp <|
      (Uint64.divChecked_ok_iff.mp epochOk).2.trans (getCurrentEpoch_toNat pre).symm
  subst current
  obtain ⟨slot, slotOk, each⟩ := upgradeValidatorsToIzar_getElem? vsOk
  -- The first state has the converted registry and the old balances, slot and mixes.
  have firstEq : first.validators.data = vs.map IzarUpgrade.record ∧
      first.balances.data = pre.balances.data ∧ first.slot = pre.slot ∧
      first.randaoMixes = pre.randaoMixes := by
    unfold IzarUpgrade.initial at firstOk
    dsimp only at firstOk
    split at firstOk
    · cases firstOk
      exact ⟨rfl, rfl, rfl, rfl⟩
    · cases firstOk
  obtain ⟨registryEq, startEq, slotEq, mixesEq⟩ := firstEq
  obtain ⟨movedFrame, amounts⟩ := processConsolidations_eq slotOk vsOk registryEq startEq
    (by simpa only [bind_ok_iff, pure, Except.pure] using movedOk)
  have movedRegistry : moved.validators.data = vs.map IzarUpgrade.record := by
    rw [movedFrame]
    exact registryEq
  rw [movedRegistry] at exitedOk
  have setsFrame := upgradeAttestingSets_frame setsOk
  have updatedFrame := processEffectiveBalanceUpdates_frame updatedOk
  obtain ⟨balancesKept, updates⟩ :=
    IzarEffectiveBalance.processEffectiveBalanceUpdates_ok updatedOk
  -- The legacy exits write the exit epochs and the withdrawable epochs only.
  simp only [initiateLegacyValidatorExits, bind_ok_iff, liftArith, mapError_ok_iff] at exitedOk
  obtain ⟨withdrawable, -, exitedOk⟩ := exitedOk
  obtain ⟨exitedSize, exits⟩ := legacyValidatorExitsWith_ok_iff.mp exitedOk
  have converted := upgradeValidatorsToIzar_size vsOk
  refine ⟨?_, ?_, ?_, fun i v found => ?_⟩
  · change sets.slot = _
    rw [setsFrame, updatedFrame, movedFrame]
    exact slotEq
  · change sets.randaoMixes = _
    rw [setsFrame, updatedFrame, movedFrame]
    exact mixesEq
  · change sets.validators.data.size = _
    rw [setsFrame]
    change updated.validators.data.size = _
    rw [(sameSizes_processEffectiveBalanceUpdates updatedOk).1]
    change exited.size = _
    rw [exitedSize, Array.size_map, converted]
  have inside : i < (vs.map IzarUpgrade.record).size := by
    rw [Array.size_map, converted]
    exact (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨old, oldFound, notLegacy, isLeg⟩ := exits i inside
  obtain rfl := Option.some.inj (found.symm.trans oldFound)
  have exitInside : i < exited.size := by omega
  obtain ⟨b, r, down, up, bFound, written, downEq, upEq, rEq⟩ :=
    updates i (exited[i]'exitInside) (Array.getElem?_eq_getElem exitInside)
  -- The record before the exits.
  have recordEq : (vs.map IzarUpgrade.record)[i] = IzarUpgrade.record
      (upgradedIzarValidator preset LegacyKeccak.computeLegacyXmssPubkey
        LegacyKeccak.computeLegacyVrfRoot
        (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR)
        (lastAppliedRegistration slot (pre.validatorPqRegistrations (by decide)).data.toList
          none i) v) := by
    have read := each i
    rw [found, Option.map_some] at read
    rw [Array.getElem_map]
    exact congrArg _ (Array.getElem_eq_iff.mpr read)
  obtain ⟨key, cap, active, flag, exit, effective⟩ := upgradedRecord slotOk i v
  rw [← recordEq] at key cap active flag exit effective
  generalize (vs.map IzarUpgrade.record)[i] = w at *
  have legacyEq : IzarUpgrade.legacy v w = isLegacy pre i v := by
    unfold IzarUpgrade.legacy isLegacy
    rw [key]
  have exitedEq : exited[i].xmssPubkey = xmssPubkey pre i v ∧
      exited[i].maxEffectiveBalance = maxEffectiveBalance pre i v ∧
      exited[i].activationEpoch = v.activationEpoch ∧ exited[i].slashed = v.slashed ∧
      exited[i].exitEpoch = exitEpoch pre i v ∧
      exited[i].effectiveBalance = v.effectiveBalance := by
    cases legacyCase : isLegacy pre i v with
    | false =>
      rw [notLegacy (legacyEq.trans legacyCase)]
      refine ⟨key, cap, active, flag, ?_, effective⟩
      rw [exit, exitEpoch, ite_eq_right (by simp [legacyCase])]
    | true =>
      rw [isLeg (legacyEq.trans legacyCase)]
      have rest : ∀ date other, (legacyValidatorExit date other v w).xmssPubkey = w.xmssPubkey ∧
          (legacyValidatorExit date other v w).maxEffectiveBalance = w.maxEffectiveBalance ∧
          (legacyValidatorExit date other v w).activationEpoch = w.activationEpoch ∧
          (legacyValidatorExit date other v w).slashed = w.slashed ∧
          (legacyValidatorExit date other v w).effectiveBalance = w.effectiveBalance := by
        intro date other
        unfold legacyValidatorExit
        repeat' split
        all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨a, b, c, d, e⟩ := rest (getCurrentEpoch pre) withdrawable
      refine ⟨a.trans key, b.trans cap, c.trans active, d.trans flag, ?_, e.trans effective⟩
      unfold legacyValidatorExit exitEpoch
      by_cases slashed : v.slashed = true
      · simp [slashed, exit]
      by_cases early : v.withdrawableEpoch < getCurrentEpoch pre
      · have : ¬ getCurrentEpoch pre ≤ v.withdrawableEpoch := UInt64.not_le.mpr early
        simp [slashed, early, this, exit]
      have late := UInt64.not_lt.mp early
      by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
      · have le : getCurrentEpoch pre ≤ FAR_FUTURE_EPOCH := by
          rw [UInt64.le_iff_toNat_le]
          have := (getCurrentEpoch pre).toNat_lt
          change _ ≤ 2 ^ 64 - 1
          omega
        simp only [slashed, early, far, legacyCase, late, not_false_eq_true, and_self,
          ↓reduceIte, Bool.false_eq_true]
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_min]
        exact (Nat.min_eq_right (UInt64.le_iff_toNat_le.mp le)).symm
      · simp [slashed, early, far, legacyCase, late]
  refine ⟨{ exited[i]'exitInside with effectiveBalance := r }, b, ?_, ?_, exitedEq.1,
    exitedEq.2.1, exitedEq.2.2.1, exitedEq.2.2.2.1, exitedEq.2.2.2.2.1, ?_, ?_⟩
  · change sets.validators.data[i]? = _
    rw [setsFrame]
    exact written
  · change sets.balances.data[i]? = _
    rw [setsFrame]
    change updated.balances.data[i]? = _
    rw [balancesKept]
    exact bFound
  · change r.toNat = _
    have amount : b.toNat = balance pre i := by
      rw [← amounts]
      have read : moved.balances.data[i]? = some b := bFound
      simp [balances, read]
    have cap : maxEffectiveBalanceAtFork preset .pq (exited[i]'exitInside) =
        maxEffectiveBalance pre i v :=
      (ite_eq_left (by decide)).trans exitedEq.2.1
    rw [rEq, cap, downEq, upEq, effectiveBalance, ConsolidationRounding.updated, amount,
      exitedEq.2.2.2.2.2, UInt64.toNat_div]
    rfl
  · rw [← amounts]
    have read : moved.balances.data[i]? = some b := bFound
    simp [balances, read]

/-! ## The attesting sets -/

/-- What a state of the upgrade shares with the reference: the slot, the mixes and the registry. -/
private structure Matches (pre : BeaconState preset .hegota) (p : BeaconState preset .pq) :
    Prop where
  slot : p.slot = pre.slot
  mixes : p.randaoMixes = pre.randaoMixes
  size : p.validators.data.size = pre.validators.data.size
  each : ∀ i v, pre.validators.data[i]? = some v → ∃ w, p.validators.data[i]? = some w ∧
    w.activationEpoch = v.activationEpoch ∧ w.slashed = v.slashed ∧
    w.exitEpoch = exitEpoch pre i v ∧ w.effectiveBalance.toNat = effectiveBalance pre i v

private theorem Matches.of_upgrade (ok : upgradeToIzar1880 config pre = .ok post) :
    Matches pre post := by
  obtain ⟨slot, mixes, size, each⟩ := registry ok
  refine ⟨slot, mixes, size, fun i v found => ?_⟩
  obtain ⟨w, -, read, -, -, -, active, flag, exit, effective, -⟩ := each i v found
  exact ⟨w, read, active, flag, exit, effective⟩

private theorem Matches.epoch {p : BeaconState preset .pq} (same : Matches pre p) :
    getCurrentEpoch p = getCurrentEpoch pre := by
  simp only [getCurrentEpoch, same.slot]

private theorem Matches.seed {p : BeaconState preset .pq} (same : Matches pre p) (epoch : Epoch)
    (domain : DomainType) : getSeed p epoch domain = getSeed pre epoch domain := by
  unfold getSeed getRandaoMix
  rw [same.mixes]

/-- Two registries of one size select the same positions when their tests agree. -/
private theorem filterMap_zipIdx_congr {β : Type} {a b : Array Validator}
    {f g : Validator × Nat → Option β} (size : a.size = b.size)
    (agree : ∀ (i : Nat) (v w : Validator), a[i]? = some w → b[i]? = some v →
      f (w, i) = g (v, i)) :
    a.toList.zipIdx.filterMap f = b.toList.zipIdx.filterMap g := by
  have maps : a.toList.zipIdx.map f = b.toList.zipIdx.map g := by
    apply List.ext_getElem
    · simp [size]
    · intro i ha hb
      simp only [List.length_map, List.length_zipIdx, Array.length_toList] at ha hb
      simp only [List.getElem_map, List.getElem_zipIdx, Array.getElem_toList, Nat.zero_add]
      exact agree i _ _ (Array.getElem?_eq_getElem ha) (Array.getElem?_eq_getElem hb)
  have split : ∀ (h : Validator × Nat → Option β) l, List.filterMap h l =
      (l.map h).filterMap id := by
    intro h l
    rw [List.filterMap_map]
    rfl
  rw [split, maps, ← split]

/-- The positions that a test of the registry of `p` selects are those of the reference test. -/
private theorem Matches.indices {p : BeaconState preset .pq} (same : Matches pre p)
    {test : Validator → Bool} {test' : Nat → Validator → Bool}
    (agree : ∀ i v w, pre.validators.data[i]? = some v → p.validators.data[i]? = some w →
      test w = test' i v) {read : List ValidatorIndex}
    (ok : (p.validators.data.toList.zipIdx.filterMap fun (w, i) =>
      if test w then some i else none).mapM ofNatChecked = .ok read) :
    read = indicesOf pre test' := by
  obtain ⟨-, rfl⟩ := mapM_ofNatChecked_eq_ok_iff.mp ok
  rw [List.map_filterMap, indicesOf]
  refine filterMap_zipIdx_congr same.size fun i v w readP readPre => ?_
  dsimp only
  rw [agree i v w readPre readP]
  split <;> rfl

/-- A read of the candidates of an epoch gives those of the reference. -/
private theorem Matches.candidates {p : BeaconState preset .pq} (same : Matches pre p)
    {epoch : Epoch} {read : List ValidatorIndex} (ok : getAttestingCandidates p epoch = .ok read) :
    read = candidates pre epoch := by
  unfold getAttestingCandidates at ok
  refine same.indices (test := fun w => isActiveValidator w epoch && !w.slashed)
    (fun i v w readPre readP => ?_) (mapError_ok_iff.mp ok)
  obtain ⟨w', readP', active, flag, exit, -⟩ := same.each i v readPre
  cases readP.symm.trans readP'
  simp [isActiveValidator, isActive, active, flag, exit]

/-- The candidates of an epoch after the upgrade are those of the reference. -/
theorem candidates_eq (ok : upgradeToIzar1880 config pre = .ok post)
    -- Each position of the registry fits a validator index, as in every reachable state.
    (indexable : pre.RegistryIndexable) (epoch : Epoch) :
    getAttestingCandidates post epoch = .ok (candidates pre epoch) := by
  have same := Matches.of_upgrade ok
  suffices ∃ read, getAttestingCandidates post epoch = .ok read by
    obtain ⟨read, readOk⟩ := this
    rw [readOk, same.candidates readOk]
  unfold getAttestingCandidates
  refine ⟨_, mapError_ok_iff.mpr (mapM_ofNatChecked_eq_ok_iff.mpr ⟨fun n member => ?_, rfl⟩)⟩
  obtain ⟨⟨w, i⟩, inside, picked⟩ := List.mem_filterMap.mp member
  have found := List.mem_zipIdx_iff_getElem?.mp inside
  dsimp only at picked found
  split at picked
  · cases picked
    have lt := (Array.getElem?_eq_some_iff.mp (by simpa using found)).1
    rw [same.size] at lt
    exact Nat.lt_of_lt_of_le lt indexable
  · cases picked

/-- The effective balance at an index, read after the upgrade. -/
private theorem Matches.effective {p : BeaconState preset .pq} (same : Matches pre p)
    {i : ValidatorIndex} {b : Gwei} (read : EthLib.Consensus.effectiveBalanceAt p i = .ok b) :
    b = (IzarFirstEpoch.effectiveBalanceAt pre i).toUInt64 := by
  unfold EthLib.Consensus.effectiveBalanceAt at read
  obtain ⟨w, wOk, read⟩ := bind_ok_iff.mp read
  cases read
  unfold getValidator at wOk
  split at wOk
  · rename_i w' found
    cases wOk
    have lt := (Array.getElem?_eq_some_iff.mp found).1
    rw [same.size] at lt
    obtain ⟨w', found', -, -, -, effective⟩ := same.each i.toNat _ (Array.getElem?_eq_getElem lt)
    cases found.symm.trans found'
    unfold IzarFirstEpoch.effectiveBalanceAt
    rw [Array.getElem?_eq_getElem lt, Option.map_some, Option.getD_some, ← effective,
      Nat.toUInt64_eq, UInt64.ofNat_toNat]
  · cases wOk

/-- The upgrade core that a state of the upgrade ranks is the reference core. -/
private theorem Matches.core {p : BeaconState preset .pq} (same : Matches pre p)
    {read : List ValidatorIndex} (ok : computeUpgradeCore config p = .ok read) :
    IzarFirstEpoch.core config pre = .ok read := by
  unfold computeUpgradeCore at ok
  obtain ⟨all, allOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨eligible, eligibleOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sorted, sortedOk, ok⟩ := bind_ok_iff.mp ok
  cases ok
  have epoch := same.epoch
  have fits : ∀ i v, pre.validators.data[i]? = some v →
      (isActive pre (getCurrentEpoch pre) i v && !v.slashed) = true → i < 2 ^ 64 := by
    intro i v found holds
    unfold getAttestingCandidates at allOk
    obtain ⟨fits, -⟩ := mapM_ofNatChecked_eq_ok_iff.mp (mapError_ok_iff.mp allOk)
    obtain ⟨w, readP, active, flag, exit, -⟩ := same.each i v found
    refine fits i (List.mem_filterMap.mpr ⟨(w, i), ?_, ?_⟩)
    · exact List.mem_zipIdx_iff_getElem?.mpr (by simpa using readP)
    · dsimp only
      rw [ite_eq_left]
      simpa [isActiveValidator, isActive, active, flag, exit, epoch] using holds
  have eligibleEq : eligible = coreCandidates pre := by
    obtain ⟨each, rfl⟩ := filterMapM_except_ok eligibleOk
    have allEq := same.candidates allOk
    rw [epoch] at allEq
    subst allEq
    unfold IzarFirstEpoch.candidates coreCandidates indicesOf
    rw [List.filterMap_filterMap]
    refine filterMap_congr fun ⟨v, i⟩ inside => ?_
    have found : pre.validators.data[i]? = some v := by
      simpa using List.mem_zipIdx_iff_getElem?.mp inside
    dsimp only
    by_cases holds : (isActive pre (getCurrentEpoch pre) i v && !v.slashed) = true
    · have lt := fits i v found holds
      have index : i.toUInt64.toNat = i := toNat_toUInt64 lt
      have member : i.toUInt64 ∈ IzarFirstEpoch.candidates pre (getCurrentEpoch pre) :=
        List.mem_filterMap.mpr ⟨(v, i), inside, by dsimp only; rw [ite_eq_left holds]⟩
      have step := each _ member
      rw [ite_eq_left holds, Option.bind_some]
      generalize exceptValue _ i.toUInt64 = value at step ⊢
      obtain ⟨w, readP, -, -, exit, -⟩ := same.each i v found
      simp only [getValidator, index, readP, bind, Except.bind, pure, Except.pure, exit,
        Except.ok.injEq] at step
      rw [← step]
      simp [holds]
    · rw [ite_eq_right holds, Option.bind_none, ite_eq_right]
      intro all
      exact holds (Bool.and_eq_true_iff.mp all).1
  subst eligibleEq
  unfold IzarFirstEpoch.core sortByCoreRank at *
  obtain ⟨ranked, rankedOk, sortedOk⟩ := bind_ok_iff.mp sortedOk
  cases sortedOk
  have ranks : (coreCandidates pre).mapM (fun i => coreRank pre (getCurrentEpoch pre) i
      (IzarFirstEpoch.effectiveBalanceAt pre i).toUInt64) = .ok ranked := by
    rw [← rankedOk]
    refine mapM_congr fun i member => ?_
    obtain ⟨rank, rankOk⟩ := mapM_ok_of_mem rankedOk i member
    unfold getCoreRank at rankOk ⊢
    obtain ⟨b, bOk, -⟩ := bind_ok_iff.mp rankOk
    rw [bOk, same.effective bOk]
    unfold coreRank
    rw [epoch]
    simp only [bind, Except.bind, same.seed]
  rw [ranks]
  rfl

/-- A set of the upgrade reads only the registry, the slot and the mixes. -/
private theorem Matches.set {p : BeaconState preset .pq} (same : Matches pre p)
    {read : List ValidatorIndex} (coreOk : IzarFirstEpoch.core config pre = .ok read)
    {epoch : Epoch} {set : AttestingSet preset}
    (ok : computeUpgradeAttestingSetWith config p read epoch = .ok set) :
    attestingSet config pre epoch = .ok set := by
  unfold computeUpgradeAttestingSetWith at ok
  obtain ⟨all, allOk, ok⟩ := bind_ok_iff.mp ok
  rw [same.candidates allOk] at ok
  unfold attestingSet
  rw [coreOk]
  simp only [bind, Except.bind]
  rw [← ok]
  unfold computeAttestingSet computeOrbitIndices
  simp only [same.seed]

/-- A read of the epoch just written gives the set written, when the set is of that epoch. -/
private theorem getAttestingSet_written {s : BeaconState preset .pq} {epoch : Epoch}
    {written : AttestingSet preset}
    {ring : Vector (AttestingSet preset) preset.ATTESTING_SET_EPOCHS.toNat}
    (computed : writeCircular (s.attestingSets (by decide)) epoch written = .ok ring)
    (tag : written.epoch = epoch) :
    getAttestingSet { s with attestingSets := fun _ => ring } (by decide) epoch =
      .ok written := by
  unfold getAttestingSet
  dsimp only
  rw [readCircular_writeCircular computed]
  simp [tag, bind, Except.bind, pure, Except.pure]

/-- **The attesting sets of the first Izar epoch and the next are those of the reference.** -/
theorem attestingSet_eq (ok : upgradeToIzar1880 config pre = .ok post)
    -- The state holds the sets of three epochs, as in the mainnet and the minimal preset.
    (three : preset.ATTESTING_SET_EPOCHS = 3) {epoch : Epoch}
    -- The epoch is the upgrade epoch or the next.
    (first : epoch = getCurrentEpoch pre ∨ epoch = getCurrentEpoch pre + 1) :
    -- The reference set exists, and the upgraded state holds it.
    ∃ set, attestingSet config pre epoch = .ok set ∧
      getAttestingSet post (by decide) epoch = .ok set := by
  have whole := Matches.of_upgrade ok
  have held := RingHolds.of_upgradeToIzar1880 three ok
  obtain ⟨p, q, setsOk, fresh, eq⟩ := upgradeToIzar1880_attestingSets ok
  have frame := upgradeAttestingSets_frame setsOk
  have same : Matches pre p := by
    have parts : post.slot = p.slot ∧ post.randaoMixes = p.randaoMixes ∧
        post.validators = p.validators := by
      rw [eq, frame]
      exact ⟨rfl, rfl, rfl⟩
    exact ⟨parts.1 ▸ whole.slot, parts.2.1 ▸ whole.mixes, parts.2.2 ▸ whole.size,
      parts.2.2 ▸ whole.each⟩
  have reads : ∀ e, getAttestingSet post (by decide) e = getAttestingSet q (by decide) e := by
    intro e
    rw [eq]
    exact SetsKept.getAttestingSet_eq (SetsKept.of_eq rfl rfl) _ _
  have room := upgradeAttestingSets_next setsOk
  rw [same.epoch] at room
  have nextNat : (getCurrentEpoch pre + 1).toNat = (getCurrentEpoch pre).toNat + 1 :=
    toNat_add_of_lt (by simpa using room)
  obtain ⟨set, setOk⟩ : ∃ set, getAttestingSet post (by decide) epoch = .ok set := by
    refine (held (by decide) epoch).mpr ?_
    rw [whole.epoch]
    unfold inWindow
    rcases first with rfl | rfl
    · omega
    · omega
  refine ⟨set, ?_, setOk⟩
  rw [reads] at setOk
  -- The writes of the upgrade, one by one.
  unfold upgradeAttestingSets at setsOk
  obtain ⟨middle, middleOk, setsOk⟩ := bind_ok_iff.mp setsOk
  obtain ⟨best, bestOk, setsOk⟩ := bind_ok_iff.mp setsOk
  obtain ⟨next, nextOk, folded⟩ := bind_ok_iff.mp setsOk
  have nextEq : next = getCurrentEpoch pre + 1 := by
    have := (addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
    rw [same.epoch] at this
    exact UInt64.toNat_inj.mp (this.trans nextNat.symm)
  simp only [List.foldlM_cons, List.foldlM_nil] at folded
  obtain ⟨one, oneOk, folded⟩ := bind_ok_iff.mp folded
  obtain ⟨two, twoOk, folded⟩ := bind_ok_iff.mp folded
  cases folded
  have middleSame : Matches pre middle := by
    unfold writeUpgradePreviousSet at middleOk
    dsimp only at middleOk
    split at middleOk
    · obtain ⟨_, -, middleOk⟩ := bind_ok_iff.mp middleOk
      cases middleOk
      exact ⟨same.slot, same.mixes, same.size, same.each⟩
    · cases middleOk
      exact same
  have coreOk := middleSame.core bestOk
  have oneSame : Matches pre one := by
    rw [writeUpgradeAttestingSetWith_frame oneOk]
    exact ⟨middleSame.slot, middleSame.mixes, middleSame.size, middleSame.each⟩
  unfold writeUpgradeAttestingSetWith at oneOk twoOk
  obtain ⟨set1, set1Ok, oneOk⟩ := bind_ok_iff.mp oneOk
  obtain ⟨ring1, ring1Ok, oneOk⟩ := bind_ok_iff.mp oneOk
  obtain ⟨set2, set2Ok, twoOk⟩ := bind_ok_iff.mp twoOk
  obtain ⟨ring2, ring2Ok, twoOk⟩ := bind_ok_iff.mp twoOk
  cases oneOk
  cases twoOk
  have tag : ∀ {s : BeaconState preset .pq} {e : Epoch} {written : AttestingSet preset},
      computeUpgradeAttestingSetWith config s best e = .ok written → written.epoch = e := by
    intro s e written computed
    unfold computeUpgradeAttestingSetWith at computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    exact (computeAttestingSet_spec computed).1
  have ref1 := middleSame.set coreOk set1Ok
  have ref2 := oneSame.set coreOk set2Ok
  rcases first with rfl | rfl
  · -- The second write is of another epoch, so the read is of the first write.
    rcases getAttestingSet_of_writeCircular ring2Ok (tag set2Ok) setOk with ⟨here, -⟩ | read
    · have := congrArg UInt64.toNat (here.trans nextEq)
      omega
    · have written := getAttestingSet_written ring1Ok (tag set1Ok)
      rw [same.epoch] at written ref1
      cases read.symm.trans written
      exact ref1
  · have written := getAttestingSet_written ring2Ok (tag set2Ok)
    rw [nextEq] at written ref2
    cases setOk.symm.trans written
    exact ref2

/-- The epoch before the upgrade, one less than the upgrade epoch. -/
private theorem previous_toNat (positive : 0 < getCurrentEpoch pre) :
    (getCurrentEpoch pre - 1).toNat + 1 = (getCurrentEpoch pre).toNat := by
  have atLeast : 1 ≤ (getCurrentEpoch pre).toNat := UInt64.lt_iff_toNat_lt.mp positive
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr
    (by rw [UInt64.toNat_one]; exact atLeast))]
  simp only [UInt64.toNat_one]
  omega

/-- **The attesting set of the last Heze epoch is empty after the upgrade.** -/
theorem attestingSet_previous (ok : upgradeToIzar1880 config pre = .ok post)
    -- The state holds the sets of three epochs, as in the mainnet and the minimal preset.
    (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- The upgrade epoch is not the genesis epoch, so there is an epoch before it.
    (positive : 0 < getCurrentEpoch pre) :
    getAttestingSet post (by decide) (getCurrentEpoch pre - 1) =
      .ok (.empty (getCurrentEpoch pre - 1)) := by
  have whole := Matches.of_upgrade ok
  have before := previous_toNat positive
  obtain ⟨set, setOk⟩ : ∃ set, getAttestingSet post (by decide) (getCurrentEpoch pre - 1) =
      .ok set := by
    refine (RingHolds.of_upgradeToIzar1880 three ok (by decide) _).mpr ?_
    rw [whole.epoch]
    unfold inWindow
    omega
  obtain ⟨p, q, setsOk, fresh, eq⟩ := upgradeToIzar1880_attestingSets ok
  have epoch : getCurrentEpoch q = getCurrentEpoch pre := by
    rw [← whole.epoch, eq]
    rfl
  have read : getAttestingSet post (by decide) (getCurrentEpoch pre - 1) =
      getAttestingSet q (by decide) (getCurrentEpoch pre - 1) := by
    rw [eq]
    exact SetsKept.getAttestingSet_eq (SetsKept.of_eq rfl rfl) _ _
  rw [setOk]
  rw [read, ← epoch] at setOk
  rw [upgradeAttestingSets_previousSet setsOk (fun _ => fresh) setOk, epoch]

/-! ## The committees and the proposers -/

/-- The members that a state from Izar reads for an epoch are those of its attesting set. -/
private theorem indices_of_set {s : BeaconState preset .pq} {epoch : Epoch}
    {set : AttestingSet preset} (read : getAttestingSet s (by decide) epoch = .ok set) :
    getActiveValidatorIndicesChecked s epoch = .ok set.members := by
  unfold getActiveValidatorIndicesChecked
  rw [dite_eq_left (by decide), read]
  rfl

/-- **The committees of the first Izar epoch and the next are those of the reference.**

Both sides also fail alike; `committee_ok` says which reads succeed. -/
theorem committee_eq (ok : upgradeToIzar1880 config pre = .ok post)
    -- The state holds the sets of three epochs, as in the mainnet and the minimal preset.
    (three : preset.ATTESTING_SET_EPOCHS = 3) {slot : Slot} (index : CommitteeIndex)
    -- The slot is in the upgrade epoch or the next.
    (first : computeEpochAtSlot preset slot = getCurrentEpoch pre ∨
      computeEpochAtSlot preset slot = getCurrentEpoch pre + 1) :
    getBeaconCommittee post slot index = committee config pre slot index := by
  obtain ⟨set, setOk, read⟩ := attestingSet_eq ok three first
  unfold getBeaconCommittee committee
  dsimp only
  rw [indices_of_set read, setOk]
  simp only [bind, Except.bind, (Matches.of_upgrade ok).seed]

/-- **The proposers of the first Izar epochs are drawn on the upgraded state.**

The upgrade does not read the proposers that Heze drew. -/
theorem proposerLookahead_eq (ok : upgradeToIzar1880 config pre = .ok post) :
    initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) := by
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨_, -, _, -, ⟨_, _, _⟩, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, lookaheadOk, _, -,
    rfl⟩ := ok
  exact lookaheadOk

/-- **The payload committees after the upgrade.**

The last Heze epoch keeps the committees that Heze drew, cut to the smaller size of Izar.

So they still have members, unlike its beacon committees.

The later epochs draw theirs on the upgraded state. -/
theorem ptcWindow_eq (ok : upgradeToIzar1880 config pre = .ok post) {position : Nat}
    -- The position is in the window, which starts with the epoch before the upgrade.
    (inside : position < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) :
    -- A position of the epoch before the upgrade.
    (position < preset.SLOTS_PER_EPOCH.toNat →
      (post.ptcWindow (by decide)).elements[position].toList =
        (pre.ptcWindow (by decide)).elements[position].toList.take preset.PTC_SIZE_PQ.toNat) ∧
    -- A position from the upgrade epoch on, whose slot counts from the start of that epoch.
    (preset.SLOTS_PER_EPOCH.toNat ≤ position → ∃ slot,
      ptcWindowSlot preset (getCurrentEpoch pre) (position - preset.SLOTS_PER_EPOCH.toNat) =
        .ok slot ∧
      computePtc post slot = .ok (post.ptcWindow (by decide)).elements[position]) := by
  have epoch := (Matches.of_upgrade ok).epoch
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨_, -, vs, -, ⟨builders, payments, withdrawals⟩, -, first, firstOk, moved,
    movedOk, _, -, _, -, exited, -, updated, updatedOk, sets, setsOk,
    _, -, window, windowOk, rfl⟩ := ok
  obtain ⟨kept, redrawn⟩ := redrawUpgradePtcWindow_getElem windowOk inside
  refine ⟨fun before => ?_, fun after => ?_⟩
  · change window.elements[position].toList = _
    rw [kept before]
    change (sets.ptcWindow _).elements[position].toList = _
    have movedFrame : moved.ptcWindow = first.ptcWindow := by
      simp only [processConsolidations, processConsolidationsWith, bind_ok_iff] at movedOk
      obtain ⟨_, -, folded⟩ := movedOk
      refine foldlM_ok_invariant (fun s => s.ptcWindow = first.ptcWindow) ?_ rfl folded
      rintro s ⟨source, target⟩ t held step
      simp only [bind_ok_iff] at step
      obtain ⟨_, -, _, -, step⟩ := step
      split at step
      · simp only [EthLib.Consensus.applyConsolidation, bind_ok_iff] at step
        obtain ⟨_, -, _, -, _, -, _, -, _, lowered, raised⟩ := step
        obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
        obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
        exact held
      · cases step
        exact held
    have windowEq : sets.ptcWindow = first.ptcWindow := by
      rw [upgradeAttestingSets_frame setsOk]
      change updated.ptcWindow = _
      rw [processEffectiveBalanceUpdates_frame updatedOk]
      exact movedFrame
    rw [windowEq]
    unfold IzarUpgrade.initial at firstOk
    dsimp only at firstOk
    split at firstOk
    · cases firstOk
      have cut : ∀ {m k : Nat} (v : Vector ValidatorIndex m) (n : Nat) (h : min n m = k),
          (Vector.cast h (v.take n)).toList = v.toList.take n := fun v n h => by
        rw [Vector.toList_cast, Vector.toList_take]
      simp only [Serialization.Ssz.RootedVector.elements_ofVector, Vector.getElem_map]
      exact cut _ _ _
    · cases firstOk
  · obtain ⟨slot, slotOk, computed⟩ := redrawn after
    exact ⟨slot, epoch ▸ slotOk, computed⟩

/-- Every step of a fold that appends what each input gives has succeeded. -/
private theorem each_of_append_fold {f : Nat → Except AccessorError (Array ValidatorIndex)} :
    ∀ {inputs : List Nat} {start result : Array ValidatorIndex},
      inputs.foldlM (fun members i => do return members ++ (← f i)) start = .ok result →
        ∀ i ∈ inputs, ∃ committee, f i = .ok committee
  | [], _, _, _ => nofun
  | i :: rest, start, result, ok => by
    rw [List.foldlM_cons] at ok
    obtain ⟨next, step, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨committee, found, -⟩ := bind_ok_iff.mp step
    intro j member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨committee, found⟩
    · exact each_of_append_fold ok j later

/-- A successful upgrade has a slot in each epoch. -/
private theorem slots_pos (ok : upgradeToIzar1880 config pre = .ok post) :
    0 < preset.SLOTS_PER_EPOCH.toNat := by
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at ok
  obtain ⟨_, divided, -⟩ := ok
  exact Nat.pos_of_ne_zero fun zero =>
    (divChecked_ok_iff.mp divided).1 (UInt64.toNat_inj.mp (by simpa using zero))

/-- **Each committee of the epochs that the upgrade draws can be read.**

These are the upgrade epoch and the `MIN_SEED_LOOKAHEAD` epochs after it. -/
theorem committee_ok (ok : upgradeToIzar1880 config pre = .ok post) {slot : Slot}
    -- The slot is not before the upgrade epoch.
    (start : getCurrentEpoch pre ≤ computeEpochAtSlot preset slot)
    -- The slot is at most `MIN_SEED_LOOKAHEAD` epochs after the upgrade epoch.
    (last : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat) :
    -- The epoch has a count of committees in each slot, and each of them can be read.
    ∃ count, getCommitteeCountPerSlotChecked post (computeEpochAtSlot preset slot) = .ok count ∧
      ∀ index < count, ∃ committee, getBeaconCommittee post slot index = .ok committee := by
  have positive := slots_pos ok
  have startNat := UInt64.le_iff_toNat_le.mp start
  have epochNat : (computeEpochAtSlot preset slot).toNat =
      slot.toNat / preset.SLOTS_PER_EPOCH.toNat := UInt64.toNat_div ..
  set n := preset.SLOTS_PER_EPOCH.toNat with nEq
  set e := (getCurrentEpoch pre).toNat with eEq
  rw [epochNat] at startNat last
  have split := Nat.div_add_mod slot.toNat n
  have remainder := Nat.mod_lt slot.toNat positive
  obtain ⟨offset, offsetEq⟩ := Nat.exists_eq_add_of_le startNat
  have offsetLe : offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat := by omega
  let position := n * offset + slot.toNat % n
  have inside : n + position < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * n := by
    have := Nat.mul_le_mul_left n offsetLe
    have expand : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * n =
        n * preset.MIN_SEED_LOOKAHEAD.toNat + 2 * n := by
      rw [Nat.add_mul, Nat.mul_comm n]
    omega
  obtain ⟨read, slotOk, computed⟩ := (ptcWindow_eq ok inside).2 (Nat.le_add_right _ _)
  rw [← nEq, Nat.add_sub_cancel_left] at slotOk
  have same : read = slot := by
    apply UInt64.toNat_inj.mp
    unfold ptcWindowSlot at slotOk
    simp only [liftArith, mapError_ok_iff, bind_ok_iff] at slotOk
    obtain ⟨epoch, epochOk, first, firstOk, slotOk⟩ := slotOk
    have slotNat := slot.toNat_lt
    have quotient : position / n = offset := by
      rw [Nat.mul_add_div positive, Nat.div_eq_of_lt remainder, Nat.add_zero]
    have rest : position % n = slot.toNat % n := by
      rw [Nat.mul_add_mod, Nat.mod_mod]
    rw [← nEq, quotient] at epochOk
    rw [← nEq, rest] at slotOk
    have offsetNat : offset.toUInt64.toNat = offset :=
      toNat_toUInt64 (by have := preset.MIN_SEED_LOOKAHEAD.toNat_lt; omega)
    have restNat : (slot.toNat % n).toUInt64.toNat = slot.toNat % n := toNat_toUInt64 (by omega)
    have one := (addChecked_ok_iff.mp epochOk).2
    have two := (computeStartSlotAtEpoch_ok_iff.mp firstOk).2
    have three := (addChecked_ok_iff.mp slotOk).2
    rw [three, restNat, two, one, offsetNat, ← nEq, ← eEq, ← offsetEq, Nat.mul_comm]
    exact split
  subst same
  unfold computePtc at computed
  obtain ⟨epochSeed, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨count, countOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨active, shuffled⟩, shuffleOk, computed⟩ := bind_ok_iff.mp computed
  unfold computePtcOf at computed
  obtain ⟨members, membersOk, -⟩ := bind_ok_iff.mp computed
  refine ⟨count, countOk, fun index below => ?_⟩
  have countEq := Except.ok.inj
    (countOk.symm.trans (getCommitteeCountPerSlotChecked_of_attesterShuffle shuffleOk))
  rw [getBeaconCommittee_eq_of_attesterShuffle shuffleOk, ← countEq]
  unfold slotCommitteeMembersOf at membersOk
  obtain ⟨committee, found⟩ := each_of_append_fold
    (f := fun i => beaconCommitteeOf preset read i.toUInt64 count active shuffled) membersOk
    index.toNat (List.mem_range.mpr (UInt64.lt_iff_toNat_lt.mp below))
  exact ⟨committee, by simpa [Nat.toUInt64_eq] using found⟩

/-- **A slot of the last Heze epoch has one committee after the upgrade, and it is empty.** -/
theorem committee_previous (ok : upgradeToIzar1880 config pre = .ok post)
    -- The state holds the sets of three epochs, as in the mainnet and the minimal preset.
    (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- The history of mixes is longer than the seed lookahead, as in every preset.
    (history : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The upgrade epoch is not the genesis epoch, so there is an epoch before it.
    (positive : 0 < getCurrentEpoch pre) {slot : Slot}
    -- The slot is in the epoch before the upgrade.
    (last : computeEpochAtSlot preset slot = getCurrentEpoch pre - 1) :
    -- The count of committees in each slot is one, and committee 0 is empty.
    getCommitteeCountPerSlotChecked post (getCurrentEpoch pre - 1) = .ok 1 ∧
      getBeaconCommittee post slot 0 = .ok #[] := by
  have read := indices_of_set (attestingSet_previous ok three positive)
  have nobody : (AttestingSet.empty (getCurrentEpoch pre - 1) :
      AttestingSet preset).members = [] := by
    simp [AttestingSet.members_eq_mergeSort, AttestingSet.empty]
  rw [nobody] at read
  have one : committeeCountOf preset 0 = 1 := by
    unfold committeeCountOf
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_max, UInt64.toNat_min]
  have counted : ofNatChecked ([] : List ValidatorIndex).length = .ok 0 := rfl
  refine ⟨?_, ?_⟩
  · simp only [getCommitteeCountPerSlotChecked, read, counted, one, liftArith, Except.mapError,
      bind, Except.bind, pure, Except.pure]
  -- The seed of the epoch before is as readable as that of the upgrade epoch.
  obtain ⟨seed, seedOk⟩ : ∃ seed, getSeed post (getCurrentEpoch pre - 1)
      DOMAIN_BEACON_ATTESTER = .ok seed := by
    refine getSeed_ok _ ?_ history
    obtain ⟨set, setOk, -⟩ := attestingSet_eq ok three (.inl rfl)
    unfold attestingSet computeAttestingSet computeOrbitIndices at setOk
    obtain ⟨_, -, setOk⟩ := bind_ok_iff.mp setOk
    obtain ⟨_, orbitOk, -⟩ := bind_ok_iff.mp setOk
    obtain ⟨_, seedOk, -⟩ := bind_ok_iff.mp orbitOk
    unfold getSeed at seedOk
    obtain ⟨_, shifted, -⟩ := bind_ok_iff.mp seedOk
    obtain ⟨_, sumOk, -⟩ := bind_ok_iff.mp (mapError_ok_iff.mp shifted)
    have room := (addChecked_ok_iff.mp sumOk).1
    have := previous_toNat positive
    omega
  have positiveSlots := slots_pos ok
  have remainder : (slot % preset.SLOTS_PER_EPOCH).toNat < preset.SLOTS_PER_EPOCH.toNat := by
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ positiveSlots
  have small := preset.SLOTS_PER_EPOCH.toNat_lt
  have product : ∀ n : UInt64, mulChecked n 1 = .ok n := fun n => mulChecked_ok_iff.mpr
    ⟨by rw [UInt64.toNat_one, Nat.mul_one]; exact n.toNat_lt,
      by rw [UInt64.toNat_one, Nat.mul_one]⟩
  have sum : ∀ n : UInt64, addChecked n 0 = .ok n := fun n => addChecked_ok_iff.mpr
    ⟨by rw [UInt64.toNat_zero, Nat.add_zero]; exact n.toNat_lt,
      by rw [UInt64.toNat_zero, Nat.add_zero]⟩
  have total : ∀ n : UInt64, mulChecked 1 n = .ok n := fun n => mulChecked_ok_iff.mpr
    ⟨by rw [UInt64.toNat_one, Nat.one_mul]; exact n.toNat_lt,
      by rw [UInt64.toNat_one, Nat.one_mul]⟩
  have cut : computeCommittee preset #[] seed (slot % preset.SLOTS_PER_EPOCH)
      preset.SLOTS_PER_EPOCH = .ok #[] := by
    unfold computeCommittee
    simp only [List.size_toArray, List.length_nil, Nat.zero_mul, Nat.zero_div, Nat.lt_irrefl,
      false_and, ↓reduceIte, pure_bind]
    refine shuffledCommittee_eq_ok_iff.mpr ⟨fun zero => ?_, by omega, by simp, by simp, ?_,
      by simp⟩
    · rw [zero] at positiveSlots
      simp at positiveSlots
    · simp [Shuffle.committeeSize]
  simp only [getBeaconCommittee, last, read, counted, one, seedOk, product, sum, total, cut,
    liftArith, Except.mapError, bind, Except.bind]

/-! ## The totals -/

/-- The effective balance of a position after the upgrade is that of the reference. -/
private theorem balanceAt_eq (ok : upgradeToIzar1880 config pre = .ok post) (i : ValidatorIndex) :
    balanceAt post i.toNat = effectiveBalanceAt pre i := by
  have same := Matches.of_upgrade ok
  unfold balanceAt effectiveBalanceAt
  cases found : pre.validators.data[i.toNat]? with
  | none =>
    have : post.validators.data[i.toNat]? = none := by
      rw [Array.getElem?_eq_none_iff] at found ⊢
      rw [same.size]
      exact found
    simp [this]
  | some v =>
    obtain ⟨w, read, -, -, -, effective⟩ := same.each _ v found
    simp [read, effective]

/-- The checked total of a list of distinct positions is that of the reference. -/
private theorem isTotal (ok : upgradeToIzar1880 config pre = .ok post)
    {indices : List ValidatorIndex} (distinct : indices.Nodup)
    (inRange : ∀ i ∈ indices, i.toNat < post.validators.data.size) :
    IsTotal preset (stakeOf pre indices) (getTotalBalance post indices) := by
  intro total
  rw [getTotalBalance_ok_iff_stake]
  have sum : Models.stake (fun i : ValidatorIndex => balanceAt post i.toNat) indices.toFinset =
      stakeOf pre indices := by
    unfold Models.stake stakeOf
    rw [List.sum_toFinset _ distinct]
    exact congrArg _ (List.map_congr_left fun i _ => balanceAt_eq ok i)
  rw [sum]
  exact ⟨fun all => all.2, fun all => ⟨inRange, all⟩⟩

/-- The reference lists are in the registry and repeat no index. -/
private theorem indicesOf_spec (indexable : pre.RegistryIndexable)
    (test : Nat → Validator → Bool) :
    (indicesOf pre test).Nodup ∧ ∀ i ∈ indicesOf pre test, i.toNat < pre.validators.data.size := by
  have place : ∀ {v : Validator} {i : Nat}, (v, i) ∈ pre.validators.data.toList.zipIdx →
      i < pre.validators.data.size := fun inside =>
    (Array.getElem?_eq_some_iff.mp
      (by simpa using List.mem_zipIdx_iff_getElem?.mp inside)).1
  have fits : ∀ {i : Nat}, i < pre.validators.data.size → i.toUInt64.toNat = i := fun lt =>
    toNat_toUInt64 (Nat.lt_of_lt_of_le lt indexable)
  constructor
  · have positions : indicesOf pre test = (pre.validators.data.toList.zipIdx.filterMap
        fun (v, i) => if test i v then some i else none).map Nat.toUInt64 := by
      rw [List.map_filterMap, indicesOf]
      refine filterMap_congr fun ⟨v, i⟩ _ => ?_
      dsimp only
      split <;> rfl
    rw [positions]
    refine List.Nodup.map_on (fun x member y member' same => ?_) ?_
    · have lt : ∀ z ∈ pre.validators.data.toList.zipIdx.filterMap
          (fun (v, i) => if test i v then some i else none), z < pre.validators.data.size := by
        intro z inside
        obtain ⟨⟨v, i⟩, found, picked⟩ := List.mem_filterMap.mp inside
        dsimp only at picked
        split at picked
        · cases picked
          exact place found
        · cases picked
      rw [← fits (lt x member), same, fits (lt y member')]
    · refine List.Nodup.sublist (filterMap_sublist_map (h := Prod.snd) fun x _ => ?_) ?_
      · dsimp only
        split <;> simp
      · rw [List.zipIdx_map_snd]
        exact List.nodup_range' ..
  · intro i member
    obtain ⟨⟨v, j⟩, found, picked⟩ := List.mem_filterMap.mp member
    dsimp only at picked
    split at picked
    · cases picked
      rw [fits (place found)]
      exact place found
    · cases picked

/-- **The three totals of the first Izar epoch.**

`get_total_active_stake` counts every active validator, a slashed one too.

`get_total_core_balance` counts the core.

`get_total_active_balance` counts the core and the orbit. -/
theorem totals (ok : upgradeToIzar1880 config pre = .ok post)
    -- The state holds the sets of three epochs, as in the mainnet and the minimal preset.
    (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- Each position of the registry fits a validator index, as in every reachable state.
    (indexable : pre.RegistryIndexable) :
    -- The reference has a set for the upgrade epoch.
    ∃ set, attestingSet config pre (getCurrentEpoch pre) = .ok set ∧
      -- The base reward reads the total over every validator active in that epoch.
      IsTotal preset (stakeOf pre (indicesOf pre (isActive pre (getCurrentEpoch pre))))
        (getTotalActiveStake post) ∧
      -- Justification reads the total over the core of the set.
      IsTotal preset (stakeOf pre set.core.data.toList) (getTotalCoreBalance post (by decide)) ∧
      -- The churn limits and the slashing penalties read the total over the core and the orbit.
      IsTotal preset (stakeOf pre set.members) (getTotalActiveBalance post) := by
  have same := Matches.of_upgrade ok
  obtain ⟨set, setOk, read⟩ := attestingSet_eq ok three (.inl rfl)
  have formed := upgradeToIzar1880_attestingSetsWellFormed ok
  have distinct := formed.nodup (by decide) _ _ read
  have inRange := formed.inRange (by decide) _ _ read
  have membersPerm : set.members.Perm (set.core.data.toList ++ set.orbit.data.toList) := by
    rw [AttestingSet.members_eq_mergeSort]
    exact List.mergeSort_perm _ _
  refine ⟨set, setOk, ?_, ?_, ?_⟩
  · -- The checked list of the active positions is the reference list.
    have positions : ∀ n ∈ post.validators.data.toList.zipIdx.filterMap (fun (validator, index) =>
        if isActiveValidator validator (getCurrentEpoch pre) then some index else none),
          n < 2 ^ 64 := by
      intro n member
      obtain ⟨⟨w, i⟩, inside, picked⟩ := List.mem_filterMap.mp member
      have found := List.mem_zipIdx_iff_getElem?.mp inside
      dsimp only at picked found
      split at picked
      · cases picked
        have lt := (Array.getElem?_eq_some_iff.mp (by simpa using found)).1
        rw [same.size] at lt
        exact Nat.lt_of_lt_of_le lt indexable
      · cases picked
    have listOk := mapM_ofNatChecked_eq_ok_iff.mpr ⟨positions, rfl⟩
    have listEq := same.indices (test := fun w => isActiveValidator w (getCurrentEpoch pre))
      (test' := isActive pre (getCurrentEpoch pre)) (fun i v w readPre readP => by
        obtain ⟨w', readP', active, -, exit, -⟩ := same.each i v readPre
        cases readP.symm.trans readP'
        simp [isActiveValidator, isActive, active, exit]) listOk
    have total : getTotalActiveStake post = getTotalBalance post
        (indicesOf pre (isActive pre (getCurrentEpoch pre))) := by
      unfold getTotalActiveStake
      dsimp only
      rw [same.epoch, listOk, ← listEq]
      rfl
    rw [total]
    obtain ⟨once, inside⟩ := indicesOf_spec indexable (isActive pre (getCurrentEpoch pre))
    exact isTotal ok once fun i member => same.size ▸ inside i member
  · have total : getTotalCoreBalance post (by decide) =
        getTotalBalance post set.core.data.toList := by
      unfold getTotalCoreBalance
      rw [same.epoch, read]
      rfl
    rw [total]
    exact isTotal ok (List.nodup_append.mp (membersPerm.nodup_iff.mp distinct)).1
      fun i member => inRange i (membersPerm.mem_iff.mpr (List.mem_append_left _ member))
  · have total : getTotalActiveBalance post = getTotalBalance post set.members := by
      unfold getTotalActiveBalance
      rw [same.epoch, indices_of_set read]
      rfl
    rw [total]
    exact isTotal ok distinct inRange

/-- **The churn limits of the first Izar epoch, when read,** use the core and orbit total. -/
theorem churn_eq (ok : upgradeToIzar1880 config pre = .ok post)
    -- The state holds the sets of three epochs, as in the mainnet and the minimal preset.
    (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- Each position of the registry fits a validator index, as in every reachable state.
    (indexable : pre.RegistryIndexable) :
    -- The reference has a set for the upgrade epoch.
    ∃ set, attestingSet config pre (getCurrentEpoch pre) = .ok set ∧
      -- `total` is `get_total_active_balance`, and `whole` rounds down to an increment.
      let total := max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (stakeOf pre set.members)
      let whole := fun x : Nat => x - x % preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      let exits := whole (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
        (total / config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat))
      -- The churn of exits.
      (∀ churn, getExitChurnLimit config post = .ok churn → churn.toNat = exits) ∧
      -- The churn of activations is that of exits up to a maximum.
      (∀ churn, getActivationChurnLimit config post = .ok churn → churn.toNat =
        min config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat exits) ∧
      -- The churn of consolidations.
      ∀ churn, getConsolidationChurnLimit config post = .ok churn → churn.toNat =
        whole (total / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat) := by
  obtain ⟨set, setOk, -, -, read⟩ := totals ok three indexable
  refine ⟨set, setOk, ?_⟩
  intro total whole exits
  have exitsEq : ∀ churn, getExitChurnLimit config post = .ok churn → churn.toNat = exits := by
    intro churn churnOk
    obtain ⟨value, valueOk, -, rounded⟩ := getExitChurnLimit_ok_iff.mp churnOk
    rw [toNat_roundToIncrement rounded, UInt64.toNat_max, UInt64.toNat_div,
      ((read value).mp valueOk).2]
  refine ⟨exitsEq, fun churn churnOk => ?_, fun churn churnOk => ?_⟩
  · unfold getActivationChurnLimit at churnOk
    obtain ⟨limit, limitOk, churnOk⟩ := bind_ok_iff.mp churnOk
    cases churnOk
    rw [UInt64.toNat_min, exitsEq limit limitOk]
  · obtain ⟨value, valueOk, -, rounded⟩ :=
      (getConsolidationChurnLimit_ok_iff_of_gloas (by decide)).mp churnOk
    rw [toNat_roundToIncrement rounded, UInt64.toNat_div, ((read value).mp valueOk).2]

/-- **The base reward per increment of the first Izar epoch, when read,** uses all active stake. -/
theorem baseRewardPerIncrement_eq (ok : upgradeToIzar1880 config pre = .ok post)
    -- The state holds the sets of three epochs, as in the mainnet and the minimal preset.
    (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- Each position of the registry fits a validator index, as in every reachable state.
    (indexable : pre.RegistryIndexable)
    -- The base reward reads `total`.
    {total reward : Gwei} (read : getBaseRewardTotal config post = .ok total)
    -- The base reward per increment is `reward`.
    (paid : getBaseRewardPerIncrement preset total = .ok reward) :
    -- The increment times the factor, divided by the root of the stake of all active validators.
    reward.toNat = preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat /
      (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        (stakeOf pre (indicesOf pre (isActive pre (getCurrentEpoch pre))))).sqrt := by
  obtain ⟨-, -, all, -⟩ := totals ok three indexable
  have value := ((all total).mp read).2
  unfold getBaseRewardPerIncrement at paid
  simp only [liftArith, mapError_ok_iff, bind_ok_iff] at paid
  obtain ⟨product, productOk, divided⟩ := paid
  rw [(divChecked_ok_iff.mp divided).2, (mulChecked_ok_iff.mp productOk).2,
    toNat_integerSquareroot, value]

/-- **The last Heze epoch has a target balance of one increment after the upgrade.**

No vote for it counts, whatever its participation flags say. -/
theorem coreTarget_previous (ok : upgradeToIzar1880 config pre = .ok post)
    -- The state holds the sets of three epochs, as in the mainnet and the minimal preset.
    (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- The upgrade epoch is not the genesis epoch, so there is an epoch before it.
    (positive : 0 < getCurrentEpoch pre) :
    getCoreTargetBalance post (by decide) (getCurrentEpoch pre - 1) =
      .ok preset.EFFECTIVE_BALANCE_INCREMENT := by
  have same := Matches.of_upgrade ok
  have empty := attestingSet_previous ok three positive
  have read := indices_of_set empty
  have nobody : (AttestingSet.empty (getCurrentEpoch pre - 1) :
      AttestingSet preset).members = [] := by
    simp [AttestingSet.members_eq_mergeSort, AttestingSet.empty]
  rw [nobody] at read
  have previous : getPreviousEpoch post = getCurrentEpoch pre - 1 := by
    unfold getPreviousEpoch
    rw [same.epoch]
    apply UInt64.toNat_inj.mp
    have := previous_toNat positive
    rw [toNat_saturatingSub]
    simp only [UInt64.toNat_one]
    omega
  unfold getCoreTargetBalance getUnslashedParticipatingIndices
  simp only [previous, read, empty, bind, Except.bind, pure, Except.pure, List.mapM_nil, true_or,
    ↓reduceIte, List.filter_nil, List.map_nil]
  exact getTotalBalance_ok_iff_stake.mpr
    ⟨by simp, by simp [Models.stake], by simp [Models.stake]⟩

/-! ## The rest of the first epoch -/

variable {checks : SignatureChecks}

/-- What the blocks and the slots inside one epoch keep of a state `s`. -/
private structure Kept (s t : BeaconState preset .pq) : Prop where
  epoch : getCurrentEpoch t = getCurrentEpoch s
  sets : SetsKept s t
  effective : EffectiveKept s t
  grows : s.validators.data.size ≤ t.validators.data.size
  active : ActiveKept (getCurrentEpoch s) s t
  mixes : MixesKeptBut (getCurrentEpoch s) s t

private theorem Kept.refl (s : BeaconState preset .pq) : Kept s s :=
  ⟨rfl, SetsKept.refl s, EffectiveKept.refl s, Nat.le_refl _, ActiveKept.refl _ _,
    fun _ _ => rfl⟩

private theorem Kept.trans {s m t : BeaconState preset .pq} (one : Kept s m) (two : Kept m t) :
    Kept s t :=
  ⟨two.epoch.trans one.epoch, one.sets.trans two.sets,
    EffectiveKept.trans one.effective two.effective one.grows, one.grows.trans two.grows,
    one.active.trans (one.epoch ▸ two.active),
    fun e apart => (two.mixes e (one.epoch ▸ apart)).trans (one.mixes e apart)⟩

private theorem Kept.of_block {engine : ExecutionEngine preset .pq}
    {block : BeaconBlock preset .pq} {s t : BeaconState preset .pq}
    (ok : processBlock config checks engine s block = .ok t) : Kept s t := by
  have frame := frame_processBlock ok
  exact ⟨frame.epochs.1, setsKept_processBlock ok, effectiveKept_processBlock ok,
    frame.registryGrows,
    (activeKept_processBlock ok).mono (getCurrentEpoch_le_activityFixedEpoch s),
    mixesKeptBut_processBlock ok⟩

private theorem Kept.of_run {s : BeaconState preset .pq} {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, s⟩ y)
    (same : getCurrentEpoch y.state = getCurrentEpoch s) :
    ∃ t : BeaconState preset .pq, y = ⟨.pq, t⟩ ∧ Kept s t :=
  Run.induction_of_same_epoch
    (fun z _ => ∃ t : BeaconState preset .pq, z = ⟨.pq, t⟩ ∧ Kept s t)
    ⟨s, rfl, Kept.refl s⟩
    (fun _ _ _ ok _ prior => by
      obtain ⟨m, eq, kept⟩ := prior
      cases eq
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact ⟨_, rfl, kept.trans (.of_block blockRun.processedOk)⟩)
    (fun _ _ last cachedOk epoch prior => by
      obtain ⟨m, rfl, kept⟩ := prior
      subst last
      obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
      exact ⟨_, rfl, kept.trans ⟨epoch, SetsKept.of_eq rfl rfl, effectiveKept_data rfl,
        Nat.le_refl _, ActiveKept.of_validators rfl _, fun _ _ => rfl⟩⟩)
    run same

/-- The total of a list of positions of `s` is the same in a state that keeps `s`. -/
private theorem Kept.total {s t : BeaconState preset .pq} (kept : Kept s t)
    {indices : List ValidatorIndex} (inRange : ∀ i ∈ indices, i.toNat < s.validators.data.size) :
    getTotalBalance t indices = getTotalBalance s indices := by
  have none : ∀ u : BeaconState preset .pq, s.validators.data.size ≤ u.validators.data.size →
      indices.find? (u.validators.data.size ≤ ·.toNat) = none := by
    intro u grows
    apply List.find?_eq_none.mpr
    intro i member
    have := inRange i member
    simp only [decide_eq_true_eq]
    omega
  have sum : Models.stake (fun i => balanceAt t i.toNat) indices.toFinset =
      Models.stake (fun i => balanceAt s i.toNat) indices.toFinset :=
    Finset.sum_congr rfl fun i member =>
      kept.effective i.toNat (inRange i (List.mem_toFinset.mp member))
  simp only [getTotalBalance, none t kept.grows, none s (Nat.le_refl _),
    sumMarked_markIndices_eq_stake, sum]

/-- The active positions of a registry are the positions below its size that are active. -/
private theorem activePositions (s : BeaconState preset .pq) (epoch : Epoch) :
    (s.validators.data.toList.zipIdx.filterMap fun (v, i) =>
      if isActiveValidator v epoch then some i else none) =
        (List.range s.validators.data.size).filter (isActiveAt s epoch) := by
  have places : List.range s.validators.data.size =
      s.validators.data.toList.zipIdx.map Prod.snd := by
    rw [List.zipIdx_map_snd, List.range_eq_range', Array.length_toList]
  rw [places, ← List.filterMap_eq_filter, List.filterMap_map]
  refine filterMap_congr fun ⟨v, i⟩ inside => ?_
  have found : s.validators.data[i]? = some v := by
    simpa using List.mem_zipIdx_iff_getElem?.mp inside
  simp [isActiveAt, found, Option.guard]

/-- A state that keeps `s` has the active positions of `s` in the epoch. -/
private theorem Kept.positions {s t : BeaconState preset .pq} (kept : Kept s t) :
    (List.range t.validators.data.size).filter (isActiveAt t (getCurrentEpoch s)) =
      (List.range s.validators.data.size).filter (isActiveAt s (getCurrentEpoch s)) := by
  have test : isActiveAt t (getCurrentEpoch s) = isActiveAt s (getCurrentEpoch s) :=
    funext fun i => kept.active _ (UInt64.le_refl _) i
  obtain ⟨more, moreEq⟩ := Nat.exists_eq_add_of_le kept.grows
  have none : ((List.range more).map (s.validators.data.size + ·)).filter
      (isActiveAt s (getCurrentEpoch s)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun i member => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp member
    simp [isActiveAt]
  rw [test, moreEq, List.range_add, List.filter_append, none, List.append_nil]

/-- **The blocks and the slots inside the first Izar epoch keep these reads.**

They keep every attesting set, the committees of the three epochs in use, and the three totals. -/
theorem kept_in_epoch (ok : upgradeToIzar1880 config pre = .ok post)
    -- The seed of an epoch reads the mix two epochs back, as in every preset.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The history of mixes is longer than three epochs, as in every preset.
    (history : 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Slots and blocks lead from the upgraded state to `after`.
    {after : BeaconState preset .pq} (run : Run config checks ⟨.pq, post⟩ ⟨.pq, after⟩)
    -- The run ends in the upgrade epoch.
    (same : getCurrentEpoch after = getCurrentEpoch pre) :
    -- Every read of an attesting set stays.
    (∀ epoch, getAttestingSet after (by decide) epoch = getAttestingSet post (by decide) epoch) ∧
      -- Every committee of the epoch before the upgrade, the upgrade epoch and the next stays.
      (∀ slot index,
        (getCurrentEpoch pre).toNat ≤ (computeEpochAtSlot preset slot).toNat + 1 →
        (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch pre).toNat + 1 →
          getBeaconCommittee after slot index = getBeaconCommittee post slot index) ∧
      -- The three totals stay.
      getTotalActiveStake after = getTotalActiveStake post ∧
      getTotalCoreBalance after (by decide) = getTotalCoreBalance post (by decide) ∧
      getTotalActiveBalance after = getTotalActiveBalance post := by
  have whole := Matches.of_upgrade ok
  obtain ⟨t, eq, kept⟩ := Kept.of_run run (same.trans whole.epoch.symm)
  cases eq
  have formed := upgradeToIzar1880_attestingSetsWellFormed ok
  have reads := fun epoch => kept.sets.getAttestingSet_eq (by decide) epoch
  have indices : ∀ epoch, getActiveValidatorIndicesChecked after epoch =
      getActiveValidatorIndicesChecked post epoch := by
    intro epoch
    unfold getActiveValidatorIndicesChecked
    rw [dite_eq_left (by decide), dite_eq_left (by decide), reads]
  refine ⟨reads, fun slot index low high => ?_, ?_, ?_, ?_⟩
  · -- The seeds read a mix that no block of the epoch writes.
    have seed : getSeed after (computeEpochAtSlot preset slot) DOMAIN_BEACON_ATTESTER =
        getSeed post (computeEpochAtSlot preset slot) DOMAIN_BEACON_ATTESTER := by
      refine getSeed_eq_of_mix _ fun shifted shiftedEq => kept.mixes shifted fun clash => ?_
      have clash := congrArg UInt64.toNat clash
      rw [UInt64.toNat_mod, UInt64.toNat_mod, whole.epoch] at clash
      rw [lookahead, UInt64.toNat_one] at shiftedEq
      exact Nat.mod_ne_of_sub_lt (low := (getCurrentEpoch pre).toNat) (high := shifted.toNat)
        (length := preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) (by omega) (by omega) clash
    unfold getBeaconCommittee
    simp only [indices, seed]
  · unfold getTotalActiveStake
    dsimp only
    rw [activePositions, activePositions, kept.epoch, kept.positions]
    cases listOk : ((List.range post.validators.data.size).filter
        (isActiveAt post (getCurrentEpoch post))).mapM ofNatChecked with
    | error => rfl
    | ok list =>
      obtain ⟨fits, rfl⟩ := mapM_ofNatChecked_eq_ok_iff.mp listOk
      refine kept.total fun i member => ?_
      obtain ⟨n, inside, rfl⟩ := List.mem_map.mp member
      rw [toNat_toUInt64 (fits n inside)]
      exact List.mem_range.mp (List.mem_filter.mp inside).1
  · unfold getTotalCoreBalance
    rw [kept.epoch, reads]
    cases read : getAttestingSet post (by decide) (getCurrentEpoch post) with
    | error => rfl
    | ok set =>
      refine kept.total fun i member => formed.inRange (by decide) _ _ read i ?_
      rw [AttestingSet.members_eq_mergeSort]
      exact (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_append_left _ member)
  · unfold getTotalActiveBalance
    rw [kept.epoch, indices]
    cases read : getAttestingSet post (by decide) (getCurrentEpoch post) with
    | error =>
      unfold getActiveValidatorIndicesChecked
      rw [dite_eq_left (by decide), read]
      rfl
    | ok set =>
      rw [indices_of_set read]
      exact kept.total (formed.inRange (by decide) _ _ read)

end EthLib.Consensus.IzarFirstEpoch
