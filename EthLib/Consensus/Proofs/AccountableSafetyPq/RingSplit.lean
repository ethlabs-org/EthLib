module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowExits
public import EthLib.Consensus.Proofs.StakeChurn
public import EthLib.Consensus.Proofs.StakeFall.RunPath
public import Mathlib.Data.Finset.Powerset
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Ceiling
import EthLib.Consensus.Proofs.PlausibleLivenessSteps
import EthLib.Consensus.Proofs.Transition.ActiveKeptPq
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.EligibilityAppended
import EthLib.Consensus.Proofs.Transition.InactivityLeakCore
import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.StoredBound
import EthLib.Consensus.Proofs.Transition.ValidatorCaps

/-!
# The stake of a later attesting set, split at the start of a window

A ceiling on the stake of a later attesting set starts from what the first state `x` shows.

A key can count its *reserve* at `x`: the larger of its balance and its effective balance.

After `x` a key counts at most its reserve and its credits (`effectiveAt_le_reserveAt_add_credits`).

`ringStake_le_split` sums this over a later attesting set.

The keys that entered the core since cost entry budget, and the other members cost their reserves.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Models.Network StakeFall Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- What a key can count without a credit: the larger of its balance and its effective balance. -/
def reserveAt (x : ForkedBeaconState preset) (i : Nat) : Nat :=
  max (actualBalanceAt x i) (effectiveAt x i)

/-- The reserves of a finite set of registry positions. -/
def reserveOf (x : ForkedBeaconState preset) (S : Finset Nat) : Nat := ∑ i ∈ S, reserveAt x i

/-- The largest reserve of at most `k` positions of a set. -/
def largestReserve (x : ForkedBeaconState preset) (k : Nat) (S : Finset Nat) : Nat :=
  (S.powerset.filter fun T => T.card ≤ k).sup (reserveOf x)

/-- The positions of the held core of an epoch. -/
def corePositions (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) (epoch : Epoch) : Finset Nat :=
  (heldCore pq x.state epoch).image (·.toNat)

/-- The positions of the held orbit of an epoch. -/
def orbitPositions (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) (epoch : Epoch) :
    Finset Nat :=
  match getAttestingSet x.state pq epoch with
  | .ok set => (set.orbit.data.toList.map (·.toNat)).toFinset
  | .error _ => ∅

/-- The positions of the held attesting set of an epoch: its core and its orbit. -/
def ringPositionsAt (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork) (epoch : Epoch) :
    Finset Nat :=
  corePositions x pq epoch ∪ orbitPositions x pq epoch

/-- The positions that can still be drawn: unslashed, and with an exit after the current epoch. -/
def drawable (x : ForkedBeaconState preset) : Finset Nat :=
  (Finset.range x.state.validators.data.size).filter fun i =>
    (x.state.validators.data[i]?).any fun v =>
      !v.slashed && decide (getCurrentEpoch x.state < v.exitEpoch)

/-- The reserves of a held core and of the largest seats outside it. -/
def ringReserve (config : Config) (x : ForkedBeaconState preset) (pq : .pq ≤ x.fork)
    (epoch : Epoch) : Nat :=
  reserveOf x (corePositions x pq epoch) + largestReserve x config.ORBIT_SIZE.toNat
    ((drawable x ∪ orbitPositions x pq epoch) \ corePositions x pq epoch)

/-- `A` bounds the totals of the run before its last step.

It says nothing on the end of the run, nor on the update input of the last step. -/
def EarlierCeiling {x y : ForkedBeaconState preset} (tail : Run config checks x y) (A : Gwei) :
    Prop :=
  ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m) (step : Step config checks m y),
    pre.snoc step = tail → TailCeiling pre A

/-! ## A key counts at most its reserve and its credits -/

/-- The pending deposits create no validator with more effective balance than balance. -/
private theorem created_le_balance {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} (matched : BalancesMatch s)
    (computed : processPendingDeposits config checks s electra = .ok t) {i : Nat}
    (outside : s.validators.data.size ≤ i) :
    effectiveAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, t⟩ i := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  have kept : BalancesMatch run.next ∧
      effectiveAt ⟨fork, run.next⟩ i ≤ actualBalanceAt ⟨fork, run.next⟩ i := by
    refine foldlM_ok_invariant (fun u : BeaconState preset fork => BalancesMatch u ∧
      effectiveAt ⟨fork, u⟩ i ≤ actualBalanceAt ⟨fork, u⟩ i) ?_ ⟨matched, ?_⟩ run.applies
    · intro u deposit u' ⟨matchedU, within⟩ applied
      refine ⟨(applyPendingDeposit_kept applied).1 matchedU, ?_⟩
      -- A new validator starts at its amount, rounded down.
      have created {v : Validator} {amount : Gwei}
          (validators : u'.validators.data = u.validators.data.push v)
          (balances : u'.balances.data = u.balances.data.push amount)
          (start : v.effectiveBalance ≤ amount) :
          effectiveAt ⟨fork, u'⟩ i ≤ actualBalanceAt ⟨fork, u'⟩ i := by
        rw [actualBalanceAt_push balances, matchedU]
        simp only [effectiveAt, validators, Array.getElem?_push]
        split
        · simpa using UInt64.le_iff_toNat_le.mp start
        · exact within
      have start {pubkey : BLSPubkey} {credentials : Bytes32} {amount : Gwei}
          {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot} :
          (getValidatorFromDeposit preset fork pubkey credentials amount xmssPubkey
            vrfRoot).effectiveBalance ≤ amount := by
        have rounded : amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT ≤ amount := by
          have small : amount % preset.EFFECTIVE_BALANCE_INCREMENT ≤ amount := by
            rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
            exact Nat.mod_le _ _
          rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ small]
          exact Nat.sub_le _ _
        simp only [getValidatorFromDeposit]
        rw [UInt64.min_def]
        generalize withdrawalMaxEffectiveBalance preset fork _ = largest
        split
        · exact rounded
        · exact UInt64.le_trans (UInt64.le_of_lt (UInt64.not_le.mp ‹_›)) rounded
      rcases applyPendingDeposit_cases applied with rfl | ⟨index, raised⟩ |
        ⟨-, added, addedOk, rfl | ⟨index, validator, withdrawable, -, position, read, -, written⟩⟩
      · exact within
      · rw [actualBalanceAt_increaseBalance raised]
        obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
        exact Nat.le_trans within (Nat.le_add_right _ _)
      · obtain ⟨validators, balances⟩ := addValidatorToRegistry_push addedOk matchedU
        exact created validators balances start
      · obtain ⟨validators, same, -⟩ := exitAtOnce_spec addedOk position read written
        have balances := (addValidatorToRegistry_push addedOk matchedU).2
        exact created validators (by rw [same]; exact balances) start
    · simp [effectiveAt, Array.getElem?_eq_none outside]
  exact kept.2

/-- The epoch stages before the pending deposits append no validator. -/
private theorem prefix_size {fork : Fork} {s reset : BeaconState preset fork}
    (epoch : EpochPrefix config checks s reset) :
    reset.validators.data.size = s.validators.data.size := by
  refine epoch.trace.transport (fun a b : BeaconState preset fork =>
      b.validators.data.size = a.validators.data.size)
    (fun _ => rfl) (fun one two => two.trans one) fun k member _ _ ok => ?_
  by_cases registry : k = .registry
  · subst registry
    exact (sameSizes_processRegistryUpdates (EpochStage.action_cases.mp ok)).1
  · rw [(EpochStage.action_cases.mp ok).validators_eq ⟨registry,
      ne_of_mem_of_not_mem member (by decide), ne_of_mem_of_not_mem member (by decide),
      fun _ => ne_of_mem_of_not_mem member (by decide)⟩]

/-- The pending consolidations move balances only, so they keep the registry. -/
private theorem consolidations_validators {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} (computed : processPendingConsolidations s electra = .ok t) :
    t.validators = s.validators := by
  have pass {next : Epoch} {list : List PendingConsolidation} {a : BeaconState preset fork}
      {result} (ok : passPendingConsolidations next a list = .ok result) :
      result.1.validators = a.validators :=
    (passPendingConsolidations_of (fun a b => b.validators = a.validators) (fun _ => rfl)
      (fun one two => two.trans one) (fun _ => True)
      (fun _ _ _ lowered raised => by
        obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
        obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
        rfl)
      (fun _ _ => trivial) ok).2
  unfold processPendingConsolidations at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' (split at computed <;> try cases computed)
  exact pass ‹_›

/-- A key that a step creates counts at most what the step credits to it. -/
private theorem step_created_le {m z : ForkedBeaconState preset} (step : Step config checks m z)
    (pq : .pq ≤ m.fork) (matched : BalancesMatch m.state)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events) {i : Nat}
    (outside : m.state.validators.data.size ≤ i) :
    effectiveAt z i ≤ credits i events := by
  cases step with
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have size := processBlock_validators_size pq run.processedOk
    have none : i ≥ run.processed.validators.data.size := by rw [size]; exact outside
    simp [effectiveAt, ApplySignedBlockRun.result, Array.getElem?_eq_none none]
  | slot ok =>
    have electra : .pectra ≤ m.fork := Nat.le_trans (by decide) pq
    -- The balance after the step is at most its credits.
    have level := slot_level ok pq i replayed
    have empty : actualBalanceAt m i = 0 := by
      have : m.state.balances.data.size ≤ i := by rw [matched]; exact outside
      simp [actualBalanceAt, Array.getElem?_eq_none this]
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    have zEq : z = ⟨m.fork, advanced⟩ := processUpgrades_eq_of_pq pq upgraded
    subst zEq
    obtain ⟨run, advancedEq⟩ := advanceSlot_steps advancedOk
    obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
    have cachedValidators : run.cached.validators = m.state.validators := by rw [cachedEq]
    have cachedMatched : BalancesMatch run.cached := by rw [cachedEq]; exact matched
    have crossed := upgradeBalanceReplay_of_pq (config := config) (checks := checks)
      (s := ⟨m.fork, advanced⟩) pq
    have advancedValidators : advanced.validators = run.epoched.validators := by rw [advancedEq]
    have advancedBalances : advanced.balances = run.epoched.balances := by rw [advancedEq]
    rcases epochIfLast_cases run.epochedOk with ⟨last, epochOk⟩ | ⟨-, same⟩
    · obtain ⟨middle, updated, recorded, replayOk, updateOk, validatorsEq, balancesEq, beforeOk⟩ :=
        epochBalanceReplay_result_before run.cached run.epoched epochOk
      have stepEvents := Step.balanceEvents_epoch_slot ok run.cachedOk run.liftedNextOk last
        replayOk advancedOk crossed
      obtain rfl := Except.ok.inj (replayed.symm.trans stepEvents)
      obtain ⟨reset, deposited, epoch, depositedOk, consolidatedOk, recordedEq⟩ :=
        funding_epoch_site beforeOk replayOk
      have resetMatched := (funding_epoch_prefix electra epoch.toEpochPrefix cachedMatched).2.2
      have resetSize := prefix_size epoch.toEpochPrefix
      have outsideReset : reset.validators.data.size ≤ i := by
        rw [resetSize, cachedValidators]; exact outside
      simp only [EpochStage.Edge, electra, ↓reduceDIte] at depositedOk consolidatedOk
      have start := created_le_balance resetMatched depositedOk outsideReset
      -- The event of the pending deposits credits the balance after them.
      have credited : actualBalanceAt ⟨m.fork, deposited⟩ i ≤ credits i recorded := by
        have zero : actualBalanceAt ⟨m.fork, reset⟩ i = 0 := by
          have : reset.balances.data.size ≤ i := by rw [resetMatched]; exact outsideReset
          simp [actualBalanceAt, Array.getElem?_eq_none this]
        rw [recordedEq]
        simp only [electra, ↓reduceDIte, credits_append]
        simp only [credits, creditAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          zero]
        omega
      have middleValidators : middle.validators = deposited.validators := by
        exact consolidations_validators consolidatedOk
      have middleEffective : effectiveAt ⟨m.fork, middle⟩ i =
          effectiveAt ⟨m.fork, deposited⟩ i := by
        simp only [effectiveAt, middleValidators]
      have finalEffective : effectiveAt ⟨m.fork, advanced⟩ i =
          effectiveAt ⟨m.fork, updated⟩ i := by
        simp only [effectiveAt, advancedValidators, validatorsEq]
      have finalBalance : actualBalanceAt ⟨m.fork, advanced⟩ i =
          actualBalanceAt ⟨m.fork, middle⟩ i := by
        simp only [actualBalanceAt, advancedBalances, balancesEq]
      rw [List.append_nil] at level ⊢
      rw [finalEffective]
      cases found : middle.validators.data[i]? with
      | none =>
        have size : updated.validators.data.size = middle.validators.data.size :=
          (sameSizes_processEffectiveBalanceUpdates updateOk).1
        have none : updated.validators.data[i]? = none := by
          rw [Array.getElem?_eq_none_iff] at found ⊢
          omega
        simp [effectiveAt, none]
      | some v =>
        obtain ⟨b, _, _, _, owned, -⟩ :=
          (IzarEffectiveBalance.processEffectiveBalanceUpdates_ok updateOk).2 i _ found
        obtain ⟨res, atRes, scalar⟩ :=
          processEffectiveBalanceUpdates_effectiveBalance_eq_sweepCap updateOk found owned
        have bound := updatedEffectiveBalance_le_max scalar
        have old : effectiveAt ⟨m.fork, middle⟩ i = v.effectiveBalance.toNat := by
          simp [effectiveAt, found]
        have bal : actualBalanceAt ⟨m.fork, middle⟩ i = b.toNat := by
          simp [actualBalanceAt, owned]
        have new : effectiveAt ⟨m.fork, updated⟩ i = res.toNat := by
          simp only [effectiveAt, atRes, Option.map_some, Option.getD_some]
        rw [new]
        omega
    · have none : advanced.validators.data.size ≤ i := by
        rw [advancedValidators, same, cachedValidators]; exact outside
      simp [effectiveAt, Array.getElem?_eq_none none]

/-- **A key counts at most its reserve at `x` and its credits since.**

A key that joins after `x` has no reserve, so its credits cover it. -/
theorem effectiveAt_le_reserveAt_add_credits {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) (holds : Invariant x.state)
    {high : Nat} (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    (i : Nat) : effectiveAt y i ≤ reserveAt x i + credits i events := by
  by_cases inside : i < x.state.validators.data.size
  · obtain ⟨a, paid, path⟩ := run_balancePath run pq cover replayed i inside
    have funded := path.funded
    simp only [pointAt] at funded
    unfold reserveAt
    omega
  have start : effectiveAt x i = 0 := by
    simp [effectiveAt, Array.getElem?_eq_none (Nat.le_of_not_lt inside)]
  induction run generalizing events with
  | nil => rw [start]; exact Nat.zero_le _
  | @snoc m z pre step ih =>
    have late : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have matchedM : BalancesMatch m.state := (Run.invariant holds pre).balancesMatch
    have epoch := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    have covered : (getCurrentEpoch m.state).toNat ≤ high + 1 := by omega
    simp only [Run.balanceEvents, bind_ok_iff, covered, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at replayed
    obtain ⟨earlier, earlierOk, added, addedOk, rfl⟩ := replayed
    rw [credits_append]
    by_cases insideM : i < m.state.validators.data.size
    · -- The key is in the registry before the step, so the step is one move of its balance path.
      have before := ih covered earlierOk
      have level := run_level pre pq covered earlierOk i
      obtain ⟨a, paid, path⟩ := run_balancePath (Run.nil.snoc step) late cover (events := added)
        (by simp [Run.balanceEvents, covered, addedOk, bind, Except.bind, pure, Except.pure])
        i insideM
      have funded := path.funded
      simp only [pointAt] at funded
      unfold reserveAt at before ⊢
      omega
    · have := step_created_le step late matchedM addedOk (Nat.le_of_not_lt insideM)
      omega

/-! ## The core and the orbit that an update writes -/

/-- An orbit member of the set that an update writes is active then, and was not slashed. -/
private theorem written_orbit_candidate {fork : Fork} {pq : .pq ≤ fork}
    {s after : BeaconState preset fork}
    (computed : processAttestingSetUpdate config s pq = .ok after) {e : Epoch}
    (epochE : e.toNat = (getCurrentEpoch s).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1)
    {set : AttestingSet preset} (read : getAttestingSet after pq e = .ok set)
    {index : ValidatorIndex} (member : index ∈ set.orbit.data.toList) :
    ∃ v, s.validators.data[index.toNat]? = some v ∧ isActiveValidator v e = true ∧
      v.slashed = false := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  have same : epoch = e := by
    obtain ⟨mid, first, second⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
    have := (Uint64.addChecked_ok_iff.mp first).2
    have := (Uint64.addChecked_ok_iff.mp second).2
    simp only [UInt64.toNat_one] at *
    exact UInt64.toNat_inj.mp (by omega)
  subst same
  -- The state reads back the set that it wrote.
  have setEq : set = written := by
    unfold getAttestingSet at read
    dsimp only at read
    rw [readCircular_writeCircular ringOk] at read
    simp only [bind, Except.bind] at read
    split at read
    · simpa [pure, Except.pure] using read.symm
    · simp [throw, throwThe, MonadExceptOf.throw] at read
  subst setEq
  unfold computeAttestingSet at writtenOk
  obtain ⟨orbit, orbitOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
  obtain ⟨storedCore, storedCoreOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
  obtain ⟨storedOrbit, storedOrbitOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
  obtain ⟨count, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
  simp only [pure, Except.pure, Except.ok.injEq] at writtenOk
  subst writtenOk
  rw [toAttestingSetIndices_ok storedOrbitOk] at member
  have pooled := (List.mem_filter.mp ((computeOrbitIndices_spec orbitOk).1 index member)).1
  exact (getAttestingCandidates_spec candidatesOk).2 index pooled

/-- **What the state after an update's slot holds.**

It holds the registry of the update, right after an update of the effective balances.

An orbit member of the set that the update wrote was a candidate then. -/
private theorem update_after (window : RingWindow preset)
    (bands : preset.IncrementWithinUpwardBand) {fork : Fork} (pq : .pq ≤ fork)
    {first last : ForkedBeaconState preset} {run : Run config checks first last}
    {m u : BeaconState preset fork} (input : Run.UpdateAt run m u) :
    ∃ n : BeaconState preset fork, n.validators = u.validators ∧
      (getCurrentEpoch n).toNat = (getCurrentEpoch u).toNat + 1 ∧ Hysteresis n ∧
      (∀ (e : Epoch) (set : AttestingSet preset), e.toNat = (getCurrentEpoch u).toNat + 2 →
        getAttestingSet n pq e = .ok set → ∀ index ∈ set.orbit.data.toList,
          ∃ v, n.validators.data[index.toNat]? = some v ∧ isActiveValidator v e = true ∧
            v.slashed = false) ∧
      ∃ (pre : Run config checks first ⟨fork, n⟩) (post : Run config checks ⟨fork, n⟩ last),
        pre.append post = run := by
  obtain ⟨epochEq, -, -, -, -⟩ := input.facts pq
  obtain ⟨slotRun, next, computed, contains, boundary, epoched, head, updated⟩ := input
  obtain ⟨before, next', head', updated', tail⟩ := processEpoch_cut .attestingSetUpdate epoched
  obtain rfl : u = before :=
    Except.ok.inj ((EpochTrace.run_ok_iff.mpr head).symm.trans (EpochTrace.run_ok_iff.mpr head'))
  rw [updated] at updated'
  cases updated'
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have registry : slotRun.epoched.validators = u.validators := by
    have tailKeeps : slotRun.epoched.validators = next.validators :=
      tail.transport (fun (s t : BeaconState preset fork) => t.validators = s.validators)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun _ member _ _ ok => validators_of_tail member ok)
    rw [tailKeeps, (processAttestingSetUpdate_spec edge).1]
  have nextEpoch : (getCurrentEpoch slotRun.result).toNat = (getCurrentEpoch m).toNat + 1 := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_boundary slotRun.next_toNat boundary
  refine ⟨slotRun.result, registry, by rw [nextEpoch, epochEq], ?_, ?_, ?_⟩
  · exact hysteresis_of_crossing_slot computed bands (.inl (Nat.le_refl _)) (by
      change (getCurrentEpoch m).toNat < (getCurrentEpoch slotRun.result).toNat
      omega)
  · intro e set epochE read index member
    have tailSets : SetsKept next slotRun.epoched :=
      tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
        fun k member _ _ ok => setsKept_epochStage (fun same => by
          subst same; exact absurd member (by decide)) ok
    have readNext : getAttestingSet next pq e = .ok set :=
      (tailSets.getAttestingSet_eq pq _).symm.trans read
    have written := written_orbit_candidate edge (by rw [window.lookahead]; exact epochE)
      readNext member
    show ∃ v, slotRun.epoched.validators.data[index.toNat]? = some v ∧ _
    rw [registry]
    exact written
  · obtain ⟨pre, post, split⟩ := Run.contains_split run (Step.slot computed) contains
    exact ⟨pre.snoc (Step.slot computed), post, split.symm⟩

/-- A member of the last core of a ledger, outside the first, was admitted by an update. -/
private theorem ledger_entrant {fork : Fork} {pq : .pq ≤ fork}
    {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates) {v : ValidatorIndex}
    (now : v ∈ heldCore pq state (getCurrentEpoch state + 1))
    (old : v ∉ heldCore pq source (getCurrentEpoch source + 1)) :
    ∃ u ∈ updates, v ∈ updateWritten config pq u \ updateRead pq u := by
  rw [ledger.lastNext] at now
  have first : v ∉ chainRead config pq source updates 0 := by simpa [chainRead] using old
  -- The chain first holds the member after one of its updates.
  have walk : ∀ k ≤ updates.length, v ∈ chainRead config pq source updates k →
      ∃ u ∈ updates, v ∈ updateWritten config pq u \ updateRead pq u := by
    intro k
    induction k with
    | zero => exact fun _ held => absurd held first
    | succ k ih =>
      intro within held
      by_cases earlier : v ∈ chainRead config pq source updates k
      · exact ih (by omega) earlier
      · have inside : k < updates.length := by omega
        refine ⟨updates[k], List.getElem_mem inside, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
        · simpa [chainRead, List.getElem?_eq_getElem inside] using held
        · rw [ledger.readAt k inside]; exact earlier
  exact walk _ (Nat.le_refl _) now

/-- Amounts that each fit one admission of a list of updates sum to at most the admitted stake. -/
private theorem sum_le_admitted {fork : Fork} {pq : .pq ≤ fork} {f : ValidatorIndex → ℕ} :
    ∀ (updates : List (BeaconState preset fork)) (S : Finset ValidatorIndex),
      (∀ v ∈ S, ∃ u ∈ updates, v ∈ updateWritten config pq u \ updateRead pq u ∧
        f v ≤ effectiveBalanceNat u v) → ∑ v ∈ S, f v ≤ coreAdmittedSum config pq updates
  | [], S, each => by
    have : S = ∅ := Finset.eq_empty_of_forall_notMem fun v member => by
      obtain ⟨_, none, -⟩ := each v member
      cases none
    simp [this]
  | u :: rest, S, each => by
    classical
    let here := S.filter fun v => v ∈ updateWritten config pq u \ updateRead pq u ∧
      f v ≤ effectiveBalanceNat u v
    have head : ∑ v ∈ here, f v ≤ coreAdmittedAt config pq u :=
      (Finset.sum_le_sum fun v member => (Finset.mem_filter.mp member).2.2).trans
        (Finset.sum_le_sum_of_subset fun v member => (Finset.mem_filter.mp member).2.1)
    have tail := sum_le_admitted rest (S \ here)
      fun v member => by
        obtain ⟨inS, notHere⟩ := Finset.mem_sdiff.mp member
        obtain ⟨u', among, entered⟩ := each v inS
        rcases List.mem_cons.mp among with rfl | later
        · exact absurd (Finset.mem_filter.mpr ⟨inS, entered⟩) notHere
        · exact ⟨u', later, entered⟩
    have split : ∑ v ∈ S \ here, f v + ∑ v ∈ here, f v = ∑ v ∈ S, f v :=
      Finset.sum_sdiff (Finset.filter_subset _ S)
    simp only [coreAdmittedSum, List.map_cons, List.sum_cons] at tail ⊢
    omega

/-! ## The next epoch fits in 64 bits -/

/-- From PQ the epoch after the current one fits in 64 bits, since a set was written for it. -/
private theorem step_nextEpoch_lt (window : RingWindow preset)
    {a b : ForkedBeaconState preset} (step : Step config checks a b)
    (before : .pq ≤ a.fork → (getCurrentEpoch a.state).toNat + 1 < 2 ^ 64) (pq : .pq ≤ b.fork) :
    (getCurrentEpoch b.state).toNat + 1 < 2 ^ 64 := by
  by_cases early : Fork.pq ≤ a.fork
  · cases step with
    | block engine signed due computed =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
      have frame := frame_processBlock blockRun.processedOk
      rw [show blockRun.processed = _ from same.symm] at frame
      simpa only [getCurrentEpoch, frame.slot] using before early
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨a.fork, advanced⟩) early upgraded
      obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
      obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
      have cachedSlot : run.cached.slot = a.state.slot := by rw [cachedEq]
      have next := run.next_toNat
      have old := getCurrentEpoch_toNat a.state
      have new : (getCurrentEpoch run.result).toNat = run.next.toNat /
          preset.SLOTS_PER_EPOCH.toNat := getCurrentEpoch_toNat _
      dsimp only
      obtain ⟨last, epochedOk⟩ | ⟨notLast, -⟩ := epochIfLast_cases run.epochedOk
      · -- The update at the end of the epoch wrote the set of the epoch after the new one.
        obtain ⟨input, _, head, updated, -⟩ := processEpoch_cut .attestingSetUpdate epochedOk
        have slot := (stepKeeps_epochTrace (Nat.le_trans (by decide) early) head).2.1
        have edge := EpochStage.action_cases.mp updated
        simp only [EpochStage.Edge, early, ↓reduceDIte] at edge
        obtain ⟨w, -, wrote, -⟩ := processAttestingSetUpdate_getAttestingSet_exact edge
        have same : getCurrentEpoch input = getCurrentEpoch a.state := by
          simp only [getCurrentEpoch, slot, cachedSlot]
        rw [window.lookahead, same] at wrote
        have := w.toNat_lt
        have moved := nextSlot_epoch_of_boundary next last
        simp only [UInt64.toNat_one] at wrote
        omega
      · have notDivides : ¬ preset.SLOTS_PER_EPOCH.toNat ∣ run.next.toNat := fun divides =>
          notLast (UInt64.toNat_inj.mp (by
            rw [UInt64.toNat_mod]
            exact Nat.mod_eq_zero_of_dvd divides))
        rw [new, next, Nat.succ_div, ite_eq_right (next ▸ notDivides), Nat.add_zero, ← old]
        exact before early
  · cases step with
    | block => exact absurd pq early
    | slot computed =>
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp computed
      have reached := processUpgrades_induction
        (property := fun u : ForkedBeaconState preset =>
          u.fork < .pq ∨ (getCurrentEpoch u.state).toNat + 1 < 2 ^ 64)
        (fun {pre post} _ stepOk => by
          by_cases crossed : Fork.pq ≤ post.val.fork
          · obtain ⟨_, upgraded, -, reached, ok⟩ := upgradeNext_toPq stepOk crossed
            rw [reached]
            obtain ⟨_, _, sets, empty, result⟩ := upgradeToIzar1880_attestingSets ok
            obtain ⟨-, slot, -⟩ :=
              RingHolds.of_upgradeAttestingSets window.three sets fun _ => empty
            have fits := upgradeAttestingSets_next sets
            refine .inr ?_
            rw [result]
            simpa only [getCurrentEpoch, slot] using fits
          · exact .inl (Nat.lt_of_not_le crossed))
        (forked := ⟨a.fork, advanced⟩) (.inl (Nat.lt_of_not_le early)) upgraded
      exact reached.resolve_left (Nat.not_lt_of_le pq)

/-- At each PQ state of a run from before PQ, the epoch after the current one fits in 64 bits. -/
private theorem nextEpoch_lt (window : RingWindow preset)
    {g x : ForkedBeaconState preset} (run : Run config checks g x) (early : g.fork < .pq)
    (pq : .pq ≤ x.fork) : (getCurrentEpoch x.state).toNat + 1 < 2 ^ 64 := by
  induction run with
  | nil => exact absurd pq (Nat.not_le_of_lt early)
  | snoc pre step ih => exact step_nextEpoch_lt window step ih pq

/-! ## The split of a later ring -/

/-- States that read the same set of an epoch hold the same core and orbit positions. -/
private theorem positions_congr {fork : Fork} {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {e : Epoch} (same : getAttestingSet t pq e = getAttestingSet s pq e) :
    corePositions ⟨fork, t⟩ pq e = corePositions ⟨fork, s⟩ pq e ∧
      orbitPositions ⟨fork, t⟩ pq e = orbitPositions ⟨fork, s⟩ pq e := by
  constructor
  · unfold corePositions
    rw [show heldCore pq t e = heldCore pq s e from heldCore_congr same]
  · unfold orbitPositions
    simp only [same]

/-- An orbit holds at most `ORBIT_SIZE` positions. -/
private theorem card_orbitPositions_le {fork : Fork} {pq : .pq ≤ fork}
    {s : BeaconState preset fork} (sized : AttestingSetsSized config s) (e : Epoch) :
    (orbitPositions ⟨fork, s⟩ pq e).card ≤ config.ORBIT_SIZE.toNat := by
  unfold orbitPositions
  cases read : getAttestingSet s pq e with
  | error _ => simp
  | ok set =>
    refine (List.toFinset_card_le _).trans ?_
    simpa using (sized pq e set read).2

/-- A core holds at most `CORE_SIZE` members. -/
private theorem card_heldCore_le {fork : Fork} {pq : .pq ≤ fork}
    {s : BeaconState preset fork} (sized : AttestingSetsSized config s) (e : Epoch) :
    (heldCore pq s e).card ≤ config.CORE_SIZE.toNat := by
  cases read : getAttestingSet s pq e with
  | error _ => simp [heldCore, read]
  | ok set =>
    rw [heldCore_of_ok read]
    refine (List.toFinset_card_le _).trans ?_
    simpa using (sized pq e set read).1

/-- At most `k` positions, each new or in a set, hold at most the largest reserve of that set. -/
private theorem reserveOf_le_largest {x : ForkedBeaconState preset}
    (matched : BalancesMatch x.state) {k : ℕ} {T S : Finset ℕ} (few : T.card ≤ k)
    (each : ∀ i ∈ T, i < x.state.validators.data.size → i ∈ S) :
    reserveOf x T ≤ largestReserve x k S := by
  let known := T.filter (· < x.state.validators.data.size)
  have same : reserveOf x T = reserveOf x known := by
    refine (Finset.sum_subset (Finset.filter_subset _ T) fun i member out => ?_).symm
    have outside : x.state.validators.data.size ≤ i := by
      by_contra inside
      exact out (Finset.mem_filter.mpr ⟨member, by omega⟩)
    have : x.state.balances.data.size ≤ i := by rw [matched]; exact outside
    simp [reserveAt, actualBalanceAt, effectiveAt, Array.getElem?_eq_none outside,
      Array.getElem?_eq_none this]
  rw [same]
  refine Finset.le_sup (f := reserveOf x) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩)
  · intro i member
    obtain ⟨inT, inside⟩ := Finset.mem_filter.mp member
    exact each i inT inside
  · exact (Finset.card_le_card (Finset.filter_subset _ T)).trans few

/-- From its last admission, an entrant counts at most its entry, one band and its credits.

Below its stored maximum its balance there is within the band.

At the maximum its effective balance cannot rise. -/
private theorem entrant_le {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (caps : CapOrder preset) {fork : Fork} (pq : .pq ≤ fork) {n : BeaconState preset fork}
    {y : ForkedBeaconState preset} (shared : Run config checks g ⟨fork, n⟩)
    (run : Run config checks ⟨fork, n⟩ y) (hysteresis : Hysteresis n) {high : Nat}
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    (i : Nat) :
    effectiveAt y i ≤ effectiveAt ⟨fork, n⟩ i + preset.upwardBand + credits i events := by
  have holds : Invariant n := Run.invariant genesis.invariant shared
  have funded := effectiveAt_le_reserveAt_add_credits run pq holds cover replayed i
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  unfold reserveAt at funded
  cases found : n.validators.data[i]? with
  | none =>
    have outside := Array.getElem?_eq_none_iff.mp found
    have : n.balances.data.size ≤ i := by rw [holds.balancesMatch]; exact outside
    have zero : actualBalanceAt ⟨fork, n⟩ i = 0 := by
      simp [actualBalanceAt, Array.getElem?_eq_none this]
    omega
  | some v =>
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    have own : effectiveAt ⟨fork, n⟩ i = v.effectiveBalance.toNat := by simp [effectiveAt, found]
    by_cases below : v.effectiveBalance < withdrawalMaxEffectiveBalance preset fork v
    · have insideB : i < n.balances.data.size := by rw [holds.balancesMatch]; exact inside
      have foundB := Array.getElem?_eq_getElem insideB
      have band := hysteresis.up i v _ found foundB below
      have balance : actualBalanceAt ⟨fork, n⟩ i = (n.balances.data[i]).toNat := by
        simp [actualBalanceAt, foundB]
      omega
    · -- The stored maximum stays, and it bounds the later effective balance.
      obtain ⟨w, read, same⟩ := run.maxEffectiveBalance_eq izar found
      have late : .izar ≤ y.fork := Nat.le_trans izar (fork_le_of_chainSteps run.chainSteps)
      have capped := UInt64.le_iff_toNat_le.mp
        ((shared.append run).effectiveBalance_le_maxEffectiveBalance genesis caps late w
          (Array.mem_of_getElem? read))
      have reached := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp below)
      simp only [withdrawalMaxEffectiveBalance, izar, ↓reduceIte] at reached
      have later : effectiveAt y i = w.effectiveBalance.toNat := by simp [effectiveAt, read]
      rw [same] at capped
      omega

/-- **The stake of a later ring splits into the ring at `x`, entrants and credits.**

`epoch` is the epoch of `y` or the one before it.

The one before bounds the total that the churn reads as an epoch ends. -/
theorem ringStake_le_split {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (caps : CapOrder preset) (window : RingWindow preset)
    (bands : preset.IncrementWithinUpwardBand) (shared : Run config checks g x)
    (tail : Run config checks x y) (px : .pq ≤ x.fork) (py : .pq ≤ y.fork) (epoch : Epoch)
    (high : Nat) (A : Gwei) (events : List (BalanceEvent preset))
    (start : getCurrentEpoch x.state ≤ epoch) (current : epoch ≤ getCurrentEpoch y.state)
    (recent : (getCurrentEpoch y.state).toNat ≤ epoch.toNat + 1)
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (replayed : tail.balanceEvents high = .ok events) (earlier : EarlierCeiling tail A) :
    ∑ i ∈ ringPositionsAt y py epoch, effectiveAt y i ≤
      ringReserve config x px (min epoch (getCurrentEpoch x.state + 1)) +
        preset.upwardBand * config.CORE_SIZE.toNat +
        (coreEntryBankAt x + windowEpochs x high * exitChurnAt config preset A) +
        ∑ i ∈ ringPositionsAt y py epoch, credits i events := by
  classical
  obtain ⟨fork, x⟩ := x
  obtain ⟨y, rfl, kept⟩ := runKept_of_pq (config := config) (checks := checks) px tail
  dsimp only at px py start current recent cover ⊢
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have holds : Invariant x := Run.invariant genesis.invariant shared
  have sizedY : AttestingSetsSized config y := (shared.append tail).attestingSetsSized_of_lt early
  have startNat := UInt64.le_iff_toNat_le.mp start
  have currentNat := UInt64.le_iff_toNat_le.mp current
  have fits := epoch.toNat_lt
  -- A member's stake without its credits.
  let own (i : ℕ) : ℕ := effectiveAt ⟨fork, y⟩ i - credits i events
  have reserved (i : ℕ) : own i ≤ reserveAt ⟨fork, x⟩ i := by
    have := effectiveAt_le_reserveAt_add_credits tail px holds cover replayed i
    dsimp only [own] at this ⊢
    omega
  have uncredited : ∑ i ∈ ringPositionsAt ⟨fork, y⟩ py epoch, effectiveAt ⟨fork, y⟩ i ≤
      ∑ i ∈ ringPositionsAt ⟨fork, y⟩ py epoch, own i +
        ∑ i ∈ ringPositionsAt ⟨fork, y⟩ py epoch, credits i events := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by dsimp only [own]; omega
  refine uncredited.trans (Nat.add_le_add_right ?_ _)
  -- The orbit positions outside a core of `x` fit the largest seats there.
  have seats (T S : Finset ℕ) (few : T ⊆ orbitPositions ⟨fork, y⟩ py epoch)
      (each : ∀ i ∈ T, i < x.validators.data.size → i ∈ S) :
      ∑ i ∈ T, own i ≤ largestReserve ⟨fork, x⟩ config.ORBIT_SIZE.toNat S :=
    (Finset.sum_le_sum fun i _ => reserved i).trans
      (reserveOf_le_largest holds.balancesMatch
        ((Finset.card_le_card few).trans (card_orbitPositions_le sizedY epoch)) each)
  have next : (getCurrentEpoch x + 1).toNat = (getCurrentEpoch x).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    exact Nat.mod_eq_of_lt (nextEpoch_lt window shared early px)
  by_cases near : epoch.toNat ≤ (getCurrentEpoch x).toNat + 1
  · -- `x` holds the set of this epoch already.
    have base : min epoch (getCurrentEpoch x + 1) = epoch := by
      rw [UInt64.min_def]
      exact ite_eq_left (UInt64.le_iff_toNat_le.mpr (by omega))
    have apart : RingApart x y epoch :=
      RingApart.of_window window.lookahead window.three near recent
    obtain ⟨cores, orbits⟩ := positions_congr (kept.attesting py epoch apart)
    rw [base]
    have split : ∑ i ∈ ringPositionsAt ⟨fork, y⟩ py epoch, own i ≤
        ∑ i ∈ corePositions ⟨fork, y⟩ py epoch, own i +
          ∑ i ∈ orbitPositions ⟨fork, y⟩ py epoch \ corePositions ⟨fork, y⟩ py epoch, own i := by
      unfold ringPositionsAt
      rw [← Finset.union_sdiff_self_eq_union]
      exact (Finset.sum_union Finset.disjoint_sdiff).le
    have first : ∑ i ∈ corePositions ⟨fork, y⟩ py epoch, own i ≤
        reserveOf ⟨fork, x⟩ (corePositions ⟨fork, x⟩ px epoch) := by
      rw [cores]
      exact Finset.sum_le_sum fun i _ => reserved i
    have third := seats (orbitPositions ⟨fork, y⟩ py epoch \ corePositions ⟨fork, y⟩ py epoch)
      ((drawable ⟨fork, x⟩ ∪ orbitPositions ⟨fork, x⟩ px epoch) \
        corePositions ⟨fork, x⟩ px epoch) Finset.sdiff_subset fun i member _ => by
        rw [orbits, cores] at member
        obtain ⟨inOrbit, out⟩ := Finset.mem_sdiff.mp member
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ inOrbit, out⟩
    unfold ringReserve
    omega
  -- The core of this epoch comes from updates after `x`.
  have base : min epoch (getCurrentEpoch x + 1) = getCurrentEpoch x + 1 := by
    rw [UInt64.min_def]
    exact ite_eq_right fun low => by
      have := UInt64.le_iff_toNat_le.mp low
      omega
  rw [base]
  -- Split the tail at its last state in the epoch before.
  obtain ⟨z, pre, rest, epochZ, split⟩ :=
    Run.exists_epoch_split tail (epoch.toNat - 1) (by dsimp only; omega) (by dsimp only; omega)
  obtain ⟨z, rfl, -⟩ := runKept_of_pq (config := config) (checks := checks) px pre
  obtain ⟨y', eq, keptZ⟩ := runKept_of_pq (config := config) (checks := checks) px rest
  cases eq
  dsimp only at epochZ
  have nextZ : getCurrentEpoch z + 1 = epoch := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega)
  have sameSet : getAttestingSet y py epoch = getAttestingSet z px epoch :=
    keptZ.attesting px epoch
      (RingApart.of_window window.lookahead window.three (by omega) recent)
  obtain ⟨updates, ledger⟩ := Run.coreLedger window.lookahead window.three px pre
    (shared.attestingSetsSized_of_lt early) (shared.attestingSetsNodup_of_lt early)
    (churn := 2 ^ 64) fun _ _ limit _ => Nat.le_of_lt limit.toNat_lt
  have length := ledger.length
  -- The totals at these updates are before the last step of the tail.
  have bounded : ∀ {mid u : BeaconState preset fork}, Run.UpdateAt pre mid u →
      ∀ total, getTotalActiveBalance u = .ok total → total.toNat ≤ A.toNat := by
    intro mid u input
    cases rest with
    | nil => omega
    | snoc rest step =>
      obtain ⟨slotRun, after, computed, contains, more⟩ := input
      exact (earlier (pre.append rest) step split.symm).2 (mid := mid) (update := u)
        ⟨slotRun, after, computed, (Run.contains_append pre rest _).mpr (.inl contains), more⟩
  have limits : coreEntryLimitSum config updates ≤
      updates.length * exitChurnAt config preset A := by
    have each : ∀ l ∈ updates.map (coreEntryLimitAt config),
        l ≤ exitChurnAt config preset A := by
      intro l member
      obtain ⟨u, inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨i, h, rfl⟩ := List.getElem_of_mem inside
      obtain ⟨mid, input, -, -⟩ := ledger.onRun i h
      unfold coreEntryLimitAt
      split
      · rename_i limit computed
        exact getCoreEntryChurnLimit_le_exitChurnAt (bounded input) computed
      · exact Nat.zero_le _
    simpa using List.sum_le_length_nsmul _ _ each
  -- What a position held after an update, from the events since.
  have since {n : BeaconState preset fork} {preN : Run config checks ⟨fork, x⟩ ⟨fork, n⟩}
      {post : Run config checks ⟨fork, n⟩ ⟨fork, z⟩} (splitN : preN.append post = pre)
      (hysteresis : Hysteresis n) (i : ℕ) :
      own i ≤ effectiveAt ⟨fork, n⟩ i + preset.upwardBand := by
    obtain ⟨one, oneOk⟩ := preN.balanceEvents_ok_any_fork high
    obtain ⟨two, twoOk⟩ := (post.append rest).balanceEvents_ok_any_fork high
    have joined : events = one ++ two := by
      have whole : preN.append (post.append rest) = tail :=
        (Run.append_assoc preN post rest).trans (by rw [splitN]; exact split.symm)
      have both := balanceEvents_append preN (post.append rest) high oneOk twoOk
      rw [whole] at both
      exact Except.ok.inj (replayed.symm.trans both)
    have := entrant_le genesis caps px (shared.append preN) (post.append rest) hysteresis cover
      twoOk i
    dsimp only [own] at this ⊢
    rw [joined, credits_append]
    omega
  -- Each member falls in one of three groups.
  --
  -- The members of the base core count at most their reserves at `x`.
  --
  -- The other core members entered since, and the entry budget paid their effective balance then.
  --
  -- The other orbit members count at most the largest reserves outside the base core.
  let old := corePositions ⟨fork, x⟩ px (getCurrentEpoch x + 1)
  let core := corePositions ⟨fork, y⟩ py epoch
  let orbit := orbitPositions ⟨fork, y⟩ py epoch
  have groups : ∑ i ∈ ringPositionsAt ⟨fork, y⟩ py epoch, own i ≤
      ∑ i ∈ old, own i + ∑ i ∈ core \ old, own i + ∑ i ∈ orbit \ old, own i := by
    have covered : ringPositionsAt ⟨fork, y⟩ py epoch ⊆ old ∪ (core \ old) ∪ (orbit \ old) := by
      intro i member
      simp only [ringPositionsAt, Finset.mem_union, Finset.mem_sdiff] at member ⊢
      tauto
    refine (Finset.sum_le_sum_of_subset covered).trans ?_
    have two (S T : Finset ℕ) : ∑ i ∈ S ∪ T, own i ≤ ∑ i ∈ S, own i + ∑ i ∈ T, own i := by
      have := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := own)
      omega
    exact (two _ _).trans (Nat.add_le_add_right (two _ _) _)
  have first : ∑ i ∈ old, own i ≤ reserveOf ⟨fork, x⟩ old :=
    Finset.sum_le_sum fun i _ => reserved i
  have second : ∑ i ∈ core \ old, own i ≤ preset.upwardBand * config.CORE_SIZE.toNat +
      (coreEntryBankAt ⟨fork, x⟩ + windowEpochs ⟨fork, x⟩ high *
        exitChurnAt config preset A) := by
    let entrants := heldCore py y epoch \ heldCore px x (getCurrentEpoch x + 1)
    have positions : core \ old = entrants.image (·.toNat) := by
      ext i
      simp only [core, old, entrants, corePositions, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨v, inCore, rfl⟩, out⟩
        exact ⟨v, ⟨inCore, fun held => out ⟨v, held, rfl⟩⟩, rfl⟩
      · rintro ⟨v, ⟨inCore, out⟩, rfl⟩
        exact ⟨⟨v, inCore, rfl⟩, fun ⟨w, held, same⟩ => out (UInt64.toNat_inj.mp same ▸ held)⟩
    rw [positions, Finset.sum_image fun _ _ _ _ same => UInt64.toNat_inj.mp same]
    show ∑ v ∈ entrants, own v.toNat ≤ _
    have admitted : ∑ v ∈ entrants, (own v.toNat - preset.upwardBand) ≤
        coreAdmittedSum config px updates := by
      refine sum_le_admitted updates entrants fun v member => ?_
      obtain ⟨inCore, out⟩ := Finset.mem_sdiff.mp member
      rw [heldCore_congr sameSet, ← nextZ] at inCore
      obtain ⟨u, among, entered⟩ := ledger_entrant ledger inCore out
      refine ⟨u, among, entered, ?_⟩
      obtain ⟨i, h, rfl⟩ := List.getElem_of_mem among
      obtain ⟨mid, input, -, -⟩ := ledger.onRun i h
      obtain ⟨n, registry, -, hysteresis, -, preN, post, splitN⟩ :=
        update_after window bands px input
      have := since splitN hysteresis v.toNat
      have same : effectiveAt ⟨fork, n⟩ v.toNat = effectiveBalanceNat updates[i] v := by
        simp only [effectiveAt, registry, effectiveBalanceNat, effectiveBalanceAt, getValidator]
        cases updates[i].validators.data[v.toNat]? <;> rfl
      omega
    have spread : ∑ v ∈ entrants, own v.toNat ≤
        ∑ v ∈ entrants, (own v.toNat - preset.upwardBand) +
          entrants.card * preset.upwardBand := by
      rw [← Finset.sum_const_nat (s := entrants) (f := fun _ => preset.upwardBand) fun _ _ => rfl,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun _ _ => by omega
    have few : entrants.card * preset.upwardBand ≤
        preset.upwardBand * config.CORE_SIZE.toNat := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ ((Finset.card_le_card Finset.sdiff_subset).trans
        (card_heldCore_le sizedY epoch))
    have spent := ledger.admitted_le_spent
    have epochs : updates.length ≤ windowEpochs ⟨fork, x⟩ high := by
      unfold windowEpochs
      dsimp only
      omega
    have scaled := Nat.mul_le_mul_right (exitChurnAt config preset A) epochs
    have bank : coreEntryBankAt ⟨fork, x⟩ = (x.coreEntryBalance px).toNat := by
      unfold coreEntryBankAt
      exact dite_eq_left px
    omega
  have third : ∑ i ∈ orbit \ old, own i ≤
      largestReserve ⟨fork, x⟩ config.ORBIT_SIZE.toNat
        ((drawable ⟨fork, x⟩ ∪ orbitPositions ⟨fork, x⟩ px (getCurrentEpoch x + 1)) \ old) := by
    refine seats _ _ Finset.sdiff_subset fun i member inside => ?_
    obtain ⟨inOrbit, out⟩ := Finset.mem_sdiff.mp member
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ?_, out⟩
    -- The last update drew the member, so it was unslashed with a later exit.
    have positive : updates.length - 1 < updates.length := by omega
    have epochU := ledger.epochAt (updates.length - 1) positive
    obtain ⟨mid, input, -, -⟩ := ledger.onRun (updates.length - 1) positive
    obtain ⟨n, registry, epochN, -, drawn, preN, post, splitN⟩ :=
      update_after window bands px input
    have setN : getAttestingSet y py epoch = getAttestingSet n px epoch := by
      obtain ⟨y'', eq, keptN⟩ :=
        runKept_of_pq (config := config) (checks := checks) px (post.append rest)
      cases eq
      exact keptN.attesting px epoch
        (RingApart.of_window window.lookahead window.three (by omega) recent)
    simp only [orbit, orbitPositions] at inOrbit
    split at inOrbit
    swap
    · simp at inOrbit
    rename_i set read
    obtain ⟨index, drawnHere, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp inOrbit)
    obtain ⟨w, found, active, unslashed⟩ :=
      drawn epoch set (by omega) (setN.symm.trans read) index drawnHere
    have old := Array.getElem?_eq_getElem inside
    have notSlashed : (x.validators.data[index.toNat]).slashed = false := by
      by_contra flag
      obtain ⟨w', found', flag'⟩ :=
        preN.slashedPersistence _ _ old (Bool.eq_true_of_not_eq_false flag)
      rw [found] at found'
      cases found'
      rw [unslashed] at flag'
      cases flag'
    have exits : getCurrentEpoch x < (x.validators.data[index.toNat]).exitEpoch := by
      obtain ⟨w', found', life⟩ :=
        (preN.registryLifecycle_of_fork_eq rfl).validators _ _ old
      rw [found] at found'
      cases found'
      by_cases far : (x.validators.data[index.toNat]).exitEpoch = FAR_FUTURE_EPOCH
      · rw [far, UInt64.lt_iff_toNat_lt]
        have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
        omega
      · have same := life.exitEpoch far
        have later : epoch < w.exitEpoch := by
          simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
          exact active.2
        rw [← same, UInt64.lt_iff_toNat_lt]
        have := UInt64.lt_iff_toNat_lt.mp later
        omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr inside, ?_⟩
    simp only [old, Option.any_some, notSlashed, Bool.not_false, Bool.true_and,
      decide_eq_true_eq]
    exact exits
  unfold ringReserve
  dsimp only [old] at first second third groups
  omega

/-- The base of the split is the epoch of `x` or the next one, so the larger reserve bounds it. -/
theorem ringReserve_base_le (x : ForkedBeaconState preset) (px : .pq ≤ x.fork) (epoch : Epoch)
    (start : getCurrentEpoch x.state ≤ epoch) :
    ringReserve config x px (min epoch (getCurrentEpoch x.state + 1)) ≤
      max (ringReserve config x px (getCurrentEpoch x.state))
        (ringReserve config x px (getCurrentEpoch x.state + 1)) := by
  by_cases h : epoch ≤ getCurrentEpoch x.state + 1
  · have e : min epoch (getCurrentEpoch x.state + 1) = epoch := by
      simp [Min.min, h]
    rw [e]
    have a := UInt64.le_iff_toNat_le.mp start
    have b := UInt64.le_iff_toNat_le.mp h
    have c := UInt64.toNat_add (getCurrentEpoch x.state) 1
    have one : (1 : UInt64).toNat = 1 := rfl
    have : epoch = getCurrentEpoch x.state ∨ epoch = getCurrentEpoch x.state + 1 := by
      simp only [← UInt64.toNat_inj]
      omega
    rcases this with rfl | rfl <;> simp
  · have e : min epoch (getCurrentEpoch x.state + 1) = getCurrentEpoch x.state + 1 := by
      simp [Min.min, h]
    rw [e]
    exact Nat.le_max_right _ _

end EthLib.Consensus.DirectSafety
