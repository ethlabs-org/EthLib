module

public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMovePrices
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveCharge
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.Transition.BranchLedger
import EthLib.Base.Proofs.Uint64
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow

/-!
# The window of the move charge

`Setup` collects what a call at depth 5 or less gives about the runs from its finalized state.

`votes_run` adds up what the votes of a set of validators can earn and cost along such a run.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety DirectSafety.Apriori.Internal StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A call's state `state` and its finalized state `fin`, at most three epochs apart, from PQ. -/
structure Setup {g : ForkedBeaconState preset} {fin : BeaconState preset .pq}
    (history : Run config checks g ⟨.pq, fin⟩) (state : BeaconState preset .pq) : Prop where
  genesis : Genesis config checks g
  caps : CapOrder preset
  activation : ActivationWithinMaxEffective preset
  order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR
  window : RingWindow preset
  bands : preset.IncrementWithinUpwardBand
  delays : config.UpgradeDelayFits
  delay : 3 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat
  seed : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat
  vector : 5 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat
  apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  positive : 0 < (getCurrentEpoch fin).toNat
  call : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch state).toNat
  shallow : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch fin).toNat + 3
  /-- `fin` fixes who is active up to the epoch after the call's. -/
  seedReach : (getCurrentEpoch state).toNat + 1 ≤
    (getCurrentEpoch fin).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
  /-- A validator that exits after `fin` can't withdraw by the epoch after the call's. -/
  delayReach : (getCurrentEpoch state).toNat + 1 ≤
    (getCurrentEpoch fin).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  /-- A new slashing's delayed penalty comes after the window. -/
  vectorReach : 2 * (getCurrentEpoch state).toNat + 1 ≤
    2 * (getCurrentEpoch fin).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat
  /-- Up to the call's epoch each later state has its registry within the limit. -/
  within : ∀ z : ForkedBeaconState preset, Nonempty (Run config checks ⟨.pq, fin⟩ z) →
    (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch state).toNat →
      z.state.RegistryWithinLimit

variable {g : ForkedBeaconState preset} {fin state : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, fin⟩}

/-- Each state after `fin` is at PQ. -/
theorem Setup.pq {y : ForkedBeaconState preset} (run : Run config checks ⟨.pq, fin⟩ y) :
    .pq ≤ y.fork :=
  fork_le_of_chainSteps run.chainSteps

/-- Each state after `fin` has well-formed attesting sets. -/
theorem Setup.wellFormed (setup : Setup history state) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y) : AttestingSetsWellFormed y.state :=
  AttestingSetsWellFormed.of_run_of_lt setup.window.seedRoom (history.append run)
    (by rw [setup.genesis.phase0]; decide)

/-- Each state after `fin` has a registry that 64-bit indices can address. -/
theorem Setup.indexable (setup : Setup history state) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y) : y.state.RegistryIndexable :=
  ((history.append run).invariant setup.genesis.invariant).registryIndexable

/-- An effective balance after `fin` is at most the stored maximum in `fin`. -/
theorem Setup.effective_le_cap (setup : Setup history state) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y) {i : ℕ} (inside : i < fin.validators.data.size) :
    effectiveAt y i ≤ capAt ⟨.pq, fin⟩ i := by
  have izar : .izar ≤ y.fork := Nat.le_trans (by decide) (Setup.pq run)
  rw [← run.capAt_eq_of_izar (show Fork.izar ≤ Fork.pq by decide) inside]
  cases found : y.state.validators.data[i]? with
  | none => simp [effectiveAt, found]
  | some v =>
    have most := (history.append run).effectiveBalance_le_maxEffectiveBalance setup.genesis
      setup.caps izar v (Array.mem_of_getElem? found)
    simpa [effectiveAt, capAt, found, maxEffectiveBalanceAtFork, izar]
      using UInt64.le_iff_toNat_le.mp most

/-- An eligible weight is at most the effective balance. -/
theorem eligibleWeight_le {f : Fork} (s : BeaconState preset f) (j : ℕ) :
    eligibleWeight s j ≤ effectiveAt ⟨f, s⟩ j := by
  unfold eligibleWeight effectiveAt
  cases s.validators.data[j]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    split <;> omega

/-- What the votes at the end of an epoch pay validator `j` in a step, and nothing in a block. -/
def stepEarned (j : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  match step with
  | .slot ok => stepGain j (Step.slot (checks := checks) ok)
  | .block (fork := _fork) .. => 0

/-- What missed votes cost validator `j` in a step, and nothing in a block. -/
def stepMissed (j : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) : ℕ :=
  match step with
  | .slot ok => stepLoss j (Step.slot (checks := checks) ok)
  | .block (fork := _fork) .. => 0

/-- The votes of validators `S` along a run from `fin`, at one price for each epoch.

The bounds are asked only at the states before an epoch end of the run. -/
theorem votes_run (setup : Setup history state) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y) (S : Finset ℕ)
    (inside : ∀ j ∈ S, j < fin.validators.data.size) {b E O T U n : ℕ}
    (short : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch fin).toNat + n)
    (scored : ∀ j ∈ S, ∀ (altair : .altair ≤ Fork.pq) s,
      (fin.inactivityScores altair).data[j]? = some s → s.toNat ≤ b)
    (positive : 0 < T)
    (bounds : ∀ {m : ForkedBeaconState preset} (_pre : Run config checks ⟨.pq, fin⟩ m)
      (_rest : Run config checks m y), run = _pre.append _rest →
      getCurrentEpoch m.state < getCurrentEpoch y.state →
      ∑ j ∈ S, effectiveAt m j ≤ E ∧
        (∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat) ∧
        ∀ (late : .pq ≤ m.fork) set,
          getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
            orbitWeight m.state set S = 0 ∨ orbitWeight m.state set S ≤ O ∧
              (0 < set.orbit.data.size →
                set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)) :
    ∑ j ∈ S, runSum (stepEarned j) run ≤
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch fin).toNat) *
          (flagRewardPrice preset E T + (U - 1) * flagRewardPrice preset O T) ∧
      ∑ j ∈ S, runSum (stepMissed j) run ≤
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch fin).toNat) *
          (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T +
            E * (b + n * config.INACTIVITY_SCORE_BIAS.toNat) /
              (config.INACTIVITY_SCORE_BIAS.toNat *
                (parameters preset .pq).INACTIVITY_PENALTY_QUOTIENT.toNat)) := by
  induction run with
  | nil => simp [runSum]
  | @snoc m z pre step ih =>
    have fm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    dsimp only at fm
    obtain ⟨earned, missed⟩ := ih (by omega) fun p rest joined lt =>
      bounds p (rest.snoc step) (congrArg (fun run => run.snoc step) joined)
        (UInt64.lt_iff_toNat_lt.mpr (by
        have := UInt64.lt_iff_toNat_lt.mp lt
        omega))
    simp only [runSum, Finset.sum_add_distrib]
    -- A step that ends no epoch pays and charges nothing.
    have idle : (∀ j ∈ S, stepEarned j step = 0 ∧ stepMissed j step = 0) → _ := fun zero =>
      And.intro
        ((Nat.add_le_add earned (le_of_eq (Finset.sum_eq_zero fun j member =>
          (zero j member).1))).trans (Nat.mul_le_mul_right _
            (by omega : (getCurrentEpoch m.state).toNat - (getCurrentEpoch fin).toNat ≤
              (getCurrentEpoch z.state).toNat - (getCurrentEpoch fin).toNat)))
        ((Nat.add_le_add missed (le_of_eq (Finset.sum_eq_zero fun j member =>
          (zero j member).2))).trans (Nat.mul_le_mul_right _
            (by omega : (getCurrentEpoch m.state).toNat - (getCurrentEpoch fin).toNat ≤
              (getCurrentEpoch z.state).toNat - (getCurrentEpoch fin).toNat)))
    cases step with
    | block => exact idle fun j _ => ⟨rfl, rfl⟩
    | slot ok =>
      obtain ⟨events, eventsOk⟩ :=
        (Step.slot ok : Step config checks m z).balanceEvents_ok_any_fork
      have same : stepEvents (Step.slot (checks := checks) ok) = events := by
        simp [stepEvents, eventsOk]
      have pqM := Setup.pq pre
      rcases slot_events_pq ok pqM eventsOk with none | ⟨-, -, -, -, -, next⟩
      · exact idle fun j _ => by
          simp [stepEarned, stepMissed, stepGain, stepLoss, same, none, credits, charged]
      have next : (getCurrentEpoch m.state).toNat + 1 = (getCurrentEpoch z.state).toNat := next
      obtain ⟨weight, floor, sets⟩ := bounds pre (Run.nil.snoc (Step.slot ok)) rfl
        (UInt64.lt_iff_toNat_lt.mpr (by omega))
      have sizes := registryGrows_of_chainSteps pre.chainSteps
      -- Outside the orbit the votes count once.
      obtain ⟨O', U', orbitLe, uplift, small⟩ : ∃ O' U' : ℕ,
          (∀ set, getAttestingSet m.state pqM (getPreviousEpoch m.state) = .ok set →
            orbitWeight m.state set S ≤ O') ∧
          (∀ set, getAttestingSet m.state pqM (getPreviousEpoch m.state) = .ok set →
            0 < set.orbit.data.size →
              set.orbitCandidateCount.toNat ≤ U' * set.orbit.data.size) ∧
          ∀ c d : ℕ, (U' - 1) * (c * O' / d) ≤ (U - 1) * (c * O / d) := by
        cases read : getAttestingSet m.state pqM (getPreviousEpoch m.state) with
        | error => exact ⟨0, 0, nofun, nofun, fun c d => by simp⟩
        | ok set =>
          rcases sets pqM set read with out | ⟨held, seats⟩
          · refine ⟨0, set.orbitCandidateCount.toNat, fun other same => ?_, fun other same => ?_,
              fun c d => by simp⟩
            · obtain rfl := Except.ok.inj same
              exact le_of_eq out
            · obtain rfl := Except.ok.inj same
              exact Nat.le_mul_of_pos_right _
          · refine ⟨O, U, fun other same => ?_, fun other same => ?_, fun _ _ => le_rfl⟩
            · obtain rfl := Except.ok.inj same
              exact held
            · obtain rfl := Except.ok.inj same
              exact seats
      obtain ⟨pays, costs⟩ := slot_votes_le (checks := checks) ok pqM setup.window.seedRoom
        (setup.wellFormed pre) (setup.indexable pre) S
        (fun j member => Nat.lt_of_lt_of_le (inside j member) sizes)
        (b := b + ((getCurrentEpoch m.state).toNat - (getCurrentEpoch fin).toNat) *
          config.INACTIVITY_SCORE_BIAS.toNat)
        (fun j member => score_run pre (Nat.le_refl _) j (scored j member))
        ((Finset.sum_le_sum fun j _ => eligibleWeight_le m.state j).trans weight)
        orbitLe floor positive uplift
      replace pays := pays.trans (Nat.add_le_add_left (small _ _) _)
      replace costs := costs.trans (Nat.add_le_add_right (Nat.add_le_add_left (small _ _) _) _)
      have count : (getCurrentEpoch z.state).toNat - (getCurrentEpoch fin).toNat =
          (getCurrentEpoch m.state).toNat - (getCurrentEpoch fin).toNat + 1 := by omega
      rw [count, Nat.succ_mul, Nat.succ_mul]
      refine ⟨Nat.add_le_add earned pays, Nat.add_le_add missed (costs.trans ?_)⟩
      refine Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ ?_)) _
      rw [Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

/-- Up to two epochs after `fin`, the previous epoch's set is one of the three that `fin` holds. -/
theorem set_of_fin (setup : Setup history state) {m : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ m)
    (near : (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch fin).toNat + 2)
    (late : .pq ≤ m.fork) {set : AttestingSet preset}
    (read : getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set) :
    ∃ t ∈ [getPreviousEpoch fin, getCurrentEpoch fin, getCurrentEpoch fin + 1],
      getAttestingSet fin (Nat.le_refl _) t = .ok set := by
  have grows := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  have positive := setup.positive
  have small := (getCurrentEpoch m.state).toNat_lt
  have previous := getPreviousEpoch_toNat m.state
  dsimp only at grows
  have kept := Run.getAttestingSet_kept setup.window.lookahead setup.window.three run
    (Nat.le_refl _) late (hi := (getCurrentEpoch m.state).toNat) (e := getPreviousEpoch m.state)
    (fun E low high => by dsimp only at low; omega) (Nat.le_refl _)
  rw [read] at kept
  refine ⟨getPreviousEpoch m.state, ?_, kept.symm⟩
  have finPrevious := getPreviousEpoch_toNat fin
  have cases : (getPreviousEpoch m.state).toNat = (getPreviousEpoch fin).toNat ∨
      (getPreviousEpoch m.state).toNat = (getCurrentEpoch fin).toNat ∨
      (getPreviousEpoch m.state).toNat = (getCurrentEpoch fin + 1).toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases cases with same | same | same
  · exact .inl (UInt64.toNat_inj.mp same)
  · exact .inr (.inl (UInt64.toNat_inj.mp same))
  · exact .inr (.inr (UInt64.toNat_inj.mp same))

/-- The orbit factor of a validator covers each set of `fin` that holds it in the orbit. -/
theorem le_pinScale {set : AttestingSet preset} {i : ℕ} {t : Epoch}
    (listed : t ∈ [getPreviousEpoch fin, getCurrentEpoch fin, getCurrentEpoch fin + 1])
    (read : getAttestingSet fin (Nat.le_refl _) t = .ok set)
    (member : set.orbit.data.contains (UInt64.ofNat i) = true) :
    set.orbitCandidateCount.toNat ≤ pinScale (Nat.le_refl _) fin i * set.orbit.data.size := by
  have seats : 0 < set.orbit.data.size := by
    rcases Nat.eq_zero_or_pos set.orbit.data.size with none | some
    · rw [Array.eq_empty_of_size_eq_zero none] at member
      simp at member
    · exact some
  have covers : (set.orbitCandidateCount.toNat + set.orbit.data.size - 1) /
      set.orbit.data.size ≤ pinScale (Nat.le_refl _) fin i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    unfold pinScale
    simp only [List.foldl_cons, List.foldl_nil]
    rcases listed with rfl | rfl | rfl <;> rw [read] <;> simp only [member, ↓reduceIte] <;> omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ covers)
  have split := Nat.div_add_mod (set.orbitCandidateCount.toNat + set.orbit.data.size - 1)
    set.orbit.data.size
  have rest := Nat.mod_lt (set.orbitCandidateCount.toNat + set.orbit.data.size - 1) seats
  rw [Nat.mul_comm] at split
  omega

/-- The orbit factor is at least one. -/
theorem one_le_pinScale (i : ℕ) : 1 ≤ pinScale (Nat.le_refl _) fin i := by
  unfold pinScale
  simp only [List.foldl_cons, List.foldl_nil]
  omega

/-- One vote price and its orbit part are at most the orbit factor times the price. -/
theorem flagPrice_le (E floor scale : ℕ) (one : 1 ≤ scale) :
    flagRewardPrice preset E (max 1 floor) +
        (scale - 1) * flagRewardPrice preset E (max 1 floor) =
          scale * pinVotePrice preset 56 E floor ∧
      flagPenaltyPrice preset E (max 1 floor) +
        (scale - 1) * flagPenaltyPrice preset E (max 1 floor) =
          scale * pinVotePrice preset 41 E floor := by
  have rewards : flagRewardPrice preset E (max 1 floor) = pinVotePrice preset 56 E floor := rfl
  have penalties : flagPenaltyPrice preset E (max 1 floor) = pinVotePrice preset 41 E floor := rfl
  rw [rewards, penalties]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le one
  constructor <;> rw [Nat.add_sub_cancel_left] <;> ring

/-- The total of the base reward is positive, and at least the stake of any active validators. -/
theorem active_le_total {f : Fork} {s : BeaconState preset f} {total : Gwei}
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) (pq : .pq ≤ f)
    (based : getBaseRewardTotal config s = .ok total)
    (W : Finset ℕ) (active : ∀ i ∈ W, isActiveAt s (getCurrentEpoch s) i = true) :
    1 ≤ total.toNat ∧ ∑ i ∈ W, effectiveAt ⟨f, s⟩ i ≤ total.toNat := by
  unfold getBaseRewardTotal at based
  simp only [pq, ↓reduceIte] at based
  unfold getTotalActiveStake at based
  obtain ⟨indices, listed, staked⟩ := bind_ok_iff.mp based
  rw [liftArith, mapError_ok_iff, Uint64.mapM_ofNatChecked_eq_ok_iff] at listed
  obtain ⟨fits, rfl⟩ := listed
  obtain ⟨-, small, rfl⟩ := getTotalBalance_ok_iff.mp staked
  rw [UInt64.toNat_max, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
  refine ⟨by omega, le_trans ?_ (Nat.le_max_right _ _)⟩
  have within : W ⊆ Finset.range s.validators.data.size := fun i member => by
    obtain ⟨v, found, -⟩ := isActiveAt_eq_true_iff.mp (active i member)
    exact Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1
  rw [sumMarked_eq_sum]
  refine le_trans (Finset.sum_le_sum (g := fun j => if j ∈ W then effectiveAt ⟨f, s⟩ j else 0)
    fun i member => by simp [member]) ?_
  refine (Finset.sum_le_sum_of_subset within).trans ?_
  rw [← Multiset.sum_coe, ← Multiset.map_coe]
  refine Finset.sum_le_sum (s := Finset.range s.validators.data.size) fun j member => ?_
  have lt := Finset.mem_range.mp member
  split
  swap
  · exact Nat.zero_le _
  rename_i held
  obtain ⟨v, found, live⟩ := isActiveAt_eq_true_iff.mp (active j held)
  have chosen : j ∈ s.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
      if isActiveValidator validator (getCurrentEpoch s) then some index else none :=
    List.mem_filterMap.mpr ⟨(v, j), List.mem_zipIdx_iff_getElem?.mpr (by simp [found]),
      by simp [live]⟩
  have small := fits j chosen
  have listed : ((s.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
        if isActiveValidator validator (getCurrentEpoch s) then some index
        else none).map Nat.toUInt64).any (·.toNat == j) = true := by
    simp only [List.any_eq_true, List.mem_map, beq_iff_eq]
    exact ⟨j.toUInt64, ⟨j, chosen, rfl⟩, by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]⟩
  simp only [getElem?_markIndices, lt, ↓reduceIte, Option.getD_some, listed]
  exact le_rfl

/-- After the third epoch end from `fin`, no set whose votes the run pays has `i` in its orbit.

`fin` holds the sets of the first three ends. -/
def Apart {y : ForkedBeaconState preset} (run : Run config checks ⟨.pq, fin⟩ y) (i : ℕ) : Prop :=
  ∀ {m : ForkedBeaconState preset} (pre : Run config checks ⟨.pq, fin⟩ m)
    (rest : Run config checks m y), run = pre.append rest →
    getCurrentEpoch m.state < getCurrentEpoch y.state →
    (getCurrentEpoch fin).toNat + 2 < (getCurrentEpoch m.state).toNat →
    ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        UInt64.ofNat i ∉ set.orbit.data

/-- A run of at most three epoch ends reads only sets that `fin` holds. -/
theorem Apart.of_short {y : ForkedBeaconState preset} {run : Run config checks ⟨.pq, fin⟩ y}
    {i : ℕ}
    (short : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch fin).toNat + 3) :
    Apart run i := fun _ _ _ lt far => by
  have := UInt64.lt_iff_toNat_lt.mp lt
  omega

/-- **What a validator earns and misses by its own votes is within its charge.**

`floor` is a lower bound on the active stake before each epoch end of the run. -/
theorem own_votes (setup : Setup history state) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y) {i floor ends : ℕ}
    -- The validator is in the registry of `fin`.
    (inside : i < fin.validators.data.size)
    (short : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch fin).toNat + ends)
    -- No orbit that the window writes holds the validator at a later end.
    (apart : Apart run i)
    (active : ∀ {m : ForkedBeaconState preset} (_pre : Run config checks ⟨.pq, fin⟩ m)
      (_rest : Run config checks m y), getCurrentEpoch m.state < getCurrentEpoch y.state →
      ∀ total, getBaseRewardTotal config m.state = .ok total → floor ≤ total.toNat) :
    runSum (stepEarned i) run ≤ pinOwnGain (Nat.le_refl _) fin floor ends i ∧
      runSum (stepMissed i) run ≤ pinOwnLoss config (Nat.le_refl _) fin floor ends i := by
  have votes := votes_run setup run {i} (by simpa using inside)
    (b := pinScore (Nat.le_refl _) fin i) (E := capAt ⟨.pq, fin⟩ i) (O := capAt ⟨.pq, fin⟩ i)
    (T := max 1 floor) (U := pinScale (Nat.le_refl _) fin i) (n := ends) short
    (fun j member altair s found => by
      obtain rfl := Finset.mem_singleton.mp member
      simp [pinScore, found])
    (by omega) fun {m} pre rest joined lt => by
      have ltNat := UInt64.lt_iff_toNat_lt.mp lt
      refine ⟨by simpa using setup.effective_le_cap pre inside, fun total totalOk => ?_,
        fun late set read => ?_⟩
      · exact Nat.max_le.mpr ⟨(active_le_total setup.bands.1 (Setup.pq pre)
          totalOk ∅ nofun).1, active pre rest lt total totalOk⟩
      · by_cases member : set.orbit.data.contains (UInt64.ofNat i) = true
        · have near : (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch fin).toNat + 2 := by
            by_contra far
            exact apart pre rest joined lt (Nat.not_le.mp far) late set read
              (Array.contains_iff_mem.mp member)
          obtain ⟨t, listed, held⟩ := set_of_fin setup pre near late read
          refine .inr ⟨?_, fun _ => le_pinScale listed held member⟩
          simp only [orbitWeight, Finset.sum_singleton]
          split
          · exact (eligibleWeight_le _ _).trans (setup.effective_le_cap pre inside)
          · exact Nat.zero_le _
        · refine .inl ?_
          simp only [orbitWeight, Finset.sum_singleton]
          rw [ite_eq_right]
          intro listed
          obtain ⟨v, inOrbit, rfl⟩ := List.mem_map.mp listed
          exact member (by simpa [UInt64.ofNat_toNat] using inOrbit)
  simp only [Finset.sum_singleton] at votes
  obtain ⟨gain, loss⟩ := votes
  obtain ⟨rewards, penalties⟩ := flagPrice_le (preset := preset) (capAt ⟨.pq, fin⟩ i) floor
    (pinScale (Nat.le_refl _) fin i) (one_le_pinScale i)
  rw [rewards] at gain
  rw [penalties] at loss
  exact ⟨gain.trans (Nat.mul_le_mul_right _ (by omega)),
    loss.trans (Nat.mul_le_mul_right _ (by omega))⟩

end EthLib.Consensus.PinMove
