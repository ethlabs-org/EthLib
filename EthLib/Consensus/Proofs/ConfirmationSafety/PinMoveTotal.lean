module

public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveWhistle
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow
import EthLib.Consensus.Proofs.Transition.BranchLedger
import EthLib.Consensus.Proofs.Transition.BlockCreditBound

/-!
# The shared credits of a window against its charge

`Closed` is a run from `fin` that ends with an epoch, no later than the call's epoch.

`shared_total` bounds the shared credits along it by `pinPaid`, `pinSlashingRise` and the landings.

`toll_total` bounds their tolls by the last part of `pinSharedRise`.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety DirectSafety.Apriori.Internal StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {g : ForkedBeaconState preset} {fin state : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, fin⟩}

/-- What the call allows, besides `Setup`: the estimates of the charge apply. -/
structure Estimated (config : Config) (state fin : BeaconState preset .pq) : Prop where
  deep : pinDepth state fin ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  quotient : 2 ≤ (parameters preset .pq).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  narrow : preset.downwardBand ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- **The votes in the blocks up to the call's epoch pay their proposers at most their share.** -/
theorem rewards_le (setup : Setup history state) {m : ForkedBeaconState preset}
    (pre : Run config checks ⟨.pq, fin⟩ m)
    (early : (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch state).toNat)
    (S : Finset ℕ) (fits : ∀ i ∈ S, i < 2 ^ 64) :
    ∑ i ∈ S, runSum (stepReward i) pre ≤
      (pinDepth state fin - 1 + 1) *
        ((config.CORE_SIZE.toNat + pinTopScale config (Nat.le_refl _) state fin *
          config.ORBIT_SIZE.toNat) * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat * pinRate config (Nat.le_refl _) state fin) *
              56 / 448 := by
  set U := pinTopScale config (Nat.le_refl _) state fin
  set T := max 1 (pinFloor config (Nat.le_refl _) state fin) with floorEq
  have one : 1 ≤ U := Nat.le_max_left _ _
  have fm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  have call := setup.call
  dsimp only at fm
  have less : ∀ {k : ForkedBeaconState preset}, Run config checks k m →
      (getCurrentEpoch k.state).toNat ≤ (getCurrentEpoch state).toNat := fun rest =>
    (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)).trans early
  have main := Run.proposerCredits_le_attesting_cap setup.genesis history pre (Nat.le_refl _)
    setup.caps (fun _ => setup.order) setup.window setup.twoSlots S fits (T := T) (U := U)
    (by omega) (fun {k} head rest _ config' total based => by
      have pqK := Setup.pq head
      have same : getBaseRewardTotal config k.state = getBaseRewardTotal config' k.state := by
        unfold getBaseRewardTotal
        simp only [pqK, ↓reduceIte]
      exact Nat.max_le.mpr ⟨(active_le_total setup.bands.1 pqK based ∅ nofun).1,
        floor_le_total setup head (less rest) (same.trans based)⟩)
    (fun {k} head rest _ pqK epoch set recent read seats =>
      uplift_le_topScale setup head (less rest) pqK recent read seats)
  rw [rewards_eq]
  have root : T.sqrt = max 1 (pinFloor config (Nat.le_refl _) state fin).sqrt := by
    rcases Nat.eq_zero_or_pos (pinFloor config (Nat.le_refl _) state fin) with zero | some
    · rw [floorEq, zero]
      simp
    · have := Nat.sqrt_pos.mpr some
      rw [floorEq, Nat.max_eq_right some, Nat.max_eq_right this]
  have price : capRewardAt preset T = preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * pinRate config (Nat.le_refl _) state fin := by
    unfold capRewardAt pinRate
    rw [root]
  refine (Nat.le_div_iff_mul_le (by decide)).mpr (main.trans ?_)
  have weight : flagWeightTotal Fork.pq = 56 := by decide
  rw [price, weight, Nat.max_eq_left one, ← Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ ?_)
  · unfold pinDepth
    simp only [epochAt]
    omega
  · generalize pinRate config (Nat.le_refl _) state fin = rate
    generalize preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat = largest
    generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat = inc
    calc _ = (config.CORE_SIZE.toNat + U * config.ORBIT_SIZE.toNat) * (largest / inc) * rate := by
          ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le_mul_div_assoc _ _ _)

/-- Deposits and proposer rewards together are within `pinPaid`. -/
private theorem paid_le (setup : Setup history state) {m y : ForkedBeaconState preset}
    (pre : Run config checks ⟨.pq, fin⟩ m) (run : Run config checks ⟨.pq, fin⟩ y)
    (early : (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch state).toNat)
    (short : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch state).toNat + 1)
    (S : Finset ℕ) (inside : ∀ i ∈ S, i < fin.validators.data.size)
    (held : Unwithdrawn fin S config checks y) :
    ∑ i ∈ S, runSum (stepDeposit i) run + ∑ i ∈ S, runSum (stepReward i) pre ≤
      pinPaid config (Nat.le_refl _) state fin (pinDepth state fin - 1) := by
  have deposits := deposits_le setup run S held
  have rewards := rewards_le setup pre early S fun i member => setup.small (inside i member)
  unfold pinPaid
  dsimp only
  refine (Nat.add_le_add deposits rewards).trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ ?_) _) _)
  unfold pinDepth
  omega

/-- The largest of some balances, by count, bound the sum over any set of that size. -/
theorem sum_le_top (S : Finset ℕ) {count : ℕ}
    (inside : ∀ i ∈ S, i < fin.validators.data.size) (few : S.card ≤ count) :
    ∑ i ∈ S, pinReachedBalance fin i ≤ pinTopBalances fin count := by
  classical
  set f := pinReachedBalance fin
  set order : ℕ → ℕ → Bool := fun a b => decide (b ≤ a)
  set sorted := ((List.range fin.validators.data.size).map f).mergeSort order
  have total : ∀ a b : ℕ, (order a b || order b a) = true := fun a b => by
    simp only [order, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have transitive : ∀ a b c : ℕ, order a b = true → order b c = true → order a c = true :=
    fun a b c one two => by
      simp only [order, decide_eq_true_eq] at one two ⊢
      omega
  have descending : sorted.Pairwise (fun a b => b ≤ a) :=
    (List.pairwise_mergeSort transitive total _).imp fun h => by simpa [order] using h
  -- Any sublist of a descending list sums to at most its start of the same length.
  have start : ∀ (l part : List ℕ), l.Pairwise (fun a b => b ≤ a) → List.Sublist part l →
      ∀ k, part.length ≤ k → part.sum ≤ (l.take k).sum := by
    intro l
    induction l with
    | nil =>
      intro part _ sub k _
      rw [List.sublist_nil.mp sub]
      simp
    | cons a rest ih =>
      intro part ordered sub k long
      obtain ⟨high, lower⟩ := List.pairwise_cons.mp ordered
      cases k with
      | zero =>
        rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp long)]
        simp
      | succ k =>
        rw [List.take_succ_cons, List.sum_cons]
        cases part with
        | nil => simp
        | cons b tail =>
          rcases List.sublist_cons_iff.mp sub with skip | ⟨tail', same, keep⟩
          · have below := high b (skip.subset (.head _))
            have less := ih tail lower ((List.sublist_cons_self b tail).trans skip) k
              (by simp only [List.length_cons] at long; omega)
            simp only [List.sum_cons]
            omega
          · obtain ⟨rfl, rfl⟩ := List.cons.inj same
            have less := ih tail lower keep k
              (by simp only [List.length_cons] at long; omega)
            simp only [List.sum_cons]
            omega
  have named : (S.toList.map f).Subperm sorted := by
    have subset : S.toList.Subperm (List.range fin.validators.data.size) :=
      S.nodup_toList.subperm fun i member =>
        List.mem_range.mpr (inside i (Finset.mem_toList.mp member))
    obtain ⟨l, perm, sub⟩ := subset
    exact List.Subperm.trans ⟨l.map f, perm.map f, sub.map f⟩
      (List.mergeSort_perm _ _).symm.subperm
  obtain ⟨part, perm, sub⟩ := named
  have sums : ∑ i ∈ S, f i = part.sum := by
    rw [perm.sum_eq, Finset.sum_map_toList]
  rw [sums]
  refine start sorted part descending sub count ?_
  rw [perm.length_eq, List.length_map, Finset.length_toList]
  exact few

/-- The gains of a validator are its votes' rewards. -/
theorem stepEarned_eq (i : ℕ) {x y : ForkedBeaconState preset} (step : Step config checks x y) :
    stepEarned i step = stepGain i step := by
  cases step <;> rfl

/-- The own gains of a validator up to the call's epoch, or to its end. -/
theorem gains_le (setup : Setup history state) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y)
    (short : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch state).toNat + 1) {i : ℕ}
    -- The validator is in the registry of `fin`.
    (inside : i < fin.validators.data.size)
    -- No orbit that the window writes holds the validator at a later end.
    (apart : Apart run i) :
    runSum (stepGain i) run ≤ pinOwnGain (Nat.le_refl _) fin
      (pinFloor config (Nat.le_refl _) state fin) (pinDepth state fin - 1) i := by
  have shallow := setup.shallow
  have call := setup.call
  have depth : pinDepth state fin - 1 =
      (getCurrentEpoch state).toNat + 1 - (getCurrentEpoch fin).toNat := by
    unfold pinDepth
    omega
  have votes := (own_votes setup run (ends := pinDepth state fin - 1) inside (by omega) apart
    fun {m} pre _ lt total based => floor_le_total setup pre (by
      have := UInt64.lt_iff_toNat_lt.mp lt
      omega) based).1
  have same : runSum (stepEarned i) run = runSum (stepGain i) run := by
    have := runSum_add (stepEarned i) (fun _ => 0) (stepGain i)
      (fun step => by rw [stepEarned_eq]; rfl) run
    have zero : ∀ {z : ForkedBeaconState preset} (run : Run config checks ⟨.pq, fin⟩ z),
        runSum (fun {x y : ForkedBeaconState preset} (_ : Step config checks x y) => 0) run =
          0 := by
      intro z run
      induction run with
      | nil => rfl
      | snoc _ _ ih => simp only [runSum, ih]
    rw [zero, Nat.add_zero] at this
    exact this
  rw [← same]
  exact votes

/-- A shared credit along a run, split into its four sources. -/
theorem shared_split (setup : Setup history state) {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, fin⟩ y) (i : ℕ) :
    runSum (stepShared i) run ≤ runSum (stepDeposit i) run + runSum (stepLanded i) run +
      runSum (stepReward i) run + runSum (stepWhistle i) run := by
  induction run with
  | nil => exact Nat.zero_le _
  | snoc pre step ih =>
    have one := stepShared_le setup.genesis (history.append pre) step (Setup.pq pre) i
    simp only [runSum]
    omega

/-- **The slashing rewards up to the call's epoch are within `pinSlashingRise`.** -/
theorem whistle_total (setup : Setup history state) (estimated : Estimated config state fin)
    {m : BeaconState preset .pq} (pre : Run config checks ⟨.pq, fin⟩ ⟨.pq, m⟩)
    (early : (getCurrentEpoch m).toNat ≤ (getCurrentEpoch state).toNat) (P : Finset ℕ) :
    ∑ i ∈ P, runSum (stepWhistle i) pre ≤
      pinSlashingRise config (Nat.le_refl _) state fin (pinDepth state fin - 1) := by
  classical
  have shallow := setup.shallow
  have call := setup.call
  have two := estimated.quotient
  set N := newlySlashed (⟨.pq, fin⟩ : ForkedBeaconState preset) ⟨.pq, m⟩
  obtain ⟨inside, few⟩ := newlySlashed_facts setup pre (by dsimp only; omega)
  have held := newlySlashed_unwithdrawn setup pre (by dsimp only; omega)
  set q := (parameters preset .pq).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  -- A source of a landing counts at its maximum, and any other validator at its credits.
  set reach : ℕ → ℕ := fun i => if pinInflowCharged m fin i then capAt ⟨.pq, fin⟩ i else
    pinReachedBalance fin i + runSum (stepGain i) pre + runSum (stepShared i) pre
  have bound : ∀ Q : Finset ℕ, ∑ i ∈ Q, runSum (stepWhistle i) pre ≤ (∑ i ∈ N, reach i) / q :=
    fun Q => whistle_le setup pre Q reach fun i member {k} head rest split => by
      by_cases charged : pinInflowCharged m fin i
      · simp only [reach, charged, ↓reduceIte]
        exact setup.effective_le_cap head (inside i member)
      · simp only [reach, charged, ↓reduceIte]
        have own := (effective_le_reached head (inside i member)).1
        rw [split, runSum_append, runSum_append]
        omega
  have blocks : pre.blockCount ≤ (pinDepth state fin - 1) * preset.SLOTS_PER_EPOCH.toNat := by
    have slots := setup.twoSlots
    refine (pre.blockCount_le_epochs (by omega)).trans (Nat.mul_le_mul_right _ ?_)
    unfold pinDepth
    dsimp only
    omega
  set A := N.filter fun i => pinInflowCharged m fin i
  set B := N.filter fun i => ¬ pinInflowCharged m fin i
  have insideB : ∀ i ∈ B, i < fin.validators.data.size := fun i member =>
    inside i (Finset.mem_filter.mp member).1
  -- The sources.
  have sources : ∑ i ∈ A, capAt ⟨.pq, fin⟩ i ≤ ((pinLandings state fin).map fun c =>
      PinTerms.capAt ⟨.pq, fin⟩ c.sourceIndex.toNat).sum := by
    refine sum_le_list A (capAt ⟨.pq, fin⟩)
      (fun c : PendingConsolidation => c.sourceIndex.toNat) _ fun i member => ?_
    have charged := (Finset.mem_filter.mp member).2
    unfold pinInflowCharged pinInflowQueue at charged
    simp only [show Fork.pectra ≤ Fork.pq by decide, ↓reduceDIte, List.any_eq_true,
      beq_iff_eq] at charged
    obtain ⟨e, listed, rfl⟩ := charged
    obtain ⟨inQueue, due⟩ := List.mem_filter.mp listed
    refine ⟨e, ?_, rfl⟩
    unfold pinLandings
    simp only [show Fork.pectra ≤ Fork.pq by decide, ↓reduceDIte]
    refine List.mem_filter.mpr ⟨inQueue, ?_⟩
    unfold pinInflowDue pinInflowCutoff at due
    revert due
    cases fin.validators.data[e.sourceIndex.toNat]? with
    | none => simp
    | some v =>
      simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
      exact fun ⟨clear, due⟩ => ⟨clear, by omega⟩
  -- Every other slashed validator.
  have reachedB : ∑ i ∈ B, pinReachedBalance fin i ≤ pinTopBalances fin
      ((pinDepth state fin - 1) * preset.SLOTS_PER_EPOCH.toNat *
        (preset.MAX_PROPOSER_SLASHINGS.toNat +
          preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat / 2)) :=
    sum_le_top B insideB ((Finset.card_le_card (Finset.filter_subset _ _)).trans
      (few.trans (Nat.mul_le_mul_right _ blocks)))
  have gainsB : ∑ i ∈ B, runSum (stepGain i) pre ≤
      ∑ i ∈ Finset.range fin.validators.data.size, pinOwnGain (Nat.le_refl _) fin
        (pinFloor config (Nat.le_refl _) state fin) (pinDepth state fin - 1) i :=
    (Finset.sum_le_sum fun i member =>
      gains_le setup pre (by dsimp only; omega) (insideB i member)
        (Apart.of_short (by dsimp only; omega))).trans
        (Finset.sum_le_sum_of_subset fun i member => Finset.mem_range.mpr (insideB i member))
  have sharedB : ∑ i ∈ B, runSum (stepShared i) pre ≤
      pinPaid config (Nat.le_refl _) state fin (pinDepth state fin - 1) +
        pinLandingMass state fin + (∑ i ∈ N, reach i) / q := by
    have split := Finset.sum_le_sum fun i (_ : i ∈ B) => shared_split setup pre i
    simp only [Finset.sum_add_distrib] at split
    have paid := paid_le setup pre pre early (by dsimp only; omega) B insideB
      fun i member => held i (Finset.mem_filter.mp member).1
    have landed := landing_credits setup pre (by omega) estimated.deep B
      fun i member => (Finset.mem_filter.mp member).2
    have whistles := bound B
    omega
  have total : ∑ i ∈ N, reach i =
      ∑ i ∈ A, capAt ⟨.pq, fin⟩ i + (∑ i ∈ B, pinReachedBalance fin i +
        ∑ i ∈ B, runSum (stepGain i) pre + ∑ i ∈ B, runSum (stepShared i) pre) := by
    rw [← Finset.sum_filter_add_sum_filter_not N fun i => pinInflowCharged m fin i,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i member => by
        simp only [reach, (Finset.mem_filter.mp member).2, ↓reduceIte]
    · exact Finset.sum_congr rfl fun i member => by
        simp only [reach, (Finset.mem_filter.mp member).2, ↓reduceIte]
  refine (bound P).trans ?_
  unfold pinSlashingRise
  dsimp only
  change _ ≤ _ / (q - 1)
  set R := (∑ i ∈ N, reach i) / q
  have share : R * q ≤ ∑ i ∈ N, reach i := Nat.div_mul_le_self _ _
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- **The deposits and the proposers' rewards of a window are within their charge.** -/
theorem shared_rest (setup : Setup history state) (estimated : Estimated config state fin)
    {m y : BeaconState preset .pq} (pre : Run config checks ⟨.pq, fin⟩ ⟨.pq, m⟩)
    (ok : advanceSlotAcross config checks ⟨.pq, m⟩ = .ok ⟨.pq, y⟩)
    (early : (getCurrentEpoch m).toNat ≤ (getCurrentEpoch state).toNat)
    (short : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch state).toNat + 1) (P : Finset ℕ)
    (inside : ∀ i ∈ P, i < fin.validators.data.size)
    (held : Unwithdrawn fin P config checks ⟨.pq, y⟩) :
    ∑ i ∈ P, runSum (stepDeposit i) (pre.snoc (.slot ok)) +
        ∑ i ∈ P, runSum (stepReward i) (pre.snoc (.slot ok)) +
          ∑ i ∈ P, runSum (stepWhistle i) (pre.snoc (.slot ok)) ≤
      pinPaid config (Nat.le_refl _) state fin (pinDepth state fin - 1) +
        pinSlashingRise config (Nat.le_refl _) state fin (pinDepth state fin - 1) :=
  Nat.add_le_add (paid_le setup pre (pre.snoc (.slot ok)) early short P inside held)
    (whistle_total setup estimated pre early P)

/-- **The shared credits of a window are within their charge.**

The run ends with an epoch, no later than the call's.

No validator of `P` can withdraw by then, and none is the source of a landing. -/
theorem shared_total (setup : Setup history state) (estimated : Estimated config state fin)
    {m y : BeaconState preset .pq} (pre : Run config checks ⟨.pq, fin⟩ ⟨.pq, m⟩)
    (ok : advanceSlotAcross config checks ⟨.pq, m⟩ = .ok ⟨.pq, y⟩)
    (early : (getCurrentEpoch m).toNat ≤ (getCurrentEpoch state).toNat)
    (short : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch state).toNat + 1) (P : Finset ℕ)
    (inside : ∀ i ∈ P, i < fin.validators.data.size)
    (held : Unwithdrawn fin P config checks ⟨.pq, y⟩)
    (outside : ∀ i ∈ P, ¬ pinInflowCharged y fin i) :
    ∑ i ∈ P, runSum (stepShared i) (pre.snoc (.slot ok)) ≤
      pinPaid config (Nat.le_refl _) state fin (pinDepth state fin - 1) +
        pinSlashingRise config (Nat.le_refl _) state fin (pinDepth state fin - 1) +
          pinLandingMass state fin := by
  have split := Finset.sum_le_sum fun i (_ : i ∈ P) =>
    shared_split setup (pre.snoc (.slot ok)) i
  simp only [Finset.sum_add_distrib] at split
  have rest := shared_rest setup estimated pre ok early short P inside held
  have landed := landing_credits setup (pre.snoc (.slot ok)) short estimated.deep P outside
  omega

/-- A slot's deposits credit at most `MAX_PENDING_DEPOSITS_PER_EPOCH` old validators. -/
private theorem deposit_count {m z : ForkedBeaconState preset} {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g m)
    (ok : advanceSlotAcross config checks m = .ok z) (pq : .pq ≤ m.fork) (P : Finset ℕ)
    (inside : ∀ i ∈ P, i < m.state.validators.data.size) :
    (P.filter fun i => stepDeposit i (Step.slot (checks := checks) ok) ≠ 0).card ≤
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  obtain ⟨events, eventsOk⟩ :=
    (Step.slot ok : Step config checks m z).balanceEvents_ok_any_fork
  have same : stepEvents (Step.slot (checks := checks) ok) = events := by
    simp [stepEvents, eventsOk]
  simp only [stepDeposit, same, depositCredits]
  rcases slot_deposits_pq ok pq (history.invariant genesis.invariant) eventsOk with ⟨none, -⟩ |
    ⟨electra, reset, deposited, final, passOk, filtered, grown, -, -, matched, -⟩
  · have empty : events.filter (fun e => decide (e.source = .deposits)) = [] :=
      List.filter_eq_nil_iff.mpr fun e member same => none e member (of_decide_eq_true same)
    simp [empty]
  · rw [filtered]
    obtain ⟨credit, keys, few, off, rise, -⟩ := rise_pendingDeposits_processed passOk matched
    refine (Finset.card_le_card fun i member => ?_).trans few
    obtain ⟨old, positive⟩ := Finset.mem_filter.mp member
    by_contra away
    have := rise i (Nat.lt_of_lt_of_le (inside i old) grown)
    rw [off i away] at this
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, creditAt] at positive
    omega

/-- **The shared credits of a window reach few validators.** -/
theorem toll_total (setup : Setup history state) (estimated : Estimated config state fin)
    {m y : BeaconState preset .pq} (pre : Run config checks ⟨.pq, fin⟩ ⟨.pq, m⟩)
    (ok : advanceSlotAcross config checks ⟨.pq, m⟩ = .ok ⟨.pq, y⟩)
    (early : (getCurrentEpoch m).toNat ≤ (getCurrentEpoch state).toNat)
    (short : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch state).toNat + 1) (P : Finset ℕ)
    (inside : ∀ i ∈ P, i < fin.validators.data.size) :
    ∑ i ∈ P, runSum (stepToll i) (pre.snoc (.slot ok)) ≤
      (pinDepth state fin - 1) * (preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat +
        preset.SLOTS_PER_EPOCH.toNat + (pinLandings state fin).length) * preset.upwardBand := by
  classical
  set each := preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat + (pinLandings state fin).length
  suffices strong : ∀ {z : ForkedBeaconState preset} (run : Run config checks ⟨.pq, fin⟩ z),
      (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch state).toNat + 1 →
      ∑ i ∈ P, runSum (stepToll i) run ≤ (run.blockCount +
        ((getCurrentEpoch z.state).toNat - (getCurrentEpoch fin).toNat) * each) *
          preset.upwardBand by
    refine (strong (pre.snoc (.slot ok)) short).trans (Nat.mul_le_mul_right _ ?_)
    have slots := setup.twoSlots
    have call := setup.call
    have blocks := pre.blockCount_le_epochs (by omega)
    have count : (pre.snoc (Step.slot ok)).blockCount = pre.blockCount := rfl
    have depth : pinDepth state fin - 1 =
        (getCurrentEpoch state).toNat + 1 - (getCurrentEpoch fin).toNat := by
      unfold pinDepth
      omega
    rw [count, depth]
    dsimp only at blocks ⊢
    set ends := (getCurrentEpoch state).toNat + 1 - (getCurrentEpoch fin).toNat
    calc pre.blockCount + ((getCurrentEpoch y).toNat - (getCurrentEpoch fin).toNat) * each
        ≤ ends * preset.SLOTS_PER_EPOCH.toNat + ends * each :=
          Nat.add_le_add (blocks.trans (Nat.mul_le_mul_right _ (by omega)))
            (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by simp only [each]; ring
  intro z run
  induction run with
  | nil => intro _; simp [runSum]
  | @snoc a b head step ih =>
    intro near
    have ab := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    have fa := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps head.chainSteps)
    dsimp only at fa
    have prior := ih (by omega)
    have pqA := Setup.pq head
    have sizes := registryGrows_of_chainSteps head.chainSteps
    -- One step tolls one upward band for each validator that it credits.
    have paid : ∑ i ∈ P, stepToll i step =
        (P.filter fun i => stepShared i step ≠ 0).card * preset.upwardBand := by
      rw [← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases zero : stepShared i step = 0 <;> simp [stepToll, zero]
    simp only [runSum, Finset.sum_add_distrib, paid]
    cases step with
    | @block f s t engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have reach := history.append head
      obtain ⟨credit, -, rise⟩ := processBlock_balance_rise_le pqA setup.apart
        (setup.wellFormed head) (reach.invariant setup.genesis.invariant).balancesMatch
        blockRun.processedOk
      have one : (P.filter fun i => stepShared i
          (Step.block (checks := checks) engine signed due ok) ≠ 0).card ≤ 1 := by
        refine (Finset.card_le_card (t := {signed.message.proposerIndex.toNat})
          fun i member => ?_).trans (le_of_eq (Finset.card_singleton _))
        obtain ⟨-, positive⟩ := Finset.mem_filter.mp member
        by_contra other
        have := rise i
        rw [ite_eq_right (by simpa using other)] at this
        simp only [stepShared, ApplySignedBlockRun.result] at positive this
        omega
      have sameEpoch : getCurrentEpoch blockRun.result = getCurrentEpoch s := by
        simp only [getCurrentEpoch, (frame_processBlock blockRun.processedOk).slot]
      simp only [Run.blockCount, sameEpoch] at prior ⊢
      refine (Nat.add_le_add prior (Nat.mul_le_mul_right _ one)).trans (le_of_eq ?_)
      ring
    | slot ok =>
      obtain ⟨events, eventsOk⟩ :=
        (Step.slot ok : Step config checks a b).balanceEvents_ok_any_fork
      have same : stepEvents (Step.slot (checks := checks) ok) = events := by
        simp [stepEvents, eventsOk]
      rcases slot_events_pq ok pqA eventsOk with none | ⟨-, -, -, -, -, next⟩
      · have quiet : (P.filter fun i => stepShared i (Step.slot (checks := checks) ok) ≠ 0) =
            ∅ := Finset.filter_eq_empty_iff.mpr fun i _ => by
          simp [stepShared, same, none, credits]
        rw [quiet, Finset.card_empty, Nat.zero_mul, Nat.add_zero]
        exact prior.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (by omega)) _))
      have next : (getCurrentEpoch a.state).toNat + 1 = (getCurrentEpoch b.state).toNat := next
      have few : (P.filter fun i => stepShared i (Step.slot (checks := checks) ok) ≠ 0).card ≤
          each := by
        have cover : (P.filter fun i => stepShared i (Step.slot (checks := checks) ok) ≠ 0) ⊆
            (P.filter fun i => stepDeposit i (Step.slot (checks := checks) ok) ≠ 0) ∪
              ((pinLandings state fin).map (·.targetIndex.toNat)).toFinset := by
          intro i member
          obtain ⟨old, positive⟩ := Finset.mem_filter.mp member
          have parts := stepShared_le setup.genesis (history.append head)
            (Step.slot (checks := checks) ok) pqA i
          simp only [stepReward, stepWhistle, Nat.add_zero] at parts
          by_cases landed : stepLanded i (Step.slot (checks := checks) ok) = 0
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨old, by omega⟩)
          · obtain ⟨e, listed, target⟩ := landing_target setup head (Step.slot ok) (by omega)
              estimated.deep landed
            exact Finset.mem_union_right _ (List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨e, listed, target⟩))
        refine (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (deposit_count setup.genesis (history.append head) ok pqA P
            fun i member => Nat.lt_of_lt_of_le (inside i member) sizes) ?_))
        exact (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))
      have count : (head.snoc (Step.slot ok)).blockCount = head.blockCount := rfl
      rw [count, show (getCurrentEpoch b.state).toNat - (getCurrentEpoch fin).toNat =
        (getCurrentEpoch a.state).toNat - (getCurrentEpoch fin).toNat + 1 by omega]
      refine (Nat.add_le_add prior (Nat.mul_le_mul_right _ few)).trans (le_of_eq ?_)
      ring

end EthLib.Consensus.PinMove
