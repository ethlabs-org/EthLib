module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInheritedCarries
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ExitReserveBound
import EthLib.Consensus.Proofs.Transition.DepartureQueue.Seats
import EthLib.Consensus.Proofs.Transition.AttestingSetsSized
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.EffectiveFall

/-!
# The backlogs from before PQ drain

From PQ a departure queue's carry fits one churn at `pinCoreTotal` once its epoch has moved.

A queue that kept its epoch carries no more than before, so a PQ state bounds every later carry.

That bound is the churn and the state's carry above it, `pinCarryExcess` (`Run.pinCarries_within`).

At the first PQ state that carry is what Heze's churn left, which nothing from PQ caps.

It is at most one epoch of the largest churn read before PQ (`Run.upgradeCarries_le`).

It counts once per queue: the next bookings spend it, and each epoch they move to holds a churn.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- From PQ, a total active balance of a state reached from genesis is at most `pinCoreTotal`.

The total reads the attesting set, of at most `CORE_SIZE + ORBIT_SIZE` members at the PQ cap. -/
theorem pinCoreTotal_bounds {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (caps : CapOrder preset)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (fits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ≤ 2 * 10 ^ 17)
    (pq : .pq ≤ x.fork) (run : Run config checks g x) {total : Gwei}
    (ok : getTotalActiveBalance x.state = .ok total) :
    total.toNat ≤ (pinCoreTotal config preset).toNat := by
  obtain ⟨f, s⟩ := x
  change Fork.pq ≤ f at pq
  obtain ⟨indices, checked, totalOk⟩ := bind_ok_iff.mp ok
  simp only [getActiveValidatorIndicesChecked, pq, ↓reduceDIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at checked
  obtain ⟨attestingSet, readOk, rfl⟩ := checked
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp totalOk
  -- The set has at most `CORE_SIZE + ORBIT_SIZE` members.
  have sized := run.attestingSetsSized_of_lt (by rw [genesis.phase0]; decide)
  have count : attestingSet.members.toFinset.card ≤
      config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat := by
    have length : attestingSet.members.length =
        attestingSet.core.data.size + attestingSet.orbit.data.size := by
      simp [AttestingSet.members_eq_mergeSort, List.length_mergeSort]
    have := sized pq _ _ readOk
    have := List.toFinset_card_le attestingSet.members
    omega
  -- Each member weighs at most the PQ cap.
  have capped : ∀ index, balanceAt s index ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
    intro index
    unfold balanceAt
    cases found : s.validators.data[index]? with
    | none => simp
    | some validator =>
      have bound := UInt64.le_iff_toNat_le.mp
        (run.effectiveBalance_capped genesis caps izarCap validator (Array.mem_of_getElem? found))
      simpa [capMaxAt_of_pq pq] using bound
  have weight : stake (fun index => balanceAt s index.toNat) attestingSet.members.toFinset ≤
      (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
        preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
    (Finset.sum_le_card_nsmul _ _ _ fun index _ => capped index.toNat).trans
      (Nat.mul_le_mul_right _ count)
  have small := preset.EFFECTIVE_BALANCE_INCREMENT.toNat_lt
  have fitsWord := lt_of_le_of_lt fits (by norm_num : 2 * 10 ^ 17 < 2 ^ 64)
  rw [totalEq, pinCoreTotal, UInt64.toNat_ofNat_of_lt' (Nat.max_lt.mpr ⟨small, fitsWord⟩)]
  exact max_le_max (Nat.le_refl _) weight

/-- **From PQ, each departure queue drains its carry to one churn once its epoch moves.**

Take a run from a PQ state `x` that a run from genesis reaches, to `y`.

A queue whose epoch the run moved carries at most one churn at `pinCoreTotal` at `y`.

A queue whose epoch the run kept carries at most what it carried at `x`. -/
theorem Run.pinCarries_drain {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (caps : CapOrder preset) (order : ExitChurnOrder config)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (fits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ≤ 2 * 10 ^ 17)
    (pq : .pq ≤ x.fork) (toX : Run config checks g x) (tail : Run config checks x y) :
    let ex : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
    let ey : .pectra ≤ y.fork :=
      Nat.le_trans (Nat.le_trans (by decide) pq) (fork_le_of_chainSteps tail.chainSteps)
    ((x.state.earliestExitEpoch ex).toNat < (y.state.earliestExitEpoch ey).toNat →
        (y.state.exitBalanceToConsume ey).toNat ≤ pinExitChurn config preset) ∧
      ((y.state.earliestExitEpoch ey).toNat ≤ (x.state.earliestExitEpoch ex).toNat →
        (y.state.exitBalanceToConsume ey).toNat ≤ (x.state.exitBalanceToConsume ex).toNat) ∧
      ((x.state.earliestConsolidationEpoch ex).toNat <
          (y.state.earliestConsolidationEpoch ey).toNat →
        (y.state.consolidationBalanceToConsume ey).toNat ≤ pinConsolidationChurn config preset) ∧
      ((y.state.earliestConsolidationEpoch ey).toNat ≤
          (x.state.earliestConsolidationEpoch ex).toNat →
        (y.state.consolidationBalanceToConsume ey).toNat ≤
          (x.state.consolidationBalanceToConsume ex).toNat) := by
  intro ex ey
  -- Each step of the run reads a total of at most `pinCoreTotal`.
  have stepTotals {a b : ForkedBeaconState preset} {step : Step config checks a b}
      (member : tail.Contains step) :
      ∀ total, getTotalActiveBalance a.state = .ok total →
        total.toNat ≤ (pinCoreTotal config preset).toNat := by
    obtain ⟨pre, -, -⟩ := tail.contains_split step member
    exact fun _ ok => pinCoreTotal_bounds genesis caps
      (fun _ => izarCap (Nat.le_trans (by decide) pq)) fits
      (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)) (toX.append pre) ok
  obtain ⟨exitsBefore, exitsAfter, consolidations, -, exitCases, consolidationTrace, exitRates,
      consolidationRates⟩ :=
    DirectSafety.Run.departureCallTraces_seatsLowered tail ex
      (consolidationCapAt config preset (pinCoreTotal config preset))
      (exitCapAt config preset (pinCoreTotal config preset))
      (fun step member => by
        obtain ⟨pre, -, -⟩ := tail.contains_split step member
        exact (Run.invariant genesis.invariant (toX.append pre)).registryIndexable)
      (fun _ member _ computed => exitChurnLimit_le_exitCapAt order (stepTotals member) computed)
      (fun _ member _ _ computed =>
        consolidationChurnLimit_le_capAt order (stepTotals member) computed)
  -- The run starts at PQ, after Izar, so one exit trace runs from `x` to `y`.
  obtain ⟨-, empty, exitTrace⟩ := exitCases.resolve_right fun ⟨early, _⟩ =>
    absurd (Nat.lt_of_lt_of_le early (Nat.le_trans (by decide) pq)) (Nat.lt_irrefl _)
  subst empty
  have exitCap : exitCapAt config preset (pinCoreTotal config preset) =
      pinExitChurn config preset := rfl
  have consolidationCap : consolidationCapAt config preset (pinCoreTotal config preset) =
      pinConsolidationChurn config preset := rfl
  refine ⟨fun moved => ?_, fun kept => exitTrace.left_le_of_kept kept, fun moved => ?_,
    fun kept => consolidationTrace.left_le_of_kept kept⟩
  · rw [← exitCap]
    exact exitTrace.left_le_of_moved _ (by simpa using exitRates) moved
  · rw [← consolidationCap]
    exact consolidationTrace.left_le_of_moved _ (by simpa using consolidationRates) moved

/-- **Past the horizon the carries at a split need no premise.**

Take a PQ state `x` that a run from genesis reaches, such as the first PQ state, and a later split.

A booking at the split lands at `epoch(split) + 1 + MAX_SEED_LOOKAHEAD`.

When that is past `x`'s queue epoch, that queue's carry fits one churn at `pinCoreTotal`. -/
theorem Run.pinCarries_past_horizon {g x : ForkedBeaconState preset}
    {split : BeaconState preset fork} (genesis : Genesis config checks g) (caps : CapOrder preset)
    (order : ExitChurnOrder config)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (fits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ≤ 2 * 10 ^ 17)
    (pqx : .pq ≤ x.fork) (pq : .pq ≤ fork) (toX : Run config checks g x)
    (tail : Run config checks x ⟨fork, split⟩) :
    let ex : .pectra ≤ x.fork := Nat.le_trans (by decide) pqx
    let electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
    let opens := (getCurrentEpoch split).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat
    ((x.state.earliestExitEpoch ex).toNat < opens →
      opens ≤ (split.earliestExitEpoch electra).toNat →
        (split.exitBalanceToConsume electra).toNat ≤ pinExitChurn config preset) ∧
    ((x.state.earliestConsolidationEpoch ex).toNat < opens →
      opens ≤ (split.earliestConsolidationEpoch electra).toNat →
        (split.consolidationBalanceToConsume electra).toNat ≤
          pinConsolidationChurn config preset) := by
  intro ex electra opens
  obtain ⟨exitMoved, -, consolidationMoved, -⟩ :=
    Run.pinCarries_drain genesis caps order izarCap fits pqx toX tail
  exact ⟨fun past opened => exitMoved (Nat.lt_of_lt_of_le past opened),
    fun past opened => consolidationMoved (Nat.lt_of_lt_of_le past opened)⟩

/-- **A PQ state bounds the carries at every later state, by its own carry above the churns.**

Take a PQ state `fin` that a run from genesis reaches, and a later state `split`.

A queue of `split` may open no earlier than the epoch that a booking at `split` would land in.

Then its carry fits one churn at `pinCoreTotal` and that queue's part of `pinCarryExcess fin`.

A queue whose epoch moved since `fin` fits one churn (`Run.pinCarries_drain`).

A queue that kept it carries no more than at `fin`, where the same guard holds. -/
theorem Run.pinCarries_within {g : ForkedBeaconState preset} {fin split : BeaconState preset fork}
    (genesis : Genesis config checks g) (caps : CapOrder preset) (order : ExitChurnOrder config)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (fits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ≤ 2 * 10 ^ 17)
    (pq : .pq ≤ fork) (toFin : Run config checks g ⟨fork, fin⟩)
    (tail : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) :
    let electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
    let opens := (getCurrentEpoch split).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat
    (opens ≤ (split.earliestExitEpoch electra).toNat →
      (split.exitBalanceToConsume electra).toNat ≤
        pinExitChurn config preset + exitCarryExcess (pinExitChurn config preset) fin) ∧
    (opens ≤ (split.earliestConsolidationEpoch electra).toNat →
      (split.consolidationBalanceToConsume electra).toNat ≤
        pinConsolidationChurn config preset +
          consolidationCarryExcess (pinConsolidationChurn config preset) fin) := by
  intro electra opens
  obtain ⟨exitMoved, exitKept, consolidationMoved, consolidationKept⟩ :=
    Run.pinCarries_drain genesis caps order izarCap fits pq toFin tail
  -- The drain reads both states at `fork`, with the same queues.
  replace exitMoved : (fin.earliestExitEpoch electra).toNat <
      (split.earliestExitEpoch electra).toNat →
      (split.exitBalanceToConsume electra).toNat ≤ pinExitChurn config preset := exitMoved
  replace exitKept : (split.earliestExitEpoch electra).toNat ≤
      (fin.earliestExitEpoch electra).toNat →
      (split.exitBalanceToConsume electra).toNat ≤ (fin.exitBalanceToConsume electra).toNat :=
    exitKept
  replace consolidationMoved : (fin.earliestConsolidationEpoch electra).toNat <
      (split.earliestConsolidationEpoch electra).toNat →
      (split.consolidationBalanceToConsume electra).toNat ≤
        pinConsolidationChurn config preset := consolidationMoved
  replace consolidationKept : (split.earliestConsolidationEpoch electra).toNat ≤
      (fin.earliestConsolidationEpoch electra).toNat →
      (split.consolidationBalanceToConsume electra).toNat ≤
        (fin.consolidationBalanceToConsume electra).toNat := consolidationKept
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  change (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat at later
  unfold exitCarryExcess consolidationCarryExcess
  rw [dite_eq_left electra, dite_eq_left electra]
  refine ⟨fun opened => ?_, fun opened => ?_⟩
  · by_cases moved : (fin.earliestExitEpoch electra).toNat < (split.earliestExitEpoch electra).toNat
    · have := exitMoved moved
      omega
    · have kept := exitKept (Nat.le_of_not_lt moved)
      have guard : (getCurrentEpoch fin).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
          (fin.earliestExitEpoch electra).toNat := by
        simp only [opens] at opened
        omega
      rw [ite_eq_left guard]
      omega
  · by_cases moved : (fin.earliestConsolidationEpoch electra).toNat <
        (split.earliestConsolidationEpoch electra).toNat
    · have := consolidationMoved moved
      omega
    · have kept := consolidationKept (Nat.le_of_not_lt moved)
      have guard : (getCurrentEpoch fin).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
          (fin.earliestConsolidationEpoch electra).toNat := by
        simp only [opens] at opened
        omega
      rw [ite_eq_left guard]
      omega

/-- **The carry above the PQ churns is gone once both queues moved under PQ.**

Take a PQ state `x` that a run from genesis reaches, and a later state `fin`.

When both queue epochs moved since `x`, each carry fits one churn, so `pinCarryExcess fin = 0`.

This is the witness of the restated readers: their term is `0` past the queue epochs. -/
theorem pinCarryExcess_eq_zero_of_moved {g x : ForkedBeaconState preset}
    {fin : BeaconState preset fork} (genesis : Genesis config checks g) (caps : CapOrder preset)
    (order : ExitChurnOrder config)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (fits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ≤ 2 * 10 ^ 17)
    (pq : .pq ≤ x.fork) (toX : Run config checks g x) (tail : Run config checks x ⟨fork, fin⟩) :
    let ex : .pectra ≤ x.fork := Nat.le_trans (by decide) pq
    let electra : .pectra ≤ fork :=
      Nat.le_trans (Nat.le_trans (by decide) pq) (fork_le_of_chainSteps tail.chainSteps)
    (x.state.earliestExitEpoch ex).toNat < (fin.earliestExitEpoch electra).toNat →
    (x.state.earliestConsolidationEpoch ex).toNat <
      (fin.earliestConsolidationEpoch electra).toNat →
    pinCarryExcess (config := config) fin = 0 := by
  intro ex electra exitMoved consolidationMoved
  obtain ⟨exitLe, -, consolidationLe, -⟩ :=
    Run.pinCarries_drain genesis caps order izarCap fits pq toX tail
  have exitFits : (fin.exitBalanceToConsume electra).toNat ≤ pinExitChurn config preset :=
    exitLe exitMoved
  have consolidationFits : (fin.consolidationBalanceToConsume electra).toNat ≤
      pinConsolidationChurn config preset := consolidationLe consolidationMoved
  unfold pinCarryExcess queueCarryExcess exitCarryExcess consolidationCarryExcess
  rw [dite_eq_left electra, dite_eq_left electra]
  split_ifs <;> omega

/-- A state whose queues open before a booking at it would land carries nothing that counts. -/
theorem queueCarryExcess_eq_zero_of_past (exitCap consolidationCap : ℕ)
    {s : BeaconState preset fork} (electra : .pectra ≤ fork)
    (exitPast : (s.earliestExitEpoch electra).toNat <
      (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
    (consolidationPast : (s.earliestConsolidationEpoch electra).toNat <
      (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) :
    queueCarryExcess exitCap consolidationCap s = 0 := by
  unfold queueCarryExcess exitCarryExcess consolidationCarryExcess
  rw [dite_eq_left electra, dite_eq_left electra, ite_eq_right (Nat.not_le_of_lt exitPast),
    ite_eq_right (Nat.not_le_of_lt consolidationPast)]

/-- **At the first PQ state the carry above the PQ churns is one epoch of a pre-PQ churn, less.**

Take `T` bounding the totals from Electra on, and any two caps.

The inherited carry above them is at most each queue's churn at `T` less its cap.

That is `Run.upgradeCarries_le`. -/
theorem Run.upgradeCarryExcess_le {checks : SignatureChecks} {g x p : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (order : ExitChurnOrder config)
    -- The upgrade to Electra and the upgrade to Izar are due at different slots.
    (separate : config.ELECTRA_FORK_EPOCH < config.IZAR_FORK_EPOCH)
    (toX : Run config checks g x) (electra : .pectra ≤ x.fork) (early : x.fork < .pq)
    (step : Step config checks x p) (pq : .pq ≤ p.fork) {T : Gwei}
    (totals : ∀ {u : ForkedBeaconState preset} (pre : Run config checks g u)
      (post : Run config checks u x), pre.append post = toX → .pectra ≤ u.fork →
        ∀ total, getTotalActiveBalance u.state = .ok total → total.toNat ≤ T.toNat)
    (exitCap consolidationCap : ℕ) :
    queueCarryExcess exitCap consolidationCap p.state ≤
      (exitCapAt config preset T - exitCap) +
        (consolidationCapAt config preset T - consolidationCap) := by
  have ep : .pectra ≤ p.fork := Nat.le_trans (by decide) pq
  obtain ⟨exitLe, consolidationLe⟩ :=
    Run.upgradeCarries_le genesis order separate toX electra early step pq totals
  replace exitLe : (p.state.exitBalanceToConsume ep).toNat ≤ exitCapAt config preset T := exitLe
  replace consolidationLe : (p.state.consolidationBalanceToConsume ep).toNat ≤
      consolidationCapAt config preset T := consolidationLe
  unfold queueCarryExcess exitCarryExcess consolidationCarryExcess
  rw [dite_eq_left ep, dite_eq_left ep]
  split_ifs <;> omega

/-- **`Run.upgradeCarryExcess_le` without `electra`, when Electra starts before PQ.**

That is `Run.upgradeCarries_le_of_separated`. -/
theorem Run.upgradeCarryExcess_le_of_separated {checks : SignatureChecks}
    {g x p : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (order : ExitChurnOrder config)
    (separated : config.ForkEpochsSeparated) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (toX : Run config checks g x) (early : x.fork < .pq)
    (step : Step config checks x p) (pq : .pq ≤ p.fork) {T : Gwei}
    (totals : ∀ {u : ForkedBeaconState preset} (pre : Run config checks g u)
      (post : Run config checks u x), pre.append post = toX → .pectra ≤ u.fork →
        ∀ total, getTotalActiveBalance u.state = .ok total → total.toNat ≤ T.toNat)
    (exitCap consolidationCap : ℕ) :
    queueCarryExcess exitCap consolidationCap p.state ≤
      (exitCapAt config preset T - exitCap) +
        (consolidationCapAt config preset T - consolidationCap) := by
  have ep : .pectra ≤ p.fork := Nat.le_trans (by decide) pq
  obtain ⟨exitLe, consolidationLe⟩ := Run.upgradeCarries_le_of_separated genesis order separated
    twoSlots toX early step pq totals
  replace exitLe : (p.state.exitBalanceToConsume ep).toNat ≤ exitCapAt config preset T := exitLe
  replace consolidationLe : (p.state.consolidationBalanceToConsume ep).toNat ≤
      consolidationCapAt config preset T := consolidationLe
  unfold queueCarryExcess exitCarryExcess consolidationCarryExcess
  rw [dite_eq_left ep, dite_eq_left ep]
  split_ifs <;> omega

/-- **`Run.upgradeCarryExcess_le` with no `electra` premise.**

That is `Run.upgradeCarries_le_of_run`. -/
theorem Run.upgradeCarryExcess_le_of_run {checks : SignatureChecks}
    {g x p : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (order : ExitChurnOrder config)
    (separate : config.ELECTRA_FORK_EPOCH < config.IZAR_FORK_EPOCH)
    (toX : Run config checks g x) (early : x.fork < .pq)
    (step : Step config checks x p) (pq : .pq ≤ p.fork) {T : Gwei}
    (totals : ∀ {u : ForkedBeaconState preset} (pre : Run config checks g u)
      (post : Run config checks u x), pre.append post = toX → .pectra ≤ u.fork →
        ∀ total, getTotalActiveBalance u.state = .ok total → total.toNat ≤ T.toNat)
    (exitCap consolidationCap : ℕ) :
    queueCarryExcess exitCap consolidationCap p.state ≤
      (exitCapAt config preset T - exitCap) +
        (consolidationCapAt config preset T - consolidationCap) :=
  Run.upgradeCarryExcess_le genesis order separate toX
    (Nat.le_of_not_lt fun before => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
      (Nat.lt_trans (crossing_before_izar step before separate) (by decide)) pq))
    early step pq totals exitCap consolidationCap

/-- The mainnet preset has 32 slots an epoch, so it meets `twoSlots`. -/
theorem twoSlots_mainnet : 2 ≤ Preset.mainnet.SLOTS_PER_EPOCH.toNat := by decide

/-- The minimal preset has 8 slots an epoch, so it meets `twoSlots`. -/
theorem twoSlots_minimal : 2 ≤ Preset.minimal.SLOTS_PER_EPOCH.toNat := by decide

/-! ### No constant caps the carry that the first PQ state inherits

From Gloas the exit churn reads the total with no `MAX_PER_EPOCH_*` cap (`getExitChurnLimit`).

So does the consolidation churn (`getConsolidationChurnLimit`), as EIP-8061 specifies.

The Gloas and Heze upgrades carry both queues, so a Heze booking can set the carry at `p`.

Each check below reads one formula on mainnet, one increment past `pinCoreTotal`'s churn. -/

/-- The exit churn of a Gloas total of 67,141,632 ETH is 2,049 ETH, above 2,048 ETH. -/
theorem pinGloasExitChurn_past :
    roundToIncrement Preset.mainnet (max Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
      ((67141632 * 10 ^ 9 : UInt64) / Config.mainnet.CHURN_LIMIT_QUOTIENT_GLOAS)) =
      .ok (2049 * 10 ^ 9) ∧ pinExitChurn Config.mainnet Preset.mainnet < 2049 * 10 ^ 9 := by
  rw [roundToIncrement_ok_iff]
  decide

/-- The consolidation churn of a Gloas total of 67,174,400 ETH is 1,025 ETH, above 1,024 ETH. -/
theorem pinGloasConsolidationChurn_past :
    roundToIncrement Preset.mainnet
      ((67174400 * 10 ^ 9 : UInt64) / Config.mainnet.CONSOLIDATION_CHURN_LIMIT_QUOTIENT) =
      .ok (1025 * 10 ^ 9) ∧
        pinConsolidationChurn Config.mainnet Preset.mainnet < 1025 * 10 ^ 9 := by
  rw [roundToIncrement_ok_iff]
  decide

/-! ### Illustrations of the drain

Each `placeInChurnQueue` call below reads an inherited carry of 5.

That is above the rate 2 of a later booking.
-/

/-- A booking that keeps the epoch spends from the carry and can leave more than its own rate.

So the wrong reading that every booking from PQ leaves at most its churn fails: 4 is above 2. -/
theorem pinDrain_kept_carry : placeInChurnQueue { epoch := 10, churnLeft := 5 } 6 2 1 =
    .ok { epoch := 10, churnLeft := 4 } := rfl

/-- A booking that moves the epoch leaves at most its rate: 8 takes epochs 10 to 12 and leaves 1.
-/
theorem pinDrain_moved_carry : placeInChurnQueue { epoch := 10, churnLeft := 5 } 6 2 8 =
    .ok { epoch := 12, churnLeft := 1 } := rfl

/-! ### The counterexample to the old premise

Each check below is queue arithmetic on mainnet, not a replayed run.

Take 68,190,208 ETH active in the last Heze epoch, with PQ at epoch 12.

Slashings book 66 exits of 32 ETH; they land from epoch 16, at Heze's churn.

The 66th moves the queue to epoch 17 and leaves 2,050 ETH, which the upgrades copy.

Epoch 17 is no earlier than `12 + 1 + MAX_SEED_LOOKAHEAD`, so the removed premise read that queue.

It asked for 2,050 ETH within 2,048 ETH, which fails.

It needs more active stake than the 67,108,864 ETH of the largest PQ total. -/

/-- At 68,190,208 ETH active, Heze's exit churn is 2,081 ETH and its consolidation churn 1,040 ETH.
-/
theorem upgradeCarry_counterexample_churns :
    exitCapAt Config.mainnet Preset.mainnet (68190208 * 10 ^ 9) = 2081 * 10 ^ 9 ∧
      consolidationCapAt Config.mainnet Preset.mainnet (68190208 * 10 ^ 9) = 1040 * 10 ^ 9 := by
  decide

/-- 66 exits of 32 ETH from an empty queue before epoch 16 leave 2,050 ETH at epoch 17.

65 exits leave 1 ETH, and the 66th opens the next epoch. -/
theorem upgradeCarry_counterexample_queue :
    (List.replicate 66 (32 * 10 ^ 9 : Gwei)).foldlM
        (fun (queue : ChurnQueue) amount => placeInChurnQueue queue 16 (2081 * 10 ^ 9) amount)
        { epoch := 15, churnLeft := 0 } =
      .ok { epoch := 17, churnLeft := 2050 * 10 ^ 9 } := by
  rfl

/-- The queue lands at the first PQ booking's epoch, and its carry is above the PQ churn. -/
theorem upgradeCarry_counterexample_guard :
    12 + 1 + Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat ≤ 17 ∧
      pinExitChurn Config.mainnet Preset.mainnet < 2050 * 10 ^ 9 := by
  rw [pinExitChurn_mainnet]
  decide

/-- The counterexample carries 2 ETH above the PQ churn, within the 33 ETH that its stake allows.
-/
theorem upgradeCarry_counterexample_excess :
    2050 * 10 ^ 9 - pinExitChurn Config.mainnet Preset.mainnet = 2 * 10 ^ 9 ∧
      2 * 10 ^ 9 ≤
        exitCapAt Config.mainnet Preset.mainnet (68190208 * 10 ^ 9) -
          pinExitChurn Config.mainnet Preset.mainnet := by
  rw [pinExitChurn_mainnet]
  decide

/-- At 34.8M ETH active, the inherited carries do not exceed the PQ churns at all.

The PQ churns are those of 67,108,864 ETH. -/
theorem upgradeCarryExcess_mainnet :
    (exitCapAt Config.mainnet Preset.mainnet (34800000 * 10 ^ 9) -
        pinExitChurn Config.mainnet Preset.mainnet) +
      (consolidationCapAt Config.mainnet Preset.mainnet (34800000 * 10 ^ 9) -
        pinConsolidationChurn Config.mainnet Preset.mainnet) = 0 := by
  rw [pinExitChurn_mainnet, pinConsolidationChurn_mainnet]
  decide

end EthLib.Consensus.Models.Network
