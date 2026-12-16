module

public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.EpochJustification
import EthLib.Consensus.Proofs.Transition.EpochParticipation
import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.RegisteredEligible
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits
import EthLib.Consensus.Proofs.Transition.ValidatorCaps

/-!
# Proofs: the shape of the state that a run of slots keeps

The totality theorems of the epoch steps read lists indexed by the registry.

They assume a shape of the state:

- Each such list has one entry for each validator.
- From Electra, each effective balance is at most the largest one of its validator.
- From Electra, each queued consolidation names two validators of the registry.

Before Electra they assume a weaker bound on the effective balances, which that cap implies.

One epoch keeps these facts, and so does one slot and a run of slots within a fork.

So do the upgrades, when the caps of the preset grow at Electra.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 EpochStage EpochTrace

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- The facts on the shape of a state that the epoch steps assume.

The balances, the flags and the scores have one entry for each validator.

Each effective balance is within its cap.

From Electra, each queued consolidation is inside the registry.

From PQ, each sweep threshold is at most `MAX_EFFECTIVE_BALANCE_PQ`. -/
structure Shaped (state : BeaconState preset fork) : Prop where
  -- Each list indexed by the registry has one entry for each validator.
  balancesMatch : BalancesMatch state
  participationMatches : ParticipationMatches state
  inactivityScoresMatch : InactivityScoresMatch state
  -- From Electra the epoch steps also assume a cap on each effective balance.
  --
  -- The cap is the largest effective balance of its validator.
  --
  -- Before Electra, the epoch steps assume a weaker bound, which this cap implies.
  capped : EffectiveBalancesCapped state
  -- From Electra, each queued consolidation names two validators of the registry.
  inside : ConsolidationsInside state
  -- From PQ the cap of a compounding validator is its sweep threshold, within the PQ maximum.
  bounded : SweepThresholdsBounded state

/-- The facts of the shape other than the caps, which each stage of an epoch keeps. -/
private structure Sized (state : BeaconState preset fork) : Prop where
  balancesMatch : BalancesMatch state
  participationMatches : ParticipationMatches state
  inactivityScoresMatch : InactivityScoresMatch state
  inside : ConsolidationsInside state

/-- A state of the right shape has the facts other than the caps. -/
private theorem Shaped.sized {s : BeaconState preset fork} (shaped : Shaped s) : Sized s :=
  ⟨shaped.balancesMatch, shaped.participationMatches, shaped.inactivityScoresMatch, shaped.inside⟩

/-- The facts other than the caps, the caps and the bound on the thresholds give the shape. -/
private theorem Sized.shaped {s : BeaconState preset fork} (sized : Sized s)
    (capped : EffectiveBalancesCapped s) (bounded : SweepThresholdsBounded s) : Shaped s :=
  ⟨sized.balancesMatch, sized.participationMatches, sized.inactivityScoresMatch, capped,
    sized.inside, bounded⟩

/-- A step that keeps the registry, the queue of consolidations and the sizes keeps the facts. -/
private theorem Sized.of_kept {s t : BeaconState preset fork} (sized : Sized s)
    (validators : t.validators = s.validators)
    (balances : BalancesMatch s → BalancesMatch t)
    (participation : ParticipationMatches s → ParticipationMatches t)
    (scores : InactivityScoresMatch s → InactivityScoresMatch t)
    (consolidations : t.pendingConsolidations = s.pendingConsolidations) : Sized t := by
  refine ⟨balances sized.balancesMatch, participation sized.participationMatches,
    scores sized.inactivityScoresMatch, ?_⟩
  unfold ConsolidationsInside
  rw [validators, consolidations]
  exact sized.inside

/-- A step that keeps every list that the facts read keeps the facts. -/
private theorem Sized.of_eq {s t : BeaconState preset fork} (sized : Sized s)
    (validators : t.validators = s.validators := by rfl)
    (balances : t.balances = s.balances := by rfl)
    (previous : t.previousEpochParticipation = s.previousEpochParticipation := by rfl)
    (current : t.currentEpochParticipation = s.currentEpochParticipation := by rfl)
    (scores : t.inactivityScores = s.inactivityScores := by rfl)
    (consolidations : t.pendingConsolidations = s.pendingConsolidations := by rfl) :
    Sized t :=
  sized.of_kept validators
    (fun matched => by unfold BalancesMatch; rw [validators, balances]; exact matched)
    (fun sized altair => by rw [validators, previous, current]; exact sized altair)
    (fun scored altair => by rw [validators, scores]; exact scored altair) consolidations

/-- A step that keeps the sizes of the registry and of the balances keeps the facts.

It must also keep both lists of flags, the scores and the queue of consolidations. -/
private theorem Sized.of_sizes {s t : BeaconState preset fork} (sized : Sized s)
    (size : t.validators.data.size = s.validators.data.size)
    (balances : t.balances.data.size = s.balances.data.size)
    (previous : t.previousEpochParticipation = s.previousEpochParticipation := by rfl)
    (current : t.currentEpochParticipation = s.currentEpochParticipation := by rfl)
    (scores : t.inactivityScores = s.inactivityScores := by rfl)
    (consolidations : t.pendingConsolidations = s.pendingConsolidations := by rfl) :
    Sized t := by
  refine ⟨?_, fun altair => ?_, fun altair => ?_, fun electra c member => ?_⟩
  · unfold BalancesMatch
    rw [size, balances]
    exact sized.balancesMatch
  · rw [previous, current, size]
    exact sized.participationMatches altair
  · rw [scores, size]
    exact sized.inactivityScoresMatch altair
  · rw [consolidations] at member
    rw [size]
    exact sized.inside electra c member

/-- A write of one validator keeps the facts: it keeps the size of the registry. -/
private theorem Sized.of_setValidator {s t : BeaconState preset fork} {index : ValidatorIndex}
    {validator : Validator} (written : s.setValidator index validator = .ok t) (sized : Sized s) :
    Sized t := by
  obtain ⟨_, rfl⟩ := setValidator_ok written
  exact sized.of_sizes (by simp [BeaconState.putValidator,
    Serialization.Ssz.RootedForkList.data_set]) rfl

/-- A raised balance keeps the facts. -/
private theorem Sized.of_increaseBalance {s t : BeaconState preset fork} {index : ValidatorIndex}
    {delta : Gwei} (computed : increaseBalance s index delta = .ok t) (sized : Sized s) :
    Sized t := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  exact sized.of_sizes rfl (by simp [BeaconState.putBalance])

/-- A new validator adds one entry to each list, and keeps the queue of consolidations. -/
private theorem Sized.of_addValidatorToRegistry {s t : BeaconState preset fork}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey credentials amount xmssPubkey vrfRoot
      = .ok t) (sized : Sized s) :
    Sized t := by
  have flags := addValidatorToRegistry_matches computed sized.participationMatches
    sized.inactivityScoresMatch
  have grows : s.validators.data.size ≤ t.validators.data.size := by
    rw [addValidatorToRegistry_validators_eq_push computed, Array.size_push]
    exact Nat.le_succ _
  refine ⟨balancesMatch_addValidatorToRegistry computed sized.balancesMatch, flags.1, flags.2,
    fun electra c member => ?_⟩
  rw [addValidatorToRegistry_pendingConsolidations computed] at member
  have held := sized.inside electra c member
  exact ⟨Nat.lt_of_lt_of_le held.1 grows, Nat.lt_of_lt_of_le held.2 grows⟩

/-- A pending deposit tops up a balance, adds a validator, or registers a key.

Each of these keeps the facts other than the caps. -/
private theorem Sized.of_applyPendingDeposit {d : PendingDeposit} {s t : BeaconState preset fork}
    (run : applyPendingDeposit config checks s d = .ok t) (sized : Sized s) : Sized t :=
  applyPendingDeposit_of (fun s t => Sized s → Sized t) (fun _ => id)
    (fun one two held => two (one held)) (fun raised held => held.of_increaseBalance raised)
    (fun added held => held.of_addValidatorToRegistry added)
    -- From PQ the new validator of a legacy deposit exits at once.
    --
    -- That is one write of the validator just added.
    (fun _ _ _ _ _ written held => held.of_setValidator written) run sized

/-- The pending deposits keep the facts other than the caps, at every fork. -/
private theorem Sized.of_processPendingDepositsAtFork {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks s electra = .ok t) (sized : Sized s) :
    Sized t := by
  unfold processPendingDepositsAtFork at computed
  exact processPendingDeposits_of (fun s t => Sized s → Sized t) (fun _ => id)
    (fun one two held => two (one held)) (fun step held => held.of_applyPendingDeposit step)
    (fun _ _ _ held => held.of_eq) computed sized

/-- One stage of the epoch keeps the facts other than the caps. -/
private theorem Sized.of_action {stage : EpochStage} {s t : BeaconState preset fork}
    (computed : action config checks stage s = .ok t) (shaped : Sized s) : Sized t := by
  have edge := action_cases.mp computed
  cases stage <;> simp only [Edge] at edge
  case justification =>
    rw [processJustificationAndFinalization_eq edge]
    exact shaped.of_eq
  case inactivity =>
    split at edge
    · have sizes := processInactivityUpdates_sizes edge
      rw [processInactivityUpdates_frame edge]
      refine shaped.of_kept rfl id id (fun scored altair => ?_) rfl
      rw [← scored altair]
      exact sizes.2
    · subst edge
      exact shaped
  case rewards =>
    have matched := (mutatorEpochFrameLaws.toEpochStepLaws.epochEdge (stage := .rewards)
      ⟨nofun, nofun, nofun, nofun⟩ computed).toEpochFrame.toFrame.balancesMatch
    rw [processRewardsAndPenalties_frame edge] at matched ⊢
    exact shaped.of_kept rfl matched id id rfl
  case registry =>
    have sizes := sameSizes_processRegistryUpdates edge
    obtain ⟨-, consolidations⟩ := processRegistryUpdates_kept edge
    obtain ⟨-, previous, current, scores, -⟩ := processRegistryUpdates_fields edge
    have balances := processRegistryUpdates_balances edge
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold BalancesMatch
      rw [balances, sizes.1]
      exact shaped.balancesMatch
    · intro altair
      rw [previous, current, sizes.1]
      exact shaped.participationMatches altair
    · intro altair
      rw [scores, sizes.1]
      exact shaped.inactivityScoresMatch altair
    · intro electra
      rw [consolidations, sizes.1]
      exact shaped.inside electra
  case slashings =>
    have matched := (mutatorEpochFrameLaws.toEpochStepLaws.epochEdge (stage := .slashings)
      ⟨nofun, nofun, nofun, nofun⟩ computed).toEpochFrame.toFrame.balancesMatch
    rw [processSlashings_frame edge] at matched ⊢
    exact shaped.of_kept rfl matched id id rfl
  case eth1Reset =>
    split at edge
    · rw [processEth1DataReset_frame edge]
      exact shaped.of_eq
    · subst edge
      exact shaped
  -- A deposit appends one entry to each list.
  case pendingDeposits =>
    split at edge
    · exact shaped.of_processPendingDepositsAtFork edge
    · subst edge
      exact shaped
  -- From PQ the attesting set update writes only the core entry balance and the sets.
  case attestingSetUpdate =>
    split at edge
    · obtain ⟨-, balances, consolidations⟩ := processAttestingSetUpdate_kept edge
      obtain ⟨-, previous, current, scores, -⟩ := processAttestingSetUpdate_fields edge
      exact shaped.of_eq (processAttestingSetUpdate_spec edge).1 balances previous current scores
        consolidations
    · subst edge
      exact shaped
  case preregistrationExpiry =>
    split at edge <;> subst edge <;> exact shaped.of_eq
  case pendingConsolidations =>
    split at edge
    · have matched := (mutatorEpochFrameLaws.toEpochStepLaws.epochEdge
        (stage := .pendingConsolidations) ⟨nofun, nofun, nofun, nofun⟩
          computed).toEpochFrame.toFrame.balancesMatch
          shaped.balancesMatch
      obtain ⟨registry, previous, current, scores, -⟩ := processPendingConsolidations_fields edge
      obtain ⟨_, -, -, queue⟩ := processPendingConsolidations_pass edge
      -- From PQ the pass can raise an effective balance, but it keeps every other field.
      have size : t.validators.data.size = s.validators.data.size := by
        rcases Nat.lt_trichotomy t.validators.data.size s.validators.data.size with lt | eq | gt
        · have := registry.2.2 t.validators.data.size
          simp [Array.getElem?_eq_getElem lt] at this
        · exact eq
        · have := registry.2.2 s.validators.data.size
          simp [Array.getElem?_eq_getElem gt] at this
      refine ⟨matched, ?_, ?_, ?_⟩
      · intro altair
        rw [previous, current, size]
        exact shaped.participationMatches altair
      · intro altair
        rw [scores, size]
        exact shaped.inactivityScoresMatch altair
      · intro electra' consolidation member
        rw [size]
        have listed : consolidation ∈ (t.pendingConsolidations electra').data.toList :=
          Array.mem_toList_iff.mpr member
        rw [queue] at listed
        exact shaped.inside electra' consolidation
          (Array.mem_toList_iff.mp (List.mem_of_mem_drop listed))
    · subst edge
      exact shaped
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact shaped.of_eq
    · subst edge
      exact shaped
  case effectiveBalances =>
    have sizes := sameSizes_processEffectiveBalanceUpdates edge
    have frame := processEffectiveBalanceUpdates_frame edge
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold BalancesMatch
      rw [sizes.1, sizes.2]
      exact shaped.balancesMatch
    · intro altair
      rw [frame, sizes.1]
      exact shaped.participationMatches altair
    · intro altair
      rw [frame, sizes.1]
      exact shaped.inactivityScoresMatch altair
    · intro electra
      rw [frame, sizes.1]
      exact shaped.inside electra
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact shaped.of_eq
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact shaped.of_eq
  case history =>
    split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact shaped.of_eq
    · unfold processHistoricalRootsUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact shaped.of_eq
  -- The rotation of the flags writes a fresh list of the registry size.
  case participation =>
    split at edge
    · rename_i altair
      subst edge
      refine ⟨shaped.balancesMatch, fun _ => ⟨?_, ?_⟩, shaped.inactivityScoresMatch,
        shaped.inside⟩
      · exact (shaped.participationMatches altair).2
      · simp [processParticipationFlagUpdates]
    · rename_i early
      obtain ⟨u, computed, _, _, restored⟩ :=
        processParticipationRecordUpdates_eq (state := s) (Nat.lt_of_not_le early)
      obtain rfl := Except.ok.inj (computed.symm.trans edge)
      exact shaped.of_kept (congrArg (·.validators) restored)
        (fun _ => by unfold BalancesMatch; rw [← restored] at shaped; exact shaped.balancesMatch)
        (fun _ altair => absurd altair early) (fun _ altair => absurd altair early)
        (congrArg (·.pendingConsolidations) restored)
  case syncCommittees =>
    split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact shaped.of_eq
    · subst edge
      exact shaped
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact shaped.of_eq
    · subst edge
      exact shaped
  case ptcWindow =>
    split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact shaped.of_eq
    · subst edge
      exact shaped

/-- One epoch keeps the facts of the shape other than the caps. -/
private theorem processEpoch_sized (computed : processEpoch config checks state = .ok after)
    (sized : Sized state) : Sized after :=
  (processEpoch_trace computed).transport (fun s t => Sized s → Sized t) (fun _ => id)
    (fun one two held => two (one held)) (fun _ _ _ _ ok held => held.of_action ok) sized

/-- One epoch keeps the shape of the state.

The caps of the preset are assumed in order (`CapOrder`). -/
theorem processEpoch_shaped (caps : CapOrder preset)
    (computed : processEpoch config checks state = .ok after)
    (shaped : Shaped state) : Shaped after :=
  -- The update of the effective balances caps each one.
  (processEpoch_sized computed shaped.sized).shaped (processEpoch_capped computed shaped.capped)
    (processEpoch_sweepThresholdsBounded caps computed shaped.capped shaped.bounded)

/-- One slot keeps the shape of the state.

The caps of the preset are assumed in order (`CapOrder`). -/
theorem advanceSlot_shaped (caps : CapOrder preset)
    (computed : advanceSlot config checks state = .ok after)
    (shaped : Shaped state) : Shaped after := by
  have capped := advanceSlot_capped computed shaped.capped
  have bounded := advanceSlot_sweepThresholdsBounded caps computed shaped.capped shaped.bounded
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedSized : Sized run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · rw [cachedEq] at epochedOk
      exact processEpoch_sized epochedOk shaped.sized.of_eq
    · rw [same, cachedEq]
      exact shaped.sized.of_eq
  exact epochedSized.of_eq.shaped capped bounded

/-- A run of slots within one fork keeps the shape of the state.

The caps of the preset are assumed in order (`CapOrder`). -/
theorem advanceSlots_shaped (caps : CapOrder preset) {count : Nat}
    (computed : advanceSlots config checks count state = .ok after)
    (shaped : Shaped state) : Shaped after := by
  induction count generalizing state with
  | zero =>
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ shaped
  | succ count ih =>
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    exact ih rest (advanceSlot_shaped caps nextOk shaped)

/-- An upgrade from a fork at or after Altair keeps the shape.

It must carry the registry, the flags and the scores.

Each queued consolidation after it must name validators of the registry before it. -/
private theorem Shaped.of_carried_inside {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (shaped : Shaped s) (capped : EffectiveBalancesCapped t)
    (bounded : SweepThresholdsBounded t)
    (matched : BalancesMatch t) (altair : .altair ≤ f) (forward : f ≤ h)
    (validators : t.validators.data.size = s.validators.data.size)
    (previous : (t.previousEpochParticipation (Nat.le_trans altair forward)).data =
      (s.previousEpochParticipation altair).data)
    (current : (t.currentEpochParticipation (Nat.le_trans altair forward)).data =
      (s.currentEpochParticipation altair).data)
    (scores : (t.inactivityScores (Nat.le_trans altair forward)).data =
      (s.inactivityScores altair).data)
    (consolidations : ∀ (electra : .pectra ≤ h), ∀ c ∈ (t.pendingConsolidations electra).data,
      c.sourceIndex.toNat < s.validators.data.size ∧
        c.targetIndex.toNat < s.validators.data.size) : Shaped t := by
  refine ⟨matched, fun _ => ⟨?_, ?_⟩, fun _ => ?_, capped, fun electra c member => ?_, bounded⟩
  · rw [validators, ← (shaped.participationMatches altair).1]
    exact congrArg Array.size previous
  · rw [validators, ← (shaped.participationMatches altair).2]
    exact congrArg Array.size current
  · rw [validators, ← shaped.inactivityScoresMatch altair]
    exact congrArg Array.size scores
  · rw [validators]
    exact consolidations electra c member

/-- An upgrade from a fork at or after Altair keeps the shape.

It must carry the registry, the flags and the scores.

Each queued consolidation after it must be one queued before it. -/
private theorem Shaped.of_carried {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (shaped : Shaped s) (capped : EffectiveBalancesCapped t)
    (bounded : SweepThresholdsBounded t)
    (matched : BalancesMatch t) (altair : .altair ≤ f) (forward : f ≤ h)
    (validators : t.validators.data.size = s.validators.data.size)
    (previous : (t.previousEpochParticipation (Nat.le_trans altair forward)).data =
      (s.previousEpochParticipation altair).data)
    (current : (t.currentEpochParticipation (Nat.le_trans altair forward)).data =
      (s.currentEpochParticipation altair).data)
    (scores : (t.inactivityScores (Nat.le_trans altair forward)).data =
      (s.inactivityScores altair).data)
    (consolidations : ∀ (electra : .pectra ≤ h), ∀ c ∈ (t.pendingConsolidations electra).data,
      ∃ early : .pectra ≤ f, c ∈ (s.pendingConsolidations early).data) : Shaped t :=
  shaped.of_carried_inside capped bounded matched altair forward validators previous current
    scores fun electra c member =>
      let ⟨early, found⟩ := consolidations electra c member
      shaped.inside early c found

/-- A step of the upgrade to Electra keeps the size of the registry and four lists.

These are both lists of flags, the scores and the queue of consolidations. -/
private def QueueKept (s t : BeaconState preset fork) : Prop :=
  t.validators.data.size = s.validators.data.size ∧
    t.previousEpochParticipation = s.previousEpochParticipation ∧
    t.currentEpochParticipation = s.currentEpochParticipation ∧
    t.inactivityScores = s.inactivityScores ∧ t.pendingConsolidations = s.pendingConsolidations

private theorem QueueKept.trans {s t u : BeaconState preset fork} (one : QueueKept s t)
    (two : QueueKept t u) : QueueKept s u :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
    two.2.2.2.1.trans one.2.2.2.1, two.2.2.2.2.trans one.2.2.2.2⟩

private theorem QueueKept.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (kept : ∀ s x t, step s x = .ok t → QueueKept s t) {items : List α}
    {s t : BeaconState preset fork} (computed : items.foldlM step s = .ok t) : QueueKept s t :=
  foldlM_ok_rel QueueKept (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) QueueKept.trans kept computed

private theorem QueueKept.queuePreActivation {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queuePreActivation s electra index = .ok t) : QueueKept s t := by
  simp only [Consensus.queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, _, _, _, set₁, _, set₂, rfl⟩ := computed
  obtain ⟨_, rfl⟩ := setBalance_ok set₁
  obtain ⟨_, rfl⟩ := setValidator_ok set₂
  exact ⟨(sameSizes_putValidator _ _ _).1, rfl, rfl, rfl, rfl⟩

private theorem QueueKept.queueCompoundingExcess {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : Nat}
    (computed : queueCompoundingExcess s electra index = .ok t) : QueueKept s t := by
  unfold Consensus.queueCompoundingExcess at computed
  split at computed
  · split at computed
    · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes (liftAccessor_ok.mp computed)
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases computed
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases computed
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The upgrade to PQ keeps the size of the registry and carries three lists:

both lists of flags and the scores.

Each pending consolidation keeps its source.

Its target stays or moves to a validator of the registry.

This is as the consolidation merge retargets it. -/
private theorem upgradeToPq_lists {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok post) :
    post.validators.data.size = pre.validators.data.size ∧
      (post.previousEpochParticipation (by decide)).data =
        (pre.previousEpochParticipation (by decide)).data ∧
      (post.currentEpochParticipation (by decide)).data =
        (pre.currentEpochParticipation (by decide)).data ∧
      (post.inactivityScores (by decide)).data = (pre.inactivityScores (by decide)).data ∧
      ∀ c ∈ (post.pendingConsolidations (by decide)).data, ∃ d ∈
        (pre.pendingConsolidations (by decide)).data, c.sourceIndex = d.sourceIndex ∧
          (c.targetIndex = d.targetIndex ∨ c.targetIndex.toNat < pre.validators.data.size) := by
  have size := upgradeToPq_validators_size computed
  obtain ⟨merged, mid, mergeOk, upgraded, midPost⟩ := upgradeToPq_merged computed
  obtain ⟨g, retargeted, moved⟩ := mergeConsolidationRegistrations_retarget mergeOk
  obtain ⟨vs, bs, registrations, consolidations, withdrawals, shape⟩ :=
    mergeConsolidationRegistrations_shape mergeOk
  subst midPost
  replace upgraded := upgradeToPqMerged_redraw upgraded
  obtain ⟨_, _, upgraded, -, rfl⟩ := upgraded
  unfold upgradeToPqMergedLookahead at upgraded
  obtain ⟨validators, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨payments, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨withdrawals', -, upgraded⟩ := bind_ok_iff.mp upgraded
  dsimp only at upgraded
  split at upgraded
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at upgraded
  simp only [pure, Except.pure, bind, Except.bind] at upgraded
  split at upgraded
  · cases upgraded
  rename_i sets setsOk
  split at upgraded
  · cases upgraded
  simp only [Except.ok.injEq] at upgraded
  subst upgraded
  rw [liftAccessor, mapError_ok_iff] at setsOk
  have frame := upgradeAttestingSets_frame setsOk
  refine ⟨size, ?_, ?_, ?_, fun c member => ?_⟩
  · rw [frame]; simp only [carryList]; rw [shape]
  · rw [frame]; simp only [carryList]; rw [shape]
  · rw [frame]; simp only [carryList]; rw [shape]
  · rw [frame] at member
    simp only [carryList] at member
    rw [retargeted] at member
    obtain ⟨d, found, rfl⟩ := Array.mem_map.mp member
    refine ⟨d, found, rfl, ?_⟩
    rcases moved d.targetIndex with same | ⟨inside, -⟩
    · exact .inl same
    · exact .inr inside

/-- The upgrade to the next fork keeps the shape of the state.

The caps of the preset are assumed in order.

The largest balance before Electra must be at most the least one from Electra.

That one must be at most the largest one for compounding credentials. -/
theorem upgradeNext_shaped {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (caps : CapOrder preset)
    (computed : upgradeNext config checks pre = .ok post) (shaped : Shaped pre.state) :
    Shaped post.val.state := by
  have capped := upgradeNext_capped caps computed shaped.capped
  have bounded := upgradeNext_sweepThresholdsBounded caps computed shaped.capped shaped.bounded
  have matched := (upgradeFrame_upgradeNext computed).balancesMatch shaped.balancesMatch
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  · obtain ⟨_, upgraded, rfl⟩ := computed
    dsimp only at shaped capped bounded matched ⊢
    obtain ⟨validators, -, previous, current, scores, -⟩ := upgradeToAltair_spec upgraded
    refine ⟨matched, fun _ => ⟨?_, ?_⟩, fun _ => ?_, capped, fun electra => absurd electra ?_,
      bounded⟩
    · rw [validators]; exact previous
    · rw [validators]; exact current
    · rw [validators]; exact scores
    · decide
  case altair | bellatrix | shapella =>
    subst computed
    dsimp only at shaped capped bounded matched ⊢
    refine shaped.of_carried capped bounded matched (by decide) (by decide) ?_ ?_ ?_ ?_
      (fun electra => absurd electra (by decide)) <;>
      simp [carryFields, carryList, carryRooted] <;> rw [dite_eq_left (by decide)]
  · obtain ⟨_, upgraded, rfl⟩ := computed
    dsimp only at shaped capped bounded matched ⊢
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, -, _, -, _, -, _, -, _, queued, compounded⟩ := upgraded
    obtain ⟨size, previous, current, scores, consolidations⟩ :=
      (QueueKept.foldlM (fun _ _ _ ok => QueueKept.queuePreActivation ok) queued).trans
        (QueueKept.foldlM (fun _ _ _ ok => QueueKept.queueCompoundingExcess ok) compounded)
    clear queued compounded
    refine shaped.of_carried capped bounded matched (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
    · rw [size]; simp [carryFields, carryRooted]
    · rw [previous]; simp [carryFields, carryList]; rw [dite_eq_left (by decide)]
    · rw [current]; simp [carryFields, carryList]; rw [dite_eq_left (by decide)]
    · rw [scores]; simp [carryFields, carryList]; rw [dite_eq_left (by decide)]
    · intro electra c member
      rw [consolidations] at member
      have early : ¬Fork.pectra ≤ Fork.dencun := by decide
      simp [carryFields, early] at member
  · obtain ⟨_, upgraded, rfl⟩ := computed
    dsimp only at shaped capped bounded matched ⊢
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, -, rfl⟩ := upgraded
    have altair : Fork.altair ≤ Fork.pectra := by decide
    have electra : Fork.pectra ≤ Fork.pectra := by decide
    refine shaped.of_carried capped bounded matched altair (by decide) ?_ ?_ ?_ ?_
      (fun _ c member => ⟨electra, ?_⟩) <;> clear capped bounded matched
    · simp [carryFields, carryRooted]
    · simp [carryFields, carryList, altair]
    · simp [carryFields, carryList, altair]
    · simp [carryFields, carryList, altair]
    · simpa [carryFields, carryList, electra] using member
  · obtain ⟨_, upgraded, rfl⟩ := computed
    dsimp only at shaped capped bounded matched ⊢
    unfold upgradeToGloas at upgraded
    obtain ⟨root, -, rest⟩ := bind_ok_iff.mp upgraded
    obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨builders, pending, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    obtain ⟨validators, -, -, -, consolidations, -⟩ :=
      upgradeFields_lists (config := config) state root
    exact shaped.of_carried capped bounded matched (by decide) (by decide)
      (congrArg Array.size validators) rfl rfl rfl
      (fun _ c member => ⟨by decide, consolidations ▸ member⟩)
  · obtain ⟨_, upgraded, rfl⟩ := computed
    dsimp only at shaped capped bounded matched ⊢
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact shaped.of_carried capped bounded matched (by decide) (by decide) rfl rfl rfl rfl
      (fun _ c member => ⟨by decide, member⟩)
  case hegota =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    dsimp only at shaped capped bounded matched ⊢
    obtain ⟨size, previous, current, scores, consolidations⟩ := upgradeToPq_lists upgraded
    -- A retargeted consolidation keeps its source, and a new target is in the registry.
    refine shaped.of_carried_inside capped bounded matched (by decide) (by decide) size previous
      current scores fun _ c member => ?_
    obtain ⟨d, found, source, target⟩ := consolidations c member
    have inside := shaped.inside (by decide) d found
    rw [source]
    exact ⟨inside.1, target.elim (· ▸ inside.2) id⟩

/-- The upgrades due at a slot keep the shape of the state, under the same conditions. -/
theorem processUpgrades_shaped {forked upgraded : ForkedBeaconState preset}
    (caps : CapOrder preset)
    (computed : processUpgrades config checks forked = .ok upgraded)
    (shaped : Shaped forked.state) : Shaped upgraded.state :=
  processUpgrades_induction (property := fun forked => Shaped forked.state)
    (fun held ok => upgradeNext_shaped caps ok held) shaped computed

end EthLib.Consensus
