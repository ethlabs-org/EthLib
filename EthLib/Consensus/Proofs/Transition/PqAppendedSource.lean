module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.PqUnqueuedExit
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: an appended validator that has exited is never queued as a consolidation source

From PQ a slot appends validators with no activation, and with no exit or an exit at once.

A consolidation request accepts only a source with no exit, and an assigned exit stays assigned.

So the validator of a legacy deposit, which exits at once, is never queued as a source later.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

namespace PqAppendedSource

/-! ## The new validators of a PQ slot -/

/-- A validator with no activation, and with no exit or an exit at `epoch`. -/
def Fresh (epoch : Epoch) (v : Validator) : Prop :=
  v.activationEpoch = FAR_FUTURE_EPOCH ∧ (v.exitEpoch = FAR_FUTURE_EPOCH ∨ v.exitEpoch = epoch)

/-- Every validator at position `n` or later is `Fresh epoch`. -/
def FreshFrom (epoch : Epoch) (n : Nat) {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ i v, n ≤ i → s.validators.data[i]? = some v → Fresh epoch v

/-- Each position from which the first registry is `Fresh epoch` stays so in the second. -/
def FreshKept (epoch : Epoch) {f g : Fork} (s : BeaconState preset f)
    (t : BeaconState preset g) : Prop :=
  ∀ n, FreshFrom epoch n s → FreshFrom epoch n t

private theorem freshFrom_size (epoch : Epoch) (s : BeaconState preset fork) :
    FreshFrom epoch s.validators.data.size s := by
  intro i v large found
  have := (Array.getElem?_eq_some_iff.mp found).1
  omega

private theorem FreshKept.refl (epoch : Epoch) (s : BeaconState preset fork) :
    FreshKept epoch s s := fun _ => id

private theorem FreshKept.trans {epoch : Epoch} {f g h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} {u : BeaconState preset h} (one : FreshKept epoch s t)
    (two : FreshKept epoch t u) : FreshKept epoch s u := fun n => two n ∘ one n

private theorem FreshKept.of_data {epoch : Epoch} {g : Fork} {s : BeaconState preset fork}
    {t : BeaconState preset g} (same : t.validators.data = s.validators.data) :
    FreshKept epoch s t := by
  intro n h i v hi found
  exact h i v hi (same ▸ found)

private theorem FreshKept.push {epoch : Epoch} {s t : BeaconState preset fork} {v : Validator}
    (added : t.validators.data = s.validators.data.push v) (fresh : Fresh epoch v) :
    FreshKept epoch s t := by
  intro n h i w large found
  rw [added, Array.getElem?_push] at found
  split at found
  · cases found; exact fresh
  · exact h i w large found

/-- A write that keeps the activation and exit of each validator keeps every fresh suffix. -/
private theorem FreshKept.of_epochs {epoch : Epoch} {s t : BeaconState preset fork}
    (same : ∀ (i : Nat) (w : Validator), t.validators.data[i]? = some w →
      ∃ v, s.validators.data[i]? = some v ∧
      w.activationEpoch = v.activationEpoch ∧ w.exitEpoch = v.exitEpoch) :
    FreshKept epoch s t := by
  intro n h i w large found
  obtain ⟨v, old, activation, exit⟩ := same i w found
  obtain ⟨far, unset⟩ := h i v large old
  exact ⟨activation.trans far, exit ▸ unset⟩

/-- From PQ, a pending deposit appends only a validator that is `Fresh` at its epoch.

It keeps the slot, so the epoch of its input is the epoch of its output. -/
private theorem freshKept_applyPendingDeposit {deposit : PendingDeposit}
    (ok : applyPendingDeposit config checks state deposit = .ok after) :
    after.slot = state.slot ∧ FreshKept (getCurrentEpoch state) state after := by
  refine ⟨(frame_applyPendingDeposit ok).toFrame.slot, ?_⟩
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, added, addedOk, rfl | ⟨_, _, _, -, position, read, -, written⟩⟩
  · exact FreshKept.refl _ _
  · exact FreshKept.of_data (congrArg (·.data) (increaseBalance_validators raised))
  · exact FreshKept.push (addValidatorToRegistry_validators_eq_push addedOk) ⟨rfl, .inl rfl⟩
  · -- A legacy deposit exits its new validator at the current epoch of the added state.
    have epoch : getCurrentEpoch added = getCurrentEpoch state := by
      unfold getCurrentEpoch
      rw [addValidatorToRegistry_slot addedOk]
    exact FreshKept.push (exitAtOnce_spec addedOk position read written).1 ⟨rfl, .inr epoch⟩

/-- From PQ, the pending deposits append only validators `Fresh` at the epoch they process. -/
private theorem freshKept_processPendingDeposits {electra : .pectra ≤ fork}
    (ok : processPendingDeposits config checks state electra = .ok after) :
    FreshKept (getCurrentEpoch state) state after :=
  (processPendingDeposits_of
    (fun s t => t.slot = s.slot ∧ FreshKept (getCurrentEpoch s) s t)
    (fun s => ⟨rfl, FreshKept.refl _ s⟩)
    (fun {s m t} one two => ⟨two.1.trans one.1, one.2.trans (by
      have epoch : getCurrentEpoch m = getCurrentEpoch s := by
        unfold getCurrentEpoch
        rw [one.1]
      exact epoch ▸ two.2)⟩)
    (fun step => freshKept_applyPendingDeposit step)
    (fun _ _ _ => ⟨rfl, FreshKept.of_data rfl⟩) ok).2

/-- The effective-balance updates write only effective balances. -/
private theorem freshKept_processEffectiveBalanceUpdates {epoch : Epoch}
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    FreshKept epoch state after := by
  refine processEffectiveBalanceUpdates_induction (FreshKept epoch state)
    (fun mid position _ before ok => before.trans ?_) (FreshKept.refl _ state)
    computed
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨old, found, _, _, _, _, set⟩ := ok
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro n h j w large read
  simp only [BeaconState.putValidator, RootedForkList.data_set, Array.getElem?_set] at read
  split at read
  · rename_i same
    subst j
    cases read
    have oldEq : mid.validators.data[position] = old := by
      simpa [getValidatorAt, inside] using found
    exact h _ old large (by simp [Array.getElem?_eq_getElem inside, oldEq])
  · exact h j w large read

/-- From PQ, every stage after the pending deposits keeps each activation and exit. -/
private theorem freshKept_stage_after_deposits {epoch : Epoch} {k : EpochStage}
    {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks k s t) (other : k ≠ .registry ∧ k ≠ .pendingDeposits) :
    FreshKept epoch s t := by
  by_cases pass : k = .pendingConsolidations
  · subst pass
    simp only [EpochStage.Edge] at edge
    split at edge
    · have kept := (processPendingConsolidations_kept edge).1
      refine FreshKept.of_epochs fun i w found => ?_
      have inside : i < s.validators.data.size := by
        rw [← kept.size_eq]; exact (Array.getElem?_eq_some_iff.mp found).1
      obtain ⟨w', read, same⟩ := kept.lookup (Array.getElem?_eq_getElem inside)
      rw [found] at read
      cases read
      exact ⟨_, Array.getElem?_eq_getElem inside, congrArg (·.activationEpoch) same,
        congrArg (·.exitEpoch) same⟩
    · exact edge ▸ FreshKept.refl _ _
  by_cases balances : k = .effectiveBalances
  · subst balances
    exact freshKept_processEffectiveBalanceUpdates edge
  exact FreshKept.of_data (congrArg (·.data)
    (edge.validators_eq ⟨other.1, other.2, balances, fun _ => pass⟩))

/-- From PQ, an epoch step appends only validators `Fresh` at the epoch it processes.

The stages before the pending deposits keep the registry size, the registry updates included.

So no validator appended in a step gets an activation in that step. -/
private theorem freshFrom_processEpoch (pq : .pq ≤ fork)
    (computed : processEpoch config checks state = .ok after) :
    FreshFrom (getCurrentEpoch state) state.validators.data.size after := by
  obtain ⟨reset, deposited, head, depositedOk, rest⟩ := processEpoch_cut .pendingDeposits computed
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  -- The stages before the pending deposits keep the slot and the size of the registry.
  have kept : reset.slot = state.slot ∧
      reset.validators.data.size = state.validators.data.size :=
    head.transport (fun a b : BeaconState preset fork =>
        b.slot = a.slot ∧ b.validators.data.size = a.validators.data.size)
      (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
      fun k member _ _ ok => by
        have edge := EpochStage.action_cases.mp ok
        refine ⟨edge.slot_eq, ?_⟩
        by_cases registry : k = .registry
        · subst registry
          have := (sameSizes_processRegistryUpdates edge).1
          omega
        · rw [edge.validators_eq ⟨registry, ne_of_mem_of_not_mem member (by decide),
            ne_of_mem_of_not_mem member (by decide),
            fun _ => ne_of_mem_of_not_mem member (by decide)⟩]
  have epoch : getCurrentEpoch reset = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [kept.1]
  have depositsEdge := EpochStage.action_cases.mp depositedOk
  simp only [EpochStage.Edge, electra, ↓reduceDIte, processPendingDepositsAtFork]
    at depositsEdge
  have deposits := freshKept_processPendingDeposits depositsEdge
  rw [epoch] at deposits
  have tail := rest.transport (FreshKept (getCurrentEpoch state)) (FreshKept.refl _)
    (fun one two => one.trans two) fun k member _ _ ok =>
      freshKept_stage_after_deposits (EpochStage.action_cases.mp ok)
        ⟨ne_of_mem_of_not_mem member (by decide), ne_of_mem_of_not_mem member (by decide)⟩
  exact tail _ (deposits _ (kept.2 ▸ freshFrom_size _ reset))

/-- From PQ, a slot appends only validators `Fresh` at the epoch of its input. -/
private theorem freshFrom_advanceSlot (pq : .pq ≤ fork)
    (computed : advanceSlot config checks state = .ok after) :
    FreshFrom (getCurrentEpoch state) state.validators.data.size after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have size : run.cached.validators.data.size = state.validators.data.size := by
    rw [cachedEq]
  have epoch : getCurrentEpoch run.cached = getCurrentEpoch state := by
    rw [cachedEq]; rfl
  have epoched : FreshFrom (getCurrentEpoch state) state.validators.data.size run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · rw [← size, ← epoch]
      exact freshFrom_processEpoch pq epochedOk
    · rw [same, ← size]
      exact freshFrom_size _ _
  exact FreshKept.of_data (s := run.epoched) rfl _ epoched

/-! ## Exited validators are not queued again -/

/-- Each pending consolidation with source `i` is in the list `L`. -/
def SourceInherited (L : List PendingConsolidation) (i : Nat) {f : Fork}
    (s : BeaconState preset f) : Prop :=
  ∀ electra : .pectra ≤ f, ∀ c ∈ (s.pendingConsolidations electra).data.toList,
    c.sourceIndex.toNat = i → c ∈ L

/-- An epoch stage keeps the queue or drops a prefix of it. -/
private theorem SourceInherited.stage {L : List PendingConsolidation} {i : Nat} {k : EpochStage}
    {a b : BeaconState preset fork} (edge : EpochStage.Edge config checks k a b)
    (prior : SourceInherited L i a) : SourceInherited L i b := by
  intro electra c member
  by_cases pass : k = .pendingConsolidations
  · subst pass
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    obtain ⟨_, -, -, queue⟩ := processPendingConsolidations_pass edge
    rw [queue] at member
    exact prior electra c ((List.drop_sublist _ _).subset member)
  · have same : b.pendingConsolidations = a.pendingConsolidations := edge.samePendingQueue pass
    rw [same] at member
    exact prior electra c member

/-- From PQ, a slot appends nothing to the queue of pending consolidations. -/
private theorem SourceInherited.slot {L : List PendingConsolidation} {i : Nat}
    {x y : ForkedBeaconState preset} (pq : .pq ≤ x.fork)
    (ok : advanceSlotAcross config checks x = .ok y) (prior : SourceInherited L i x.state) :
    SourceInherited L i y.state := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) pq upgraded
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have first : SourceInherited L i run.cached := by rw [cachedEq]; exact prior
  have kept : SourceInherited L i run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact (processEpoch_trace epochedOk).transport
        (fun a b => SourceInherited L i a → SourceInherited L i b) (fun _ => id)
        (fun one two => two ∘ one)
        (fun _ _ _ _ computed => SourceInherited.stage (EpochStage.action_cases.mp computed))
        first
    · rw [same]
      exact first
  exact kept

/-- A block queues only sources whose exit is after its epoch.

It keeps every assigned exit, so it does not queue a validator that had exited by its epoch. -/
private theorem SourceInherited.block {L : List PendingConsolidation} {i : Nat} {v : Validator}
    {engine : ExecutionEngine preset fork} {body : BeaconBlock preset fork}
    {s t : BeaconState preset fork}
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ok : processBlock config checks engine s body = .ok t)
    (found : s.validators.data[i]? = some v) (exited : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (early : v.exitEpoch ≤ getCurrentEpoch s) (prior : SourceInherited L i s) :
    SourceInherited L i t := by
  obtain ⟨later, read, kept⟩ := (registryLifecycle_processBlock_atFork ok).validators i v found
  have exit := kept.exitEpoch exited
  intro electra c member source
  obtain ⟨added, queue, new⟩ := (ConsolidationQueueRise.appends_processBlock delay ok).2.2 electra
  rw [queue] at member
  rcases List.mem_append.mp member with old | fresh
  · exact prior electra c old source
  · obtain ⟨w, at_i, after, -⟩ := new c fresh
    rw [source, read, Option.some.injEq] at at_i
    subst at_i
    rw [exit] at after
    exact absurd early (UInt64.not_le.mpr after)

/-- From PQ, one step keeps the property for a validator that had exited by the step's epoch. -/
private theorem SourceInherited.step {L : List PendingConsolidation} {i : Nat} {v : Validator}
    {x y : ForkedBeaconState preset} (pq : .pq ≤ x.fork)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (step : Step config checks x y)
    (found : x.state.validators.data[i]? = some v) (exited : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (early : v.exitEpoch ≤ getCurrentEpoch x.state) (prior : SourceInherited L i x.state) :
    SourceInherited L i y.state := by
  cases step with
  | block engine signed available ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact SourceInherited.block delay blockRun.processedOk found exited early prior
  | slot ok => exact SourceInherited.slot pq ok prior

end PqAppendedSource

open PqAppendedSource

/-- **From PQ, a slot appends validators with no activation.**

Each such validator has no exit, or exits at the epoch of the slot's input. -/
theorem advanceSlotAcross_new_validators_fresh_of_pq {m n : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks m = .ok n) (pq : .pq ≤ m.fork) :
    ∀ (i : Nat) (w : Validator), m.state.validators.data.size ≤ i →
      n.state.validators.data[i]? = some w →
      w.activationEpoch = FAR_FUTURE_EPOCH ∧
        (w.exitEpoch = FAR_FUTURE_EPOCH ∨ w.exitEpoch = getCurrentEpoch m.state) := by
  -- From PQ no upgrade is due, so the slot runs no upgrade.
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  obtain rfl := processUpgrades_eq_of_pq (forked := ⟨m.fork, advanced⟩) pq upgrades
  -- Only the pending deposits of the epoch step append, after the registry updates.
  --
  -- A legacy deposit exits its validator at the epoch that the step processes.
  --
  -- That is the epoch of the slot's input, one less than the epoch of its output.
  exact freshFrom_advanceSlot pq slotOk

/-- **From PQ, a validator that had exited by a run's start is not queued as a source later.**

Each pending consolidation at the run's end with that source was pending at its start.

A consolidation request accepts only a source with no exit.

Every assigned exit stays the same along a run from PQ. -/
theorem Run.pendingConsolidation_source_mem_of_exited {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {i : Nat} {v : Validator}
    (found : x.state.validators.data[i]? = some v) (exited : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (early : v.exitEpoch ≤ getCurrentEpoch x.state) :
    ∀ electra : .pectra ≤ y.fork, ∀ c ∈ (y.state.pendingConsolidations electra).data.toList,
      c.sourceIndex.toNat = i →
        c ∈ (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList := by
  suffices carried : SourceInherited
      (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList i y.state from
    carried
  induction run with
  | nil => exact fun _ c member _ => member
  | @snoc middle last pre step ih =>
    have middlePq := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨later, read, kept⟩ := (Run.registryLifecycle_of_pq pre pq).validators i v found
    have exit := kept.exitEpoch exited
    exact SourceInherited.step middlePq delay step read (by rw [exit]; exact exited)
      (by rw [exit]; exact UInt64.le_trans early (currentEpoch_le_of_chainSteps pre.chainSteps))
      ih

/-- **From PQ, a validator appended with an exit is never a pending consolidation source.**

A slot appends it, and the legacy deposit that created it set its exit at once.

Its exit is then at the epoch of the slot's input, so no later request can queue it.

The queue at the slot's input names only sources inside its registry, which it is not. -/
theorem Run.pendingConsolidation_source_ne_of_appended_exited
    {g m n y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g m) (ok : advanceSlotAcross config checks m = .ok n)
    (tail : Run config checks n y) (pq : .pq ≤ m.fork)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {i : Nat} {w : Validator}
    (appended : m.state.validators.data.size ≤ i) (found : n.state.validators.data[i]? = some w)
    (exited : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∀ electra : .pectra ≤ y.fork, ∀ c ∈ (y.state.pendingConsolidations electra).data.toList,
      c.sourceIndex.toNat ≠ i := by
  have electra : .pectra ≤ m.fork := Nat.le_trans (by decide) pq
  have exit : w.exitEpoch = getCurrentEpoch m.state :=
    ((advanceSlotAcross_new_validators_fresh_of_pq ok pq i w appended found).2.resolve_left
      exited)
  have step : Step config checks m n := .slot ok
  have nPq : .pq ≤ n.fork := Nat.le_trans pq step.chainStep.fork_le
  -- The slot adds no entry, so each entry of its output with source `i` was at its input.
  have atN : SourceInherited (m.state.pendingConsolidations electra).data.toList i n.state :=
    SourceInherited.slot pq ok fun _ c member _ => member
  have sources := Run.pendingConsolidation_sources history genesis (by omega) electra
  intro electraY c member source
  have atStart := tail.pendingConsolidation_source_mem_of_exited nPq delay found exited
    (by rw [exit]; exact step.chainStep.currentEpoch_le) electraY c member source
  have inside := sources c (atN _ c atStart source)
  omega

end EthLib.Consensus
