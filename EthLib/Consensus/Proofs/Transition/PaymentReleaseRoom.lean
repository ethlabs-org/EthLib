module

public import EthLib.Consensus.Proofs.Transition.RegistryGrowth
public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.BuilderDebtSlots
import EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock
import EthLib.Consensus.Proofs.Transition.Upgrade

/-!
# Proofs: room in the registries along a chain from Gloas

From Gloas the registries of validators and of builders have no limit in their types.

Along a chain from Gloas, also one across the upgrade to Heze, each grows by a bounded amount.

The validators grow only at the end of an epoch, by at most one epoch's pending deposits.

The upgrade to Izar also adds one for each deposit left in the Heze queue (`Run.leftovers`).

The builders grow only in a block, by at most one payload's builder deposit requests.

Given room at the first state up to a horizon slot, both registries end with at most `2^40` entries.

The payment theorems of a chain take those two bounds.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From Gloas, one step of a chain grows the builders by a bounded amount, across forks. -/
private theorem ChainStep.builders_le {forked after : ForkedBeaconState preset}
    -- One step of a chain goes from `forked` to `after`.
    (step : ChainStep config checks forked after)
    -- The fork of `forked` is Gloas or later.
    (early : .glamsterdam ≤ forked.fork)
    -- The fork of `after` is Gloas or later.
    (late : .glamsterdam ≤ after.fork) :
    -- The slot does not fall.
    forked.state.slot.toNat ≤ after.state.slot.toNat ∧
      -- The step keeps the slot of the latest block header.
      ((after.state.latestBlockHeader.slot = forked.state.latestBlockHeader.slot ∧
          -- The step also keeps the number of builders.
          (after.state.builders late).data.size = (forked.state.builders early).data.size) ∨
        -- Or the latest block header of `forked` is at an earlier slot than its state.
        (forked.state.latestBlockHeader.slot.toNat < forked.state.slot.toNat ∧
          -- The latest block header of `after` is at its slot.
          after.state.latestBlockHeader.slot = after.state.slot ∧
          -- The slot stays.
          after.state.slot = forked.state.slot ∧
          -- The builders grow by at most the builder deposit requests of one payload.
          (after.state.builders late).data.size ≤ (forked.state.builders early).data.size +
            preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat)) := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- The upgrades keep the slot, the latest header, and the number of builders.
    have slot := processUpgrades_slot upgraded
    have header := latestBlockHeader_processUpgrades upgraded
    have builders := processUpgrades_builders_size upgraded early late
    dsimp only at slot header builders
    have moved := advanceSlot_slot advancedOk
    obtain ⟨_, -, advancedHeader⟩ := advanceSlot_latestBlockHeader advancedOk
    have headerSlot : advanced.latestBlockHeader.slot = forked.state.latestBlockHeader.slot := by
      rw [advancedHeader]
      split <;> rfl
    rw [slot, header, builders, advanceSlot_builders early advancedOk]
    exact ⟨by omega, .inl ⟨headerSlot, rfl⟩⟩
  | @block _ state _ engine signed validateResult applied =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    have computed := run.processedOk
    have same := processBlock_slot computed
    obtain ⟨atSlot, newer, -⟩ := processBlock_parentRoot computed
    obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock computed
    have headerSlot : run.result.latestBlockHeader.slot = run.result.slot := by
      rw [header, same, atSlot]
    dsimp only
    refine ⟨by rw [same], .inr ⟨?_, headerSlot, same,
      processBlock_builders_le early computed⟩⟩
    rw [← atSlot]
    exact UInt64.lt_iff_toNat_lt.mp newer

/-- From Gloas, a run adds validators only at epoch ends and at the upgrade to Izar. -/
private theorem Run.validators_size_le_of_gloas {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (early : .glamsterdam ≤ first.fork) :
    (getCurrentEpoch first.state).toNat ≤ (getCurrentEpoch last.state).toNat ∧
      last.state.validators.data.size ≤ first.state.validators.data.size + run.leftovers +
        ((getCurrentEpoch last.state).toNat - (getCurrentEpoch first.state).toNat) *
          maxPendingDepositsPerEpoch preset := by
  induction run with
  | nil => simp [Run.leftovers]
  | @snoc middle last pre step ih =>
    obtain ⟨before, grown⟩ := ih
    have gloas : .glamsterdam ≤ middle.fork :=
      Nat.le_trans early (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨later, added⟩ : (getCurrentEpoch middle.state).toNat ≤
          (getCurrentEpoch last.state).toNat ∧
        last.state.validators.data.size ≤ middle.state.validators.data.size + step.leftovers +
          ((getCurrentEpoch last.state).toNat - (getCurrentEpoch middle.state).toNat) *
            maxPendingDepositsPerEpoch preset := by
      cases step with
      | slot ok => exact advanceSlotAcross_validators_size_le ok
      | block engine signed due ok =>
        obtain ⟨epochs, size⟩ :=
          ChainStep.validators_size_le_of_gloas gloas (.block engine signed true ok)
        exact ⟨epochs, by dsimp only [Step.leftovers] at size ⊢; omega⟩
    have split : (getCurrentEpoch last.state).toNat - (getCurrentEpoch first.state).toNat =
        ((getCurrentEpoch middle.state).toNat - (getCurrentEpoch first.state).toNat) +
          ((getCurrentEpoch last.state).toNat - (getCurrentEpoch middle.state).toNat) := by omega
    refine ⟨before.trans later, ?_⟩
    rw [split, Nat.add_mul, Run.leftovers]
    omega

/-- From Gloas, along a run across forks, the registries grow by bounded amounts. -/
theorem registries_le_of_run {first last : ForkedBeaconState preset}
    -- A run leads from `first` to `last`.
    (run : Run config checks first last)
    -- The fork of `first` is Gloas or later.
    (early : .glamsterdam ≤ first.fork) :
    -- The validators grow by at most the pending deposits of one epoch per epoch.
    --
    -- The upgrade to Izar adds one validator for each leftover deposit.
    last.state.validators.data.size ≤ first.state.validators.data.size +
        ((getCurrentEpoch last.state).toNat - (getCurrentEpoch first.state).toNat) *
          maxPendingDepositsPerEpoch preset +
        run.leftovers ∧
      -- From Gloas, the builders grow by at most the requests of one payload per slot.
      ∀ late : .glamsterdam ≤ last.fork,
        (last.state.builders late).data.size ≤ (first.state.builders early).data.size +
          -- The slots run from just after the latest block of `first` to the slot of `last`.
          (last.state.slot.toNat - first.state.latestBlockHeader.slot.toNat) *
            preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat := by
  have steps := run.chainSteps
  -- Each state of the run is from Gloas on.
  have since : ∀ {x : ForkedBeaconState preset},
      Relation.ReflTransGen (ChainStep config checks) first x → .glamsterdam ≤ x.fork :=
    fun reach => Nat.le_trans early (fork_le_of_chainSteps reach)
  obtain ⟨-, validators⟩ := run.validators_size_le_of_gloas early
  -- The builders grow by at most one payload's builder deposit requests for each block.
  have builders := le_of_chainSteps_of_headerCharge steps
    (fun x => if gloas : .glamsterdam ≤ x.fork then (x.state.builders gloas).data.size else 0)
    (fun _ => 0) preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat fun {x y} reach step => by
      have before := since reach
      have after := since (.tail reach step)
      obtain ⟨-, ⟨header, size⟩ | ⟨newer, header, slot, size⟩⟩ :=
        ChainStep.builders_le step before after
      · simp only [before, after, ↓reduceDIte, header, Nat.sub_self, Nat.zero_mul, size]
        omega
      · have charge := Nat.mul_le_mul_right preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat
          (show 1 ≤ y.state.latestBlockHeader.slot.toNat - x.state.latestBlockHeader.slot.toNat by
            rw [header, slot]
            omega)
        simp only [before, after, ↓reduceDIte, Nat.one_mul] at charge ⊢
        omega
  refine ⟨by omega, fun late => ?_⟩
  simp only [early, late, ↓reduceDIte] at builders
  omega

/-- From Gloas, room at the first state of a run keeps both registries small, across forks. -/
theorem registriesFit_of_run {first last : ForkedBeaconState preset}
    -- A run leads from the first state to the last one.
    (run : Run config checks first last)
    -- The fork of the first state is Gloas or later.
    (early : .glamsterdam ≤ first.fork)
    -- The chain ends by a horizon slot: the slot of the last state is at most `horizon`.
    {horizon : ℕ} (inHorizon : last.state.slot.toNat ≤ horizon)
    -- The validators fit with one epoch's pending deposits per epoch up to that of the horizon.
    --
    -- They also fit with the validators that the upgrade to Izar adds.
    (validatorRoom : first.state.validators.data.size +
        (horizon / preset.SLOTS_PER_EPOCH.toNat - (getCurrentEpoch first.state).toNat) *
          maxPendingDepositsPerEpoch preset +
        run.leftovers ≤ 2 ^ 40)
    -- The builders fit with one payload's builder deposit requests for each slot up to the horizon.
    (builderRoom : (first.state.builders early).data.size +
        -- Those slots are the ones after the latest block of the first state.
        (horizon - first.state.latestBlockHeader.slot.toNat) *
          preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40) :
    -- The registry of validators holds at most `2^40` entries at the last state.
    last.state.validators.data.size ≤ 2 ^ 40 ∧
      -- From Gloas, so does the registry of builders; the payment theorems of a chain take both.
      ∀ late : .glamsterdam ≤ last.fork, (last.state.builders late).data.size ≤ 2 ^ 40 := by
  obtain ⟨validators, builders⟩ := registries_le_of_run run early
  -- The epoch of the last state is at most that of the horizon.
  have epoch : (getCurrentEpoch last.state).toNat ≤ horizon / preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch_toNat]
    exact Nat.div_le_div_right inHorizon
  have fewer := Nat.mul_le_mul_right (maxPendingDepositsPerEpoch preset)
    (Nat.sub_le_sub_right epoch (getCurrentEpoch first.state).toNat)
  have fewerBuilders := Nat.mul_le_mul_right preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat
    (Nat.sub_le_sub_right inHorizon first.state.latestBlockHeader.slot.toNat)
  exact ⟨by omega, fun late => by have := builders late; omega⟩

/-- A chain from the upgrade to Gloas needs no bound on the builders of its first state. -/
theorem registriesFit_of_upgradeToGloas {pre : BeaconState preset .fusaka}
    {upgraded : BeaconState preset .glamsterdam}
    -- The upgrade from Fulu to Gloas succeeds with the state `upgraded`.
    (computed : upgradeToGloas config checks pre = .ok upgraded)
    {last : ForkedBeaconState preset}
    -- A run leads from the upgraded state to the last one.
    (run : Run config checks ⟨.glamsterdam, upgraded⟩ last)
    -- The chain ends by a horizon slot: the slot of the last state is at most `horizon`.
    {horizon : ℕ} (inHorizon : last.state.slot.toNat ≤ horizon)
    -- The validators fit with one epoch's pending deposits per epoch up to that of the horizon.
    --
    -- They also fit with the validators that the upgrade to Izar adds.
    (validatorRoom : upgraded.validators.data.size +
        -- This room stays a premise, since the Fulu registry may already be near its limit.
        (horizon / preset.SLOTS_PER_EPOCH.toNat - (getCurrentEpoch upgraded).toNat) *
          maxPendingDepositsPerEpoch preset +
        run.leftovers ≤ 2 ^ 40)
    -- The upgrade makes builders only from the Fulu queue of pending deposits, at most its limit.
    (builderRoom : preset.PENDING_DEPOSITS_LIMIT.toNat +
        -- The upgrade copies the Fulu latest block header, after whose slot the count starts.
        (horizon - upgraded.latestBlockHeader.slot.toNat) *
          -- A full queue fits with one payload's builder deposit requests per slot to the horizon.
          preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40) :
    -- The registry of validators holds at most `2^40` entries at the last state.
    last.state.validators.data.size ≤ 2 ^ 40 ∧
      -- From Gloas, so does the registry of builders.
      ∀ late : .glamsterdam ≤ last.fork, (last.state.builders late).data.size ≤ 2 ^ 40 := by
  refine registriesFit_of_run run (Nat.le_refl _) inHorizon validatorRoom ?_
  -- The upgrade makes at most as many builders as the Fulu queue holds deposits.
  have made := Nat.le_trans (Nat.le_add_right _ _) (upgradeToGloas_builders_le computed)
  have queued := Nat.le_trans made ((pre.pendingDeposits (by decide)).size_le (by decide))
  exact Nat.le_trans (Nat.add_le_add_right queued _) builderRoom

end EthLib.Consensus
