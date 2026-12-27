module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowSlashings
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveSlashed
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Whistleblower
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: how many validators a run slashes, and what it pays for them

From PQ a block limits the validators that its slashings can name.

So a run slashes at most that many validators for each of its blocks.

Each slashing pays the proposer a fraction of the slashed validator's effective balance.

The fraction reads the balance just before the block that slashes the validator.
-/

@[expose] public section

namespace EthLib.Consensus

open Base DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The count -/

/-- The most validators that one block can slash from PQ.

A proposer slashing names one validator.

An attester slashing needs two signatures of each validator that it slashes. -/
def maxSlashedPerBlock (preset : Preset) : Nat :=
  preset.MAX_PROPOSER_SLASHINGS.toNat +
    preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat / 2

/-- On mainnet a block slashes at most 80 validators. -/
theorem maxSlashedPerBlock_mainnet : maxSlashedPerBlock Preset.mainnet = 80 := by decide

/-- A slashed position is in the registry. -/
private theorem lt_size_of_slashed {s : ForkedBeaconState preset} {i : Nat}
    (flag : (s.state.validators.data[i]?.map (·.slashed)).getD false = true) :
    i < s.state.validators.data.size := by
  by_contra outside
  rw [Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at flag
  simp at flag

/-- A member of `newlySlashed` is a position that is unslashed at `x` and slashed at `y`. -/
theorem mem_newlySlashed {x y : ForkedBeaconState preset} {i : Nat} :
    i ∈ newlySlashed x y ↔
      (x.state.validators.data[i]?.map (·.slashed)).getD false = false ∧
        (y.state.validators.data[i]?.map (·.slashed)).getD false = true := by
  simp only [newlySlashed, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
    Bool.not_eq_true']
  exact ⟨fun h => h.2, fun h => ⟨lt_size_of_slashed h.2, h⟩⟩

/-- From PQ, one step slashes at most `maxSlashedPerBlock` validators, and a slot step none. -/
private theorem step_newlySlashed_card_le {a b : ForkedBeaconState preset}
    (step : Step config checks a b) (pq : .pq ≤ a.fork) :
    (newlySlashed a b).card ≤ maxSlashedPerBlock preset *
      (Run.nil.snoc step : Run config checks a b).blockCount := by
  classical
  cases step with
  | slot ok =>
    have empty : newlySlashed a b = ∅ := Finset.eq_empty_of_forall_notMem fun i member => by
      obtain ⟨before, after⟩ := mem_newlySlashed.mp member
      have same := slashedFlagAt_advanceSlotAcross ok i
      simp only [slashedFlagAt, before, after] at same
      cases same
    simp [empty]
  | @block fork s t engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
    -- Each slashed position is one that the block's slashings name.
    refine le_trans ?_ (le_trans (PinMove.block_slashed_length pq run.processedOk)
      (by simp [maxSlashedPerBlock, Run.blockCount]))
    refine le_trans (Finset.card_le_card fun i member => ?_)
      ((List.toFinset_card_le _).trans (le_of_eq (List.length_map (·.toNat))))
    obtain ⟨before, after⟩ := mem_newlySlashed.mp member
    obtain ⟨-, v, named, rfl⟩ := PinMove.block_newly_slashed gloas run.processedOk after before
    exact List.mem_toFinset.mpr (List.mem_map_of_mem named)

/-- **From PQ, a run slashes at most `maxSlashedPerBlock` validators for each of its blocks.** -/
theorem Run.newlySlashed_card_le {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (pq : .pq ≤ x.fork) :
    (newlySlashed x y).card ≤ maxSlashedPerBlock preset * tail.blockCount := by
  classical
  induction tail with
  | nil =>
    have empty : newlySlashed x x = ∅ := Finset.eq_empty_of_forall_notMem fun i member => by
      obtain ⟨before, after⟩ := mem_newlySlashed.mp member
      rw [before] at after
      cases after
    simp [empty]
  | @snoc middle last pre step ih =>
    have one := step_newlySlashed_card_le step
      (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))
    -- A position slashed over the run is slashed before its last step or by it.
    have cover : newlySlashed x last ⊆ newlySlashed x middle ∪ newlySlashed middle last := by
      intro i member
      obtain ⟨before, after⟩ := mem_newlySlashed.mp member
      rw [Finset.mem_union, mem_newlySlashed, mem_newlySlashed]
      cases flag : (middle.state.validators.data[i]?.map (·.slashed)).getD false with
      | true => exact .inl ⟨before, rfl⟩
      | false => exact .inr ⟨rfl, after⟩
    have count : (pre.snoc step).blockCount = pre.blockCount +
        (Run.nil.snoc step : Run config checks middle last).blockCount := by
      cases step <;> simp [Run.blockCount]
    rw [count, Nat.mul_add]
    exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ih one))

/-- **From PQ, a run slashes at most `maxSlashedPerBlock` validators for each slot of its epochs.**

A run that crosses `n` epoch boundaries has slots in at most `n + 1` epochs. -/
theorem Run.newlySlashed_card_le_epochs {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (pq : .pq ≤ x.fork)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {n : Nat}
    (epochs : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch x.state).toNat + n) :
    (newlySlashed x y).card ≤
      maxSlashedPerBlock preset * ((n + 1) * preset.SLOTS_PER_EPOCH.toNat) :=
  (tail.newlySlashed_card_le pq).trans (Nat.mul_le_mul_left _
    ((tail.blockCount_le_epochs positive).trans (Nat.mul_le_mul_right _ (by omega))))

/-! ## What the slashings pay -/

/-- The effective balance of position `i` just before the step of a run that slashes it.

It is zero for a position that the run does not slash. -/
def Run.slashedBalance {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat → Nat
  | _, .nil, _ => 0
  | _, .snoc (middle := m) (last := n) pre _, i =>
    if (!(m.state.validators.data[i]?.map (·.slashed)).getD false &&
        (n.state.validators.data[i]?.map (·.slashed)).getD false) = true then effectiveAt m i
    else pre.slashedBalance i

/-- `slashedBalance` reads the effective balance at the one step that slashes the position. -/
theorem Run.slashedBalance_eq {x y a b : ForkedBeaconState preset} (tail : Run config checks x y)
    (step : Step config checks a b) (member : tail.Contains step) {i : Nat}
    (flip : NewlySlashed (a := a) (b := b) i) : tail.slashedBalance i = effectiveAt a i := by
  induction member with
  | last pre step => simp only [Run.slashedBalance, ite_eq_left flip]
  | @earlier middle last _ _ pre step member next ih =>
    -- The flag stays set after the step, so no later step sets it again.
    obtain ⟨_, post, _⟩ := pre.contains_split step member
    have set : (middle.state.validators.data[i]?.map (·.slashed)).getD false = true :=
      SlashedPersistence.flag post.slashedPersistence i
        (((Bool.and_eq_true _ _).mp flip).2)
    simp only [Run.slashedBalance, set, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    exact ih flip

/-- **From PQ, the slashing rewards of a run, over the validators that it slashes.**

A slashing pays the block's proposer a fraction of the slashed validator's effective balance.

The whistleblower is the proposer itself, so this is the whole payment.

Each validator is slashed once, so it counts once. -/
theorem Run.slashingRewards_le {g x y : ForkedBeaconState preset}
    -- A run leads from a genesis state to `x`, and `tail` leads on to `y`.
    (genesis : Genesis config checks g) (history : Run config checks g x)
    -- The tail starts from PQ.
    (tail : Run config checks x y) (pq : .pq ≤ x.fork)
    -- The replay covers the epoch of `y`.
    {high : Nat} (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The events are those of the replay.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- Then the slashing rewards are at most this sum over the validators slashed.
    creditsOf .slashings events ≤ ∑ i ∈ newlySlashed x y,
      tail.slashedBalance i / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat := by
  -- The recorded slashing credits are within their limits.
  obtain ⟨found, foundOk, limited⟩ := history.balanceEvents_bounded tail genesis high
  rw [replayed] at foundOk
  rw [← Except.ok.inj foundOk] at limited
  have observed : creditsOf .slashings events ≤
      (events.map fun e => if e.source = .slashings then e.creditLimit else 0).sum := by
    unfold creditsOf
    exact List.sum_le_sum fun e member => by
      split
      · exact (limited e member).1
      · exact Nat.le_refl _
  refine observed.trans (Apriori.Internal.slashing_credits_le history tail genesis high cover _ _
    (fun {a b} step member i _ flip => ⟨?_, ?_⟩) replayed)
  · -- A position that a step slashes is unslashed at `x` and slashed at `y`.
    obtain ⟨pre, post, -⟩ := tail.contains_split step member
    obtain ⟨before, after⟩ : (a.state.validators.data[i]?.map (·.slashed)).getD false = false ∧
        (b.state.validators.data[i]?.map (·.slashed)).getD false = true := by
      simpa only [Bool.and_eq_true, Bool.not_eq_true'] using flip
    refine mem_newlySlashed.mpr ⟨?_, SlashedPersistence.flag post.slashedPersistence i after⟩
    cases atX : (x.state.validators.data[i]?.map (·.slashed)).getD false with
    | false => rfl
    | true =>
      rw [SlashedPersistence.flag pre.slashedPersistence i atX] at before
      cases before
  · have electra : Fork.pectra ≤ a.fork :=
      Nat.le_trans (Nat.le_trans (by decide) pq) (tail.fork_le_of_contains member)
    rw [tail.slashedBalance_eq step member flip]
    simp [EthLib.Consensus.parameters, electra]

/-- From PQ, a validator is slashed at an effective balance of at most Izar's maximum. -/
theorem Run.slashedBalance_le_max {g x y : ForkedBeaconState preset}
    -- A run leads from a genesis state to `x`, and `tail` leads on to `y`.
    (genesis : Genesis config checks g) (history : Run config checks g x)
    -- The tail starts from PQ, and the caps of the preset are in order.
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- Balances from Izar on are within Izar's maximum only if that is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) (i : Nat) :
    -- Then the balance is at most the maximum.
    tail.slashedBalance i ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  induction tail with
  | nil => exact Nat.zero_le _
  | @snoc middle last pre step ih =>
    unfold Run.slashedBalance
    split
    · have late : .izar ≤ middle.fork := Nat.le_trans (Nat.le_trans (by decide) pq)
        (fork_le_of_chainSteps pre.chainSteps)
      cases found : middle.state.validators.data[i]? with
      | none => simp [effectiveAt, found]
      | some v =>
        have capped := (history.append pre).effectiveBalance_capped genesis caps
          (fun _ => raised) v (Array.mem_of_getElem? found)
        simpa [effectiveAt, found, capMaxAt, late] using UInt64.le_iff_toNat_le.mp capped
    · exact ih

end EthLib.Consensus
