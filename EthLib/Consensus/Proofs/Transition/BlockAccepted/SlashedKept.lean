module

public import EthLib.Consensus.Proofs.Transition.AttestationAccepted
public import EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock
import EthLib.Consensus.Proofs.Transition.ValidatorStep
-- The proofs use the private steps that keep the flags, the scores and the deposit carry.
import all EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock
-- The proofs use the private steps that keep the stored maxima.
import all EthLib.Consensus.Proofs.Transition.StoredBound
-- The proofs use the private reads of the pending payments after a parent payload.
import all EthLib.Consensus.Proofs.Transition.PaymentReleaseInvariants
-- The proofs use the private frame of the registry and the flags up to the attestations.
import all EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
import EthLib.Consensus.Proofs.Transition.BuilderDebtOperations

/-!
# Proofs: what an Izar block keeps up to its attestations

The attestations of a block run after its slashings.

The steps up to there keep the scores, the deposit carry and the caps of the effective balances.
-/

@[expose] public section

namespace EthLib.Consensus

open Base StoredBound

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state input proposed first : BeaconState preset fork}
  {block : BeaconBlock preset fork}

/-- Up to its attestations, a block keeps the history, the deposit carry and the scores. -/
theorem blockKept_slashed (started : OperationsInput config checks engine state block input)
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first) : BlockKept state first :=
  (started.step_of BlockKept BlockKept.refl BlockKept.trans
    (fun _ paid => kept_parentPayload paid)
    (fun headed => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      exact BlockKept.of_eq)
    (fun _ executed => (Kept.blockExecution executed).kept)
    (fun revealed => by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      exact BlockKept.of_eq)
    (fun _ voted => by
      -- The vote changes only the votes and the deposit contract data.
      rw [← (processEth1Data_eq voted).2.2]
      exact BlockKept.of_eq)).trans <|
  (BlockKept.foldlM (fun _ _ _ ok => (Kept.proposerSlashing ok).kept) proposedOk).trans <|
    BlockKept.foldlM (fun _ _ _ ok => (Kept.attesterSlashing ok).kept) slashedOk

/-- Up to its attestations, a block keeps the lists of flags in the size of the registry. -/
theorem participationMatches_slashed (shaped : Shaped state)
    (started : OperationsInput config checks engine state block input)
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first) :
    ParticipationMatches first := by
  obtain ⟨steady, flags, -⟩ := attestationsStart_same started proposedOk slashedOk
  intro altair
  rw [steady.2, flags.1, flags.2]
  exact shaped.participationMatches altair

/-- Up to its attestations, a block keeps every stored maximum and the caps that they set. -/
theorem storedMaxima_slashed (started : OperationsInput config checks engine state block input)
    -- The proposer slashings of the block run from that state and reach `proposed`.
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    -- The attester slashings then run and reach `first`.
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first)
    -- From Izar, each stored maximum before the block is at most the Izar cap of the preset.
    (bounded : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- From Izar, each effective balance before the block is at most its stored maximum.
    (within : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.effectiveBalance ≤ v.maxEffectiveBalance) :
    -- From Izar, each stored maximum after the slashings is at most the Izar cap of the preset.
    (.izar ≤ fork → ∀ v ∈ first.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) ∧
      -- From Izar, each effective balance after the slashings is at most its stored maximum.
      (.izar ≤ fork → ∀ v ∈ first.validators.data, v.effectiveBalance ≤ v.maxEffectiveBalance) := by
  have kept : Keeps state first :=
    (started.step_of Keeps Keeps.refl Keeps.trans
      (fun _ paid => keeps_processParentExecutionPayload paid) keeps_processBlockHeader
      (fun _ executed => keeps_processBlockExecution executed) keeps_processRandao
      (fun _ voted => by
        rw [← (processEth1Data_eq voted).2.2]
        exact Keeps.of_data)).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processProposerSlashing ok) proposedOk).trans <|
      Keeps.foldlM (fun _ _ _ ok => keeps_processAttesterSlashing ok) slashedOk
  exact ⟨fun izar => kept.bounded (bounded izar), kept.within within⟩

/-- **Up to its attestations, a block keeps each effective balance within its validator's cap.**

Before Izar a request can only raise that cap, and from Izar it is the stored maximum. -/
theorem effectiveBalance_capped_slashed (caps : CapOrder preset)
    -- The block starts its operations at `input`, after the steps before them.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings of the block run from that state and reach `proposed`.
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    -- The attester slashings then run and reach `first`.
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first)
    -- Before the block, each effective balance is within the bound of its validator.
    (capped : EffectiveBalancesCapped state)
    -- From Izar, each stored maximum before the block is at most the Izar cap of the preset.
    (bounded : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- From Izar, each effective balance before the block is at most its stored maximum.
    (within : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.effectiveBalance ≤ v.maxEffectiveBalance) :
    -- After the slashings, each effective balance is at most its validator's cap at the fork.
    ∀ v ∈ first.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork v := by
  by_cases izar : .izar ≤ fork
  · have kept := (storedMaxima_slashed started proposedOk slashedOk bounded within).2
    intro v member
    simp only [maxEffectiveBalanceAtFork, izar, ↓reduceIte]
    exact kept izar v member
  have early := Nat.lt_of_not_le izar
  let Capped (s t : BeaconState preset fork) : Prop :=
    EffectiveBalancesCapped s → EffectiveBalancesCapped t
  have step : ∀ {s t : BeaconState preset fork}, Internal.CapStep config s t → Capped s t :=
    fun step => step.capped fun late => absurd late izar
  have same : ∀ {s t : BeaconState preset fork}, t.validators.data = s.validators.data →
      Capped s t := fun same capped v member => capped v (same ▸ member)
  have trans : ∀ {s t u : BeaconState preset fork}, Capped s t → Capped t u → Capped s u :=
    fun one two => two ∘ one
  have head : Capped state input := started.step_of Capped (fun _ => id) trans
    (fun _ paid => processParentExecutionPayload_step_of Capped (fun _ => id) trans
      (fun _ validators => same (congrArg (·.data) validators))
      (fun ok => step (Internal.CapStep.withdrawalRequest ok).1)
      (fun ok => step (Internal.CapStep.consolidationRequest caps ok).1) paid)
    (fun headed => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      exact id)
    (fun _ executed => same (congrArg (·.data) (processBlockExecution_validators executed)))
    (fun revealed => by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      exact id)
    (fun _ voted => by
      rw [← (processEth1Data_eq voted).2.2]
      exact id)
  have last := foldlM_ok_rel Capped (fun _ => id) trans
    (fun _ _ _ ok => step (Internal.CapStep.attesterSlashing ok).1) slashedOk <|
      foldlM_ok_rel Capped (fun _ => id) trans
        (fun _ _ _ ok => step (Internal.CapStep.proposerSlashing ok).1) proposedOk (head capped)
  exact fun v member => capBoundAt_of_lt_izar early v ▸ last v member

/-- A slashing puts no weight on a pending payment. -/
private theorem weight_slashValidator_le {state after : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork)
    {index : ValidatorIndex} (computed : slashValidator config state index = .ok after)
    (position : Nat) : (paymentAt after gloas position).weight.toNat ≤
      (paymentAt state gloas position).weight.toNat := by
  rcases paymentAt_slashValidator (gloas := gloas) computed position with same | empty
  · exact Nat.le_of_eq (by rw [same])
  · rw [empty]
    exact Nat.zero_le _

/-- **Up to its attestations, a block keeps the room of each pending payment.**

No payment gains weight, and the flags and the effective balances stay. -/
theorem paymentRoom_slashed (room : PaymentRoom state)
    (started : OperationsInput config checks engine state block input)
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first) : PaymentRoom first := by
  intro gloas
  let Falls (s t : BeaconState preset fork) : Prop := ∀ position,
    (paymentAt t gloas position).weight.toNat ≤
      (paymentAt s gloas position).weight.toNat
  have refl : ∀ s, Falls s s := fun _ _ => Nat.le_refl _
  have trans : ∀ {s t u}, Falls s t → Falls t u → Falls s u :=
    fun one two position => (two position).trans (one position)
  have same : ∀ {s t : BeaconState preset fork},
      t.builderPendingPayments = s.builderPendingPayments → Falls s t :=
    fun kept position => Nat.le_of_eq (by simp only [paymentAt, kept])
  have headFalls : Falls state input := started.step_of Falls refl trans
    (fun _ paid position => by
      rcases paymentAt_processParentExecutionPayload paid position with same | empty
      · exact Nat.le_of_eq (by rw [same])
      · rw [empty]
        exact Nat.zero_le _)
    (fun headed => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      exact refl _)
    (fun _ executed => by
      simp only [processBlockExecution, gloas, ↓reduceDIte] at executed
      obtain ⟨withdrawn, withdrawnOk, biddedOk⟩ := bind_ok_iff.mp executed
      refine trans (same (processWithdrawals_payments gloas withdrawnOk)) fun position => ?_
      rcases paymentAt_processExecutionPayloadBid biddedOk position with same | ⟨-, zero⟩
      · exact Nat.le_of_eq (by rw [same])
      · rw [zero]
        exact Nat.zero_le _)
    (fun revealed => by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      exact refl _)
    (fun _ voted => by
      rw [← (processEth1Data_eq voted).2.2]
      exact same rfl)
  have proposedFalls : Falls input proposed := foldlM_ok_rel Falls refl trans (fun _ _ _ ok =>
    weight_slashValidator_le gloas (slashValidator_of_processProposerSlashing ok)) proposedOk
  have firstFalls : Falls proposed first := foldlM_ok_rel Falls refl trans (fun s _ t ok =>
    foldlM_ok_rel (fun a b : BeaconState preset fork × Bool => Falls a.1 b.1) (fun _ => refl _)
      (fun one two => trans one two) (fun _ _ _ ok => by
        obtain ⟨_, ⟨-, slashed, -⟩ | ⟨-, same, -⟩⟩ := slashIfSlashable_cases ok
        · exact weight_slashValidator_le gloas slashed
        · rw [same]
          exact refl _) (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) slashedOk
  obtain ⟨steady, flags, -⟩ := attestationsStart_same started proposedOk slashedOk
  -- The unflagged balances read the flags and the effective balances, which the steps keep.
  have unflagged : ∀ participation, unflaggedBalance first participation =
      unflaggedBalance state participation := fun participation => by
    unfold unflaggedBalance
    rw [steady.2]
    refine congrArg List.sum (List.map_congr_left fun position member => ?_)
    have kept := steady.1 position (List.mem_range.mp member)
    simp only [effectiveAt] at kept
    rw [kept]
  intro position inside
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  have recent : ∀ current, recentParticipation first altair current =
      recentParticipation state altair current := fun current => by
    cases current <;> simp only [recentParticipation, flags.1, flags.2]
  have falls := firstFalls position |>.trans (proposedFalls position) |>.trans (headFalls position)
  rw [paymentAt_of_lt inside, paymentAt_of_lt inside] at falls
  rw [unflagged, recent]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right falls _) (room gloas position inside)

end EthLib.Consensus
