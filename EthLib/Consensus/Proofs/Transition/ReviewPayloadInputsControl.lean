module

public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.BuilderDebt

/-!
# Review controls for the sync clause of `processBlock_gloas_ok`

Scratch controls for the review of `work/pq-payload-inputs` at `68f4a7181`.
Not for merging.
-/

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-! ## Control 1: the old clause no longer elaborates

Its fork argument proves only `.altair ≤ fork`, but both `processSyncAggregate` and the
`syncAggregate` field now require `.altair ≤ fork ∧ fork < .pq`. -/

/--
error: Application type mismatch: The argument
  altair
has type
  Fork.altair ≤ fork
but is expected to have type
  Fork.altair ≤ fork ∧ fork < Fork.pq
in the application
  processSyncAggregate config checks operated altair
---
error: Application type mismatch: The argument
  altair
has type
  Fork.altair ≤ fork
but is expected to have type
  Fork.altair ≤ fork ∧ fork < Fork.pq
in the application
  block.body.syncAggregate altair
-/
#guard_msgs (error) in
example (gloas : .glamsterdam ≤ fork) (block : BeaconBlock preset fork)
    (operated : BeaconState preset fork) : Prop :=
  -- The old argument, named so that the error is the guard and not elaboration order.
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  processSyncAggregate config checks operated altair
    (block.body.syncAggregate altair) = .ok after

/-! ## Control 2: a clause that requires the sync step refutes every successful PQ block

Any well-typed form that asserts a sync step needs a proof of `fork < .pq`, which a PQ fork
cannot supply. So without the `else pure operated` branch the theorem would claim that no PQ
block succeeds. -/

example {block : BeaconBlock preset fork} {operated : BeaconState preset fork}
    (pq : .pq ≤ fork)
    (strong : ∃ during : .altair ≤ fork ∧ fork < .pq,
      processSyncAggregate config checks operated during (block.body.syncAggregate during) =
        .ok after) : False := by
  obtain ⟨⟨-, before⟩, -⟩ := strong
  exact absurd (Nat.lt_of_lt_of_le before pq) (Nat.lt_irrefl _)

/-! ## Control 3: the new clause on both sides of the Heze/PQ boundary

At Heze it is exactly the sync step; at PQ it is exactly `operated = after`. -/

example {block : BeaconBlock preset .hegota} {operated after : BeaconState preset .hegota} :
    ((if during : .altair ≤ (.hegota : Fork) ∧ (.hegota : Fork) < .pq then
        processSyncAggregate config checks operated during (block.body.syncAggregate during)
       else pure operated) = .ok after) ↔
      processSyncAggregate config checks operated ⟨by decide, by decide⟩
        (block.body.syncAggregate ⟨by decide, by decide⟩) = .ok after := by
  split
  · rfl
  · exact absurd (⟨by decide, by decide⟩ : .altair ≤ (.hegota : Fork) ∧ (.hegota : Fork) < .pq) ‹_›

example {block : BeaconBlock preset .pq} {operated after : BeaconState preset .pq} :
    ((if during : .altair ≤ (.pq : Fork) ∧ (.pq : Fork) < .pq then
        processSyncAggregate config checks operated during (block.body.syncAggregate during)
       else pure operated) = .ok after) ↔ operated = after := by
  split
  · exact absurd ‹_› (by decide)
  · exact ⟨fun h => by cases h; rfl, fun h => h ▸ rfl⟩

/-! ## Control 4: the clause is exactly what production gives

`processBlock_gloas_ok` reproduces the last conjunct of `processBlock_operationsInput`, which
unfolds `processBlockAltair`. -/

example (gloas : .glamsterdam ≤ fork) {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ∃ operated, (if during : .altair ≤ fork ∧ fork < .pq then
        processSyncAggregate config checks operated during (block.body.syncAggregate during)
       else pure operated) = .ok after := by
  obtain ⟨-, -, -, -, -, -, operated, -, -, -, -, -, -, -, -, -, synced⟩ :=
    processBlock_gloas_ok gloas computed
  exact ⟨operated, synced⟩

/-! ## Control 5: the caller in `BuilderDebtBlock` can still read the new clause

`processBlock_gloas_steps` (`BuilderDebtBlock.lean:153`) needs a builder frame (:166) and the
registry growth of a block frame (:172) from the steps after the operations. Both follow from
the new clause: a sync lemma before PQ and reflexivity at PQ. -/

example {block : BeaconBlock preset fork} {operated : BeaconState preset fork}
    (synced : (if during : .altair ≤ fork ∧ fork < .pq then
        processSyncAggregate config checks operated during (block.body.syncAggregate during)
       else pure operated) = .ok after) :
    operated.validators.data.size ≤ after.validators.data.size := by
  split at synced
  · exact (frame_processSyncAggregate synced).registryGrows
  · cases synced; exact (BlockFrame.refl _).registryGrows

-- The builder frame of a sync step is the private lemma of `BuilderDebtBlock`, retyped to
-- `during`; this control takes it as a hypothesis, since `BuilderDebtSlots` does not build.
example {block : BeaconBlock preset fork} {operated : BeaconState preset fork}
    (builderFrame_sync : ∀ {s t : BeaconState preset fork} {during : .altair ≤ fork ∧ fork < .pq}
      {aggregate : SyncAggregate preset},
      processSyncAggregate config checks s during aggregate = .ok t → BuilderFrame s t)
    (synced : (if during : .altair ≤ fork ∧ fork < .pq then
        processSyncAggregate config checks operated during (block.body.syncAggregate during)
       else pure operated) = .ok after) :
    BuilderFrame operated after := by
  split at synced
  · exact builderFrame_sync synced
  · cases synced; exact BuilderFrame.refl _

end EthLib.Consensus
