module

public import EthLib.Consensus.Proofs.DirectSafety.Identity
public import EthLib.Consensus.Proofs.DirectSafety.Hashes
public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq
public import EthLib.Consensus.Proofs.Transition.FfgSlackChain

/-!
# Keys of the votes of runs that reach Izar

The upgrade to Izar rewrites the key of every validator.

So a key names one validator only on one side of the upgrade.

From some epoch on, the steps of a run may all be on the side of Izar of its last state.

Then each vote for a target from that epoch on is read under the key of the last state.

Along a run from genesis the keys stay distinct, unless two keys derive one legacy key.

This mirrors `DirectSafety/Settled.lean` of upstream EthLib `pq`.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The slot and the fork along a run -/

/-- A run that does not move the slot on stays in one fork.

Each slot step moves the slot on by one, and a block keeps the slot and the fork. -/
theorem _root_.EthLib.Consensus.Run.fork_eq_of_slot_le {u x : ForkedBeaconState preset}
    (run : Run config checks u x) (late : x.state.slot.toNat ≤ u.state.slot.toNat) :
    u.fork = x.fork := by
  induction run with
  | nil => rfl
  | @snoc middle last pre step ih =>
    have before := pre.slot_le
    cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      have next := advanceSlot_slot advancedOk
      have kept := congrArg UInt64.toNat (processUpgrades_slot upgraded)
      dsimp only at kept
      omega
    | block engine signed due ok =>
      have blockOk := applySignedBlock_steps ok
      obtain ⟨blockRun, rfl⟩ := blockOk
      have same := congrArg UInt64.toNat (frame_processBlock blockRun.processedOk).slot
      simp only [ApplySignedBlockRun.result] at late
      exact ih (by dsimp only at same late ⊢; omega)

/-- A vote that a step casts targets an epoch no later than the epoch of the state before it.

The block checks that the target is its current or its previous epoch.

It needs more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem _root_.EthLib.Consensus.Step.vote_epoch_le {u w : ForkedBeaconState preset}
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {step : Step config checks u w} {vote : ValidatorIndex × AttestationData}
    (cast : vote ∈ step.votes) :
    vote.2.target.epoch.toNat ≤ (getCurrentEpoch u.state).toNat := by
  cases step with
  | slot ok => exact False.elim cast
  | block engine signed due applied =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
    obtain ⟨attestation, included, dataEq, -⟩ := cast
    obtain ⟨-, -, -, -, -, -, -, epoch, -⟩ :=
      processBlock_attestation_checked lookahead blockRun.processedOk included
    rw [dataEq]
    rcases epoch with previousEq | currentEq
    · simp only [previousEq, getPreviousEpoch_toNat]
      omega
    · rw [currentEq]

/-! ## Runs whose steps settle on one side of the key rewrite -/

/-- From the first slot of `epoch` on, each step of the run is on the side of Izar of its end.

The upgrade to Izar rewrites the keys, so a step on the other side reads other keys.

A run that ends before Izar meets it at every epoch.

So does a run whose upgrade to Izar comes before that slot. -/
def PqSettledFrom {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (epoch : Nat) : Prop :=
  ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), run.Contains step →
    epoch * preset.SLOTS_PER_EPOCH.toNat ≤ u.state.slot.toNat → IzarUncrossed u.fork a.fork

/-- A run that ends before Izar is settled from every epoch. -/
theorem PqSettledFrom.of_lt_izar {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (early : a.fork < .izar) (epoch : Nat) : PqSettledFrom run epoch :=
  fun _ _ _ => .inl early

/-- A run settled from an epoch is settled from each later epoch. -/
theorem PqSettledFrom.mono {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {epoch later : Nat} (settled : PqSettledFrom run epoch) (le : epoch ≤ later) :
    PqSettledFrom run later :=
  fun step member late => settled step member (Nat.le_trans (Nat.mul_le_mul_right _ le) late)

/-- A step of a settled run that casts a vote from the settled epoch is on the Izar side of the end.

It needs more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem PqSettledFrom.uncrossed_of_vote {g a u w : ForkedBeaconState preset}
    {run : Run config checks g a}
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {epoch : Nat} (settled : PqSettledFrom run epoch) {step : Step config checks u w}
    (member : run.Contains step) {vote : ValidatorIndex × AttestationData}
    (cast : vote ∈ step.votes) (late : epoch ≤ vote.2.target.epoch.toNat) :
    IzarUncrossed u.fork a.fork := by
  apply settled step member
  -- The step runs in an epoch no earlier than the target, so from its first slot on.
  have bound := Step.vote_epoch_le lookahead cast
  rw [getCurrentEpoch_toNat] at bound
  rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
  · simp [zero]
  · exact (Nat.le_div_iff_mul_le positive).mp (Nat.le_trans late bound)

/-- A shared prefix and a tail that does not cross into Izar settle from an epoch after the prefix.

The end of the prefix must be no later than the first slot of that epoch.

A step of the prefix from that slot on runs at the slot of its end, so in its fork. -/
theorem PqSettledFrom.of_append {g x a : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x a)
    (within : IzarUncrossed x.fork a.fork) {epoch : Nat}
    (starts : x.state.slot.toNat ≤ epoch * preset.SLOTS_PER_EPOCH.toNat) :
    PqSettledFrom (shared.append tail) epoch := by
  intro u w step member late
  rcases within with early | upgraded
  · exact .inl early
  rcases (shared.contains_append tail step).mp member with inShared | inTail
  · -- The step starts no earlier than the end of the prefix, so at its slot and in its fork.
    obtain ⟨-, post, -⟩ := shared.contains_split step inShared
    have same := ((Run.nil.snoc step).append post).fork_eq_of_slot_le (by omega)
    exact .inr (same ▸ upgraded)
  · obtain ⟨pre, -, -⟩ := tail.contains_split step inTail
    exact .inr (Nat.le_trans upgraded (fork_le_of_chainSteps pre.chainSteps))

/-- A vote of a settled run is accepted under the key that the last state has at its index.

Its target must be from the epoch on which the run is settled.

It needs more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.

The members of the attesting sets of the run's start must be in its registry. -/
theorem settled_vote_key {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (start : AttestingSetsInRange g.state)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {epoch : Nat} (settled : PqSettledFrom run epoch)
    (i : ValidatorIndex) (data : AttestationData)
    (v : Validator) (found : a.state.validators.data[i.toNat]? = some v)
    (voted : (i, data) ∈ run.votes) (late : epoch ≤ data.target.epoch.toNat) :
    run.Accepted v.pubkey data :=
  vote_key_of_uncrossed run start i data v found voted fun _ member cast =>
    settled.uncrossed_of_vote lookahead member cast late

/-! ## The PQ upgrade in the shared prefix -/

/-- The PQ upgrade lies in the shared prefix: its last common state is at PQ or later.

The upgrade writes the XMSS key of each validator from the registrations of its own pre-state.

If the branches split before PQ, each writes these keys from its own registrations.

One index can then hold a different XMSS key on each branch, so its identity depends on the branch.

This is a hypothesis about the two branches, not a fact that is proved.

It is the one place that states it.

Every headline that covers runs reaching PQ takes it through this definition. -/
def PqInSharedPrefix (x : ForkedBeaconState preset) : Prop :=
  .pq ≤ x.fork

/-- With the PQ upgrade in the shared prefix, every step of a tail starts at PQ or later. -/
theorem PqInSharedPrefix.le_fork {x a u v : ForkedBeaconState preset}
    (upgraded : PqInSharedPrefix x) (tail : Run config checks x a)
    {step : Step config checks u v} (member : tail.Contains step) : .pq ≤ u.fork := by
  obtain ⟨pre, -, -⟩ := tail.contains_split step member
  exact Nat.le_trans upgraded (fork_le_of_chainSteps pre.chainSteps)

/-- A tail that reaches PQ only with the PQ upgrade in the shared prefix does not cross into PQ. -/
theorem PqInSharedPrefix.pqUncrossed {x a : ForkedBeaconState preset}
    (upgraded : .pq ≤ a.fork → PqInSharedPrefix x) : PqUncrossed x.fork a.fork :=
  (Classical.em (a.fork < .pq)).imp id fun late => upgraded (Nat.le_of_not_lt late)

/-- When a tail that reaches Izar has PQ in the shared prefix, the tail does not cross into Izar.

Izar votes carry no signature and the Izar upgrade rewrites the keys.

So a tail must stay before Izar or start at PQ. -/
theorem PqInSharedPrefix.izarUncrossed {x a : ForkedBeaconState preset}
    (upgraded : .izar ≤ a.fork → PqInSharedPrefix x) : IzarUncrossed x.fork a.fork :=
  (Classical.em (a.fork < .izar)).imp id fun late =>
    Nat.le_trans (by decide) (upgraded (Nat.le_of_not_lt late))

/-- Two runs that end before Izar meet the hypothesis on the Izar upgrade. -/
theorem pqInSharedPrefix_of_lt_izar {x a b : ForkedBeaconState preset} (beforeA : a.fork < .izar)
    (beforeB : b.fork < .izar) : .izar ≤ a.fork ∨ .izar ≤ b.fork → PqInSharedPrefix x := by
  rintro (later | later)
  · exact absurd later (Nat.not_le.mpr beforeA)
  · exact absurd later (Nat.not_le.mpr beforeB)

/-- Two runs that end before PQ meet the hypothesis on the PQ upgrade, since neither reaches PQ. -/
theorem pqInSharedPrefix_of_lt_pq {x a b : ForkedBeaconState preset} (beforeA : a.fork < .pq)
    (beforeB : b.fork < .pq) : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x := by
  rintro (later | later)
  · exact absurd later (Nat.not_le.mpr beforeA)
  · exact absurd later (Nat.not_le.mpr beforeB)

/-! ## The legacy keys of a run -/

/-- A run that starts at Izar derives no legacy key. -/
theorem _root_.EthLib.Consensus.Run.legacyKeys_eq_nil_of_izar_le
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (late : .izar ≤ first.fork) : run.legacyKeys = [] := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    have middle : ¬ _ < Fork.izar := Nat.not_lt_of_le
      (Nat.le_trans late (fork_le_of_chainSteps pre.chainSteps))
    cases step <;> simp [Run.legacyKeys, Step.legacyKeys, ih, middle]

/-- A run that does not cross into Izar derives no legacy key. -/
theorem _root_.EthLib.Consensus.Run.legacyKeys_eq_nil_of_uncrossed
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (within : IzarUncrossed first.fork last.fork) : run.legacyKeys = [] :=
  within.elim run.legacyKeys_eq_nil run.legacyKeys_eq_nil_of_izar_le

/-- A tail that does not cross into Izar adds no legacy key to the shared prefix. -/
theorem _root_.EthLib.Consensus.NoLegacyKeyCollision.append {g x a : ForkedBeaconState preset}
    {shared : Run config checks g x} (tail : Run config checks x a)
    (keys : NoLegacyKeyCollision shared) (within : IzarUncrossed x.fork a.fork) :
    NoLegacyKeyCollision (shared.append tail) := by
  unfold NoLegacyKeyCollision
  rw [Run.legacyKeys_append, tail.legacyKeys_eq_nil_of_uncrossed within, List.append_nil]
  exact keys

end EthLib.Consensus.DirectSafety
