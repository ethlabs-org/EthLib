module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori
public import EthLib.Consensus.Proofs.DirectSafety.FfgSlashedNames
public import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Contracts.Cohorts
import EthLib.Consensus.Proofs.DirectSafety.AprioriFork
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.ValidatorCaps

/-!
# Proofs: how far the stake of honest validators moves in a window of epochs

Between two states, rewards, penalties, deposits and withdrawals move effective balances.

Honest validators with two thirds of the active stake and a margin keep two thirds in the window.

From Altair to Izar, two thirds remain if the honest stake covers twice the newly slashed stake.

From Gloas the margin takes the churns of Gloas.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models DirectSafety DirectSafety.Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The active stake that the slashed validators of a state may add later, beyond their stake now.

A slashed validator active at the state counts its cap there, less its effective balance.

A slashed validator not active there counts its whole cap. -/
def slashedHeadroom (x : ForkedBeaconState preset) : ℕ :=
  ∑ i ∈ Finset.range x.state.validators.data.size,
    ((x.state.validators.data[i]?).map fun v =>
      if v.slashed then
        (maxEffectiveBalanceAtFork preset x.fork v).toNat -
          (if isActiveValidator v (getCurrentEpoch x.state) then v.effectiveBalance.toNat else 0)
      else 0).getD 0

/-- The stake margin of a window up to epoch `high + 1`, read at its first state.

The drift leaves out the slashed validators, so the margin also charges their room below their caps.

It is twice the a priori drift and twice the room of the slashed validators below their caps. -/
noncomputable def stakeMargin (config : Config) (x : ForkedBeaconState preset) (high : ℕ) : ℕ :=
  2 * drift (config := config) x high + 2 * slashedHeadroom x

/-- The stake margin of a window up to epoch `high + 1`, with the Gloas flag.

It is twice the a priori drift with the flag and twice the room of the slashed validators. -/
noncomputable def stakeMarginWith (config : Config) (gloas : Bool) (x : ForkedBeaconState preset)
    (high : ℕ) : ℕ :=
  2 * driftWith (config := config) gloas x high + 2 * slashedHeadroom x

/-- The stake margin of a window up to epoch `high + 1`, at every fork.

The window sets the Gloas flag itself. -/
noncomputable def forkStakeMargin (config : Config) (x : ForkedBeaconState preset) (high : ℕ) :
    ℕ :=
  stakeMarginWith config (reachesGloas config x high) x high

/-- The stake margin without Gloas is the flagged margin with the flag unset. -/
theorem stakeMargin_eq_stakeMarginWith_false (x : ForkedBeaconState preset) (high : ℕ) :
    stakeMargin config x high = stakeMarginWith config false x high := rfl

/-- Along a run that does not cross into Izar, a registry position keeps its key. -/
private theorem pubkey_eq_of_run {x w : ForkedBeaconState preset}
    (tail : Run config checks x w) (within : IzarUncrossed x.fork w.fork) {i : Nat}
    {vx vw : Validator}
    (fx : x.state.validators.data[i]? = some vx) (fw : w.state.validators.data[i]? = some vw) :
    vx.pubkey = vw.pubkey := by
  obtain ⟨current, read, key⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps within).1 fx
  rw [fw] at read
  cases read
  exact key.symm

/-- An active index names a validator of the registry. -/
private theorem found_of_active {s : ForkedBeaconState preset} {i : ValidatorIndex}
    (inRange : AttestingSetsInRange s.state)
    (member : i ∈ getActiveValidatorIndices s.state (getCurrentEpoch s.state)) :
    ∃ v, s.state.validators.data[i.toNat]? = some v :=
  ⟨_, Array.getElem?_eq_getElem (lt_size_of_mem_getActiveValidatorIndices inRange member)⟩

/-- A current FFG voter is a validator of the registry.

Before PQ it is active; at PQ it is a core member, so a member of the attesting set. -/
private theorem found_of_voter {s : ForkedBeaconState preset} {i : ValidatorIndex}
    (inRange : AttestingSetsInRange s.state)
    (member : i ∈ justificationVoters s.state (getCurrentEpoch s.state)) :
    ∃ v, s.state.validators.data[i.toNat]? = some v := by
  unfold justificationVoters at member
  split at member
  · rename_i pq
    split at member
    · rename_i attesters read
      have core : i ∈ attesters.members := by
        simpa [AttestingSet.members_eq_mergeSort, List.mem_mergeSort] using
          (Or.inl member : i ∈ attesters.core.data.toList ∨ i ∈ attesters.orbit.data.toList)
      exact ⟨_, Array.getElem?_eq_getElem (inRange pq _ attesters read i core)⟩
    · simp at member
  · exact found_of_active inRange member

/-- The key of a validator at a listed index is among the keys at those indices. -/
private theorem mem_keysAt {fork : Fork} {s : BeaconState preset fork}
    {indices : List ValidatorIndex} {i : ValidatorIndex} (member : i ∈ indices) {v : Validator}
    (found : s.validators.data[i.toNat]? = some v) : v.pubkey ∈ keysAt s indices := by
  simp only [keysAt, List.mem_toFinset, List.mem_filterMap]
  exact ⟨i, member, by simp [found]⟩

/-- A validator slashed at `x` stays within its cap at `x`, when a slashing assigns an exit. -/
private theorem slashed_effective_le_cap {g x w : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `w`.
    (shared : Run config checks g x) (tail : Run config checks x w)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The state `w` is before Izar.
    (wEarly : w.fork < .izar)
    -- The branch does not cross Electra: `x` is from Electra on, or `w` is before Electra.
    (regime : .pectra ≤ x.fork ∨ w.fork < .pectra)
    -- The delay before a withdrawal is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {i : Nat} {vx vw : Validator}
    -- The validator at position `i` is `vx` at `x`.
    (fx : x.state.validators.data[i]? = some vx)
    -- The validator at position `i` is `vw` at `w`.
    (fw : w.state.validators.data[i]? = some vw)
    -- The validator is slashed at `x`.
    (slashed : vx.slashed = true) :
    -- Its effective balance at `w` is at most its cap at `x`.
    vw.effectiveBalance.toNat ≤ (maxEffectiveBalanceAtFork preset x.fork vx).toNat := by
  -- The slashing assigned an exit, so the credentials of the validator stay as they were.
  have assigned := run_slashed_exit_assigned shared genesis caps
    delay i vx fx slashed
  have xEarly : x.fork < .izar :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) wEarly
  obtain ⟨u, read, credentials⟩ := tail.compounding_of_exit_assigned caps
    (fun _ late => absurd late (Nat.not_le_of_lt wEarly)) i vx fx assigned
  rw [fw] at read
  cases read
  have wNotIzar : ¬ Fork.izar ≤ w.fork := Nat.not_le_of_gt wEarly
  have xNotIzar : ¬ Fork.izar ≤ x.fork := Nat.not_le_of_gt xEarly
  have cap := (shared.append tail).effectiveBalance_capped_of_lt_pq genesis caps wEarly vw
      (Array.mem_of_getElem? fw)
  -- The cap at `w` is at most the cap at `x`, on either side of Electra.
  have kept : maxEffectiveBalanceAtFork preset w.fork vw ≤
      maxEffectiveBalanceAtFork preset x.fork vx := by
    rcases regime with electra | before
    · have later : Fork.pectra ≤ w.fork :=
        Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)
      simp only [maxEffectiveBalanceAtFork,
        wNotIzar, xNotIzar, later, electra, ↓reduceIte, getMaxEffectiveBalance]
      by_cases compound : hasCompoundingWithdrawalCredential vw = true
      · simp only [compound, credentials compound, ↓reduceIte]
        exact UInt64.le_refl _
      · simp only [compound, Bool.false_eq_true, ↓reduceIte]
        split
        · exact caps.compounding
        · exact UInt64.le_refl _
    · have xBefore := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) before
      have wNot : ¬ Fork.pectra ≤ w.fork := Nat.not_le_of_gt before
      have xNot : ¬ Fork.pectra ≤ x.fork := Nat.not_le_of_gt xBefore
      simp only [maxEffectiveBalanceAtFork,
        wNotIzar, xNotIzar, wNot, xNot, ↓reduceIte]
      exact UInt64.le_refl _
  exact (UInt64.le_iff_toNat_le.mp cap).trans (UInt64.le_iff_toNat_le.mp kept)

/-- The caps of the slashed entries are their active stake and their room.

The state is before PQ, because from PQ an active reserve validator does not attest. -/
private theorem slashedCaps_le {x : ForkedBeaconState preset}
    -- The state is before PQ.
    (before : x.fork < .pq)
    -- Each position of the registry fits a 64-bit validator index.
    (indexable : x.state.RegistryIndexable) :
    -- The sum, over the registry, of the cap of each slashed validator is bounded.
    ∑ n ∈ Finset.range x.state.validators.data.size,
      ((x.state.validators.data[n]?).map fun v =>
        if v.slashed then (maxEffectiveBalanceAtFork preset x.fork v).toNat else 0).getD 0 ≤
    -- The bound is the stake of the active slashed ones, plus the room of every slashed one.
    ∑ i ∈ (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset with
        (x.state.validators.data[i.toNat]?).map (·.slashed) = some true,
      balanceAt x.state i.toNat + slashedHeadroom x := by
  classical
  -- The part of each cap that the entry holds while active and slashed.
  let held : ℕ → ℕ := fun n => ((x.state.validators.data[n]?).map fun v =>
    if v.slashed then
      (if isActiveValidator v (getCurrentEpoch x.state) then v.effectiveBalance.toNat else 0)
    else 0).getD 0
  calc _ ≤ ∑ n ∈ Finset.range x.state.validators.data.size, (held n +
        ((x.state.validators.data[n]?).map fun v =>
          if v.slashed then
            (maxEffectiveBalanceAtFork preset x.fork v).toNat -
              (if isActiveValidator v (getCurrentEpoch x.state) then v.effectiveBalance.toNat
                else 0)
          else 0).getD 0) := by
        refine Finset.sum_le_sum fun n _ => ?_
        simp only [held]
        cases x.state.validators.data[n]? with
        | none => simp
        | some v =>
          simp only [Option.map_some, Option.getD_some]
          split
          · exact le_add_tsub
          · simp
    _ = _ + slashedHeadroom x := Finset.sum_add_distrib
    _ ≤ _ := by
      refine Nat.add_le_add_right ?_ _
      -- Only a slashed active entry holds anything, and it is a slashed active index.
      refine (Finset.sum_le_sum_of_ne_zero (t := (
        (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset.filter
          (fun i => (x.state.validators.data[i.toNat]?).map (·.slashed) = some true)).image
            UInt64.toNat) fun n inside nonzero => ?_).trans (le_of_eq ?_)
      · have small := Finset.mem_range.mp inside
        obtain ⟨v, found⟩ : ∃ v, x.state.validators.data[n]? = some v :=
          ⟨_, Array.getElem?_eq_getElem small⟩
        simp only [held, found, Option.map_some, Option.getD_some] at nonzero
        have flag : v.slashed = true := by
          by_contra clean
          simp [clean] at nonzero
        have active : isActiveValidator v (getCurrentEpoch x.state) = true := by
          by_contra idle
          simp [flag, idle] at nonzero
        have fits : n < UInt64.size := Nat.lt_of_lt_of_le small indexable
        have back := UInt64.toNat_ofNat_of_lt' fits
        refine Finset.mem_image.mpr ⟨UInt64.ofNat n, Finset.mem_filter.mpr ⟨?_, ?_⟩, back⟩
        · exact List.mem_toFinset.mpr ((mem_getActiveValidatorIndices_of_indexable indexable
            (.of_lt before _)).mpr
            ⟨v, by rw [back]; exact found, by simpa [before] using active⟩)
        · simp [back, found, flag]
      · rw [Finset.sum_image fun i _ j _ same => UInt64.toNat_inj.mp same]
        refine Finset.sum_congr rfl fun i member => ?_
        obtain ⟨active, flag⟩ := Finset.mem_filter.mp member
        obtain ⟨v, found, live⟩ :=
          (mem_getActiveValidatorIndices_of_indexable indexable (.of_lt before _)).mp
            (List.mem_toFinset.mp active)
        have marked : v.slashed = true := by simpa [found] using flag
        have live := isActiveValidator_of_isAttestingAtFork
          (AttestingSetsWellFormed.of_lt before _).active found live
        simp [held, balanceAt, found, marked, live]

/-- The unslashed active indices weigh at most the recent keys of the state. -/
private theorem unslashed_le_recentKeys {g w : ForkedBeaconState preset}
    (run : Run config checks g w) (genesis : Genesis (config := config) (checks := checks) g)
    (before : w.fork < .izar) :
    ∑ i ∈ (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset with
        ¬ (w.state.validators.data[i.toNat]?).map (·.slashed) = some true,
      balanceAt w.state i.toNat ≤ stake (effectiveWeight w.state) (recentKeys w.state) := by
  classical
  have dw := run.pubkeysDistinct genesis before
  have inRange := run.attestingSetsInRange (.of_lt (by rw [genesis.phase0]; decide) _)
  -- Each unslashed active index is charged to its key, which is recent.
  let key : ValidatorIndex → Cryptography.Bls.BLSPubkey := fun i =>
    ((w.state.validators.data[i.toNat]?).map (·.pubkey)).getD default
  have facts : ∀ i ∈ (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset.filter
      (fun i => ¬ (w.state.validators.data[i.toNat]?).map (·.slashed) = some true),
      ∃ v, w.state.validators.data[i.toNat]? = some v ∧ v.slashed = false ∧
        i ∈ getActiveValidatorIndices w.state (getCurrentEpoch w.state) := by
    intro i member
    obtain ⟨active, flag⟩ := Finset.mem_filter.mp member
    have active := List.mem_toFinset.mp active
    obtain ⟨v, found⟩ := found_of_active inRange active
    exact ⟨v, found, by simpa [found] using flag, active⟩
  refine Finset.sum_le_sum_of_injOn key ?_ ?_ ?_ (fun _ _ _ => Nat.zero_le _)
  · intro i member j other same
    obtain ⟨vi, fi, _⟩ := facts i member
    obtain ⟨vj, fj, _⟩ := facts j other
    simp only [key, fi, fj, Option.map_some, Option.getD_some] at same
    exact UInt64.toNat_inj.mp (dw.index_eq fi fj same)
  · intro k image
    obtain ⟨i, member, rfl⟩ := Finset.mem_image.mp image
    obtain ⟨v, found, flag, active⟩ := facts i member
    have keyEq : key i = v.pubkey := by simp [key, found]
    rw [keyEq]
    unfold recentKeys activeKeys
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_union_left _ (mem_keysAt active found),
      not_slashedAt dw (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found)) flag⟩
  · intro i member
    obtain ⟨v, found, _⟩ := facts i member
    have keyEq : key i = v.pubkey := by simp [key, found]
    rw [keyEq,
      effectiveWeight_of_member dw (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found))]
    simp [balanceAt, found]

/-- The unslashed keys of a state weigh at most its unslashed active indices. -/
private theorem unslashedKeys_le {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (before : x.fork < .izar) :
    stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
      ∑ i ∈ (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset with
        ¬ (x.state.validators.data[i.toNat]?).map (·.slashed) = some true,
      balanceAt x.state i.toNat := by
  classical
  have dx := run.pubkeysDistinct genesis before
  have inRange := run.attestingSetsInRange (.of_lt (by rw [genesis.phase0]; decide) _)
  let key : ValidatorIndex → Cryptography.Bls.BLSPubkey := fun i =>
    ((x.state.validators.data[i.toNat]?).map (·.pubkey)).getD default
  -- Each unslashed key is the key of an unslashed active index.
  have covered : unslashedKeys x.state ⊆
      ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset.filter
        (fun i => ¬ (x.state.validators.data[i.toNat]?).map (·.slashed) = some true)).image
          key := by
    intro k member
    unfold unslashedKeys activeKeys keysAt at member
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filterMap,
      Option.map_eq_some_iff] at member
    obtain ⟨⟨i, active, v, found, rfl⟩, clean⟩ := member
    have flag : v.slashed = false := by
      cases marked : v.slashed
      · rfl
      · exact absurd ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), rfl, marked⟩ clean
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr active, ?_⟩, ?_⟩
    · simp [found, flag]
    · simp [key, found]
  -- The map to keys is injective on indices that name validators.
  have injective : Set.InjOn key
      ↑((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset.filter
        (fun i => ¬ (x.state.validators.data[i.toNat]?).map (·.slashed) = some true)) := by
    intro i member j other same
    obtain ⟨vi, fi⟩ := found_of_active inRange
      (List.mem_toFinset.mp (Finset.mem_filter.mp member).1)
    obtain ⟨vj, fj⟩ := found_of_active inRange
      (List.mem_toFinset.mp (Finset.mem_filter.mp other).1)
    simp only [key, fi, fj, Option.map_some, Option.getD_some] at same
    exact UInt64.toNat_inj.mp (dx.index_eq fi fj same)
  refine (Finset.sum_le_sum_of_subset covered).trans (le_of_eq ?_)
  rw [Finset.sum_image injective]
  refine Finset.sum_congr rfl fun i member => ?_
  obtain ⟨v, found⟩ := found_of_active inRange
    (List.mem_toFinset.mp (Finset.mem_filter.mp member).1)
  simp only [key, found, Option.map_some, Option.getD_some]
  rw [effectiveWeight_of_member dx (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found))]
  simp [balanceAt, found]

/-- Honest stake falls by at most the stake that the drift says unslashed voters lose.

Before PQ the current FFG voters are the active validators; at PQ they are the core. -/
theorem stake_le_add_referenceLoss {g x w : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `w`.
    (shared : Run config checks g x) (tail : Run config checks x w)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The branch does not cross into Izar.
    (within : IzarUncrossed x.fork w.fork)
    -- The registrations of the run to `x` are possessed.
    (possessed : shared.RegistrationsPossessed)
    -- No two keys of the run to `x` derive one legacy key at the Izar upgrade.
    (keys : NoLegacyKeyCollision shared)
    {honest : Finset ValidatorIndex}
    -- Each honest validator is a current FFG voter at `w`.
    (active : ∀ i ∈ honest, i ∈ justificationVoters w.state (getCurrentEpoch w.state))
    -- Each honest validator is unslashed at `w`.
    (unslashed : ∀ i ∈ honest, (w.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- Each honest validator is a current FFG voter at `x`.
    (activeBefore : ∀ i ∈ honest, i ∈ justificationVoters x.state (getCurrentEpoch x.state)) :
    -- The honest stake at `x` is at most the honest stake at `w` plus the loss of the drift.
    stake (fun i => balanceAt x.state i.toNat) honest ≤
      stake (fun i => balanceAt w.state i.toNat) honest + referenceLoss x w := by
  classical
  have dx := shared.pubkeysDistinct_of_keys genesis possessed keys
  have dw := (shared.append tail).pubkeysDistinct_of_keys genesis
    (possessed.append (tail.registrationsPossessed_of_uncrossed within)) (keys.append tail within)
  have inRangeX := shared.attestingSetsInRange (.of_lt (by rw [genesis.phase0]; decide) _)
  have inRangeW := (shared.append tail).attestingSetsInRange
    (.of_lt (by rw [genesis.phase0]; decide) _)
  -- Each honest index names an unslashed validator at both states, with one key.
  have facts : ∀ i ∈ honest, ∃ vx vw, x.state.validators.data[i.toNat]? = some vx ∧
      w.state.validators.data[i.toNat]? = some vw ∧ vx.pubkey = vw.pubkey ∧
      vx.slashed = false ∧ vw.slashed = false := by
    intro i member
    obtain ⟨vw, fw⟩ := found_of_voter inRangeW (active i member)
    obtain ⟨vx, fx⟩ := found_of_voter inRangeX (activeBefore i member)
    have flag : vw.slashed = false := by simpa [fw] using unslashed i member
    refine ⟨vx, vw, fx, fw, pubkey_eq_of_run tail within fx fw, ?_, flag⟩
    -- A slashed flag at `x` would stay set at `w`.
    cases old : vx.slashed
    · rfl
    · obtain ⟨u, read, marked⟩ := tail.slashedPersistence _ vx fx old
      rw [fw] at read
      cases read
      simp [flag] at marked
  -- Each honest index is charged to its key, which the loss counts once.
  let key : ValidatorIndex → Cryptography.Bls.BLSPubkey := fun i =>
    ((w.state.validators.data[i.toNat]?).map (·.pubkey)).getD default
  have charged : ∑ i ∈ honest, (balanceAt x.state i.toNat - balanceAt w.state i.toNat) ≤
      referenceLoss x w := by
    unfold referenceLoss
    refine Finset.sum_le_sum_of_injOn key ?_ ?_ ?_ (fun _ _ _ => Nat.zero_le _)
    · intro i member j other same
      obtain ⟨_, vi, _, fi, _⟩ := facts i member
      obtain ⟨_, vj, _, fj, _⟩ := facts j other
      simp only [key, fi, fj, Option.map_some, Option.getD_some] at same
      exact UInt64.toNat_inj.mp (dw.index_eq fi fj same)
    · -- The key is unslashed at both states, and active at `x`.
      intro k image
      obtain ⟨i, member, rfl⟩ := Finset.mem_image.mp image
      obtain ⟨vx, vw, fx, fw, same, flagx, flagw⟩ := facts i member
      have keyEq : key i = vw.pubkey := by simp [key, fw]
      rw [keyEq, Finset.mem_filter]
      refine ⟨?_, not_slashedAt dw (Array.mem_toList_iff.mpr (Array.mem_of_getElem? fw)) flagw⟩
      unfold refKeys justificationKeys
      rw [Finset.mem_filter, ← same]
      exact ⟨mem_keysAt (activeBefore i member) fx,
        not_slashedAt dx (Array.mem_toList_iff.mpr (Array.mem_of_getElem? fx)) flagx⟩
    · -- The key weighs its effective balance at each state, and it is recent at `w`.
      intro i member
      obtain ⟨vx, vw, fx, fw, same, flagx, flagw⟩ := facts i member
      have keyEq : key i = vw.pubkey := by simp [key, fw]
      have recent : vw.pubkey ∈ recentRefKeys w.state := by
        unfold recentRefKeys justificationKeys
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_union_left _ (mem_keysAt (active i member) fw),
          not_slashedAt dw (Array.mem_toList_iff.mpr (Array.mem_of_getElem? fw)) flagw⟩
      simp only [keyEq, supported, recent, ↓reduceIte]
      rw [effectiveWeight_of_member dw (Array.mem_toList_iff.mpr (Array.mem_of_getElem? fw)),
        ← same,
        effectiveWeight_of_member dx (Array.mem_toList_iff.mpr (Array.mem_of_getElem? fx))]
      simp [balanceAt, fx, fw]
  calc stake (fun i => balanceAt x.state i.toNat) honest
      ≤ ∑ i ∈ honest, (balanceAt w.state i.toNat +
          (balanceAt x.state i.toNat - balanceAt w.state i.toNat)) :=
        Finset.sum_le_sum fun i _ => by omega
    _ = stake (fun i => balanceAt w.state i.toNat) honest +
          ∑ i ∈ honest, (balanceAt x.state i.toNat - balanceAt w.state i.toNat) :=
        Finset.sum_add_distrib
    _ ≤ _ := Nat.add_le_add_left charged _

/-- The stake active at `w` that `w` records as slashed and `x` does not. -/
def newlySlashedStake (x w : ForkedBeaconState preset) : ℕ :=
  let active := (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset
  stake (fun i => balanceAt w.state i.toNat) (slashedIn w.state active \ slashedIn x.state active)

/-- No newly slashed stake if each validator active and slashed at `w` was slashed at `x`. -/
theorem newlySlashedStake_eq_zero {x w : ForkedBeaconState preset}
    (noSlashing : ∀ i ∈ getActiveValidatorIndices w.state (getCurrentEpoch w.state),
      (w.state.validators.data[i.toNat]?).map (·.slashed) = some true →
        (x.state.validators.data[i.toNat]?).map (·.slashed) = some true) :
    newlySlashedStake x w = 0 := by
  simp only [newlySlashedStake]
  rw [Finset.sdiff_eq_empty_iff_subset.mpr ?_, stake_empty]
  intro i member
  obtain ⟨active, flag⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨active, noSlashing i (List.mem_toFinset.mp active) flag⟩

/-- The newly slashed stake is at most the validators that slashings name, times the largest cap. -/
theorem newlySlashedStake_le_card_named {g x w : ForkedBeaconState preset}
    -- A run from genesis reaches `x` and continues to `w`.
    (shared : Run config checks g x) (tail : Run config checks x w)
    -- The initial state comes from deposits.
    (genesis : Genesis config checks g)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The state `w` is before Izar.
    (before : w.fork < .izar) :
    -- The bound counts the validators that the slashings of the continuation name.
    newlySlashedStake x w ≤
      (tail.proposerNamed ∪ tail.attesterNamed).card * preset.largestEffectiveBalance := by
  let active := (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset
  -- A slashing on the continuation must name each newly slashed index.
  have named : slashedIn w.state active \ slashedIn x.state active ⊆
      tail.proposerNamed ∪ tail.attesterNamed := by
    intro i member
    obtain ⟨marked, fresh⟩ := Finset.mem_sdiff.mp member
    have later := (Finset.mem_union.mp (tail.slashedIn_subset active marked)).resolve_left fresh
    exact Finset.union_subset_union Finset.inter_subset_left Finset.inter_subset_left later
  refine (stake_mono (w := fun i => balanceAt w.state i.toNat) named).trans ?_
  -- Bound each named index by the largest cap, even if it was absent at the start.
  exact Finset.sum_le_card_nsmul _ _ preset.largestEffectiveBalance
    fun i _ => (shared.append tail).balanceAt_le_largestEffectiveBalance genesis caps before i.toNat

section ActiveStake

variable {g x w : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `w`, at any fork.
    (shared : Run config checks g x) (tail : Run config checks x w)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- A positive withdrawal delay makes a slashing assign an exit.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The state `w` is before Izar.
    (before : w.fork < .izar)
    -- The branch does not cross Electra: `x` is from Electra on, or `w` is before Electra.
    (regime : .pectra ≤ x.fork ∨ w.fork < .pectra)

include shared tail genesis caps delay before regime

/-- The gain, initial slashed headroom and newly slashed stake bound the rise in active stake. -/
theorem activeStake_le_add_referenceGain_add_newlySlashedStake :
    -- The active stake at `w` is bounded.
    stake (fun i => balanceAt w.state i.toNat)
        (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset ≤
      -- The bound is the active stake at `x`.
      stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
        -- The drift omits slashed validators, so charge old headroom and new slashings separately.
        referenceGain x w + slashedHeadroom x + newlySlashedStake x w := by
  classical
  -- The unslashed active stake at `w` is within the recent keys, so within the gain.
  have unslashedPart :
      ∑ i ∈ (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset with
          ¬ (w.state.validators.data[i.toNat]?).map (·.slashed) = some true,
        balanceAt w.state i.toNat ≤
      ∑ i ∈ (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset with
          ¬ (x.state.validators.data[i.toNat]?).map (·.slashed) = some true,
        balanceAt x.state i.toNat + referenceGain x w := by
    have recent := unslashed_le_recentKeys (shared.append tail) genesis before
    have xBefore : x.fork < .izar :=
      Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) before
    have keys := unslashedKeys_le shared genesis xBefore
    have gained : stake (effectiveWeight w.state) (recentKeys w.state) ≤
        stake (effectiveWeight x.state) (unslashedKeys x.state) + referenceGain x w := by
      unfold stake referenceGain
      -- Before PQ the reference voters are the unslashed active keys.
      rw [refKeys_of_lt x.state (Nat.lt_trans xBefore (by decide)),
        recentRefKeys_of_lt w.state (Nat.lt_trans before (by decide))]
      calc ∑ k ∈ recentKeys w.state, effectiveWeight w.state k
          ≤ ∑ k ∈ recentKeys w.state,
              (supported (unslashedKeys x.state) (effectiveWeight x.state) k +
                (effectiveWeight w.state k -
                  supported (unslashedKeys x.state) (effectiveWeight x.state) k)) :=
            Finset.sum_le_sum fun k _ => by omega
        _ = _ := Finset.sum_add_distrib
        _ ≤ _ := by
          refine Nat.add_le_add_right ?_ _
          -- The supported weight counts only the recent keys among the unslashed keys.
          simp only [supported]
          rw [Finset.sum_ite_mem]
          exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
    omega
  -- For validators already slashed at `x`, the headroom covers any rise up to their caps at `x`.
  have slashedPart :
      ∑ i ∈ (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset with
          (x.state.validators.data[i.toNat]?).map (·.slashed) = some true,
        balanceAt w.state i.toNat ≤
      ∑ i ∈ (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset with
          (x.state.validators.data[i.toNat]?).map (·.slashed) = some true,
        balanceAt x.state i.toNat + slashedHeadroom x := by
    -- Each such index names a slashed entry at `x`, whose cap bounds its balance at `w`.
    let cap : ℕ → ℕ := fun n => ((x.state.validators.data[n]?).map fun v =>
      if v.slashed then (maxEffectiveBalanceAtFork preset x.fork v).toNat else 0).getD 0
    have charged : ∀ i ∈ (getActiveValidatorIndices w.state
        (getCurrentEpoch w.state)).toFinset.filter
          (fun i => (x.state.validators.data[i.toNat]?).map (·.slashed) = some true),
        ∃ v, x.state.validators.data[i.toNat]? = some v ∧
          balanceAt w.state i.toNat ≤ cap i.toNat := by
      intro i member
      obtain ⟨active, flag⟩ := Finset.mem_filter.mp member
      have active := List.mem_toFinset.mp active
      obtain ⟨vw, fw⟩ := found_of_active
        ((shared.append tail).attestingSetsInRange
          (.of_lt (by rw [genesis.phase0]; decide) _)) active
      obtain ⟨vx, fx, marked⟩ := Option.map_eq_some_iff.mp flag
      have bound := slashed_effective_le_cap shared tail genesis caps before regime delay
        fx fw marked
      refine ⟨vx, fx, ?_⟩
      simp only [cap, balanceAt, fx, fw, marked, Option.map_some, Option.getD_some, ↓reduceIte]
      exact bound
    refine le_trans ?_ (slashedCaps_le
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) (Nat.lt_trans before (by decide)))
      (run_justified_separated shared genesis).1.registryIndexable)
    refine Finset.sum_le_sum_of_injOn UInt64.toNat
      (fun i _ j _ same => UInt64.toNat_inj.mp same) ?_ ?_ (fun _ _ _ => Nat.zero_le _)
    · intro n image
      obtain ⟨i, member, rfl⟩ := Finset.mem_image.mp image
      obtain ⟨v, found, _⟩ := charged i member
      exact Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1
    · intro i member
      obtain ⟨_, _, bound⟩ := charged i member
      exact bound
  -- The remaining slashed indices contribute their full active stake at `w`.
  let active := (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset
  have split := stake_add_stake_sdiff (w := fun i => balanceAt w.state i.toNat)
    (slashedIn x.state active) (slashedIn w.state active)
  simp only [newlySlashedStake, stake, slashedIn, active] at split ⊢
  -- Split the active indices of each state by their slashed flags.
  rw [← Finset.sum_filter_add_sum_filter_not
      (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset
      (fun i => (w.state.validators.data[i.toNat]?).map (·.slashed) = some true),
    ← Finset.sum_filter_add_sum_filter_not
      (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset
      (fun i => (x.state.validators.data[i.toNat]?).map (·.slashed) = some true)]
  omega

/-- Active stake rises by at most the gain that the drift charges and the slashed headroom. -/
theorem activeStake_le_add_referenceGain_any_fork
    -- Every validator active and slashed at `w` was slashed at `x`.
    (noSlashing : ∀ i ∈ getActiveValidatorIndices w.state (getCurrentEpoch w.state),
      (w.state.validators.data[i.toNat]?).map (·.slashed) = some true →
        (x.state.validators.data[i.toNat]?).map (·.slashed) = some true) :
    -- The active stake at `w` is bounded.
    stake (fun i => balanceAt w.state i.toNat)
        (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset ≤
      -- The bound is the active stake at `x`.
      stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
        -- It adds the gain that the drift charges and the slashed headroom at `x`.
        referenceGain x w + slashedHeadroom x := by
  have bound := activeStake_le_add_referenceGain_add_newlySlashedStake shared tail genesis caps
    delay before regime
  rwa [newlySlashedStake_eq_zero noSlashing, Nat.add_zero] at bound

end ActiveStake

/-- Active stake rises by at most the gain that the drift charges and the slashed headroom. -/
theorem activeStake_le_add_referenceGain {g x w : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `w`, before Gloas.
    (shared : Run config checks g x) (tail : Run config checks x w)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- A positive withdrawal delay makes a slashing assign an exit.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The state `w` is before Gloas.
    (early : w.fork < .glamsterdam)
    -- The branch does not cross Electra: `x` is from Electra on, or `w` is before Electra.
    (regime : .pectra ≤ x.fork ∨ w.fork < .pectra)
    -- Every validator active and slashed at `w` was slashed at `x`.
    (noSlashing : ∀ i ∈ getActiveValidatorIndices w.state (getCurrentEpoch w.state),
      (w.state.validators.data[i.toNat]?).map (·.slashed) = some true →
        (x.state.validators.data[i.toNat]?).map (·.slashed) = some true) :
    -- The active stake at `w` is bounded.
    stake (fun i => balanceAt w.state i.toNat)
        (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset ≤
      -- The bound is the active stake at `x`.
      stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
        -- It adds the gain that the drift charges and the slashed headroom at `x`.
        referenceGain x w + slashedHeadroom x :=
  activeStake_le_add_referenceGain_any_fork shared tail genesis caps delay
    (Nat.lt_trans early (by decide)) regime noSlashing

section Quorum

variable {g x w : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `w`.
    (shared : Run config checks g x) (tail : Run config checks x w)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the a priori drift.
    (parameters : DirectSafety.Parameters preset)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The flag `gloas` selects whether the margin and the guard take the churns of Gloas.
    (gloas : Bool)
    -- With the flag off, `w` is before Gloas.
    (flag : gloas = false → w.fork < .glamsterdam)
    -- The state `w` is before Izar.
    (before : w.fork < .izar)
    -- From Gloas, `w` has at most `2^40` validators, so no index carries the builder index flag.
    (room : .glamsterdam ≤ w.fork → w.state.validators.data.size ≤ 2 ^ 40) {high : ℕ}
    -- The epoch of `w` is at most `high + 1`.
    (window : (getCurrentEpoch w.state).toNat ≤ high + 1)
    -- The guard of the drift, with the flag `gloas`, holds at `x` and `high`.
    (guard : aprioriGuardAtWith config gloas x high) {honest : Finset ValidatorIndex}
    -- Each honest validator is active at `w`.
    (active : ∀ i ∈ honest, i ∈ getActiveValidatorIndices w.state (getCurrentEpoch w.state))
    -- Each honest validator is unslashed at `w`.
    (unslashed : ∀ i ∈ honest, (w.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- Each honest validator is active at `x`.
    (activeBefore : ∀ i ∈ honest, i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state))

include shared tail genesis parameters caps aligned twoSlots gloas flag before room window guard
  active unslashed activeBefore

/-- A margin covering twice the newly slashed stake preserves the honest quorum. -/
theorem quorum_of_stakeMarginWith_add_newlySlashedStake
    -- Three times the honest stake covers twice the active stake, the margin and the new slashings.
    (margin : 2 * stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
        stakeMarginWith config gloas x high + 2 * newlySlashedStake x w ≤
      3 * stake (fun i => balanceAt x.state i.toNat) honest) :
    -- Then at `w`, three times the honest stake is at least twice the active stake.
    2 * stake (fun i => balanceAt w.state i.toNat)
        (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset ≤
      3 * stake (fun i => balanceAt w.state i.toNat) honest := by
  -- Before PQ the FFG voters are the active validators.
  have xEarly : x.fork < .izar :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) before
  have wPq : ¬ Fork.pq ≤ w.fork := Nat.not_le.mpr (Nat.lt_trans before (by decide))
  have xPq : ¬ Fork.pq ≤ x.fork := Nat.not_le.mpr (Nat.lt_trans xEarly (by decide))
  have lost := stake_le_add_referenceLoss shared tail genesis (.of_lt_izar before)
    (shared.registrationsPossessed_of_uncrossed (.inl xEarly)) (.of_lt_pq _ xEarly)
    (fun i member => by simpa [justificationVoters, wPq] using active i member) unslashed
    (fun i member => by simpa [justificationVoters, xPq] using activeBefore i member)
  -- The guard keeps the whole window on one side of Electra.
  have regime := Internal.regime_of_supportedWith shared tail
    ⟨genesis, parameters, caps, aligned, flag, window, guard, room, before⟩
  -- The guard asks for a withdrawal delay of at least two epochs.
  have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    have := guard.2.2.2.2.2.2.2.2.2.1
    omega
  have gained := activeStake_le_add_referenceGain_add_newlySlashedStake shared tail genesis caps
    delay before regime
  -- The a priori drift of accountable safety bounds the movement, from the first state alone.
  have drifted := stateDrift_le_driftWith shared tail genesis parameters caps aligned twoSlots
    gloas flag before room window guard
  unfold stateDrift at drifted
  unfold stakeMarginWith at margin
  omega

/-- Honest validators with two thirds of the active stake and the margin keep two thirds later. -/
theorem quorum_of_stakeMarginWith
    -- Every validator active and slashed at `w` was slashed at `x`.
    (noSlashing : ∀ i ∈ getActiveValidatorIndices w.state (getCurrentEpoch w.state),
      (w.state.validators.data[i.toNat]?).map (·.slashed) = some true →
        (x.state.validators.data[i.toNat]?).map (·.slashed) = some true)
    -- At `x`, three times the honest stake covers twice the active stake and the margin.
    (margin : 2 * stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
        stakeMarginWith config gloas x high ≤
      3 * stake (fun i => balanceAt x.state i.toNat) honest) :
    -- Then at `w`, three times the honest stake is at least twice the active stake.
    2 * stake (fun i => balanceAt w.state i.toNat)
        (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset ≤
      3 * stake (fun i => balanceAt w.state i.toNat) honest := by
  apply quorum_of_stakeMarginWith_add_newlySlashedStake shared tail genesis parameters caps
    aligned twoSlots gloas flag before room window guard active unslashed activeBefore
  rwa [newlySlashedStake_eq_zero noSlashing, Nat.mul_zero, Nat.add_zero]

end Quorum

/-- Honest validators with two thirds of the active stake and the margin keep two thirds later. -/
theorem quorum_of_stakeMargin {g x w : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `w`.
    (shared : Run config checks g x) (tail : Run config checks x w)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the a priori drift.
    (parameters : DirectSafety.Parameters preset)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The state `w` is before Gloas.
    (early : w.fork < .glamsterdam) {high : ℕ}
    -- The epoch of `w` is at most `high + 1`.
    (window : (getCurrentEpoch w.state).toNat ≤ high + 1)
    -- The guard of the drift holds at `x` and `high`.
    (guard : aprioriGuardAt config x high) {honest : Finset ValidatorIndex}
    -- Each honest validator is active at `w`.
    (active : ∀ i ∈ honest, i ∈ getActiveValidatorIndices w.state (getCurrentEpoch w.state))
    -- Each honest validator is unslashed at `w`.
    (unslashed : ∀ i ∈ honest, (w.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- Each honest validator is active at `x`.
    (activeBefore : ∀ i ∈ honest, i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state))
    -- Every validator active and slashed at `w` was slashed at `x`.
    (noSlashing : ∀ i ∈ getActiveValidatorIndices w.state (getCurrentEpoch w.state),
      (w.state.validators.data[i.toNat]?).map (·.slashed) = some true →
        (x.state.validators.data[i.toNat]?).map (·.slashed) = some true)
    -- At `x`, three times the honest stake covers twice the active stake and the margin.
    (margin : 2 * stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
        stakeMargin config x high ≤
      3 * stake (fun i => balanceAt x.state i.toNat) honest) :
    -- At `w`, twice the active stake is at most three times the honest stake.
    2 * stake (fun i => balanceAt w.state i.toNat)
        (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset ≤
      3 * stake (fun i => balanceAt w.state i.toNat) honest :=
  quorum_of_stakeMarginWith shared tail genesis parameters caps aligned twoSlots false
    (fun _ => early) (Nat.lt_trans early (by decide))
    (fun gloas => absurd gloas (Nat.not_le_of_lt early)) window guard active
    unslashed activeBefore noSlashing margin

/-- Honest validators with two thirds of the active stake and the margin keep two thirds later. -/
theorem quorum_of_forkStakeMargin {g x w : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `w`.
    (shared : Run config checks g x) (tail : Run config checks x w)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the parameters of the a priori drift.
    (parameters : DirectSafety.Parameters preset)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The state `w` is before Izar.
    (before : w.fork < .izar)
    -- From Gloas, `w` has at most `2^40` validators, so no index carries the builder index flag.
    (room : .glamsterdam ≤ w.fork → w.state.validators.data.size ≤ 2 ^ 40) {high : ℕ}
    -- The epoch of `w` is at most `high + 1`.
    (window : (getCurrentEpoch w.state).toNat ≤ high + 1)
    -- The guard of the drift, with the Gloas flag that the window sets, holds at `x` and `high`.
    (guard : forkGuardAt config x high) {honest : Finset ValidatorIndex}
    -- Each honest validator is active at `w`.
    (active : ∀ i ∈ honest, i ∈ getActiveValidatorIndices w.state (getCurrentEpoch w.state))
    -- Each honest validator is unslashed at `w`.
    (unslashed : ∀ i ∈ honest, (w.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- Each honest validator is active at `x`.
    (activeBefore : ∀ i ∈ honest, i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state))
    -- Every validator active and slashed at `w` was slashed at `x`.
    (noSlashing : ∀ i ∈ getActiveValidatorIndices w.state (getCurrentEpoch w.state),
      (w.state.validators.data[i.toNat]?).map (·.slashed) = some true →
        (x.state.validators.data[i.toNat]?).map (·.slashed) = some true)
    -- At `x`, three times the honest stake covers twice the active stake and the margin.
    (margin : 2 * stake (fun i => balanceAt x.state i.toNat)
          (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
        forkStakeMargin config x high ≤
      3 * stake (fun i => balanceAt x.state i.toNat) honest) :
    -- Then at `w`, three times the honest stake is at least twice the active stake.
    2 * stake (fun i => balanceAt w.state i.toNat)
        (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).toFinset ≤
      3 * stake (fun i => balanceAt w.state i.toNat) honest :=
  quorum_of_stakeMarginWith shared tail genesis parameters caps aligned twoSlots _
    (fork_lt_glamsterdam_of_not_reachesGloas tail window) before room window guard active
    unslashed activeBefore noSlashing margin

end EthLib.Consensus
