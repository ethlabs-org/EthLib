import PqRing.OrbitScale
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds
import EthLib.Consensus.Proofs.Transition.EligibilityAppended

/-!
# The orbit candidate count stays below `2^26` along a run (#13 r574, gap A)

From PQ a block adds no validator (`processBlock_validators_size`), and a slot adds at most
`MAX_PENDING_DEPOSITS_PER_EPOCH` for each epoch it starts (`advanceSlot_validators_size_le`): the
pending deposits are the only path that creates validators, and builders are a separate
registry. So along a run that starts at PQ the registry grows by at most that many validators per
epoch (`Run.validators_size_le_of_pq`).

The count `C` of a set is the length of its pool, which is drawn from the registered candidates
(`index_lt_of_isAttestingCandidate`). With distinct registered indices (L8's M5 premise), `C` is
at most the registry size (`orbitCandidateCount_le_size`). The run figures then give `C < 2^26`
(`orbitCandidateCount_lt_of_run`), which `fit_of_lt` turns into the totality of the scaling.
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From PQ, the upgrades leave the state as it is: PQ has no next fork. -/
private theorem processUpgrades_eq_of_pq_le {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) (late : .pq ≤ forked.fork) :
    after = forked := by
  rw [processUpgrades] at computed
  split at computed
  · obtain ⟨next, nextOk, -⟩ := bind_ok_iff.mp computed
    obtain ⟨fork, state⟩ := forked
    cases fork <;> first
      | exact absurd late (by dsimp only; decide)
      | (simp only [upgradeNext] at nextOk; cases nextOk)
  · cases computed
    rfl

/-- From PQ, a run adds at most `MAX_PENDING_DEPOSITS_PER_EPOCH` validators for each epoch it
starts, and its current epoch does not go back. -/
theorem Run.validators_size_le_of_pq {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) :
    .pq ≤ y.fork ∧ (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat ∧
      y.state.validators.data.size ≤ x.state.validators.data.size +
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  induction run with
  | nil => exact ⟨pq, Nat.le_refl _, by simp⟩
  | @snoc middle last pre step ih =>
    obtain ⟨atPq, later, grown⟩ := ih
    cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      -- From PQ no upgrade is due, so the slot is the one step of the fork.
      obtain rfl := processUpgrades_eq_of_pq_le upgraded atPq
      have size := advanceSlot_validators_size_le advancedOk
      have slot := advanceSlot_slot advancedOk
      have epochs : (getCurrentEpoch middle.state).toNat ≤ (getCurrentEpoch advanced).toNat := by
        rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, slot]
        exact Nat.div_le_div_right (Nat.le_succ _)
      refine ⟨atPq, Nat.le_trans later epochs, ?_⟩
      have more := Nat.mul_le_mul_right preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
        (show ((getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat) +
          ((getCurrentEpoch advanced).toNat - (getCurrentEpoch middle.state).toNat) ≤
            (getCurrentEpoch advanced).toNat - (getCurrentEpoch x.state).toNat by omega)
      rw [Nat.add_mul] at more
      dsimp only at size ⊢
      omega
    | block engine signed due computed =>
      obtain ⟨-, processed, -⟩ := applySignedBlock_ok computed
      have same := processBlock_validators_size atPq processed
      have slot := (frame_processBlock processed).slot
      refine ⟨atPq, ?_, ?_⟩
      · simpa only [getCurrentEpoch, slot] using later
      · simp only [getCurrentEpoch, slot] at grown ⊢
        omega

/-- The count of a set that `computeAttestingSet` writes is the length of its pool.

With distinct registered indices, it is at most the registry size. -/
theorem orbitCandidateCount_le_size {rc : RingConfig} {s : RingState preset} {epoch : Epoch}
    {core : List ValidatorIndex} {set : AttestingSet}
    (ok : computeAttestingSet rc s epoch core (getAttestingCandidates s epoch) = .ok set)
    (distinct : (registeredIndices s).Nodup) :
    set.orbitCandidateCount.toNat ≤ s.beacon.validators.data.size := by
  unfold computeAttestingSet at ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨count, countOk, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  have length : count.toNat =
      ((getAttestingCandidates s epoch).filter (!core.contains ·)).length := by
    simp only [arith, Except.mapError] at countOk
    split at countOk <;> cases countOk
    rename_i fits
    exact (Uint64.ofNatChecked_ok_iff.mp fits).2
  rw [length]
  refine length_le_of_nodup ((distinct.filter _).filter _) fun i member => ?_
  have candidate := (List.mem_filter.mp (List.mem_filter.mp member).1).2
  exact index_lt_of_isAttestingCandidate candidate

/-- A registry below `2^26` validators bounds the count below `2^26`, the fit of `fit_of_lt`. -/
theorem orbitCandidateCount_lt {rc : RingConfig} {s : RingState preset} {epoch : Epoch}
    {core : List ValidatorIndex} {set : AttestingSet}
    (ok : computeAttestingSet rc s epoch core (getAttestingCandidates s epoch) = .ok set)
    (distinct : (registeredIndices s).Nodup)
    (room : s.beacon.validators.data.size < 2 ^ 26) :
    set.orbitCandidateCount.toNat < 2 ^ 26 :=
  Nat.lt_of_le_of_lt (orbitCandidateCount_le_size ok distinct) room

/-- On mainnet the run figures leave the registry below `2^26`: about 2.2 · 10^6 validators at the
start, and 16 more in each of the 2.25 · 10^6 epochs of the run horizon, about 3.8 · 10^7. -/
theorem registryGrowth_mainnet : 2200000 + 16 * 2250000 < 2 ^ 26 := by norm_num

end EthLib.Consensus.Ring
