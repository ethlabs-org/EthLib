module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingSplit
public import EthLib.Consensus.Proofs.Transition.OrbitSizes
public import EthLib.Consensus.Proofs.Transition.RingHolds
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.Transition.AttestingSetsCounted

/-!
# The candidates per orbit seat of a later state (S4)

An orbit draws `min ORBIT_SIZE C` seats from its `C` candidates.

A set that a later state reads is held at `x`, or an update of the tail wrote it.

A held set has at most `heldUplift` candidates per seat.

A written set draws from candidates of the registry of `x`, which `x` could draw too.

It also draws from new validators.

From Gloas the registry grows by at most `MAX_PENDING_DEPOSITS_PER_EPOCH` validators per epoch.

`seatsUplifted` proves `SeatsUplifted` from two facts of the parameters.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Uint64 StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- `c` is at most its quotient by `k`, rounded up, times `k`. -/
theorem le_ceilDiv_mul {c k : Nat} (positive : 0 < k) : c ≤ (c + k - 1) / k * k := by
  have split := Nat.div_add_mod (c + k - 1) k
  have small := Nat.mod_lt (c + k - 1) positive
  rw [Nat.mul_comm] at split
  omega

/-- **The set that an update writes counts at most the candidates of its epoch.** -/
theorem written_count
    -- The shortest seed lookahead is one epoch.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    {fork : Fork}
    -- The fork is PQ or later.
    {pq : .pq ≤ fork}
    {u after : BeaconState preset fork}
    -- The attesting-set update at `u` succeeds and gives `after`.
    (computed : processAttestingSetUpdate config u pq = .ok after) :
    -- The epoch that the update writes fits 64 bits.
    (getCurrentEpoch u).toNat + 2 < 2 ^ 64 ∧
    -- There are a set `S` and a list of candidates for that epoch.
    ∃ (S : AttestingSet preset) (candidates : List ValidatorIndex),
      -- The output holds `S` for that epoch.
      getAttestingSet after pq (getCurrentEpoch u + 2) = .ok S ∧
      -- The candidates are those that the update input gives.
      getAttestingCandidates u (getCurrentEpoch u + 2) = .ok candidates ∧
      -- The candidate count of `S` is at most the length of that list.
      S.orbitCandidateCount.toNat ≤ candidates.length := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk
  obtain ⟨sum, sumOk, oneOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
  have sumEq := (addChecked_ok_iff.mp sumOk).2
  have epochEq := (addChecked_ok_iff.mp oneOk).2
  rw [lookahead] at sumEq
  simp only [UInt64.toNat_one] at sumEq epochEq
  have fits : (getCurrentEpoch u).toNat + 2 < 2 ^ 64 := by
    have := epoch.toNat_lt
    omega
  have epochIs : epoch = getCurrentEpoch u + 2 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega)
  subst epochIs
  have read : getAttestingSet { { u with coreEntryBalance := fun _ => kept } with
      attestingSets := fun _ => ring } pq (getCurrentEpoch u + 2) = .ok written := by
    unfold getAttestingSet
    dsimp only
    rw [readCircular_writeCircular ringOk]
    simp [writtenEpoch, bind, Except.bind, pure, Except.pure]
  exact ⟨fits, written, candidates, read, candidatesOk, computeAttestingSet_count_le writtenOk⟩

/-- A trace of the epoch stages from a state ends at one state. -/
private theorem epochTrace_unique' {fork : Fork} {stages : List EpochStage}
    {s t t' : BeaconState preset fork}
    (one : EpochTrace (EpochStage.action config checks) stages s t)
    (two : EpochTrace (EpochStage.action config checks) stages s t') : t = t' := by
  induction one generalizing t' with
  | nil => cases two; rfl
  | cons ok _ ih =>
    cases two with
    | cons ok' rest' =>
      rw [ok] at ok'
      cases ok'
      exact ih rest'

/-- An update of a run, seen from the state after its slot, without its bands.

That state holds the validators the update read, one epoch on, and reads its sets as its output. -/
theorem updateAt_after {first last : ForkedBeaconState preset} {run : Run config checks first last}
    {fork : Fork}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {m u : BeaconState preset fork}
    -- `u` is the input of the attesting-set update in the slot step from `m`.
    (input : Run.UpdateAt run m u) :
    -- The update succeeds with `after`, and `n` is the state after its slot step.
    ∃ n after : BeaconState preset fork,
      processAttestingSetUpdate config u pq = .ok after ∧
      -- That state holds the validators that the update read.
      n.validators = u.validators ∧
      -- It is one epoch later.
      (getCurrentEpoch n).toNat = (getCurrentEpoch u).toNat + 1 ∧
      -- It reads every attesting set as the update's output does.
      (∀ e, getAttestingSet n pq e = getAttestingSet after pq e) ∧
      -- The run contains that slot step.
      ∃ computed : advanceSlotAcross config checks ⟨fork, m⟩ = .ok ⟨fork, n⟩,
        run.Contains (Step.slot computed) := by
  obtain ⟨epochEq, -, -, -, -⟩ := input.facts pq
  obtain ⟨slotRun, next, computed, contains, boundary, epoched, head, updated⟩ := input
  obtain ⟨before, next', head', updated', tail⟩ := processEpoch_cut .attestingSetUpdate epoched
  obtain rfl := epochTrace_unique' head head'
  rw [updated] at updated'
  cases updated'
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have nextEpoch : (getCurrentEpoch slotRun.result).toNat = (getCurrentEpoch m).toNat + 1 := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_boundary slotRun.next_toNat boundary
  refine ⟨slotRun.result, next, edge, ?_, ?_, ?_, computed, contains⟩
  · have tailKeeps : slotRun.epoched.validators = next.validators :=
      tail.transport (fun (s t : BeaconState preset fork) => t.validators = s.validators)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun _ member _ _ ok => validators_of_tail member ok)
    show slotRun.epoched.validators = u.validators
    rw [tailKeeps, processAttestingSetUpdate_validators edge]
  · rw [epochEq]
    exact nextEpoch
  · intro e
    have tailSets : SetsKept next slotRun.epoched :=
      tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
        fun k member _ _ ok => setsKept_epochStage (fun same => by
          subst same; exact absurd member (by decide)) ok
    exact tailSets.getAttestingSet_eq pq e

/-- **Candidates at a later update: drawable at `x`, or new since `x`.**

The update runs in a step of a run from `x` that ends at `n`, at least two epochs after `x`.

From Gloas the run adds at most `MAX_PENDING_DEPOSITS_PER_EPOCH` validators per epoch. -/
theorem candidates_le {xs n u : BeaconState preset .pq}
    (pre : Run config checks ⟨.pq, xs⟩ ⟨.pq, n⟩) (valsEq : n.validators = u.validators)
    {e : Epoch} (late : (getCurrentEpoch xs).toNat + 2 ≤ e.toNat)
    {candidates : List ValidatorIndex} (listed : getAttestingCandidates u e = .ok candidates) :
    candidates.length ≤ (drawable (⟨.pq, xs⟩ : ForkedBeaconState preset)).card +
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        ((getCurrentEpoch n).toNat - (getCurrentEpoch xs).toNat) := by
  classical
  obtain ⟨nodup, each⟩ := getAttestingCandidates_spec listed
  have grown := (run_validators_size_le_of_gloas (show Fork.glamsterdam ≤ Fork.pq by decide)
    pre (Nat.le_refl _)).2
  change n.validators.data.size ≤ xs.validators.data.size +
    preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
      ((getCurrentEpoch n).toNat - (getCurrentEpoch xs).toNat) at grown
  have lengthEq : candidates.length = (candidates.map (·.toNat)).toFinset.card := by
    rw [List.toFinset_card_of_nodup
      (List.Nodup.map_on (fun a _ b _ same => UInt64.toNat_inj.mp same) nodup), List.length_map]
  have inside : (candidates.map (·.toNat)).toFinset ⊆
      drawable (⟨.pq, xs⟩ : ForkedBeaconState preset) ∪
        Finset.Ico xs.validators.data.size n.validators.data.size := by
    intro i member
    obtain ⟨c, inList, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    obtain ⟨v, found, active, clean⟩ := each c inList
    rw [← valsEq] at found
    by_cases old : c.toNat < xs.validators.data.size
    · exact Finset.mem_union_left _ (drawable_of_candidate pre late found active clean old)
    · refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt old, ?_⟩)
      exact (Array.getElem?_eq_some_iff.mp found).1
  have bound := (Finset.card_le_card inside).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ico] at bound
  omega

/-- **S4 for one set**, with the uplift written out.

`y` is a state of a tail from `x`, which reads a set of some epoch. -/
theorem count_le_uplift
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- The orbit has at least one seat.
    (orbit : 0 < config.ORBIT_SIZE.toNat)
    {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    {xs ys : BeaconState preset .pq} (shared : Run config checks g ⟨.pq, xs⟩)
    (tail : Run config checks ⟨.pq, xs⟩ ⟨.pq, ys⟩) {high : Nat}
    -- The epoch of `ys` is at most `high + 1`.
    (cover : (getCurrentEpoch ys).toNat ≤ high + 1)
    -- The fork is PQ or later.
    {pq : (Fork.pq) ≤ .pq}
    {e : Epoch} {S : AttestingSet preset}
    -- The attesting set that `ys` holds for `e` is `S`.
    (read : getAttestingSet ys pq e = .ok S) :
    -- The set has at most the uplift of the window times its orbit size in candidates.
    S.orbitCandidateCount.toNat ≤
      max (max 1 (stakeSeen config ⟨.pq, xs⟩ pq).heldUplift)
        (((stakeSeen config ⟨.pq, xs⟩ pq).drawable +
            (high + 1 - (getCurrentEpoch xs).toNat) * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat +
            config.ORBIT_SIZE.toNat - 1) / config.ORBIT_SIZE.toNat) *
        S.orbit.data.size := by
  classical
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have whole := shared.append tail
  have sizes := (whole.orbitSizes (config := config) early) pq e S read
  obtain ⟨-, sizeEq⟩ := sizes
  change S.orbit.data.size = min config.ORBIT_SIZE.toNat S.orbitCandidateCount.toNat at sizeEq
  have hold := whole.ringHolds window.lookahead window.three (RingHolds.of_lt early _ _)
  obtain ⟨low, top⟩ := (hold pq e).mp ⟨S, read⟩
  change (getCurrentEpoch ys).toNat ≤ e.toNat + 1 at low
  change e.toNat ≤ (getCurrentEpoch ys).toNat + 1 at top
  have epochXY := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  change (getCurrentEpoch xs).toNat ≤ (getCurrentEpoch ys).toNat at epochXY
  generalize hU : max (max 1 (stakeSeen config ⟨.pq, xs⟩ pq).heldUplift)
    (((stakeSeen config ⟨.pq, xs⟩ pq).drawable +
      (high + 1 - (getCurrentEpoch xs).toNat) * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat +
      config.ORBIT_SIZE.toNat - 1) / config.ORBIT_SIZE.toNat) = U
  have one : 1 ≤ U := by
    rw [← hU]
    exact (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)
  -- An orbit of all its candidates has one candidate per seat.
  by_cases small : S.orbitCandidateCount.toNat ≤ config.ORBIT_SIZE.toNat
  · rw [sizeEq, Nat.min_eq_right small]
    exact Nat.le_mul_of_pos_left _ one
  have full : S.orbit.data.size = config.ORBIT_SIZE.toNat := by
    rw [sizeEq]
    exact Nat.min_eq_left (Nat.le_of_not_le small)
  rw [full]
  by_cases near : e.toNat ≤ (getCurrentEpoch xs).toNat + 1
  · -- The set is held at `x`, so `heldUplift` counts it.
    obtain ⟨t, same, kept⟩ := runKept_of_pq (config := config) (checks := checks) pq tail
    cases same
    have apart : RingApart xs ys e :=
      RingApart.of_window window.lookahead window.three near low
    have readX : getAttestingSet xs pq e = .ok S := by
      rw [← kept.attesting pq e apart]
      exact read
    have held : upliftAt (⟨.pq, xs⟩ : ForkedBeaconState preset) pq e ≤
        (stakeSeen config ⟨.pq, xs⟩ pq).heldUplift := by
      have previous : (getPreviousEpoch xs).toNat = (getCurrentEpoch xs).toNat - 1 := by
        rw [getPreviousEpoch, Uint64.toNat_saturatingSub, UInt64.toNat_one]
      rcases Nat.lt_or_ge e.toNat (getCurrentEpoch xs).toNat with before | atLeast
      · have isPrevious : e = getPreviousEpoch xs := UInt64.toNat_inj.mp (by omega)
        subst isPrevious
        exact Nat.le_max_left _ _
      · rcases Nat.lt_or_ge e.toNat ((getCurrentEpoch xs).toNat + 1) with now | next
        · have isNow : e = getCurrentEpoch xs := UInt64.toNat_inj.mp (by omega)
          subst isNow
          exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
        · have isNext : e = getCurrentEpoch xs + 1 := by
            apply UInt64.toNat_inj.mp
            have := e.toNat_lt
            rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
            omega
          subst isNext
          exact (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
    have upliftEq : upliftAt (⟨.pq, xs⟩ : ForkedBeaconState preset) pq e =
        (S.orbitCandidateCount.toNat + S.orbit.data.size - 1) / S.orbit.data.size := by
      simp only [upliftAt, readX]
    rw [upliftEq, full] at held
    have ceil := le_ceilDiv_mul (c := S.orbitCandidateCount.toNat) orbit
    have heldLe : (stakeSeen config ⟨.pq, xs⟩ pq).heldUplift ≤ U := by
      rw [← hU]
      exact (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
    exact ceil.trans (Nat.mul_le_mul_right _ (held.trans heldLe))
  · -- The set was written by an update of the tail, from candidates drawable at `x` or new.
    have far : (getCurrentEpoch xs).toNat + 2 ≤ e.toNat := by omega
    have sizedX := shared.attestingSetsSized_of_lt (config := config) early
    have nodupX := shared.attestingSetsNodup_of_lt early
    obtain ⟨updates, ledger⟩ := Run.coreLedger (churn := 2 ^ 64) window.lookahead window.three
      pq tail sizedX nodupX (fun _ _ limit _ => Nat.le_of_lt limit.toNat_lt)
    have length := ledger.length
    have hjlt : e.toNat - 2 - (getCurrentEpoch xs).toNat < updates.length := by omega
    obtain ⟨mid, input, -, -⟩ := ledger.onRun _ hjlt
    have epochJ := ledger.epochAt _ hjlt
    obtain ⟨n, after, computed, valsEq, epochN, setsN, slot, contains⟩ := updateAt_after pq input
    obtain ⟨-, S', candidates, readAfter, listed, counted⟩ :=
      written_count window.lookahead computed
    have eIs : getCurrentEpoch updates[e.toNat - 2 - (getCurrentEpoch xs).toNat] + 2 = e := by
      apply UInt64.toNat_inj.mp
      have := e.toNat_lt
      rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [eIs] at readAfter listed
    obtain ⟨pre, post, -⟩ := Run.contains_split tail (Step.slot slot) contains
    obtain ⟨t, same, kept⟩ := runKept_of_pq (config := config) (checks := checks) pq post
    cases same
    have apart : RingApart n ys e :=
      RingApart.of_window window.lookahead window.three (by omega) low
    have sameS : S = S' := by
      have reads := kept.attesting pq e apart
      rw [read, setsN, readAfter] at reads
      exact Except.ok.inj reads
    subst sameS
    have bound := candidates_le (pre.snoc (Step.slot slot)) valsEq far listed
    have epochs : (getCurrentEpoch n).toNat - (getCurrentEpoch xs).toNat ≤
        high + 1 - (getCurrentEpoch xs).toNat := by omega
    have scaled := Nat.mul_le_mul_left preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat epochs
    have drawableEq : (stakeSeen config ⟨.pq, xs⟩ pq).drawable =
        (drawable (⟨.pq, xs⟩ : ForkedBeaconState preset)).card := rfl
    have total : S.orbitCandidateCount.toNat ≤ (stakeSeen config ⟨.pq, xs⟩ pq).drawable +
        (high + 1 - (getCurrentEpoch xs).toNat) * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
      rw [drawableEq, Nat.mul_comm (high + 1 - _)]
      omega
    have ceil := le_ceilDiv_mul (c := (stakeSeen config ⟨.pq, xs⟩ pq).drawable +
      (high + 1 - (getCurrentEpoch xs).toNat) * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) orbit
    have drawnLe : ((stakeSeen config ⟨.pq, xs⟩ pq).drawable +
        (high + 1 - (getCurrentEpoch xs).toNat) * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat +
        config.ORBIT_SIZE.toNat - 1) / config.ORBIT_SIZE.toNat ≤ U := by
      rw [← hU]
      exact Nat.le_max_right _ _
    exact total.trans (ceil.trans (Nat.mul_le_mul_right _ drawnLe))

/-- **S4: each orbit of a later state has at most `upliftWithin` candidates per seat.**

The preset reads the seed one epoch ahead and keeps three sets, and the orbit has a seat. -/
theorem seatsUplifted (window : RingWindow preset) (orbit : 0 < config.ORBIT_SIZE.toNat) :
    SeatsUplifted config checks preset := by
  intro g x y genesis shared tail px py high _ _ _ cover _ _
  obtain ⟨fx, xs⟩ := x
  obtain rfl : fx = .pq := fork_eq_pq px
  obtain ⟨fy, ys⟩ := y
  obtain rfl : fy = .pq := fork_eq_pq py
  intro epoch set read
  unfold upliftWithin
  exact count_le_uplift window orbit genesis shared tail cover read

end EthLib.Consensus.DirectSafety
