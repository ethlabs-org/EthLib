module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreReserves
import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# Proofs: the core admissions of a run from a split state, with the entry bank telescoped

From PQ each `update_core` admits entrants within its entry budget.

The budget is the carried `core_entry_balance`, the core entry churn and the departed core stake.

The update keeps what it does not spend as the next `core_entry_balance`.

So over a run of `k` updates the admitted stake telescopes:

`admitted + bank(last) ≤ bank(first) + k·churn + slashed departures + unslashed departures`.

This is leaf L8(i′) of the PQ pin: the bank is charged once, not once per update.

The same budget pays for what the entry loop displaces from the core it starts with.

The admitted and the displaced stake are each bounded by it, separately, not jointly.

Each displaced member also weighs at most an entrant of the same update (the rank cut).

Every stake is read at the effective balances of the input of its own attesting-set update.

That input comes after the epoch's effective-balance update.

It is not the split state, nor the state that counts the votes.

`Run.CoreLedger` ties the list of updates to the run: one per epoch boundary, in order.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-! ## The sets of one update -/

/-- The core of an epoch that a state holds, as a set of indices, and empty where the read fails. -/
def heldCore (pq : .pq ≤ fork) (state : BeaconState preset fork) (epoch : Epoch) :
    Finset ValidatorIndex :=
  match getAttestingSet state pq epoch with
  | .ok attestingSet => attestingSet.core.data.toList.toFinset
  | .error _ => ∅

/-- A core that the state reads is its held core. -/
theorem heldCore_of_ok {pq : .pq ≤ fork} {state : BeaconState preset fork} {epoch : Epoch}
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet state pq epoch = .ok attestingSet) :
    heldCore pq state epoch = attestingSet.core.data.toList.toFinset := by
  unfold heldCore
  rw [read]

/-- States that read the same set hold the same core. -/
theorem heldCore_congr {pq : .pq ≤ fork} {state other : BeaconState preset fork} {epoch : Epoch}
    (same : getAttestingSet state pq epoch = getAttestingSet other pq epoch) :
    heldCore pq state epoch = heldCore pq other epoch := by
  unfold heldCore
  rw [same]

/-- The core that the update at an update input's epoch `E` reads: its core of `E + 1`. -/
abbrev updateRead (pq : .pq ≤ fork) (update : BeaconState preset fork) : Finset ValidatorIndex :=
  heldCore pq update (getCurrentEpoch update + 1)

/-- The core that the update at an update input's epoch `E` writes: the core of `E + 2`.

It is empty where the update fails. -/
def updateWritten (config : Config) (pq : .pq ≤ fork) (update : BeaconState preset fork) :
    Finset ValidatorIndex :=
  match processAttestingSetUpdate config update pq with
  | .ok after => heldCore pq after (getCurrentEpoch update + 2)
  | .error _ => ∅

/-- The stake that one update admits: its written core outside the core it reads. -/
def coreAdmittedAt (config : Config) (pq : .pq ≤ fork) (update : BeaconState preset fork) : ℕ :=
  stake (effectiveBalanceNat update) (updateWritten config pq update \ updateRead pq update)

/-- The members that one update displaces: still candidates, but outside the core it writes. -/
abbrev updateDisplaced (config : Config) (pq : .pq ≤ fork) (update : BeaconState preset fork) :
    Finset ValidatorIndex :=
  (updateRead pq update).filter fun v =>
    v ∉ updateWritten config pq update ∧
      leftCandidates update (getCurrentEpoch update + 2) v = false

/-- The stake that one update displaces from the core it reads. -/
def coreDisplacedAt (config : Config) (pq : .pq ≤ fork) (update : BeaconState preset fork) : ℕ :=
  stake (effectiveBalanceNat update) (updateDisplaced config pq update)

/-- The members an update drops that are still active at the epoch it writes: those it popped.

A slashed member keeps its seat until its exit epoch, so an update can pop it too. -/
noncomputable def updatePopped (config : Config) (pq : .pq ≤ fork)
    (update : BeaconState preset fork) : Finset ValidatorIndex := by
  classical
  exact (updateRead pq update \ updateWritten config pq update).filter fun v =>
    ∃ validator, update.validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator (getCurrentEpoch update + 2) = true

/-- The stake that one update pops from the core it reads, slashed or not. -/
noncomputable def corePoppedAt (config : Config) (pq : .pq ≤ fork)
    (update : BeaconState preset fork) : ℕ :=
  stake (effectiveBalanceNat update) (updatePopped config pq update)

/-- The slashed stake that leaves the core one update reads: it left the candidates slashed. -/
def coreDepartedSlashedAt (pq : .pq ≤ fork) (update : BeaconState preset fork) : ℕ :=
  stake (effectiveBalanceNat update) ((updateRead pq update).filter fun v =>
    leftCandidates update (getCurrentEpoch update + 2) v = true ∧ slashedIn update v = true)

/-- The unslashed stake that leaves the core one update reads: it exited or is not active. -/
def coreDepartedUnslashedAt (pq : .pq ≤ fork) (update : BeaconState preset fork) : ℕ :=
  stake (effectiveBalanceNat update) ((updateRead pq update).filter fun v =>
    leftCandidates update (getCurrentEpoch update + 2) v = true ∧ slashedIn update v = false)

/-! ## The budget of one update -/

/-- A step keeps the effective balance that it admits. -/
private theorem admitSteps_valued {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {core reached : List ValidatorIndex} {budget remaining : Gwei}
    {entered : List (ValidatorIndex × Gwei)}
    (steps : AdmitSteps config state epoch core budget entered reached remaining) :
    ∀ p ∈ entered, effectiveBalanceAt state p.1 = .ok p.2 := by
  induction steps with
  | nil => simp
  | cons _ balanceOk _ _ _ ih =>
    intro p member
    rcases List.mem_cons.mp member with rfl | member
    · exact balanceOk
    · exact ih p member

/-- The admitted indices weigh at most the balances that the loop charges for them. -/
private theorem stake_names_le {state : BeaconState preset fork} :
    ∀ entered : List (ValidatorIndex × Gwei),
      (∀ p ∈ entered, effectiveBalanceAt state p.1 = .ok p.2) →
      stake (effectiveBalanceNat state) (entered.map (·.1)).toFinset ≤ coreBalanceSum entered
  | [], _ => by simp [stake, coreBalanceSum]
  | p :: rest, valued => by
    have ih := stake_names_le rest fun q member => valued q (List.mem_cons_of_mem _ member)
    have head : effectiveBalanceNat state p.1 = p.2.toNat := by
      simp [effectiveBalanceNat, valued p List.mem_cons_self]
    have split := stake_union_le (w := effectiveBalanceNat state) {p.1}
      (rest.map (·.1)).toFinset
    rw [List.map_cons, List.toFinset_cons, Finset.insert_eq]
    have single : stake (effectiveBalanceNat state) {p.1} = p.2.toNat := by simp [stake, head]
    have sum : coreBalanceSum (p :: rest) = p.2.toNat + coreBalanceSum rest := by
      simp [coreBalanceSum]
    omega

/-- Ring PQ `get_core_rank` sorts first by checked balance deficit. -/
private theorem rank_deficit {state : BeaconState preset fork} {epoch : Epoch}
    {index : ValidatorIndex} {rank : Gwei × Nat × ValidatorIndex}
    (read : getCoreRank state epoch index = .ok rank) :
    rank.1.toNat + effectiveBalanceNat state index =
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  unfold getCoreRank at read
  obtain ⟨balance, balanceOk, read⟩ := bind_ok_iff.mp read
  unfold coreRank at read
  obtain ⟨_, -, read⟩ := bind_ok_iff.mp read
  obtain ⟨deficit, diff, read⟩ := bind_ok_iff.mp read
  cases read
  simp only [liftArith, mapError_ok_iff, subChecked_ok_iff] at diff
  simp only [effectiveBalanceNat, balanceOk]
  omega

/-- An entrant into a full core outranks the validator it replaces, so it weighs as much or more.
-/
private theorem lowest_le {config : Config} {state : BeaconState preset fork} {epoch : Epoch}
    {core : List ValidatorIndex} {index lowest : ValidatorIndex} {balance : Gwei}
    (full : config.CORE_SIZE.toNat ≤ core.length)
    (admitted : canEnterCore config state epoch core index = .ok true)
    (lowestOk : getLowestBalanceCoreValidator state epoch core = .ok lowest)
    (balanceOk : effectiveBalanceAt state index = .ok balance) :
    effectiveBalanceNat state lowest ≤ balance.toNat := by
  unfold canEnterCore at admitted
  simp only [Nat.not_lt.mpr full, ↓reduceIte, lowestOk, bind_ok_iff] at admitted
  obtain ⟨chosen, same, a, ra, b, rb, before⟩ := admitted
  obtain rfl : lowest = chosen := Except.ok.inj same
  have ha := rank_deficit ra
  have hb := rank_deficit rb
  simp only [effectiveBalanceNat, balanceOk] at ha
  have le : a.1.toNat ≤ b.1.toNat := by
    simp [coreRankBefore, pure, Except.pure] at before
    rcases before with lt | ⟨eq, -⟩
    · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt)
    · rw [eq]
  omega

/-- Each member that admission steps remove weighs at most an index they admit and keep.

A removed member was replaced by an entrant of at least its balance.

That entrant stays, or was itself replaced by a heavier one, and so on. -/
private theorem admitSteps_displaced_by {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {core reached : List ValidatorIndex} {budget remaining : Gwei}
    {entered : List (ValidatorIndex × Gwei)}
    (steps : AdmitSteps config state epoch core budget entered reached remaining) :
    ∀ v ∈ core, v ∉ reached →
      ∃ p ∈ entered, p.1 ∈ reached ∧
        effectiveBalanceNat state v ≤ effectiveBalanceNat state p.1 := by
  induction steps with
  | nil => exact fun v member gone => absurd member gone
  | @cons core next reached budget remaining balance index rest admitted balanceOk _ enteredOk _
      ih =>
    have weight : effectiveBalanceNat state index = balance.toNat := by
      simp [effectiveBalanceNat, balanceOk]
    have inNext : index ∈ next := by
      rcases enterCore_eq enteredOk with ⟨-, rfl⟩ | ⟨-, lowest, -, rfl⟩ <;>
        exact List.mem_insert_iff.mpr (.inl rfl)
    -- The entrant of this step stays, or a later admitted index outweighs it.
    have carried : ∃ p ∈ (index, balance) :: rest, p.1 ∈ reached ∧
        balance.toNat ≤ effectiveBalanceNat state p.1 := by
      by_cases stays : index ∈ reached
      · exact ⟨(index, balance), List.mem_cons_self, stays, weight.ge⟩
      · obtain ⟨p, member, kept, le⟩ := ih index inNext stays
        exact ⟨p, List.mem_cons_of_mem _ member, kept, weight ▸ le⟩
    intro v member gone
    by_cases inNextV : v ∈ next
    · obtain ⟨p, inRest, kept, le⟩ := ih v inNextV gone
      exact ⟨p, List.mem_cons_of_mem _ inRest, kept, le⟩
    · -- This step removed `v`: the core was full and `v` was its lowest member.
      rcases enterCore_eq enteredOk with ⟨-, rfl⟩ | ⟨full, lowest, lowestOk, rfl⟩
      · exact absurd (List.mem_insert_iff.mpr (.inr member)) inNextV
      · have isLowest : v = lowest := by
          by_contra other
          exact inNextV (List.mem_insert_iff.mpr (.inr ((List.mem_erase_of_ne other).mpr member)))
        subst isLowest
        have le := lowest_le full admitted lowestOk balanceOk
        obtain ⟨p, inList, kept, le'⟩ := carried
        exact ⟨p, inList, kept, le.trans le'⟩

/-- The entrants of a core are outside it. -/
private theorem not_mem_of_getCoreEntrants {state : BeaconState preset fork} {epoch : Epoch}
    {core candidates entrants : List ValidatorIndex}
    (computed : getCoreEntrants state epoch core candidates = .ok entrants) :
    ∀ index ∈ entrants, index ∉ core := by
  unfold getCoreEntrants at computed
  obtain ⟨ranked, rankedOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨each, rfl⟩ := filterMapM_except_ok rankedOk
  intro index member
  obtain ⟨rank, ranked, rfl⟩ := List.mem_map.mp member
  obtain ⟨candidate, inside, value⟩ :=
    List.mem_filterMap.mp ((Base.mergeSort_perm _ _).mem_iff.mp ranked)
  have step := each candidate inside
  rw [value] at step
  revert step
  split
  · intro step; cases step
  rename_i outside
  intro step
  obtain ⟨validator, -, step⟩ := bind_ok_iff.mp step
  split at step
  · cases step
  obtain ⟨returned, rankOk, step⟩ := bind_ok_iff.mp step
  cases step
  unfold coreRank at rankOk
  obtain ⟨_, -, rankOk⟩ := bind_ok_iff.mp rankOk
  obtain ⟨_, -, rankOk⟩ := bind_ok_iff.mp rankOk
  cases rankOk
  exact fun inCore => outside (List.elem_iff.mpr inCore)

/-- A previous core member that has not left the candidates is a candidate. -/
private theorem mem_candidates_of_left_false {state : BeaconState preset fork} {epoch : Epoch}
    {candidates : List ValidatorIndex}
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates) {v : ValidatorIndex}
    (stays : leftCandidates state epoch v = false) : v ∈ candidates := by
  unfold leftCandidates at stays
  split at stays
  · rename_i validator read
    have active : isActiveValidator validator epoch = true := by
      cases h : isActiveValidator validator epoch <;> simp_all
    have unslashed : validator.slashed = false := by
      cases h : validator.slashed <;> simp_all
    exact mem_getAttestingCandidates candidatesOk read active unslashed
  · cases stays

/-- `update_core`'s departed balance is the stake of the read core outside the candidates. -/
private theorem coreBalanceSum_left_le {state : BeaconState preset fork}
    {candidates previous : List ValidatorIndex} {left : List (ValidatorIndex × Gwei)}
    (names : left.map (·.1) = (previous.filter
      (!((previous.filter (candidates.contains ·)).eraseDups).contains ·)).eraseDups)
    (valued : ∀ p ∈ left, effectiveBalanceAt state p.1 = .ok p.2) :
    coreBalanceSum left ≤
      stake (effectiveBalanceNat state) (previous.toFinset.filter (· ∉ candidates)) := by
  unfold coreBalanceSum stake
  have values : left.map (·.2.toNat) = (left.map (·.1)).map (effectiveBalanceNat state) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p member
    simp [effectiveBalanceNat, valued p member]
  rw [values, names]
  have nodup := nodup_eraseDups (previous.filter
    (!((previous.filter (candidates.contains ·)).eraseDups).contains ·))
  rw [← List.sum_toFinset _ nodup]
  apply Finset.sum_le_sum_of_subset
  intro v member
  obtain ⟨inPrevious, notKept⟩ := List.mem_filter.mp
    (List.mem_eraseDups.mp (List.mem_toFinset.mp member))
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inPrevious, fun candidate => ?_⟩
  have stays : v ∈ (previous.filter (candidates.contains ·)).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨inPrevious, by simpa using candidate⟩)
  simp only [Bool.not_eq_true'] at notKept
  have found : ((previous.filter (candidates.contains ·)).eraseDups).contains v = true :=
    List.elem_iff.mpr stays
  rw [found] at notKept
  cases notKept

/-- **One `update_core`'s ledger.**

What it admits, plus the balance it keeps, is at most its budget.

The budget is the carried balance, the churn and the stake of the read core that left.

The same holds for what it displaces from the read core.

Each displaced member also weighs at most an index that the update admits and keeps. -/
theorem updateCore_ledger {config : Config} {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} {epoch previousEpoch : Epoch} {previousSet : AttestingSet preset}
    {candidates core : List ValidatorIndex}
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : updateCore config state pq epoch candidates = .ok (after, core))
    (previousEpochOk : liftArith (Uint64.subChecked epoch 1) = .ok previousEpoch)
    (previousOk : getAttestingSet state pq previousEpoch = .ok previousSet)
    {churn : ℕ} (churnLe : ∀ limit, getCoreEntryChurnLimitBeforeDrift config state = .ok limit →
      limit.toNat ≤ churn) :
    stake (effectiveBalanceNat state) (core.toFinset \ previousSet.core.data.toList.toFinset) +
        (after.coreEntryBalance pq).toNat ≤
      (state.coreEntryBalance pq).toNat + churn + stake (effectiveBalanceNat state)
        (previousSet.core.data.toList.toFinset.filter (leftCandidates state epoch · = true)) ∧
    stake (effectiveBalanceNat state) (previousSet.core.data.toList.toFinset.filter fun v =>
        v ∉ core.toFinset ∧ leftCandidates state epoch v = false) +
        (after.coreEntryBalance pq).toNat ≤
      (state.coreEntryBalance pq).toNat + churn + stake (effectiveBalanceNat state)
        (previousSet.core.data.toList.toFinset.filter (leftCandidates state epoch · = true)) ∧
    ∀ v ∈ previousSet.core.data.toList.toFinset, v ∉ core.toFinset →
      leftCandidates state epoch v = false →
      ∃ e ∈ core.toFinset, e ∉ previousSet.core.data.toList.toFinset ∧
        effectiveBalanceNat state v ≤ effectiveBalanceNat state e := by
  obtain ⟨previousEpoch', previousSet', left, previousEpochOk', previousOk', names, valued,
    cases⟩ := updateCore_budget computed
  obtain rfl : previousEpoch' = previousEpoch :=
    Except.ok.inj (previousEpochOk'.symm.trans previousEpochOk)
  obtain rfl : previousSet' = previousSet := Except.ok.inj (previousOk'.symm.trans previousOk)
  set P := previousSet'.core.data.toList.toFinset with hP
  set K := (previousSet'.core.data.toList.filter (candidates.contains ·)).eraseDups with hK
  have inK : ∀ v ∈ P, leftCandidates state epoch v = false → v ∈ K := fun v member stays =>
    List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp member,
      by simpa using mem_candidates_of_left_false candidatesOk stays⟩)
  have KinP : ∀ v ∈ K, v ∈ P := fun v member =>
    List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_eraseDups.mp member)).1
  -- The departed balance is at most the stake of the read core that left the candidates.
  have leftLe : coreBalanceSum left ≤ stake (effectiveBalanceNat state)
      (P.filter (leftCandidates state epoch · = true)) := by
    refine (coreBalanceSum_left_le names valued).trans (stake_mono fun v member => ?_)
    obtain ⟨inP, out⟩ := Finset.mem_filter.mp member
    refine Finset.mem_filter.mpr ⟨inP, ?_⟩
    cases h : leftCandidates state epoch v
    · exact absurd (mem_candidates_of_left_false candidatesOk h) out
    · rfl
  rcases cases with ⟨-, rfl, leakEq⟩ | ⟨-, churn', budget, entrants, admitted, churnOk',
      budgetEq, entrantsOk, admittedOk, rfl⟩
  · -- During a leak the core is the kept core: nothing enters and nothing is displaced.
    have member : ∀ v, v ∈ (K.mergeSort).toFinset ↔ v ∈ K := fun v => by
      rw [List.mem_toFinset, (List.mergeSort_perm _ _).mem_iff]
    have admEmpty : (K.mergeSort).toFinset \ P = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr fun v m => KinP v ((member v).mp m)
    have dispEmpty : P.filter (fun v => v ∉ (K.mergeSort).toFinset ∧
        leftCandidates state epoch v = false) = ∅ :=
      Finset.filter_false_of_mem fun v inP ⟨gone, stays⟩ => gone ((member v).mpr (inK v inP stays))
    have kept := Nat.min_le_left ((state.coreEntryBalance pq).toNat + coreBalanceSum left)
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
    rw [← leakEq] at kept
    refine ⟨?_, ?_, fun v inP gone stays => absurd ((member v).mpr (inK v inP stays)) gone⟩
    · rw [admEmpty]
      simp only [stake_empty]
      omega
    · rw [dispEmpty]
      simp only [stake_empty]
      omega
  · obtain ⟨entered, remaining, prefixEq, steps, stop⟩ := admitEntrants_budget admittedOk
    have spent := steps.budget_eq
    have charged := churnLe churn' churnOk'
    have keptLe : (after.coreEntryBalance pq).toNat + coreBalanceSum entered ≤ budget.toNat := by
      unfold coreBalanceSum
      rcases stop with ⟨-, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, -, -, -, h⟩
      · rw [h]; simp only [show (0 : Gwei).toNat = 0 from rfl]; omega
      · rw [h]; simp only [show (0 : Gwei).toNat = 0 from rfl]; omega
      · rw [h]; omega
    have member : ∀ v, v ∈ (admitted.mergeSort).toFinset ↔ v ∈ admitted := fun v => by
      rw [List.mem_toFinset, (List.mergeSort_perm _ _).mem_iff]
    -- Every admitted index outside the read core was entered by the loop.
    have admLe : stake (effectiveBalanceNat state) ((admitted.mergeSort).toFinset \ P) ≤
        coreBalanceSum entered := by
      refine (stake_mono fun v m => ?_).trans (stake_names_le entered (admitSteps_valued steps))
      obtain ⟨inCore, outside⟩ := Finset.mem_sdiff.mp m
      rcases steps.members v ((member v).mp inCore) with old | ⟨p, inEntered, rfl⟩
      · exact absurd (KinP _ old) outside
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, inEntered, rfl⟩)
    -- Every displaced member was in the kept core that the loop starts from.
    have dispLe : stake (effectiveBalanceNat state) (P.filter fun v =>
        v ∉ (admitted.mergeSort).toFinset ∧ leftCandidates state epoch v = false) ≤
        coreBalanceSum entered := by
      have bound := steps.displaced_le (P.filter (leftCandidates state epoch · = false))
        fun v m => inK v (Finset.mem_filter.mp m).1 (Finset.mem_filter.mp m).2
      refine (stake_mono fun v m => ?_).trans bound
      obtain ⟨inP, gone, stays⟩ := Finset.mem_filter.mp m
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inP, stays⟩,
        fun inAdmitted => gone ((member v).mpr inAdmitted)⟩
    have entrantsOut := not_mem_of_getCoreEntrants entrantsOk
    refine ⟨by omega, by omega, fun v inP gone stays => ?_⟩
    obtain ⟨p, inEntered, kept, le⟩ := admitSteps_displaced_by steps v (inK v inP stays)
      fun inAdmitted => gone ((member v).mpr inAdmitted)
    -- The entrant is a candidate outside the kept core, so it is outside the read core.
    have entrant : p.1 ∈ entrants := List.mem_of_mem_take
      (prefixEq ▸ List.mem_map.mpr ⟨p, inEntered, rfl⟩)
    refine ⟨p.1, (member p.1).mpr kept, fun inP' => entrantsOut p.1 entrant ?_, le⟩
    exact List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp inP',
      by simpa using mem_of_getCoreEntrants entrantsOk p.1 entrant⟩)

/-- The stake of a list's members is at most the sum over the list. -/
private theorem stake_toFinset_le {w : ValidatorIndex → ℕ} :
    ∀ list : List ValidatorIndex, stake w list.toFinset ≤ (list.map w).sum
  | [] => by simp [stake]
  | a :: rest => by
    have rest' := stake_toFinset_le (w := w) rest
    unfold stake at rest' ⊢
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases member : a ∈ rest.toFinset
    · rw [Finset.insert_eq_of_mem member]
      omega
    · rw [Finset.sum_insert member]
      omega

/-- A validator of the core read that did not leave the candidates is in the registry and active.
-/
private theorem active_of_left_false {state : BeaconState preset fork} {epoch : Epoch}
    {v : ValidatorIndex} (stays : leftCandidates state epoch v = false) :
    ∃ validator, state.validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator epoch = true := by
  unfold leftCandidates at stays
  split at stays
  · rename_i validator read
    refine ⟨validator, read, ?_⟩
    cases h : isActiveValidator validator epoch <;> simp_all
  · cases stays

/-- The ledger of `compute_core_indices_and_update_churn` (pq-orbit 5f07d0fe8).

What it admits, plus the balance it keeps, is at most the carried balance and the churn.

So is what it displaces; the stake that left the candidates no longer funds either.

Jointly, what it admits, twice what it pops and the balance it keeps fit the same budget.

It pops the previous members that it drops while they are still active, slashed ones too.

Each displaced member weighs at most an entrant that the update admits and keeps.

That is `computeCoreIndicesFrom_cut`.

The size and repeat premises are not read. -/
theorem computeCoreIndicesFrom_ledger {config : Config} {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} {epoch previousEpoch : Epoch} {previousSet : AttestingSet preset}
    {candidates core : List ValidatorIndex}
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (previousEpochOk : liftArith (Uint64.subChecked epoch 1) = .ok previousEpoch)
    (previousOk : getAttestingSet state pq previousEpoch = .ok previousSet)
    (_small : previousSet.core.data.size ≤ config.CORE_SIZE.toNat)
    (_stored : AttestingSetsNodup state)
    {churn : ℕ} (churnLe : ∀ limit, getCoreEntryChurnLimit config state = .ok limit →
      limit.toNat ≤ churn) :
    stake (effectiveBalanceNat state) (core.toFinset \ previousSet.core.data.toList.toFinset) +
        (after.coreEntryBalance pq).toNat ≤
      (state.coreEntryBalance pq).toNat + churn + stake (effectiveBalanceNat state)
        (previousSet.core.data.toList.toFinset.filter (leftCandidates state epoch · = true)) ∧
    stake (effectiveBalanceNat state) (previousSet.core.data.toList.toFinset.filter fun v =>
        v ∉ core.toFinset ∧ leftCandidates state epoch v = false) +
        (after.coreEntryBalance pq).toNat ≤
      (state.coreEntryBalance pq).toNat + churn + stake (effectiveBalanceNat state)
        (previousSet.core.data.toList.toFinset.filter (leftCandidates state epoch · = true)) ∧
    (∀ popped : Finset ValidatorIndex, (∀ v ∈ popped, v ∈ previousSet.core.data.toList ∧ v ∉ core ∧
        ∃ validator, state.validators.data[v.toNat]? = some validator ∧
          isActiveValidator validator epoch = true) →
      stake (effectiveBalanceNat state) (core.toFinset \ previousSet.core.data.toList.toFinset) +
          2 * stake (effectiveBalanceNat state) popped + (after.coreEntryBalance pq).toNat ≤
        (state.coreEntryBalance pq).toNat + churn) ∧
    ∀ v ∈ previousSet.core.data.toList.toFinset, v ∉ core.toFinset →
      leftCandidates state epoch v = false →
      ∃ e ∈ core.toFinset, e ∉ previousSet.core.data.toList.toFinset ∧
        effectiveBalanceNat state v ≤ effectiveBalanceNat state e := by
  obtain ⟨previousEpoch', previousSet', displaced, admitted, previousEpochOk', previousOk', leaves,
    -, -, -, coreFrom, spends⟩ := computeCoreIndicesFrom_leaves computed
  obtain rfl : previousEpoch = previousEpoch' :=
    Except.ok.inj (previousEpochOk.symm.trans previousEpochOk')
  obtain rfl : previousSet = previousSet' := Except.ok.inj (previousOk.symm.trans previousOk')
  -- The update spends at most the carried balance and the churn.
  have spent : (admitted.map (effectiveBalanceNat state)).sum +
      2 * (displaced.map (effectiveBalanceNat state)).sum + (after.coreEntryBalance pq).toNat ≤
      (state.coreEntryBalance pq).toNat + churn := by
    rcases spends with ⟨rfl, rfl, rfl⟩ | ⟨limit, churnOk, spends⟩
    · simp
    · have := churnLe limit churnOk
      omega
  have admittedLe : stake (effectiveBalanceNat state)
      (core.toFinset \ previousSet.core.data.toList.toFinset) ≤
      (admitted.map (effectiveBalanceNat state)).sum := by
    refine (stake_mono fun v member => ?_).trans (stake_toFinset_le admitted)
    obtain ⟨inCore, outside⟩ := Finset.mem_sdiff.mp member
    rcases coreFrom v (List.mem_toFinset.mp inCore) with entered | old
    · exact List.mem_toFinset.mpr entered
    · exact absurd (List.mem_toFinset.mpr old) outside
  -- A member dropped while still active was displaced by the walk, which charges it twice.
  have joint : ∀ popped : Finset ValidatorIndex, (∀ v ∈ popped,
      v ∈ previousSet.core.data.toList ∧ v ∉ core ∧
        ∃ validator, state.validators.data[v.toNat]? = some validator ∧
          isActiveValidator validator epoch = true) →
      stake (effectiveBalanceNat state) (core.toFinset \ previousSet.core.data.toList.toFinset) +
          2 * stake (effectiveBalanceNat state) popped + (after.coreEntryBalance pq).toNat ≤
        (state.coreEntryBalance pq).toNat + churn := by
    intro popped inside
    have poppedLe : stake (effectiveBalanceNat state) popped ≤
        (displaced.map (effectiveBalanceNat state)).sum := by
      refine (stake_mono fun v member => ?_).trans (stake_toFinset_le displaced)
      obtain ⟨inPrevious, gone, active⟩ := inside v member
      exact List.mem_toFinset.mpr ((leaves v inPrevious gone).resolve_right (not_not.mpr active))
    omega
  have displacedLe := joint (previousSet.core.data.toList.toFinset.filter fun v =>
    v ∉ core.toFinset ∧ leftCandidates state epoch v = false) fun v member => by
      obtain ⟨inPrevious, gone, stays⟩ := Finset.mem_filter.mp member
      exact ⟨List.mem_toFinset.mp inPrevious, fun inCore => gone (List.mem_toFinset.mpr inCore),
        active_of_left_false stays⟩
  refine ⟨by omega, by omega, joint, fun v inPrevious gone stays => ?_⟩
  obtain ⟨e, inCore, outside, le⟩ := computeCoreIndicesFrom_cut candidatesOk computed
    previousEpochOk previousOk (List.mem_toFinset.mp inPrevious)
    (fun inCore => gone (List.mem_toFinset.mpr inCore)) (active_of_left_false stays)
  exact ⟨e, List.mem_toFinset.mpr inCore, fun inPrevious' => outside
    (List.mem_toFinset.mp inPrevious'), le⟩

/-- **One attesting-set update's ledger** (L8(i′) for one update).

The update at `u`'s epoch `E` reads the core of `E + 1` and writes the core of `E + 2`.

What it admits, plus the balance it keeps, is at most a budget.

The budget is the balance it carries, its churn, and the slashed and unslashed core stake that left.

So is what it displaces, and each displaced member weighs at most an entrant that it keeps.

Jointly, what it admits, twice what it pops and the balance it keeps fit its carry and churn.

That is the spend of pq-orbit 5f07d0fe8, with no departures term. -/
theorem processAttestingSetUpdate_ledger {config : Config}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) {update after : BeaconState preset fork}
    {pq : .pq ≤ fork} (computed : processAttestingSetUpdate config update pq = .ok after)
    {churn : ℕ} (churnLe : ∀ limit, getCoreEntryChurnLimit config update = .ok limit →
      limit.toNat ≤ churn) (sized : AttestingSetsSized config update)
    (nodup : AttestingSetsNodup update) :
    (getCurrentEpoch update).toNat + 2 < 2 ^ 64 ∧
    updateWritten config pq update = heldCore pq after (getCurrentEpoch update + 2) ∧
    coreAdmittedAt config pq update + (after.coreEntryBalance pq).toNat ≤
      (update.coreEntryBalance pq).toNat + churn + coreDepartedSlashedAt pq update +
        coreDepartedUnslashedAt pq update ∧
    coreDisplacedAt config pq update + (after.coreEntryBalance pq).toNat ≤
      (update.coreEntryBalance pq).toNat + churn + coreDepartedSlashedAt pq update +
        coreDepartedUnslashedAt pq update ∧
    coreAdmittedAt config pq update + 2 * corePoppedAt config pq update +
        (after.coreEntryBalance pq).toNat ≤ (update.coreEntryBalance pq).toNat + churn ∧
    ∀ v ∈ updateDisplaced config pq update, ∃ e ∈ updateWritten config pq update \
      updateRead pq update, effectiveBalanceNat update v ≤ effectiveBalanceNat update e := by
  have writtenEq : updateWritten config pq update =
      heldCore pq after (getCurrentEpoch update + 2) := by
    unfold updateWritten
    rw [computed]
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
  obtain ⟨previousEpoch, previous, previousEpochOk, previousOk, -, -⟩ :=
    computeCoreIndicesFrom_bounds coreOk
  -- The epoch written is the current one plus two, and the one read is one before it.
  obtain ⟨sum, sumOk, oneOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
  have sumEq := (addChecked_ok_iff.mp sumOk).2
  have epochEq := (addChecked_ok_iff.mp oneOk).2
  rw [lookahead] at sumEq
  simp only [UInt64.toNat_one] at sumEq epochEq
  have previousEq := (Uint64.subChecked_ok_iff.mp (mapError_ok_iff.mp previousEpochOk)).2
  simp only [UInt64.toNat_one] at previousEq
  have fits : (getCurrentEpoch update).toNat + 2 < 2 ^ 64 := by
    have := epoch.toNat_lt
    omega
  have epochIs : epoch = getCurrentEpoch update + 2 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega)
  have previousIs : previousEpoch = getCurrentEpoch update + 1 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega)
  subst epochIs previousIs
  -- The written set holds the new core.
  have coreEq : written.core.data.toList = core := by
    unfold computeAttestingSet at writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨storedCore, storedOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    simp only [pure, Except.pure, Except.ok.injEq] at writtenOk
    subst writtenOk
    exact toAttestingSetIndices_ok storedOk
  have read : getAttestingSet { { update with coreEntryBalance := fun _ => kept } with
      attestingSets := fun _ => ring } pq (getCurrentEpoch update + 2) = .ok written := by
    unfold getAttestingSet
    dsimp only
    rw [readCircular_writeCircular ringOk]
    simp [writtenEpoch, bind, Except.bind, pure, Except.pure]
  have writtenSet : updateWritten config pq update = core.toFinset := by
    rw [writtenEq, heldCore_of_ok read, coreEq]
  have readSet : updateRead pq update = previous.core.data.toList.toFinset :=
    heldCore_of_ok previousOk
  obtain ⟨admitted, displaced, joint, cut⟩ := computeCoreIndicesFrom_ledger candidatesOk coreOk
    previousEpochOk previousOk (sized pq _ _ previousOk).1 nodup (churn := churn) churnLe
  -- The stake that left splits into its slashed and unslashed parts.
  have split : stake (effectiveBalanceNat update) (previous.core.data.toList.toFinset.filter
      (leftCandidates update (getCurrentEpoch update + 2) · = true)) ≤
      coreDepartedSlashedAt pq update + coreDepartedUnslashedAt pq update := by
    unfold coreDepartedSlashedAt coreDepartedUnslashedAt
    rw [readSet]
    refine (stake_mono fun v member => ?_).trans (stake_union_le _ _)
    obtain ⟨inP, gone⟩ := Finset.mem_filter.mp member
    cases h : slashedIn update v
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inP, gone, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inP, gone, h⟩)
  refine ⟨fits, writtenEq, ?_, ?_, ?_, ?_⟩
  · unfold coreAdmittedAt
    rw [writtenSet, readSet]
    exact admitted.trans (by omega)
  · unfold coreDisplacedAt updateDisplaced
    rw [writtenSet, readSet]
    exact displaced.trans (by omega)
  · unfold coreAdmittedAt corePoppedAt
    rw [writtenSet, readSet]
    refine joint (updatePopped config pq update) fun v member => ?_
    unfold updatePopped at member
    obtain ⟨dropped, active⟩ := Finset.mem_filter.mp member
    rw [writtenSet, readSet] at dropped
    obtain ⟨inPrevious, gone⟩ := Finset.mem_sdiff.mp dropped
    exact ⟨List.mem_toFinset.mp inPrevious, fun inCore => gone (List.mem_toFinset.mpr inCore),
      active⟩
  · intro v member
    unfold updateDisplaced at member
    rw [writtenSet, readSet] at member ⊢
    obtain ⟨inP, gone, stays⟩ := Finset.mem_filter.mp member
    obtain ⟨e, inCore, outside, le⟩ := cut v inP gone stays
    exact ⟨e, Finset.mem_sdiff.mpr ⟨inCore, outside⟩, le⟩

/-! ## The updates of a run -/

/-- A state at which `update_core` runs for a run from the source, at any depth.

It is the input of the attesting-set update of a slot that ends an epoch.

The slot starts at a state that a run from the source reaches.

`UpdateInputWithin` is the same with the near window's epoch bound. -/
def UpdateInputOn (config : Config) (checks : SignatureChecks)
    (source update : BeaconState preset fork) : Prop :=
  ∃ (state : BeaconState preset fork) (slotRun : AdvanceSlotRun config checks state) (next : _),
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) ∧
    processEpoch config checks slotRun.cached = .ok slotRun.epoched ∧
    EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .attestingSetUpdate) slotRun.cached update ∧
    EpochStage.action config checks .attestingSetUpdate update = .ok next

/-- An update input of a run from a source with sized sets reads sized sets. -/
theorem UpdateInputOn.sized {config : Config} {checks : SignatureChecks}
    {source update : BeaconState preset fork}
    (input : UpdateInputOn config checks source update)
    (sized : AttestingSetsSized config source) : AttestingSetsSized config update := by
  obtain ⟨_, slotRun, _, ⟨run⟩, -, head, -⟩ := input
  exact (run.attestingSetsSized sized).of_stagesBefore slotRun head

/-- An update input of a run from a source whose sets repeat no member reads such sets. -/
theorem UpdateInputOn.nodup {config : Config} {checks : SignatureChecks}
    {source update : BeaconState preset fork}
    (input : UpdateInputOn config checks source update)
    (nodup : AttestingSetsNodup source) : AttestingSetsNodup update := by
  obtain ⟨_, slotRun, _, ⟨run⟩, -, head, -⟩ := input
  exact (run.attestingSetsNodup nodup).of_stagesBefore slotRun head

/-- The cores that a state holds: those of its previous, current and next epochs. -/
def heldCores (pq : .pq ≤ fork) (state : BeaconState preset fork) : Finset ValidatorIndex :=
  heldCore pq state (getCurrentEpoch state - 1) ∪ heldCore pq state (getCurrentEpoch state) ∪
    heldCore pq state (getCurrentEpoch state + 1)

/-- The stake that a list of updates admits, each at its own effective balances. -/
abbrev coreAdmittedSum (config : Config) (pq : .pq ≤ fork)
    (updates : List (BeaconState preset fork)) : ℕ :=
  (updates.map (coreAdmittedAt config pq)).sum

/-- The entry churn limit at the update input, zero if the read fails. -/
def coreEntryLimitAt (config : Config) (update : BeaconState preset fork) : ℕ :=
  match getCoreEntryChurnLimit config update with
  | .ok limit => limit.toNat
  | .error _ => 0

/-- Sum of the individual limits, including unused allowance during a leak. -/
abbrev coreEntryLimitSum (config : Config) (updates : List (BeaconState preset fork)) : ℕ :=
  (updates.map (coreEntryLimitAt config)).sum

/-- The stake that a list of updates displaces, each at its own effective balances. -/
abbrev coreDisplacedSum (config : Config) (pq : .pq ≤ fork)
    (updates : List (BeaconState preset fork)) : ℕ :=
  (updates.map (coreDisplacedAt config pq)).sum

/-- The stake that a list of updates pops, each at its own effective balances. -/
noncomputable abbrev corePoppedSum (config : Config) (pq : .pq ≤ fork)
    (updates : List (BeaconState preset fork)) : ℕ :=
  (updates.map (corePoppedAt config pq)).sum

/-- An update pops each member that it displaces, since a candidate is still active. -/
theorem updateDisplaced_subset_updatePopped (config : Config) (pq : .pq ≤ fork)
    (update : BeaconState preset fork) :
    updateDisplaced config pq update ⊆ updatePopped config pq update := by
  intro v member
  obtain ⟨read, gone, stays⟩ := Finset.mem_filter.mp member
  unfold updatePopped
  exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨read, gone⟩, active_of_left_false stays⟩

/-- A list of updates pops at least the stake that it displaces. -/
theorem coreDisplacedSum_le_corePoppedSum (config : Config) (pq : .pq ≤ fork)
    (updates : List (BeaconState preset fork)) :
    coreDisplacedSum config pq updates ≤ corePoppedSum config pq updates := by
  induction updates with
  | nil => simp [coreDisplacedSum, corePoppedSum]
  | cons u rest ih =>
    have one : coreDisplacedAt config pq u ≤ corePoppedAt config pq u :=
      stake_mono (updateDisplaced_subset_updatePopped config pq u)
    simp only [coreDisplacedSum, corePoppedSum, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The slashed core stake that leaves the cores a list of updates reads. -/
abbrev coreDepartedSlashedSum (pq : .pq ≤ fork) (updates : List (BeaconState preset fork)) : ℕ :=
  (updates.map (coreDepartedSlashedAt pq)).sum

/-- The unslashed core stake that leaves the cores a list of updates reads. -/
abbrev coreDepartedUnslashedSum (pq : .pq ≤ fork) (updates : List (BeaconState preset fork)) :
    ℕ :=
  (updates.map (coreDepartedUnslashedAt pq)).sum

/-- An update of a run, at the run's state `mid` at an epoch boundary.

The run contains the slot step from `mid` that runs the epoch.

Its next slot starts an epoch, so `processEpochIfLastSlot` ran `processEpoch` on that step.

`update` is the input of that slot's attesting-set update, and `next` its output. -/
def Run.UpdateAt {config : Config} {checks : SignatureChecks}
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (mid update : BeaconState preset fork) : Prop :=
  ∃ (slotRun : AdvanceSlotRun config checks mid) (next : BeaconState preset fork)
    (computed : advanceSlotAcross config checks ⟨fork, mid⟩ = .ok ⟨fork, slotRun.result⟩),
    run.Contains (Step.slot computed) ∧
    slotRun.next % preset.SLOTS_PER_EPOCH = 0 ∧
    processEpoch config checks slotRun.cached = .ok slotRun.epoched ∧
    EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .attestingSetUpdate) slotRun.cached update ∧
    EpochStage.action config checks .attestingSetUpdate update = .ok next

/-- The core that the `i`-th update of a run from the source reads.

The first update reads the source's own next core.

Each later update reads the core that the update before it wrote. -/
def chainRead (config : Config) (pq : .pq ≤ fork) (source : BeaconState preset fork)
    (updates : List (BeaconState preset fork)) (i : ℕ) : Finset ValidatorIndex :=
  if i = 0 then heldCore pq source (getCurrentEpoch source + 1)
  else match updates[i - 1]? with
    | some u => updateWritten config pq u
    | none => ∅

/-- An update appended after the `i`-th keeps what the `i`-th reads. -/
theorem chainRead_append {config : Config} {pq : .pq ≤ fork} {source : BeaconState preset fork}
    {updates : List (BeaconState preset fork)} {i : ℕ} (u : BeaconState preset fork)
    (within : i ≤ updates.length) :
    chainRead config pq source (updates ++ [u]) i = chainRead config pq source updates i := by
  unfold chainRead
  split
  · rfl
  · rw [List.getElem?_append_left (by omega)]

/-- The update after the last reads the core that the last one wrote. -/
theorem chainRead_append_length {config : Config} {pq : .pq ≤ fork}
    {source : BeaconState preset fork} (updates : List (BeaconState preset fork))
    (u : BeaconState preset fork) :
    chainRead config pq source (updates ++ [u]) (updates.length + 1) =
      updateWritten config pq u := by
  unfold chainRead
  simp

/-- **The ledger of the core updates of a run from a source to a state, from PQ.**

`updates` lists the attesting-set updates of the run's epoch-boundary slots, in the run's order.

The departures are the slashed and unslashed core stake that left the cores they read.

Every stake of an update is read at the effective balances of its input.

That input comes after the epoch's effective-balance update, before its attesting-set update.

The admitted and the displaced stake are each bounded by the budget, separately, not jointly. -/
structure Run.CoreLedger {config : Config} {checks : SignatureChecks} (pq : .pq ≤ fork)
    {source : BeaconState preset fork} {last : ForkedBeaconState preset}
    (run : Run config checks ⟨fork, source⟩ last) (state : BeaconState preset fork) (churn : ℕ)
    (updates : List (BeaconState preset fork)) : Prop where
  /-- One update for each epoch that the run crosses. -/
  length : (getCurrentEpoch source).toNat + updates.length = (getCurrentEpoch state).toNat
  /-- The `i`-th update runs at the epoch `c + i`, so the epochs are distinct and increasing. -/
  epochAt : ∀ i (h : i < updates.length),
    (getCurrentEpoch updates[i]).toNat = (getCurrentEpoch source).toNat + i
  /-- The `i`-th update is that of the run's step from its state `mid` at that boundary. -/
  onRun : ∀ i (h : i < updates.length), ∃ mid, Run.UpdateAt run mid updates[i] ∧
    getCurrentEpoch mid = getCurrentEpoch updates[i] ∧
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, mid⟩)
  /-- The first update reads the source's next core, and each later one the core written before.
  -/
  readAt : ∀ i (h : i < updates.length),
    updateRead pq updates[i] = chainRead config pq source updates i
  /-- The state's next core is the last core written, or the source's next core. -/
  lastNext : heldCore pq state (getCurrentEpoch state + 1) =
    chainRead config pq source updates updates.length
  /-- Each displaced member weighs at most an entrant that its update admits and keeps. -/
  cut : ∀ u ∈ updates, ∀ v ∈ updateDisplaced config pq u,
    ∃ e ∈ updateWritten config pq u \ updateRead pq u,
      effectiveBalanceNat u v ≤ effectiveBalanceNat u e
  /-- The admitted stake and the bank left fit the source's bank, the churn and the departures. -/
  admitted : coreAdmittedSum config pq updates + (state.coreEntryBalance pq).toNat ≤
    (source.coreEntryBalance pq).toNat + updates.length * churn +
      coreDepartedSlashedSum pq updates + coreDepartedUnslashedSum pq updates
  /-- The displaced stake and the bank left fit the same budget. -/
  displaced : coreDisplacedSum config pq updates + (state.coreEntryBalance pq).toNat ≤
    (source.coreEntryBalance pq).toNat + updates.length * churn +
      coreDepartedSlashedSum pq updates + coreDepartedUnslashedSum pq updates
  /-- Admissions use the limits at the update inputs, with one opening credit. -/
  admitted_limits : coreAdmittedSum config pq updates + (state.coreEntryBalance pq).toNat ≤
    (source.coreEntryBalance pq).toNat + coreEntryLimitSum config updates +
      coreDepartedSlashedSum pq updates + coreDepartedUnslashedSum pq updates
  /-- The same limits bound displacements separately. -/
  displaced_limits : coreDisplacedSum config pq updates + (state.coreEntryBalance pq).toNat ≤
    (source.coreEntryBalance pq).toNat + coreEntryLimitSum config updates +
      coreDepartedSlashedSum pq updates + coreDepartedUnslashedSum pq updates
  /-- The admitted stake, twice the popped stake and the bank left fit the bank and limits.

  That is the spend of pq-orbit 5f07d0fe8, telescoped over the run.

  No departure funds an entrant, slashed or not. -/
  popped : coreAdmittedSum config pq updates + 2 * corePoppedSum config pq updates +
      (state.coreEntryBalance pq).toNat ≤
    (source.coreEntryBalance pq).toNat + coreEntryLimitSum config updates
  /-- The limits read sum to at most `d` times the churn bound.

  Each limit is within it inside the induction; only the sum is kept here. -/
  limits : coreEntryLimitSum config updates ≤ updates.length * churn
  /-- A member of a core that the state holds was in one the source holds, or an update admitted it.
  -/
  covered : ∀ v ∈ heldCores pq state, v ∈ heldCores pq source ∨
    ∃ u ∈ updates, v ∈ updateWritten config pq u \ updateRead pq u

/-- The admitted stake, twice the displaced stake and the bank left fit the bank and limits.

An update pops each member that it displaces, so `Run.CoreLedger.popped` pays for them. -/
theorem Run.CoreLedger.spent {config : Config} {checks : SignatureChecks} {pq : .pq ≤ fork}
    {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates) :
    coreAdmittedSum config pq updates + 2 * coreDisplacedSum config pq updates +
        (state.coreEntryBalance pq).toNat ≤
      (source.coreEntryBalance pq).toNat + coreEntryLimitSum config updates := by
  have := coreDisplacedSum_le_corePoppedSum config pq updates
  have := ledger.popped
  omega

/-- **A member that leaves the next core over a ledger's run was dropped by one of its updates.**

The source's next core is the chain's first read, and the state's next core its last write.

So the least update after which the member is out read it and did not write it. -/
theorem Run.CoreLedger.departed {config : Config} {checks : SignatureChecks} {pq : .pq ≤ fork}
    {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : ℕ}
    {updates : List (BeaconState preset fork)} {v : ValidatorIndex}
    (ledger : Run.CoreLedger pq run state churn updates)
    (start : v ∈ heldCore pq source (getCurrentEpoch source + 1))
    (gone : v ∉ heldCore pq state (getCurrentEpoch state + 1)) :
    ∃ i, ∃ h : i < updates.length,
      v ∈ updateRead pq updates[i] ∧ v ∉ updateWritten config pq updates[i] := by
  classical
  have first : v ∈ chainRead config pq source updates 0 := by simpa [chainRead] using start
  have out : ∃ k, v ∉ chainRead config pq source updates k :=
    ⟨updates.length, by rw [← ledger.lastNext]; exact gone⟩
  set k := Nat.find out with hk
  have kOut : v ∉ chainRead config pq source updates k := Nat.find_spec out
  have kPos : 0 < k := Nat.pos_of_ne_zero fun zero => kOut (zero ▸ first)
  have kLe : k ≤ updates.length := Nat.find_min' out (by rw [← ledger.lastNext]; exact gone)
  have before : v ∈ chainRead config pq source updates (k - 1) := by
    by_contra h
    exact Nat.find_min out (by omega : k - 1 < k) h
  have lt : k - 1 < updates.length := by omega
  refine ⟨k - 1, lt, ?_, ?_⟩
  · rw [ledger.readAt (k - 1) lt]; exact before
  · have written :
        chainRead config pq source updates k = updateWritten config pq updates[k - 1] := by
      unfold chainRead
      simp [show k ≠ 0 by omega, List.getElem?_eq_getElem lt]
    rw [← written]; exact kOut

/-- A step that keeps the epoch, the sets and the bank keeps the ledger. -/
private theorem Run.CoreLedger.keep {config : Config} {checks : SignatureChecks}
    {pq : .pq ≤ fork} {source m result : BeaconState preset fork}
    {after : ForkedBeaconState preset} {pre : Run config checks ⟨fork, source⟩ ⟨fork, m⟩}
    {churn : ℕ} {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq pre m churn updates) (step : Step config checks ⟨fork, m⟩ after)
    (epochEq : getCurrentEpoch result = getCurrentEpoch m)
    (sets : ∀ e, getAttestingSet result pq e = getAttestingSet m pq e)
    (bank : result.coreEntryBalance = m.coreEntryBalance) :
    Run.CoreLedger pq (.snoc pre step) result churn updates := by
  have cores : heldCores pq result = heldCores pq m := by
    unfold heldCores
    rw [epochEq, heldCore_congr (sets _), heldCore_congr (sets _), heldCore_congr (sets _)]
  refine ⟨by rw [epochEq]; exact ledger.length, ledger.epochAt, fun i h => ?_, ledger.readAt,
    by rw [epochEq, heldCore_congr (sets _)]; exact ledger.lastNext, ledger.cut,
    by rw [bank]; exact ledger.admitted, by rw [bank]; exact ledger.displaced,
    by rw [bank]; exact ledger.admitted_limits, by rw [bank]; exact ledger.displaced_limits,
    by rw [bank]; exact ledger.popped, ledger.limits, by rw [cores]; exact ledger.covered⟩
  obtain ⟨mid, ⟨slotRun, next, computed, contains, rest⟩, epochMid, reach⟩ := ledger.onRun i h
  exact ⟨mid, ⟨slotRun, next, computed, .earlier contains step, rest⟩, epochMid, reach⟩

/-- The ledger of a run from a source, by induction on its steps. -/
private theorem Run.coreLedgerAux {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source : BeaconState preset fork} {last : ForkedBeaconState preset}
    (run : Run config checks ⟨fork, source⟩ last)
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source)
    {churn : ℕ} (churns : ∀ update, UpdateInputOn config checks source update →
      ∀ limit, getCoreEntryChurnLimit config update = .ok limit → limit.toNat ≤ churn) :
    ∀ state : BeaconState preset fork, last = ⟨fork, state⟩ →
      ∃ updates, Run.CoreLedger pq run state churn updates := by
  induction run with
  | nil =>
    intro state same
    cases same
    refine ⟨[], ⟨by simp, fun i h => absurd h (by simp), fun i h => absurd h (by simp),
      fun i h => absurd h (by simp), by simp [chainRead], by simp,
      by simp [coreAdmittedSum, coreDepartedSlashedSum, coreDepartedUnslashedSum],
      by simp [coreDisplacedSum, coreDepartedSlashedSum, coreDepartedUnslashedSum],
      by simp [coreAdmittedSum, coreEntryLimitSum, coreDepartedSlashedSum,
        coreDepartedUnslashedSum],
      by simp [coreDisplacedSum, coreEntryLimitSum, coreDepartedSlashedSum,
        coreDepartedUnslashedSum],
      by simp [coreAdmittedSum, corePoppedSum, coreEntryLimitSum],
      by simp [coreEntryLimitSum], fun v member => .inl member⟩⟩
  | @snoc middle last pre step ih =>
    intro state same
    obtain ⟨f, m⟩ := middle
    have forkEq : fork = f := (Run.fork_eq_of_pq pre pq).symm
    subst forkEq
    obtain ⟨updates, ledger⟩ := ih m rfl
    cases step with
    | block engine signed due computed =>
      cases same
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
      have frame := frame_processBlock blockRun.processedOk
      have sets : SetsKept m blockRun.processed := setsKept_processBlock blockRun.processedOk
      exact ⟨updates, ledger.keep _ (by simp only [getCurrentEpoch, frame.slot])
        (sets.getAttestingSet_eq pq) (processBlock_coreEntryBalance blockRun.processedOk)⟩
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨fork, advanced⟩) pq upgraded
      cases same
      obtain ⟨slotRun, rfl⟩ := advanceSlot_steps advancedOk
      obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
      have cachedSlot : slotRun.cached.slot = m.slot := by rw [cachedEq]
      have cached : SetsKept m slotRun.cached := by rw [cachedEq]; exact .of_eq
      have cachedBank : slotRun.cached.coreEntryBalance = m.coreEntryBalance := by rw [cachedEq]
      have nextSlot := slotRun.next_toNat
      have resultEpoch := getCurrentEpoch_toNat slotRun.result
      have midEpochNat := getCurrentEpoch_toNat m
      have resultSlot : slotRun.result.slot = slotRun.next := rfl
      obtain ⟨lastSlot, epochedOk⟩ | ⟨notLast, kept⟩ :=
        processEpochIfLastSlot_cases slotRun.epochedOk
      · have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
        obtain ⟨update, next, head, updated, tail⟩ :=
          processEpoch_cut .attestingSetUpdate epochedOk
        have headSets : SetsKept slotRun.cached update :=
          head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
            fun k member _ _ ok => setsKept_epochStage (fun same => by
              subst same; exact absurd member (by decide)) ok
        have slot := (stepKeeps_epochTrace altair head).2.1
        have headBank : update.coreEntryBalance = slotRun.cached.coreEntryBalance :=
          coreKept_epochTrace (by decide) head
        have tailBank : slotRun.epoched.coreEntryBalance = next.coreEntryBalance :=
          coreKept_epochTrace (by decide) tail
        have edge := EpochStage.action_cases.mp updated
        simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
        have input : UpdateInputOn config checks source update :=
          ⟨m, slotRun, next, ⟨pre⟩, epochedOk, head, updated⟩
        obtain ⟨fits, writtenEq, admitted, displaced, joint, cut⟩ :=
          processAttestingSetUpdate_ledger lookahead edge (churn := coreEntryLimitAt config update)
            (fun limit ok => by simp [coreEntryLimitAt, ok])
            (input.sized sized) (input.nodup nodup)
        have limitLe : coreEntryLimitAt config update ≤ churn := by
          unfold coreEntryLimitAt
          split
          · exact churns update input _ (by assumption)
          · exact Nat.zero_le _
        have updateEpoch : getCurrentEpoch update = getCurrentEpoch m := by
          simp only [getCurrentEpoch, slot, cachedSlot]
        rw [updateEpoch] at fits writtenEq
        -- The slot moves to the next epoch.
        have divides : preset.SLOTS_PER_EPOCH.toNat ∣ slotRun.next.toNat := by
          have := congrArg UInt64.toNat lastSlot
          rw [UInt64.toNat_mod] at this
          exact Nat.dvd_of_mod_eq_zero this
        have moved : (getCurrentEpoch slotRun.result).toNat = (getCurrentEpoch m).toNat + 1 := by
          rw [resultEpoch, resultSlot, nextSlot, Nat.succ_div, midEpochNat]
          simp only [nextSlot ▸ divides, ↓reduceIte]
        set E := getCurrentEpoch m with hE
        have plusOne : (E + 1).toNat = E.toNat + 1 := by
          rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
        have plusTwo : (E + 2).toNat = E.toNat + 2 := by
          rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
        have R1 : getCurrentEpoch slotRun.result = E + 1 := UInt64.toNat_inj.mp (by omega)
        have R0 : getCurrentEpoch slotRun.result - 1 = E := UInt64.toNat_inj.mp (by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
            rw [UInt64.toNat_one]; omega)), UInt64.toNat_one]
          omega)
        have R2 : getCurrentEpoch slotRun.result + 1 = E + 2 := UInt64.toNat_inj.mp (by
          rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega), plusTwo]
          omega)
        -- The result holds the sets of `E` and `E + 1` that `m` holds, and the written core.
        have keptAt : ∀ e : Epoch, e.toNat % 3 ≠ (E.toNat + 2) % 3 →
            heldCore pq slotRun.result e = heldCore pq m e := by
          intro e other
          apply heldCore_congr
          have kept := getAttestingSet_processEpoch_of_ne lookahead three pq epochedOk (e := e)
            (by simp only [getCurrentEpoch, cachedSlot]; exact other)
          rw [(SetsKept.of_eq (state := slotRun.epoched) (after := slotRun.result)
            ).getAttestingSet_eq, kept, cached.getAttestingSet_eq]
        have atE := keptAt E (by omega)
        have atE1 := keptAt (E + 1) (by rw [plusOne]; omega)
        have atE2 : heldCore pq slotRun.result (E + 2) = updateWritten config pq update := by
          rw [writtenEq]
          apply heldCore_congr
          have tailSets : SetsKept next slotRun.epoched :=
            tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
              fun k member _ _ ok => setsKept_epochStage (fun same => by
                subst same; exact absurd member (by decide)) ok
          rw [(SetsKept.of_eq (state := slotRun.epoched) (after := slotRun.result)
            ).getAttestingSet_eq, tailSets.getAttestingSet_eq]
        -- The update reads `m`'s next core, which the ledger names.
        have readEq : updateRead pq update = chainRead config pq source updates updates.length := by
          unfold updateRead
          rw [updateEpoch, ← ledger.lastNext]
          apply heldCore_congr
          rw [headSets.getAttestingSet_eq, cached.getAttestingSet_eq]
        have mCores : ∀ v, v ∈ heldCore pq m E ∨ v ∈ heldCore pq m (E + 1) →
            v ∈ heldCores pq m := by
          intro v member
          unfold heldCores
          rcases member with member | member
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ member)
          · exact Finset.mem_union_right _ member
        have bankNat : (slotRun.result.coreEntryBalance pq).toNat =
            (next.coreEntryBalance pq).toNat := by
          show (slotRun.epoched.coreEntryBalance pq).toNat = _
          rw [tailBank]
        have bankNat' : (update.coreEntryBalance pq).toNat = (m.coreEntryBalance pq).toNat := by
          rw [headBank, cachedBank]
        have lift : ∀ v, (v ∈ heldCores pq source ∨
            ∃ u ∈ updates, v ∈ updateWritten config pq u \ updateRead pq u) →
            (v ∈ heldCores pq source ∨
              ∃ u ∈ updates ++ [update], v ∈ updateWritten config pq u \ updateRead pq u) := by
          intro v member
          rcases member with old | ⟨u, inUpdates, inU⟩
          · exact .inl old
          · exact .inr ⟨u, List.mem_append_left _ inUpdates, inU⟩
        have mul : (updates.length + 1) * churn = updates.length * churn + churn :=
          Nat.succ_mul _ _
        have length : (updates ++ [update]).length = updates.length + 1 := by simp
        have sumL : coreEntryLimitSum config (updates ++ [update]) =
            coreEntryLimitSum config updates + coreEntryLimitAt config update := by
          simp [coreEntryLimitSum]
        have sumA : coreAdmittedSum config pq (updates ++ [update]) =
            coreAdmittedSum config pq updates + coreAdmittedAt config pq update := by
          simp [coreAdmittedSum]
        have sumD : coreDisplacedSum config pq (updates ++ [update]) =
            coreDisplacedSum config pq updates + coreDisplacedAt config pq update := by
          simp [coreDisplacedSum]
        have sumP : corePoppedSum config pq (updates ++ [update]) =
            corePoppedSum config pq updates + corePoppedAt config pq update := by
          simp [corePoppedSum]
        have sumS : coreDepartedSlashedSum pq (updates ++ [update]) =
            coreDepartedSlashedSum pq updates + coreDepartedSlashedAt pq update := by
          simp [coreDepartedSlashedSum]
        have sumU : coreDepartedUnslashedSum pq (updates ++ [update]) =
            coreDepartedUnslashedSum pq updates + coreDepartedUnslashedAt pq update := by
          simp [coreDepartedUnslashedSum]
        -- An index of the longer list is an old index, or the new update's.
        have index : ∀ i (h : i < (updates ++ [update]).length),
            (∃ old : i < updates.length, (updates ++ [update])[i] = updates[i]) ∨
              (i = updates.length ∧ (updates ++ [update])[i] = update) := by
          intro i h
          by_cases old : i < updates.length
          · exact .inl ⟨old, List.getElem_append_left old⟩
          · have : i = updates.length := by simp at h; omega
            subst this
            exact .inr ⟨rfl, by simp⟩
        have epochs := ledger.length
        rw [← hE] at epochs
        refine ⟨updates ++ [update], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [length]
          omega
        · intro i h
          rcases index i h with ⟨old, eq⟩ | ⟨rfl, eq⟩
          · rw [eq]
            exact ledger.epochAt i old
          · rw [eq, updateEpoch]
            omega
        · intro i h
          rcases index i h with ⟨old, eq⟩ | ⟨rfl, eq⟩
          · rw [eq]
            obtain ⟨mid, ⟨slotRun', next', computed', contains, rest⟩, epochMid, reach⟩ :=
              ledger.onRun i old
            exact ⟨mid, ⟨slotRun', next', computed', .earlier contains _, rest⟩, epochMid, reach⟩
          · rw [eq]
            exact ⟨m, ⟨slotRun, next, computed, .last pre _, lastSlot, epochedOk, head, updated⟩,
              updateEpoch.symm, ⟨pre⟩⟩
        · intro i h
          rcases index i h with ⟨old, eq⟩ | ⟨rfl, eq⟩
          · rw [eq, chainRead_append update old.le]
            exact ledger.readAt i old
          · rw [eq, chainRead_append update le_rfl]
            exact readEq
        · rw [R2, atE2, length]
          exact (chainRead_append_length updates update).symm
        · intro u member
          rcases List.mem_append.mp member with old | new
          · exact ledger.cut u old
          · rw [List.mem_singleton.mp new]
            exact cut
        · rw [sumA, sumS, sumU, length, mul, bankNat]
          have := ledger.admitted
          omega
        · rw [sumD, sumS, sumU, length, mul, bankNat]
          have := ledger.displaced
          omega
        · rw [sumA, sumS, sumU, sumL, bankNat]
          have := ledger.admitted_limits
          omega
        · rw [sumD, sumS, sumU, sumL, bankNat]
          have := ledger.displaced_limits
          omega
        · rw [sumA, sumP, sumL, bankNat]
          have := ledger.popped
          omega
        · rw [sumL, length, mul]
          have := ledger.limits
          omega
        · intro v member
          unfold heldCores at member
          rw [R0, R2, R1, atE, atE1, atE2] at member
          rcases Finset.mem_union.mp member with member | written
          · exact lift v (ledger.covered v (mCores v (Finset.mem_union.mp member)))
          · by_cases read : v ∈ updateRead pq update
            · have inNext : v ∈ heldCore pq m (E + 1) := by
                rw [ledger.lastNext, ← readEq]
                exact read
              exact lift v (ledger.covered v (mCores v (.inr inNext)))
            · exact .inr ⟨update, List.mem_append_right _ (List.mem_singleton_self _),
                Finset.mem_sdiff.mpr ⟨written, read⟩⟩
      · -- Without the epoch, the slot keeps the epoch, the sets and the bank.
        have notDivides : ¬ preset.SLOTS_PER_EPOCH.toNat ∣ slotRun.next.toNat := by
          intro divides
          apply notLast
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_mod]
          exact Nat.mod_eq_zero_of_dvd divides
        rw [resultSlot, nextSlot, Nat.succ_div] at resultEpoch
        simp only [nextSlot ▸ notDivides, ↓reduceIte, Nat.add_zero] at resultEpoch
        refine ⟨updates, ledger.keep _ (UInt64.toNat_inj.mp (by omega)) (fun e => ?_) ?_⟩
        · rw [(SetsKept.of_eq (state := slotRun.cached) (after := slotRun.result)
            (by show slotRun.epoched.forkVersions = _; rw [kept])
            (by show slotRun.epoched.attestingSets = _; rw [kept])).getAttestingSet_eq,
            cached.getAttestingSet_eq]
        · show slotRun.epoched.coreEntryBalance = _
          rw [kept, cachedBank]

/-- **The core chain of a run from a split state (L8(i′) and the displacement law).**

Take a run from PQ from a source `S` to a state `d` epochs later.

The run's `d` attesting-set updates, in its order, form a `Run.CoreLedger` with any churn bound.

So the stake they admit is at most `S`'s bank, `d · churn` and the departures.

The bank is charged once, and the stake they displace has the same bound.

The ledger ties each update to the run's own step at its epoch boundary.

The depth is any `d`. -/
theorem Run.coreLedger {config : Config} {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {source state : BeaconState preset fork}
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩)
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source)
    {churn : ℕ} (churns : ∀ update, UpdateInputOn config checks source update →
      ∀ limit, getCoreEntryChurnLimit config update = .ok limit → limit.toNat ≤ churn) :
    ∃ updates, Run.CoreLedger pq run state churn updates :=
  Run.coreLedgerAux lookahead three pq run sized nodup churns state rfl

/-- **The core chain from genesis (L8(i′) at `o + d · c`).**

For a split state that a run from genesis reaches, the ledger holds at `coreEntryChurnCap`.

The bank at the source is at most `3 * MAX_EFFECTIVE_BALANCE_IZAR` (pq-orbit 5f07d0fe8).

So over `d` updates the stake admitted is at most `3 * o + d · c` plus the core stake that left.

Here `o` is `MAX_EFFECTIVE_BALANCE_IZAR` and `c` is `coreEntryChurnCap`.

The same bounds the stake displaced. -/
theorem Run.coreLedger_of_genesis {config : Config} {checks : SignatureChecks}
    (caps : CapOrder preset) (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) (pq : .pq ≤ fork) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    -- The Izar balance cap covers every balance allowed at Electra.
    (order : .pq ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {source state : BeaconState preset fork}
    (pre : Run config checks g ⟨fork, source⟩)
    (run : Run config checks ⟨fork, source⟩ ⟨fork, state⟩) :
    ∃ updates, Run.CoreLedger pq run state (coreEntryChurnCap config preset) updates ∧
      coreAdmittedSum config pq updates ≤
        3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
          updates.length * coreEntryChurnCap config preset +
          coreDepartedSlashedSum pq updates + coreDepartedUnslashedSum pq updates ∧
      coreDisplacedSum config pq updates ≤
        3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
          updates.length * coreEntryChurnCap config preset +
          coreDepartedSlashedSum pq updates + coreDepartedUnslashedSum pq updates := by
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have churns : ∀ update, UpdateInputOn config checks source update →
      ∀ limit, getCoreEntryChurnLimit config update = .ok limit →
        limit.toNat ≤ coreEntryChurnCap config preset := by
    intro update input limit computed
    obtain ⟨mid, slotRun, next, ⟨toMid⟩, epochOk, head, updated⟩ := input
    exact runCoreChurnWithin_of_run caps pq genesis (order) (pre.append toMid) update
      ⟨mid, slotRun, next, ⟨.nil⟩, Nat.le_add_right _ _, epochOk, head, updated⟩ limit computed
  obtain ⟨updates, ledger⟩ :=
    Run.coreLedger lookahead three pq run (pre.attestingSetsSized_of_lt early)
      (pre.attestingSetsNodup_of_lt early) churns
  have opening : (source.coreEntryBalance pq).toNat ≤
    3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
    (pre.coreEntryWithin caps genesis order).le pq
  have := ledger.admitted
  have := ledger.displaced
  exact ⟨updates, ledger, by omega, by omega⟩

/-- The admitted stake and the bank left fit the source's bank and the limits read.

No departure funds an admission (pq-orbit 5f07d0fe8). -/
theorem Run.CoreLedger.admitted_le_spent {config : Config} {checks : SignatureChecks}
    {pq : .pq ≤ fork} {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates) :
    coreAdmittedSum config pq updates + (state.coreEntryBalance pq).toNat ≤
      (source.coreEntryBalance pq).toNat + coreEntryLimitSum config updates := by
  have := ledger.spent
  omega

/-- Twice the displaced stake and the bank left fit the source's bank and the limits read.

No departure funds a displacement (pq-orbit 5f07d0fe8). -/
theorem Run.CoreLedger.displaced_le_spent {config : Config} {checks : SignatureChecks}
    {pq : .pq ≤ fork} {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : ℕ}
    {updates : List (BeaconState preset fork)}
    (ledger : Run.CoreLedger pq run state churn updates) :
    2 * coreDisplacedSum config pq updates + (state.coreEntryBalance pq).toNat ≤
      (source.coreEntryBalance pq).toNat + coreEntryLimitSum config updates := by
  have := ledger.spent
  omega

end EthLib.Consensus.Models.Network
