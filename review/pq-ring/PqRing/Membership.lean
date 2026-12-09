import PqRing.Model
import EthLib.Base.Proofs.Uint64

/-!
# The ring's membership rows (lane E, #13 r565)

The core and the orbit that `processAttestingSetUpdate` writes, read against the model sketch
`PqRing.Model` (pq-cl `investigations/uniform-dynasties/orbit-structure.md` at [a28d10b]).

- The core holds registered attesting candidates of its epoch, with no duplicates (:10–14,
  :228–243).
- The orbit is drawn from the pool, the candidates outside the core, so it is disjoint from the
  core, and it has at most `ORBIT_SIZE` members (:12–14, :260–268).
- `coreEntryBalance` is what the admitted entrants left of the entry budget, when an entrant
  waits for more, and 0 otherwise (:202–225).
- Every core of the ring stays within `MAX_ACTIVE_VALIDATORS`; the core written is strictly
  increasing by index and the orbit sorted (:173–191, :243, :268).

Orbit no-duplicates is L8's (r570), and the bounds on `coreEntryBalance` are R4's.

The slot and window rows (each slot holds its epoch, reads inside and outside the window) are
R3's and are not stated here.

[a28d10b]: https://github.com/ethlabs-org/pq-cl/blob/a28d10b/investigations/uniform-dynasties/orbit-structure.md
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset} {config : Config} {rc : RingConfig}

/-- The epoch that `processAttestingSetUpdate` fixes: the current epoch plus
`MIN_SEED_LOOKAHEAD` plus one, with no overflow. -/
def updateEpoch (s : RingState preset) (epoch : Epoch) : Prop :=
  epoch.toNat = (getCurrentEpoch s.beacon).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1

/-- The attesting candidates of `s` at `epoch`, in registration order. -/
def candidatesAt (s : RingState preset) (epoch : Epoch) : List ValidatorIndex :=
  (registeredIndices s).filter (isAttestingCandidate s · epoch)

/-! ## Entry accounting -/

/-- The admissions of the entry loop, in order: from `core`, each entrant of `entered` passes
`canEnterCore` against the core so far and `enterCore` adds it, ending at `core'`. -/
inductive AdmitChain (config : Config) (s : RingState preset) :
    List ValidatorIndex → List ValidatorIndex → List ValidatorIndex → Prop where
  | nil (core : List ValidatorIndex) : AdmitChain config s core [] core
  | cons {core next core' : List ValidatorIndex} {index : ValidatorIndex}
      {entered : List ValidatorIndex}
      (admitted : canEnterCore config s core index = .ok true)
      (added : enterCore config s core index = .ok next)
      (rest : AdmitChain config s next entered core') :
      AdmitChain config s core (index :: entered) core'

/-- **Entry accounting, one loop.** The loop admits the entrants of a prefix `entered`, in order,
by `canEnterCore` and `enterCore` from `core` to the core it returns, and their effective balances
sum to at most the budget. It stops at the first entrant it does not admit:
- when it keeps a budget, the next entrant passes `canEnterCore` but its effective balance exceeds
  the budget kept, which is the budget less that sum;
- otherwise the entrants ran out, or the next entrant fails `canEnterCore`.
So `entered` is the loop's own admissions, the displaced included. -/
theorem admitEntrants_spent {s : RingState preset}
    {core entrants core' : List ValidatorIndex} {budget : Gwei} {waiting : Option Gwei}
    (computed : admitEntrants config s core entrants budget = .ok (core', waiting)) :
    ∃ entered rest, entrants = entered ++ rest ∧ AdmitChain config s core entered core' ∧
      (entered.map (effectiveBalanceOf s · |>.toNat)).sum ≤ budget.toNat ∧
      (∀ kept, waiting = some kept →
        kept.toNat = budget.toNat - (entered.map (effectiveBalanceOf s · |>.toNat)).sum ∧
        ∃ next later, rest = next :: later ∧ canEnterCore config s core' next = .ok true ∧
          kept < effectiveBalanceOf s next) ∧
      (waiting = none →
        rest = [] ∨ ∃ next later, rest = next :: later ∧
          canEnterCore config s core' next = .ok false) := by
  induction entrants generalizing core budget with
  | nil =>
    simp only [admitEntrants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    exact ⟨[], [], rfl, .nil _, by simp, nofun, fun _ => .inl rfl⟩
  | cons index rest ih =>
    simp only [admitEntrants, bind, Except.bind] at computed
    split at computed
    · cases computed
    rename_i can canOk
    split at computed
    · -- The entrant cannot outrank the core: the loop stops with nothing kept.
      rename_i refused
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl⟩ := computed
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at refused
      exact ⟨[], index :: rest, rfl, .nil _, by simp, nofun,
        fun _ => .inr ⟨index, rest, rfl, refused ▸ canOk⟩⟩
    rename_i passes
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false] at passes
    split at computed
    · -- The entrant waits: the whole budget is kept for it.
      rename_i waits
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl⟩ := computed
      refine ⟨[], index :: rest, rfl, .nil _, by simp, fun kept same => ?_, nofun⟩
      cases same
      exact ⟨by simp, index, rest, rfl, passes ▸ canOk, waits⟩
    rename_i fits
    split at computed
    · cases computed
    rename_i entered enteredOk
    obtain ⟨tail, later, split, chain, spent, waiting, stopped⟩ := ih computed
    have le : effectiveBalanceOf s index ≤ budget := UInt64.not_lt.mp fits
    have sub : (budget - effectiveBalanceOf s index).toNat =
        budget.toNat - (effectiveBalanceOf s index).toNat := UInt64.toNat_sub_of_le _ _ le
    have leNat := UInt64.le_iff_toNat_le.mp le
    refine ⟨index :: tail, later, by rw [split]; rfl, .cons (passes ▸ canOk) enteredOk chain,
      ?_, fun kept same => ?_, stopped⟩
    · simp only [List.map_cons, List.sum_cons]
      omega
    · obtain ⟨keptEq, rest'⟩ := waiting kept same
      refine ⟨?_, rest'⟩
      simp only [List.map_cons, List.sum_cons]
      omega

/-- **`coreEntryBalance` matches the admitted entrants.** `computeCore` changes the ring only in
`coreEntryBalance`. It keeps the previous core's members that remain candidates, runs the entry
loop on its entrants with the entry budget of `s`, and keeps what the loop returns for a
waiting entrant, or 0. With `admitEntrants_spent`, that is the budget less the effective
balances of the admitted entrants, exactly when the next entrant waits for more. -/
theorem computeCore_coreEntryBalance {s s' : RingState preset} {epoch : Epoch}
    {candidates core : List ValidatorIndex}
    (computed : computeCore config s epoch candidates = .ok (s', core)) :
    s'.beacon = s.beacon ∧ s'.attestingSets = s.attestingSets ∧
      ∃ before budget admitted waiting,
        subChecked epoch 1 = .ok before ∧
        getCoreEntryBudget config s = .ok budget ∧
        admitEntrants config s
            (((s.setAt before).core.filter (candidates.contains ·)).dedup)
            (getCoreEntrants s
              (((s.setAt before).core.filter (candidates.contains ·)).dedup) candidates)
            budget = .ok (admitted, waiting) ∧
        s'.coreEntryBalance = waiting.getD 0 ∧ core = admitted.mergeSort (· ≤ ·) := by
  simp only [computeCore, bind, Except.bind, arith, Except.mapError] at computed
  split at computed
  · cases computed
  rename_i before beforeOk
  split at computed
  · cases computed
  rename_i budget budgetOk
  split at computed
  · cases computed
  rename_i result admittedOk
  obtain ⟨admitted, waiting⟩ := result
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
  obtain ⟨rfl, rfl⟩ := computed
  have subOk : subChecked epoch 1 = .ok before := by
    split at beforeOk
    · cases beforeOk
    · rename_i same; cases beforeOk; exact same
  exact ⟨rfl, rfl, before, budget, admitted, waiting, subOk, budgetOk, admittedOk, rfl, rfl⟩

/-! ## Plumbing -/

/-- The slot that `withSet` writes reads back the set written. -/
private theorem setAt_withSet (s : RingState preset) (epoch : Epoch) (set : AttestingSet) :
    (s.withSet epoch set).setAt epoch = set := by
  simp [RingState.setAt, RingState.withSet]

/-- A successful `mapM` in `Except` keeps the length, and each output comes from an input. -/
private theorem mapM_ok {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
      r.length = l.length ∧ ∀ y ∈ r, ∃ x ∈ l, f x = .ok y
  | [], r, ok => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨rfl, nofun⟩
  | x :: l, r, ok => by
    simp only [List.mapM_cons, bind, Except.bind] at ok
    split at ok
    · cases ok
    rename_i y fx
    split at ok
    · cases ok
    rename_i ys rest
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    obtain ⟨len, from_⟩ := mapM_ok rest
    refine ⟨by simp [len], fun z member => ?_⟩
    rcases List.mem_cons.mp member with rfl | inner
    · exact ⟨x, List.mem_cons_self .., fx⟩
    · obtain ⟨w, wMem, wOk⟩ := from_ z inner
      exact ⟨w, List.mem_cons_of_mem _ wMem, wOk⟩

/-- `processAttestingSetUpdate`, step by step: the update epoch, the core, the orbit drawn from
the pool, the pool's size, and the one slot written. -/
private theorem processAttestingSetUpdate_eq {s t : RingState preset}
    (computed : processAttestingSetUpdate config rc s = .ok t) :
    ∃ epoch s' core orbit count, updateEpoch s epoch ∧
      computeCore config s epoch (candidatesAt s epoch) = .ok (s', core) ∧
      computeOrbit rc s' epoch ((candidatesAt s epoch).filter (!core.contains ·)) = .ok orbit ∧
      count.toNat = ((candidatesAt s epoch).filter (!core.contains ·)).length ∧
      t = s'.withSet epoch ⟨core, orbit, count, epoch⟩ := by
  simp only [processAttestingSetUpdate, bind, Except.bind, arith, Except.mapError] at computed
  cases first : addChecked (getCurrentEpoch s.beacon) preset.MIN_SEED_LOOKAHEAD with
  | error => simp only [first] at computed; cases computed
  | ok lookahead =>
  cases second : addChecked lookahead 1 with
  | error => simp only [first, second] at computed; cases computed
  | ok epoch =>
  simp only [first, second] at computed
  have cdef : (registeredIndices s).filter (fun x => isAttestingCandidate s x epoch) =
      candidatesAt s epoch := rfl
  rw [cdef] at computed
  cases coreOk : computeCore config s epoch (candidatesAt s epoch) with
  | error => simp only [coreOk] at computed; cases computed
  | ok result =>
  obtain ⟨s', core⟩ := result
  simp only [coreOk] at computed
  cases orbitOk : computeOrbit rc s' epoch ((candidatesAt s epoch).filter (!core.contains ·)) with
  | error => simp only [orbitOk] at computed; cases computed
  | ok orbit =>
  simp only [orbitOk] at computed
  cases countOk : ofNatChecked ((candidatesAt s epoch).filter (!core.contains ·)).length with
  | error => simp only [countOk] at computed; cases computed
  | ok count =>
  simp only [countOk, pure, Except.pure, Except.ok.injEq] at computed
  have one := (Uint64.addChecked_ok_iff.mp first).2
  have two := (Uint64.addChecked_ok_iff.mp second).2
  refine ⟨epoch, s', core, orbit, count, ?_, coreOk, orbitOk, (ofNatChecked_ok_iff.mp countOk).2,
    computed.symm⟩
  unfold updateEpoch
  rw [two, one]
  rfl

/-- The smallest core validator is a core validator. -/
private theorem getSmallestCoreValidatorIndex_mem {s : RingState preset}
    {core : List ValidatorIndex} {x : ValidatorIndex}
    (computed : getSmallestCoreValidatorIndex s core = .ok x) : x ∈ core := by
  match core, computed with
  | first :: rest, computed =>
    simp only [getSmallestCoreValidatorIndex, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    -- The fold only ever picks an element of the list.
    have keep : ∀ (l : List ValidatorIndex) (best : ValidatorIndex), best ∈ first :: rest →
        (∀ i ∈ l, i ∈ first :: rest) →
        l.foldl (fun best i => if ranksBelow s i best then i else best) best ∈ first :: rest := by
      intro l
      induction l with
      | nil => intro best mem _; exact mem
      | cons i l ih =>
        intro best mem inside
        simp only [List.foldl_cons]
        apply ih
        · split
          · exact inside i (List.mem_cons_self ..)
          · exact mem
        · exact fun j member => inside j (List.mem_cons_of_mem _ member)
    exact keep rest first (List.mem_cons_self ..) fun i member => List.mem_cons_of_mem _ member

/-- `enterCore` adds the entrant to the core, after removing a core member when the core is
full. -/
private theorem enterCore_eq {s : RingState preset} {core core' : List ValidatorIndex}
    {index : ValidatorIndex} (computed : enterCore config s core index = .ok core') :
    (core' = core.insert index ∧ core.length < config.MAX_ACTIVE_VALIDATORS.toNat) ∨
      (config.MAX_ACTIVE_VALIDATORS.toNat ≤ core.length ∧
        ∃ x ∈ core, core' = (core.erase x).insert index) := by
  simp only [enterCore, bind, Except.bind] at computed
  split at computed
  · rename_i full
    split at computed
    · cases computed
    rename_i x xOk
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact .inr ⟨full, x, getSmallestCoreValidatorIndex_mem xOk, computed.symm⟩
  · rename_i free
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact .inl ⟨computed.symm, Nat.lt_of_not_le free⟩

/-- A property of cores that each admission keeps holds of the core the entry loop returns. -/
private theorem admitEntrants_of {s : RingState preset} (P : ValidatorIndex → Prop)
    (Q : List ValidatorIndex → Prop)
    (step : ∀ {core core' : List ValidatorIndex} {index : ValidatorIndex}, P index → Q core →
      enterCore config s core index = .ok core' → Q core') :
    ∀ {core entrants core' : List ValidatorIndex} {budget : Gwei} {waiting : Option Gwei},
      Q core → (∀ i ∈ entrants, P i) →
      admitEntrants config s core entrants budget = .ok (core', waiting) → Q core'
  | core, [], core', budget, waiting, held, _, computed => by
    simp only [admitEntrants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    exact computed.1 ▸ held
  | core, index :: rest, core', budget, waiting, held, inside, computed => by
    simp only [admitEntrants, bind, Except.bind] at computed
    split at computed
    · cases computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      exact computed.1 ▸ held
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      exact computed.1 ▸ held
    split at computed
    · cases computed
    rename_i entered enteredOk
    exact admitEntrants_of P Q step (step (inside index (List.mem_cons_self ..)) held enteredOk)
      (fun i member => inside i (List.mem_cons_of_mem _ member)) computed

/-- The entrants of a core are candidates. -/
private theorem mem_getCoreEntrants {s : RingState preset} {core candidates : List ValidatorIndex}
    {i : ValidatorIndex} (member : i ∈ getCoreEntrants s core candidates) : i ∈ candidates := by
  unfold getCoreEntrants at member
  exact (List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp member)).1

/-- The core that `computeCore` returns holds candidates, each once. -/
private theorem computeCore_core {s s' : RingState preset} {epoch : Epoch}
    {candidates core : List ValidatorIndex}
    (computed : computeCore config s epoch candidates = .ok (s', core)) :
    core.Nodup ∧ ∀ i ∈ core, i ∈ candidates := by
  obtain ⟨-, -, before, budget, admitted, waiting, -, -, admittedOk, -, rfl⟩ :=
    computeCore_coreEntryBalance computed
  have held := admitEntrants_of (· ∈ candidates)
    (fun core => core.Nodup ∧ ∀ i ∈ core, i ∈ candidates)
    (fun {core core' index} entrant ⟨nodup, inside⟩ entered => by
      rcases enterCore_eq entered with ⟨rfl, -⟩ | ⟨-, x, -, rfl⟩
      · exact ⟨nodup.insert, fun i member => by
          rcases List.mem_insert_iff.mp member with rfl | old
          · exact entrant
          · exact inside i old⟩
      · exact ⟨(nodup.erase x).insert, fun i member => by
          rcases List.mem_insert_iff.mp member with rfl | old
          · exact entrant
          · exact inside i (List.mem_of_mem_erase old)⟩)
    ⟨List.nodup_dedup _, fun i member =>
      List.of_mem_filter (List.mem_dedup.mp member) |> fun h => by simpa using h⟩
    (fun i member => mem_getCoreEntrants member) admittedOk
  exact ⟨(List.mergeSort_perm _ _).nodup_iff.mpr held.1,
    fun i member => held.2 i ((List.mergeSort_perm _ _).mem_iff.mp member)⟩

/-- `mergeSort` by `≤` sorts. -/
private theorem sorted_byIndex (l : List ValidatorIndex) :
    (l.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun a b : ValidatorIndex => decide (a ≤ b))
    (fun a b c one two => by simp only [decide_eq_true_eq] at *; exact UInt64.le_trans one two)
    (fun a b => by simpa only [Bool.or_eq_true, decide_eq_true_eq] using UInt64.le_total a b)
    l).imp (by simp)

/-- The orbit is `min ORBIT_SIZE |pool|` draws from the pool, sorted. -/
private theorem computeOrbit_spec {s : RingState preset} {epoch : Epoch}
    {pool orbit : List ValidatorIndex} (computed : computeOrbit rc s epoch pool = .ok orbit) :
    orbit.length = min rc.ORBIT_SIZE.toNat pool.length ∧ (∀ i ∈ orbit, i ∈ pool) ∧
      orbit.Pairwise (· ≤ ·) := by
  simp only [computeOrbit, bind, Except.bind, accessor, arith, Except.mapError] at computed
  split at computed
  · cases computed
  split at computed
  · cases computed
  split at computed
  · cases computed
  rename_i drawn drawnOk
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨len, from_⟩ := mapM_ok drawnOk
  refine ⟨by rw [(List.mergeSort_perm _ _).length_eq, len, List.length_range], fun i member => ?_,
    sorted_byIndex _⟩
  obtain ⟨k, -, drawOk⟩ := from_ i ((List.mergeSort_perm _ _).mem_iff.mp member)
  split at drawOk
  · cases drawOk
  split at drawOk
  · rename_i found
    simp only [pure, Except.pure, Except.ok.injEq] at drawOk
    subst drawOk
    exact List.mem_of_getElem? found
  · cases drawOk

/-- **Core membership.** The core written for the update epoch holds registered attesting
candidates of that epoch, each once. -/
theorem processAttestingSetUpdate_core {s t : RingState preset}
    (computed : processAttestingSetUpdate config rc s = .ok t) :
    ∃ epoch, updateEpoch s epoch ∧ (t.setAt epoch).core.Nodup ∧
      ∀ i ∈ (t.setAt epoch).core,
        i ∈ registeredIndices s ∧ isAttestingCandidate s i epoch = true := by
  obtain ⟨epoch, s', core, orbit, count, upd, coreOk, -, -, rfl⟩ :=
    processAttestingSetUpdate_eq computed
  obtain ⟨nodup, inside⟩ := computeCore_core coreOk
  refine ⟨epoch, upd, ?_, fun i member => ?_⟩
  · rw [setAt_withSet]
    exact nodup
  · rw [setAt_withSet] at member
    exact List.mem_filter.mp (inside i member)

/-- **Orbit membership and size.** The orbit written for the update epoch is drawn from the
pool: registered candidates outside the core. So it is disjoint from the core. It has
`min ORBIT_SIZE |pool|` members, at most `ORBIT_SIZE`, and `orbitCandidateCount` is `|pool|`. -/
theorem processAttestingSetUpdate_orbit {s t : RingState preset}
    (computed : processAttestingSetUpdate config rc s = .ok t) :
    ∃ epoch, updateEpoch s epoch ∧
      (∀ i ∈ (t.setAt epoch).orbit, i ∈ registeredIndices s ∧
        isAttestingCandidate s i epoch = true ∧ i ∉ (t.setAt epoch).core) ∧
      (t.setAt epoch).orbitCandidateCount.toNat =
        ((candidatesAt s epoch).filter (!(t.setAt epoch).core.contains ·)).length ∧
      (t.setAt epoch).orbit.length =
        min rc.ORBIT_SIZE.toNat (t.setAt epoch).orbitCandidateCount.toNat ∧
      (t.setAt epoch).orbit.length ≤ rc.ORBIT_SIZE.toNat := by
  obtain ⟨epoch, s', core, orbit, count, upd, -, orbitOk, countEq, rfl⟩ :=
    processAttestingSetUpdate_eq computed
  obtain ⟨len, inPool, -⟩ := computeOrbit_spec orbitOk
  refine ⟨epoch, upd, ?_⟩
  simp only [setAt_withSet]
  refine ⟨fun i member => ?_, countEq, by rw [len, countEq],
    by rw [len]; exact Nat.min_le_left _ _⟩
  obtain ⟨candidate, outside⟩ := List.mem_filter.mp (inPool i member)
  obtain ⟨registered, attesting⟩ := List.mem_filter.mp candidate
  refine ⟨registered, attesting, fun inCore => ?_⟩
  simp [inCore] at outside

/-! ## Core size and order -/

/-- Every slot of the ring holds a core of at most `MAX_ACTIVE_VALIDATORS` validators. -/
def RingState.CoreBounded (config : Config) (s : RingState preset) : Prop :=
  ∀ epoch, (s.setAt epoch).core.length ≤ config.MAX_ACTIVE_VALIDATORS.toNat

/-- **Core size, one step.** The core that `computeCore` returns is no longer than
`MAX_ACTIVE_VALIDATORS` or the previous core, whichever is longer. -/
theorem computeCore_length {s s' : RingState preset} {epoch : Epoch}
    {candidates core : List ValidatorIndex}
    (computed : computeCore config s epoch candidates = .ok (s', core)) :
    ∃ before, subChecked epoch 1 = .ok before ∧
      core.length ≤ max config.MAX_ACTIVE_VALIDATORS.toNat (s.setAt before).core.length := by
  obtain ⟨-, -, before, budget, admitted, waiting, subOk, -, admittedOk, -, rfl⟩ :=
    computeCore_coreEntryBalance computed
  refine ⟨before, subOk, ?_⟩
  rw [(List.mergeSort_perm _ _).length_eq]
  have insertLe : ∀ (l : List ValidatorIndex) (a : ValidatorIndex),
      (l.insert a).length ≤ l.length + 1 := fun l a => by
    by_cases mem : a ∈ l
    · rw [List.insert_of_mem mem]; omega
    · simp [List.insert_of_not_mem mem]
  exact admitEntrants_of (fun _ => True)
    (fun core => core.length ≤ max config.MAX_ACTIVE_VALIDATORS.toNat (s.setAt before).core.length)
    (fun {core core' index} _ held entered => by
      rcases enterCore_eq entered with ⟨rfl, free⟩ | ⟨full, x, mem, rfl⟩
      · have := insertLe core index
        omega
      · have := insertLe (core.erase x) index
        have erased := List.length_erase_of_mem mem
        have pos := List.length_pos_of_mem mem
        omega)
    (Nat.le_trans (Nat.le_trans (List.dedup_sublist _).length_le (List.filter_sublist).length_le)
      (Nat.le_max_right _ _))
    (fun _ _ => trivial) admittedOk

/-- **Core size.** The ring starts with empty cores. -/
theorem initialRingState_coreBounded (post : BeaconState preset .pq) :
    (initialRingState post).CoreBounded config := fun epoch => by
  simp [initialRingState, RingState.setAt, AttestingSet.empty]

/-- **Core size.** `processAttestingSetUpdate` keeps every core within `MAX_ACTIVE_VALIDATORS`. -/
theorem processAttestingSetUpdate_coreBounded {s t : RingState preset}
    (computed : processAttestingSetUpdate config rc s = .ok t)
    (bounded : s.CoreBounded config) : t.CoreBounded config := by
  obtain ⟨epoch, s', core, orbit, count, -, coreOk, -, -, rfl⟩ :=
    processAttestingSetUpdate_eq computed
  obtain ⟨-, sets, -⟩ := computeCore_coreEntryBalance coreOk
  obtain ⟨before, -, length⟩ := computeCore_length coreOk
  intro e
  simp only [RingState.setAt, RingState.withSet, Fin.getElem_fin]
  by_cases same : (ringPosition epoch).val = (ringPosition e).val
  · simp only [same, Vector.getElem_set_self]
    have := bounded before
    simp only [RingState.setAt, Fin.getElem_fin] at this length
    omega
  · rw [Vector.getElem_set_ne _ _ same]
    simp only [sets]
    simpa only [RingState.setAt, Fin.getElem_fin] using bounded e

/-- **Order.** The core written for the update epoch is strictly increasing by index, as it has
no duplicates, and the orbit is sorted by index. -/
theorem processAttestingSetUpdate_sorted {s t : RingState preset}
    (computed : processAttestingSetUpdate config rc s = .ok t) :
    ∃ epoch, updateEpoch s epoch ∧ (t.setAt epoch).core.Pairwise (· < ·) ∧
      (t.setAt epoch).orbit.Pairwise (· ≤ ·) := by
  obtain ⟨epoch, s', core, orbit, count, upd, coreOk, orbitOk, -, rfl⟩ :=
    processAttestingSetUpdate_eq computed
  have nodup := (computeCore_core coreOk).1
  obtain ⟨-, -, before, budget, admitted, waiting, -, -, -, -, rfl⟩ :=
    computeCore_coreEntryBalance coreOk
  refine ⟨epoch, upd, ?_⟩
  simp only [setAt_withSet]
  exact ⟨((sorted_byIndex _).and nodup).imp fun ⟨le, ne⟩ => UInt64.lt_of_le_of_ne le ne,
    (computeOrbit_spec orbitOk).2.2⟩

end EthLib.Consensus.Ring
