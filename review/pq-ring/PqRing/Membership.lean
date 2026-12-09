import PqRing.Model
import EthLib.Base.Proofs.Uint64

/-!
# The ring's membership rows (lane E, #13 r565)

The core and the orbit that `processAttestingSetUpdate` writes, read against `PqRing.Model`, the
translation of consensus-specs `pq-fast/gloas-min-ring` at 1dd41bfa6 (pq-cl
`investigations/uniform-dynasties/orbit-structure.md` at [a28d10b] is the sketch it began as).

- The core holds attesting candidates of its epoch, with no duplicates (:10–14, :228–243). A
  candidate is a validator of the registry that is active at the epoch and unslashed
  (`mem_getAttestingCandidates`). Every active validator is registered, so no registration list
  is read.
- The orbit is drawn from the pool, the candidates outside the core, so it is disjoint from the
  core, and it has at most `ORBIT_SIZE` members (:12–14, :260–268).
- `coreEntryBalance` is what the admitted entrants left of the entry budget, when an entrant
  waits for more, and 0 otherwise (:202–225).
- Every core of the ring stays within `CORE_SIZE`; the core written is strictly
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

/-- An attesting candidate at `epoch` is the index of a position of the registry whose validator
is active at `epoch` and not slashed. The index is the position as `UInt64`, which wraps from
`2^64` on. -/
theorem mem_getAttestingCandidates {s : RingState preset} {i : ValidatorIndex} {epoch : Epoch} :
    i ∈ getAttestingCandidates s epoch ↔ ∃ (position : Nat) (v : Validator),
      s.beacon.validators.data[position]? = some v ∧ position.toUInt64 = i ∧
        isActiveValidator v epoch = true ∧ v.slashed = false := by
  unfold getAttestingCandidates
  simp only [List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨v, position, member, hit⟩
    have read : s.beacon.validators.data[position]? = some v := by
      simpa using List.mem_zipIdx_iff_getElem?.mp member
    split at hit
    · rename_i both
      simp only [Option.some.injEq] at hit
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at both
      exact ⟨position, v, read, hit, both.1, both.2⟩
    · cases hit
  · rintro ⟨position, v, read, rfl, active, unslashed⟩
    refine ⟨v, position, List.mem_zipIdx_iff_getElem?.mpr (by simpa using read), ?_⟩
    simp [active, unslashed]

/-- The previous core's members that are still candidates, each once: where `updateCore` starts.
`previous` is the set that `getAttestingSet` returns for the epoch before. -/
def keptCore (previous : AttestingSet) (candidates : List ValidatorIndex) : List ValidatorIndex :=
  (previous.core.filter (candidates.contains ·)).dedup

/-! ## Entry accounting -/

/-- The admissions of the entry loop, in order (7d9ddc33e). From `core`, each entrant of `entered`
either takes a free seat, when the core so far is not full, at no charge, or the core is full, the
entrant passes `canEnterCore` and `enterCore` swaps it in. The entrants that displace a member are
`paid`, a sublist of `entered`; the loop ends at `core'`. -/
inductive AdmitChain (rc : RingConfig) (s : RingState preset) :
    List ValidatorIndex → List ValidatorIndex → List ValidatorIndex → List ValidatorIndex →
      Prop where
  | nil (core : List ValidatorIndex) : AdmitChain rc s core [] [] core
  | free {core core' : List ValidatorIndex} {index : ValidatorIndex}
      {entered paid : List ValidatorIndex}
      (fits : core.length < rc.CORE_SIZE.toNat)
      (rest : AdmitChain rc s (core.insert index) entered paid core') :
      AdmitChain rc s core (index :: entered) paid core'
  | cons {core next core' : List ValidatorIndex} {index : ValidatorIndex}
      {entered paid : List ValidatorIndex}
      (full : rc.CORE_SIZE.toNat ≤ core.length)
      (admitted : canEnterCore s core index = .ok true)
      (added : enterCore s core index = .ok next)
      (rest : AdmitChain rc s next entered paid core') :
      AdmitChain rc s core (index :: entered) (index :: paid) core'

/-- A free seat takes the next entrant at no charge. -/
theorem admitEntrants_free {s : RingState preset} {core rest : List ValidatorIndex}
    {index : ValidatorIndex} {budget : Gwei} (fits : core.length < rc.CORE_SIZE.toNat) :
    admitEntrants rc s core (index :: rest) budget =
      admitEntrants rc s (core.insert index) rest budget := by
  simp only [admitEntrants, fits, ↓reduceIte]

/-- **Entry accounting, one loop.** The loop admits the entrants of a prefix `entered`, in order,
from `core` to the core it returns. Free seats take entrants at no charge; the entrants that
displace a member, `paid`, have effective balances that sum to at most the budget. It stops at the
first entrant it does not admit, with the core full:
- when it keeps a budget, the next entrant passes `canEnterCore` but its effective balance exceeds
  the budget kept, which is the budget less the paid sum;
- otherwise the entrants ran out, or the next entrant fails `canEnterCore` against a full core. -/
theorem admitEntrants_spent {s : RingState preset}
    {core entrants core' : List ValidatorIndex} {budget : Gwei} {waiting : Option Gwei}
    (computed : admitEntrants rc s core entrants budget = .ok (core', waiting)) :
    ∃ entered paid rest, entrants = entered ++ rest ∧ AdmitChain rc s core entered paid core' ∧
      paid.Sublist entered ∧
      (paid.map (effectiveBalanceOf s · |>.toNat)).sum ≤ budget.toNat ∧
      (∀ kept, waiting = some kept →
        kept.toNat = budget.toNat - (paid.map (effectiveBalanceOf s · |>.toNat)).sum ∧
        ∃ next later, rest = next :: later ∧ rc.CORE_SIZE.toNat ≤ core'.length ∧
          canEnterCore s core' next = .ok true ∧ kept < effectiveBalanceOf s next) ∧
      (waiting = none →
        rest = [] ∨ ∃ next later, rest = next :: later ∧ rc.CORE_SIZE.toNat ≤ core'.length ∧
          canEnterCore s core' next = .ok false) := by
  induction entrants generalizing core budget with
  | nil =>
    simp only [admitEntrants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    exact ⟨[], [], [], rfl, .nil _, .slnil, by simp, nofun, fun _ => .inl rfl⟩
  | cons index rest ih =>
    by_cases fits : core.length < rc.CORE_SIZE.toNat
    · -- A free seat: the entrant enters at no charge.
      rw [admitEntrants_free fits] at computed
      obtain ⟨tail, paid, later, split, chain, sub, spent, waits, stopped⟩ := ih computed
      exact ⟨index :: tail, paid, later, by rw [split]; rfl, .free fits chain, sub.cons _, spent,
        waits, stopped⟩
    have full : rc.CORE_SIZE.toNat ≤ core.length := Nat.le_of_not_lt fits
    simp only [admitEntrants, fits, ↓reduceIte, bind, Except.bind] at computed
    split at computed
    · cases computed
    rename_i can canOk
    split at computed
    · -- The entrant cannot outrank the full core: the loop stops with nothing kept.
      rename_i refused
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl⟩ := computed
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at refused
      exact ⟨[], [], index :: rest, rfl, .nil _, .slnil, by simp, nofun,
        fun _ => .inr ⟨index, rest, rfl, full, refused ▸ canOk⟩⟩
    rename_i passes
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false] at passes
    split at computed
    · -- The entrant waits: the whole budget is kept for it.
      rename_i waits
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl⟩ := computed
      refine ⟨[], [], index :: rest, rfl, .nil _, .slnil, by simp, fun kept same => ?_, nofun⟩
      cases same
      exact ⟨by simp, index, rest, rfl, full, passes ▸ canOk, waits⟩
    rename_i affords
    split at computed
    · cases computed
    rename_i entered enteredOk
    obtain ⟨tail, paid, later, split, chain, sub, spent, waiting, stopped⟩ := ih computed
    have le : effectiveBalanceOf s index ≤ budget := UInt64.not_lt.mp affords
    have subEq : (budget - effectiveBalanceOf s index).toNat =
        budget.toNat - (effectiveBalanceOf s index).toNat := UInt64.toNat_sub_of_le _ _ le
    have leNat := UInt64.le_iff_toNat_le.mp le
    refine ⟨index :: tail, index :: paid, later, by rw [split]; rfl,
      .cons full (passes ▸ canOk) enteredOk chain, sub.cons_cons _, ?_, fun kept same => ?_, stopped⟩
    · simp only [List.map_cons, List.sum_cons]
      omega
    · obtain ⟨keptEq, rest'⟩ := waiting kept same
      refine ⟨?_, rest'⟩
      simp only [List.map_cons, List.sum_cons]
      omega

/-- **`coreEntryBalance` matches the admitted entrants.** `updateCore` changes the ring only in
`coreEntryBalance`. It reads the previous set with `getAttestingSet` at the epoch before and keeps
its core's members that remain candidates. During an inactivity leak (9bc9e0553) it admits no
entrant and resets the budget to 0. Otherwise it runs the entry loop on its entrants with the
entry budget `coreEntryBalance + getCoreEntryChurnLimit`, and keeps what the loop returns for a
waiting entrant, or 0. With `admitEntrants_spent`, that is the budget less the effective balances
of the admitted entrants, exactly when the next entrant waits for more. -/
theorem updateCore_coreEntryBalance {s s' : RingState preset} {epoch : Epoch}
    {candidates core : List ValidatorIndex}
    (computed : updateCore config rc s epoch candidates = .ok (s', core)) :
    s'.beacon = s.beacon ∧ s'.attestingSets = s.attestingSets ∧
      ∃ before previous, subChecked epoch 1 = .ok before ∧
        getAttestingSet s before = .ok previous ∧
        ((isInInactivityLeak s.beacon = .ok true ∧ s'.coreEntryBalance = 0 ∧
            core = (keptCore previous candidates).mergeSort (· ≤ ·)) ∨
          (isInInactivityLeak s.beacon = .ok false ∧ ∃ churn budget admitted waiting,
            getCoreEntryChurnLimit config s = .ok churn ∧
            addChecked s.coreEntryBalance churn = .ok budget ∧
            admitEntrants rc s (keptCore previous candidates)
                (getCoreEntrants s (keptCore previous candidates) candidates) budget =
              .ok (admitted, waiting) ∧
            s'.coreEntryBalance = waiting.getD 0 ∧ core = admitted.mergeSort (· ≤ ·))) := by
  simp only [updateCore, bind, Except.bind, arith, transition, Except.mapError] at computed
  cases subOk : subChecked epoch 1 with
  | error => simp only [subOk] at computed; cases computed
  | ok before =>
  simp only [subOk] at computed
  cases previousOk : getAttestingSet s before with
  | error => simp only [previousOk] at computed; cases computed
  | ok previous =>
  simp only [previousOk] at computed
  cases leakOk : isInInactivityLeak s.beacon with
  | error => simp only [leakOk] at computed; cases computed
  | ok leak =>
  cases leak
  · simp only [leakOk, Bool.false_eq_true, ↓reduceIte] at computed
    cases churnOk : getCoreEntryChurnLimit config s with
    | error => simp only [churnOk] at computed; cases computed
    | ok churn =>
    simp only [churnOk] at computed
    cases addOk : addChecked s.coreEntryBalance churn with
    | error => simp only [addOk] at computed; cases computed
    | ok budget =>
    simp only [addOk] at computed
    cases admittedOk : admitEntrants rc s (keptCore previous candidates)
        (getCoreEntrants s (keptCore previous candidates) candidates) budget with
    | error =>
      simp only [keptCore] at admittedOk; simp only [admittedOk] at computed; cases computed
    | ok result =>
    obtain ⟨admitted, waiting⟩ := result
    simp only [keptCore] at admittedOk
    simp only [admittedOk, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    exact ⟨rfl, rfl, before, previous, rfl, previousOk,
      .inr ⟨rfl, churn, budget, admitted, waiting, rfl, addOk, admittedOk, rfl, rfl⟩⟩
  · simp only [leakOk, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
      at computed
    obtain ⟨rfl, rfl⟩ := computed
    exact ⟨rfl, rfl, before, previous, rfl, previousOk, .inl ⟨rfl, rfl, rfl⟩⟩

/-- The core that `updateCore` returns is a list it reaches from the kept core: the kept core
itself during a leak, or what the entry loop returns from it, sorted. -/
theorem updateCore_reaches {s s' : RingState preset} {epoch : Epoch}
    {candidates core : List ValidatorIndex}
    (computed : updateCore config rc s epoch candidates = .ok (s', core)) :
    ∃ before previous reached, subChecked epoch 1 = .ok before ∧
      getAttestingSet s before = .ok previous ∧ core = reached.mergeSort (· ≤ ·) ∧
      (reached = keptCore previous candidates ∨ ∃ budget waiting,
        admitEntrants rc s (keptCore previous candidates)
          (getCoreEntrants s (keptCore previous candidates) candidates) budget =
            .ok (reached, waiting)) := by
  obtain ⟨-, -, before, previous, subOk, previousOk, ⟨-, -, rfl⟩ |
    ⟨-, -, budget, admitted, waiting, -, -, admittedOk, -, rfl⟩⟩ :=
    updateCore_coreEntryBalance computed
  · exact ⟨before, previous, _, subOk, previousOk, rfl, .inl rfl⟩
  · exact ⟨before, previous, admitted, subOk, previousOk, rfl, .inr ⟨budget, waiting, admittedOk⟩⟩

/-! ## Plumbing -/

/-- The slot that `withSet` writes reads back the set written. -/
theorem setAt_withSet (s : RingState preset) (epoch : Epoch) (set : AttestingSet) :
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

/-- `computeAttestingSet`, step by step: the orbit drawn from the pool, the pool's size, and the
SSZ limit on both lists. -/
private theorem computeAttestingSet_eq {s : RingState preset} {epoch : Epoch}
    {core candidates : List ValidatorIndex} {set : AttestingSet}
    (computed : computeAttestingSet rc s epoch core candidates = .ok set) :
    ∃ orbit count, computeOrbit rc s epoch (candidates.filter (!core.contains ·)) = .ok orbit ∧
      count.toNat = (candidates.filter (!core.contains ·)).length ∧
      core.length ≤ ATTESTING_SET_LIMIT ∧ orbit.length ≤ ATTESTING_SET_LIMIT ∧
      set = ⟨epoch, core, orbit, count⟩ := by
  simp only [computeAttestingSet, bind, Except.bind, arith, Except.mapError] at computed
  cases orbitOk : computeOrbit rc s epoch (candidates.filter (!core.contains ·)) with
  | error => simp only [orbitOk] at computed; cases computed
  | ok orbit =>
  simp only [orbitOk] at computed
  cases countOk : ofNatChecked (candidates.filter (!core.contains ·)).length with
  | error => simp only [countOk] at computed; cases computed
  | ok count =>
  simp only [countOk] at computed
  split at computed
  · cases computed
  rename_i coreFits
  split at computed
  · cases computed
  rename_i orbitFits
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  exact ⟨orbit, count, rfl, (ofNatChecked_ok_iff.mp countOk).2, Nat.le_of_not_lt coreFits,
    Nat.le_of_not_lt orbitFits, computed.symm⟩

/-- `processAttestingSetUpdate`, step by step: the update epoch, the core, the orbit drawn from
the pool, the pool's size, the SSZ limit on both lists, and the one slot written. -/
theorem processAttestingSetUpdate_eq {s t : RingState preset}
    (computed : processAttestingSetUpdate config rc s = .ok t) :
    ∃ epoch s' core orbit count, updateEpoch s epoch ∧
      updateCore config rc s epoch (getAttestingCandidates s epoch) = .ok (s', core) ∧
      computeOrbit rc s' epoch ((getAttestingCandidates s epoch).filter (!core.contains ·)) =
        .ok orbit ∧
      count.toNat = ((getAttestingCandidates s epoch).filter (!core.contains ·)).length ∧
      core.length ≤ ATTESTING_SET_LIMIT ∧ orbit.length ≤ ATTESTING_SET_LIMIT ∧
      t = s'.withSet epoch ⟨epoch, core, orbit, count⟩ := by
  simp only [processAttestingSetUpdate, bind, Except.bind, arith, Except.mapError] at computed
  cases first : addChecked (getCurrentEpoch s.beacon) preset.MIN_SEED_LOOKAHEAD with
  | error => simp only [first] at computed; cases computed
  | ok lookahead =>
  cases second : addChecked lookahead 1 with
  | error => simp only [first, second] at computed; cases computed
  | ok epoch =>
  simp only [first, second] at computed
  cases coreOk : updateCore config rc s epoch (getAttestingCandidates s epoch) with
  | error => simp only [coreOk] at computed; cases computed
  | ok result =>
  obtain ⟨s', core⟩ := result
  simp only [coreOk] at computed
  cases setOk : computeAttestingSet rc s' epoch core (getAttestingCandidates s epoch) with
  | error => simp only [setOk] at computed; cases computed
  | ok set =>
  simp only [setOk, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨orbit, count, orbitOk, countEq, coreFits, orbitFits, rfl⟩ :=
    computeAttestingSet_eq setOk
  have one := (Uint64.addChecked_ok_iff.mp first).2
  have two := (Uint64.addChecked_ok_iff.mp second).2
  refine ⟨epoch, s', core, orbit, count, ?_, coreOk, orbitOk, countEq, coreFits, orbitFits,
    computed.symm⟩
  unfold updateEpoch
  rw [two, one]
  rfl

/-- `getAttestingSet` returns the empty set of the epoch, before the fork, or the ring slot. -/
theorem getAttestingSet_eq {s : RingState preset} {epoch : Epoch} {set : AttestingSet}
    (computed : getAttestingSet s epoch = .ok set) :
    set = .empty epoch ∨ set = s.setAt epoch := by
  simp only [getAttestingSet, bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · exact .inl (Except.ok.inj computed).symm
  split at computed
  · simp only [Except.ok.injEq] at computed
    exact .inr computed.symm
  · cases computed

/-- The lowest-balance core validator is a core validator. -/
theorem getLowestBalanceCoreValidator_mem {s : RingState preset}
    {core : List ValidatorIndex} {x : ValidatorIndex}
    (computed : getLowestBalanceCoreValidator s core = .ok x) : x ∈ core := by
  match core, computed with
  | first :: rest, computed =>
    simp only [getLowestBalanceCoreValidator, pure, Except.pure, Except.ok.injEq] at computed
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

/-- `enterCore` swaps the entrant in for a member of the core. -/
private theorem enterCore_eq {s : RingState preset} {core core' : List ValidatorIndex}
    {index : ValidatorIndex} (computed : enterCore s core index = .ok core') :
    ∃ x ∈ core, core' = (core.erase x).insert index := by
  simp only [enterCore, bind, Except.bind] at computed
  split at computed
  · cases computed
  rename_i x xOk
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  exact ⟨x, getLowestBalanceCoreValidator_mem xOk, computed.symm⟩

/-- A property of cores that each admission keeps, by a free seat or by a swap, holds of the core
the entry loop returns. -/
private theorem admitEntrants_of {s : RingState preset} (P : ValidatorIndex → Prop)
    (Q : List ValidatorIndex → Prop)
    (fill : ∀ {core : List ValidatorIndex} {index : ValidatorIndex}, P index → Q core →
      core.length < rc.CORE_SIZE.toNat → Q (core.insert index))
    (step : ∀ {core core' : List ValidatorIndex} {index : ValidatorIndex}, P index → Q core →
      enterCore s core index = .ok core' → Q core') :
    ∀ {core entrants core' : List ValidatorIndex} {budget : Gwei} {waiting : Option Gwei},
      Q core → (∀ i ∈ entrants, P i) →
      admitEntrants rc s core entrants budget = .ok (core', waiting) → Q core'
  | core, [], core', budget, waiting, held, _, computed => by
    simp only [admitEntrants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    exact computed.1 ▸ held
  | core, index :: rest, core', budget, waiting, held, inside, computed => by
    by_cases fits : core.length < rc.CORE_SIZE.toNat
    · rw [admitEntrants_free fits] at computed
      exact admitEntrants_of P Q fill step (fill (inside index (List.mem_cons_self ..)) held fits)
        (fun i member => inside i (List.mem_cons_of_mem _ member)) computed
    simp only [admitEntrants, fits, ↓reduceIte, bind, Except.bind] at computed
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
    exact admitEntrants_of P Q fill step
      (step (inside index (List.mem_cons_self ..)) held enteredOk)
      (fun i member => inside i (List.mem_cons_of_mem _ member)) computed

/-- The entrants of a core are candidates. -/
private theorem mem_getCoreEntrants {s : RingState preset} {core candidates : List ValidatorIndex}
    {i : ValidatorIndex} (member : i ∈ getCoreEntrants s core candidates) : i ∈ candidates := by
  unfold getCoreEntrants at member
  exact (List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp member)).1

/-- The core that `updateCore` returns holds candidates, each once. -/
private theorem updateCore_core {s s' : RingState preset} {epoch : Epoch}
    {candidates core : List ValidatorIndex}
    (computed : updateCore config rc s epoch candidates = .ok (s', core)) :
    core.Nodup ∧ ∀ i ∈ core, i ∈ candidates := by
  obtain ⟨before, previous, admitted, -, -, rfl, kept | ⟨budget, waiting, admittedOk⟩⟩ :=
    updateCore_reaches computed
  · subst kept
    exact ⟨(List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _), fun i member =>
      List.of_mem_filter (List.mem_dedup.mp ((List.mergeSort_perm _ _).mem_iff.mp member)) |>
        fun h => by simpa using h⟩
  have held := admitEntrants_of (· ∈ candidates)
    (fun core => core.Nodup ∧ ∀ i ∈ core, i ∈ candidates)
    (fun {core index} entrant ⟨nodup, inside⟩ _ => ⟨nodup.insert, fun i member => by
      rcases List.mem_insert_iff.mp member with rfl | old
      · exact entrant
      · exact inside i old⟩)
    (fun {core core' index} entrant ⟨nodup, inside⟩ entered => by
      obtain ⟨x, -, rfl⟩ := enterCore_eq entered
      exact ⟨(nodup.erase x).insert, fun i member => by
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

/-- **Core membership.** The core written for the update epoch holds attesting candidates of that
epoch (`mem_getAttestingCandidates`), each once. -/
theorem processAttestingSetUpdate_core {s t : RingState preset}
    (computed : processAttestingSetUpdate config rc s = .ok t) :
    ∃ epoch, updateEpoch s epoch ∧ (t.setAt epoch).core.Nodup ∧
      ∀ i ∈ (t.setAt epoch).core,
        i ∈ getAttestingCandidates s epoch := by
  obtain ⟨epoch, s', core, orbit, count, upd, coreOk, -, -, -, -, rfl⟩ :=
    processAttestingSetUpdate_eq computed
  obtain ⟨nodup, inside⟩ := updateCore_core coreOk
  refine ⟨epoch, upd, ?_, fun i member => ?_⟩
  · rw [setAt_withSet]
    exact nodup
  · rw [setAt_withSet] at member
    exact inside i member

/-- **Orbit membership and size.** The orbit written for the update epoch is drawn from the
pool: candidates outside the core. So it is disjoint from the core. It has
`min ORBIT_SIZE |pool|` members, at most `ORBIT_SIZE`, and `orbitCandidateCount` is `|pool|`. -/
theorem processAttestingSetUpdate_orbit {s t : RingState preset}
    (computed : processAttestingSetUpdate config rc s = .ok t) :
    ∃ epoch, updateEpoch s epoch ∧
      (∀ i ∈ (t.setAt epoch).orbit, i ∈ getAttestingCandidates s epoch ∧
        i ∉ (t.setAt epoch).core) ∧
      (t.setAt epoch).orbitCandidateCount.toNat =
        ((getAttestingCandidates s epoch).filter (!(t.setAt epoch).core.contains ·)).length ∧
      (t.setAt epoch).orbit.length =
        min rc.ORBIT_SIZE.toNat (t.setAt epoch).orbitCandidateCount.toNat ∧
      (t.setAt epoch).orbit.length ≤ rc.ORBIT_SIZE.toNat := by
  obtain ⟨epoch, s', core, orbit, count, upd, -, orbitOk, countEq, -, -, rfl⟩ :=
    processAttestingSetUpdate_eq computed
  obtain ⟨len, inPool, -⟩ := computeOrbit_spec orbitOk
  refine ⟨epoch, upd, ?_⟩
  simp only [setAt_withSet]
  refine ⟨fun i member => ?_, countEq, by rw [len, countEq],
    by rw [len]; exact Nat.min_le_left _ _⟩
  obtain ⟨candidate, outside⟩ := List.mem_filter.mp (inPool i member)
  refine ⟨candidate, fun inCore => ?_⟩
  simp [inCore] at outside

/-! ## Core size and order -/

/-- Every slot of the ring holds a core of at most `CORE_SIZE` validators. -/
def RingState.CoreBounded (rc : RingConfig) (s : RingState preset) : Prop :=
  ∀ epoch, (s.setAt epoch).core.length ≤ rc.CORE_SIZE.toNat

/-- **Core size, one step.** The core that `updateCore` returns is no longer than `CORE_SIZE` or
the previous core, whichever is longer. The previous core is the one `getAttestingSet` reads for
the epoch before. -/
theorem updateCore_length {s s' : RingState preset} {epoch : Epoch}
    {candidates core : List ValidatorIndex}
    (computed : updateCore config rc s epoch candidates = .ok (s', core)) :
    ∃ before previous, subChecked epoch 1 = .ok before ∧ getAttestingSet s before = .ok previous ∧
      core.length ≤ max rc.CORE_SIZE.toNat previous.core.length := by
  obtain ⟨before, previous, admitted, subOk, previousOk, rfl,
    kept | ⟨budget, waiting, admittedOk⟩⟩ := updateCore_reaches computed
  · -- During a leak the core is the kept core, a sublist of the previous core.
    subst kept
    refine ⟨before, previous, subOk, previousOk, ?_⟩
    rw [(List.mergeSort_perm _ _).length_eq]
    exact Nat.le_trans (Nat.le_trans (List.dedup_sublist _).length_le
      (List.filter_sublist).length_le) (Nat.le_max_right _ _)
  refine ⟨before, previous, subOk, previousOk, ?_⟩
  rw [(List.mergeSort_perm _ _).length_eq]
  have insertLe : ∀ (l : List ValidatorIndex) (a : ValidatorIndex),
      (l.insert a).length ≤ l.length + 1 := fun l a => by
    by_cases mem : a ∈ l
    · rw [List.insert_of_mem mem]; omega
    · simp [List.insert_of_not_mem mem]
  exact admitEntrants_of (fun _ => True)
    (fun core => core.length ≤ max rc.CORE_SIZE.toNat previous.core.length)
    (fun {core index} _ _ free => by
      have := insertLe core index
      omega)
    (fun {core core' index} _ held entered => by
      obtain ⟨x, mem, rfl⟩ := enterCore_eq entered
      have := insertLe (core.erase x) index
      have erased := List.length_erase_of_mem mem
      have pos := List.length_pos_of_mem mem
      omega)
    (Nat.le_trans (Nat.le_trans (List.dedup_sublist _).length_le (List.filter_sublist).length_le)
      (Nat.le_max_right _ _))
    (fun _ _ => trivial) admittedOk

/-- **Core size.** The ring starts with empty cores. -/
theorem initialRingState_coreBounded (post : BeaconState preset .pq) :
    (initialRingState post).CoreBounded rc := fun epoch => by
  simp [initialRingState, RingState.setAt, AttestingSet.empty]

/-- **Core size.** `processAttestingSetUpdate` keeps every core within `CORE_SIZE`. -/
theorem processAttestingSetUpdate_coreBounded {s t : RingState preset}
    (computed : processAttestingSetUpdate config rc s = .ok t)
    (bounded : s.CoreBounded rc) : t.CoreBounded rc := by
  obtain ⟨epoch, s', core, orbit, count, -, coreOk, -, -, -, -, rfl⟩ :=
    processAttestingSetUpdate_eq computed
  obtain ⟨-, sets, -⟩ := updateCore_coreEntryBalance coreOk
  obtain ⟨before, previous, -, previousOk, length⟩ := updateCore_length coreOk
  -- The previous core is empty before the fork, or the ring slot of the epoch before.
  have previousLe : previous.core.length ≤ rc.CORE_SIZE.toNat := by
    rcases getAttestingSet_eq previousOk with rfl | rfl
    · simp [AttestingSet.empty]
    · exact bounded before
  intro e
  simp only [RingState.setAt, RingState.withSet, Fin.getElem_fin]
  by_cases same : (ringPosition epoch).val = (ringPosition e).val
  · simp only [same, Vector.getElem_set_self]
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
  obtain ⟨epoch, s', core, orbit, count, upd, coreOk, orbitOk, -, -, -, rfl⟩ :=
    processAttestingSetUpdate_eq computed
  have nodup := (updateCore_core coreOk).1
  obtain ⟨before, previous, admitted, -, -, rfl, -⟩ := updateCore_reaches coreOk
  refine ⟨epoch, upd, ?_⟩
  simp only [setAt_withSet]
  exact ⟨((sorted_byIndex _).and nodup).imp fun ⟨le, ne⟩ => UInt64.lt_of_le_of_ne le ne,
    (computeOrbit_spec orbitOk).2.2⟩

end EthLib.Consensus.Ring
