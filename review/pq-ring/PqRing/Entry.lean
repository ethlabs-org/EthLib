import PqRing.Model
import PqRing.WellFormed

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset} {config : Config} {s : RingState preset}

/-- Sum of effective balances, in Gwei without machine-word wraparound. -/
def coreWeight (s : RingState preset) (keys : List ValidatorIndex) : Nat :=
  (keys.map fun i => (effectiveBalanceOf s i).toNat).sum

/-- Witness the gross admissions and displacements of the successful loop. Every new
member appears among the admissions and every missing member among the displacements.
Both gross weights leave room for the credit carried to the next call. -/
theorem admission_accounting {core entrants final : List ValidatorIndex} {budget : Gwei}
    {saved : Option Gwei} (ok : admitEntrants config s core entrants budget = .ok (final, saved)) :
    ∃ added removed : List ValidatorIndex,
      (∀ i ∈ final, i ∈ core ∨ i ∈ added) ∧ (∀ i ∈ core, i ∈ final ∨ i ∈ removed) ∧
      coreWeight s removed ≤ coreWeight s added ∧
      coreWeight s added + (saved.getD 0).toNat ≤ budget.toNat := by
  induction entrants generalizing core budget with
  | nil =>
    simp [admitEntrants, pure, Except.pure] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨[], [], by simp, by simp, Nat.le_refl _, by simp [coreWeight]⟩
  | cons i rest ih =>
    cases can : canEnterCore config s core i with
    | error e => simp [admitEntrants, can, bind, Except.bind] at ok
    | ok allowed =>
      cases allowed with
      | false =>
        simp [admitEntrants, can, bind, Except.bind, pure, Except.pure] at ok
        obtain ⟨rfl, rfl⟩ := ok
        exact ⟨[], [], by simp, by simp, Nat.le_refl _, by simp [coreWeight]⟩
      | true =>
        by_cases short : budget < effectiveBalanceOf s i
        · simp [admitEntrants, can, short, bind, Except.bind, pure, Except.pure] at ok
          obtain ⟨rfl, rfl⟩ := ok
          exact ⟨[], [], by simp, by simp, Nat.le_refl _, by simp [coreWeight]⟩
        · cases entered : enterCore config s core i with
          | error e => simp [admitEntrants, can, short, entered, bind, Except.bind] at ok
          | ok next =>
            simp [admitEntrants, can, short, entered, bind, Except.bind] at ok
            obtain ⟨a, r, ha, hr, hw, hb⟩ := ih ok
            have fits := Nat.le_of_not_gt (fun h => short (UInt64.lt_iff_toNat_lt.mpr h))
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr fits)] at hb
            by_cases full : config.MAX_ACTIVE_VALIDATORS.toNat ≤ core.length
            · cases smallest : getSmallestCoreValidatorIndex s core with
              | error e => simp [enterCore, full, smallest, bind, Except.bind] at entered
              | ok j =>
                have lt := Nat.not_lt.mpr full
                simp [canEnterCore, lt, smallest, bind, Except.bind, pure, Except.pure] at can
                simp [enterCore, full, smallest, bind, Except.bind, pure, Except.pure] at entered
                subst next
                refine ⟨i :: a, j :: r, ?_, ?_, ?_, ?_⟩
                · intro k hk
                  rcases ha k hk with h | h
                  · rcases List.mem_insert_iff.mp h with h | h
                    · simp [h]
                    · exact Or.inl (List.mem_of_mem_erase h)
                  · simp [h]
                · intro k hk
                  by_cases eq : k = j
                  · simp [eq]
                  · have h := hr k (List.mem_insert_of_mem ((List.mem_erase_of_ne eq).mpr hk))
                    simpa [eq] using h
                · change (effectiveBalanceOf s j).toNat + _ ≤ (effectiveBalanceOf s i).toNat + _
                  exact Nat.add_le_add (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp can)) hw
                · change (effectiveBalanceOf s i).toNat + coreWeight s a + _ ≤ _
                  omega
            · simp [enterCore, full, bind, Except.bind, pure, Except.pure] at entered
              subst next
              refine ⟨i :: a, r, ?_, ?_, ?_, ?_⟩
              · intro k hk
                simpa [or_assoc, or_left_comm, or_comm] using ha k hk
              · exact fun k hk => hr k (List.mem_insert_of_mem hk)
              · change coreWeight s r ≤ (effectiveBalanceOf s i).toNat + coreWeight s a
                omega
              · change (effectiveBalanceOf s i).toNat + coreWeight s a + _ ≤ _
                omega

/-- The successful budget read adds exactly half the ring's consolidation churn. -/
theorem entry_budget_eq {fresh budget : Gwei} (read : getCoreEntryChurnLimit config s = .ok fresh)
    (ok : arith (addChecked s.coreEntryBalance fresh) = .ok budget) :
    ∃ rate, getConsolidationChurnLimit config s = .ok rate ∧
      budget.toNat = s.coreEntryBalance.toNat + rate.toNat / 2 := by
  cases h : getConsolidationChurnLimit config s with
  | error e => simp [getCoreEntryChurnLimit, h, bind, Except.bind] at read
  | ok rate =>
    refine ⟨rate, rfl, ?_⟩
    cases (show rate / 2 = fresh by
      simpa [getCoreEntryChurnLimit, h, bind, Except.bind, pure, Except.pure] using read)
    rw [(addChecked_ok_iff.mp (mapError_ok_iff.mp ok)).2, UInt64.toNat_div]
    rfl

private theorem weight_mono {l r : List ValidatorIndex} (nd : l.Nodup) (sub : l ⊆ r) :
    coreWeight s l ≤ coreWeight s r := by
  induction l generalizing r with
  | nil => simp [coreWeight]
  | cons i l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (sub (List.mem_cons_self ..))
    have h := ih (r := pre ++ post) tail (by
      intro k hk
      have ne : k ≠ i := fun e => fresh (e ▸ hk)
      have := sub (List.mem_cons_of_mem i hk)
      simpa [ne] using this)
    simp [coreWeight, List.sum_append] at h ⊢
    omega

/-- Stake in the first list absent from the second. Repeated indices count once. -/
def missing (xs ys : List ValidatorIndex) := xs.dedup.filter (!ys.contains ·)

/-- One successful `updateCore` charges new membership and displacement separately.
Only eligible incumbents enter the displacement term. -/
theorem updateCore_turnover {epoch prev : Epoch} {set : AttestingSet} {c final : List ValidatorIndex}
    {out : RingState preset} (pred : arith (subChecked epoch 1) = .ok prev)
    (read : getAttestingSet s prev = .ok set) (ok : updateCore config s epoch c = .ok (out, final)) :
    ∃ rate, getConsolidationChurnLimit config s = .ok rate ∧
      let old := set.core
      let retained := old.filter (c.contains ·)
      let limit := s.coreEntryBalance.toNat + rate.toNat / 2
      coreWeight s (missing final old) + out.coreEntryBalance.toNat ≤ limit ∧
        coreWeight s (missing retained final) + out.coreEntryBalance.toNat ≤ limit := by
  let retained := (set.core.filter (c.contains ·)).dedup
  cases f : getCoreEntryChurnLimit config s with
  | error e => simp [updateCore, pred, read, f, bind, Except.bind] at ok
  | ok fresh =>
   cases b : arith (addChecked s.coreEntryBalance fresh) with
   | error e => simp [updateCore, pred, read, f, b, bind, Except.bind] at ok
   | ok budget =>
    obtain ⟨rate, hr, hb⟩ := entry_budget_eq f b
    cases a : admitEntrants config s retained (getCoreEntrants s retained c) budget with
    | error e =>
      dsimp [retained] at a
      simp only [updateCore, pred, read, f, b, bind, Except.bind, a] at ok
      cases ok
    | ok pair =>
      obtain ⟨last, saved⟩ := pair
      dsimp [retained] at a
      simp only [updateCore, pred, read, f, b, bind, Except.bind, a,
        pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      obtain ⟨added, removed, ha, hrm, hw, hlim⟩ := admission_accounting a
      refine ⟨rate, hr, ?_, ?_⟩
      · apply Nat.le_trans (Nat.add_le_add_right
          (weight_mono (List.Nodup.filter _ (List.nodup_dedup _)) ?_) _)
        · rw [← hb]; exact hlim
        · intro i hi
          simp at hi
          rcases ha i hi.1 with h | h
          · simp at h; exact (hi.2 h.1).elim
          · exact h
      · apply Nat.le_trans (Nat.add_le_add_right
          (weight_mono (List.Nodup.filter _ (List.nodup_dedup _)) ?_) _)
        · rw [← hb]; exact Nat.le_trans (Nat.add_le_add_right hw _) hlim
        · intro i hi
          simp at hi
          exact (hrm i (by simpa [retained] using hi.1)).resolve_left hi.2

/-- A sequence of core computations. The preceding core and accumulator link successive
calls; the beacon fields may change between calls. No assumption bounds those changes.
For an arbitrary window, `previous` and `computed` are premises. `of_updates` discharges
both from successful ring updates and the intervening field-preservation hypotheses. -/
structure CoreWindow (preset : Preset) (config : Config) (k : Nat) where
  state : Nat → RingState preset
  core : Nat → List ValidatorIndex
  epoch : Nat → Epoch
  prev : Nat → Epoch
  pred : ∀ t < k, arith (subChecked (epoch t) 1) = .ok (prev t)
  previous : ∀ t < k, ∃ set, getAttestingSet (state t) (prev t) = .ok set ∧ set.core = core t
  computed : ∀ t < k, ∃ out,
    updateCore config (state t) (epoch t)
      ((registeredIndices (state t)).filter (isAttestingCandidate (state t) · (epoch t))) =
        .ok (out, core (t + 1)) ∧ out.coreEntryBalance = (state (t + 1)).coreEntryBalance

/-- Extract the core and its saved budget from a successful full ring update. Orbit
selection does not change either. -/
theorem update_core {rc : RingConfig} {out : RingState preset}
    (ok : processAttestingSetUpdate config rc s = .ok out) :
    ∃ epoch mid,
      arith (do addChecked (← addChecked (getCurrentEpoch s.beacon) preset.MIN_SEED_LOOKAHEAD) 1) =
        .ok epoch ∧
      updateCore config s epoch (getAttestingCandidates s epoch) =
        .ok (mid, (out.setAt epoch).core) ∧ mid.coreEntryBalance = out.coreEntryBalance := by
  unfold processAttestingSetUpdate at ok
  simp only [computeAttestingSet, bind, Except.bind] at ok
  split at ok <;> try contradiction
  rename_i epoch he
  split at ok <;> try contradiction
  rename_i pair hp
  obtain ⟨mid, keys⟩ := pair
  split at ok <;> try contradiction
  rename_i chosen hchosen
  split at hchosen <;> try contradiction
  split at hchosen <;> try contradiction
  cases hchosen
  cases ok
  exact ⟨epoch, mid, he, by simpa [RingState.setAt, RingState.withSet] using hp, rfl⟩

namespace CoreWindow

/-- After the epoch advances, its lookahead slot reads the set just written. This needs
preservation of the ring contents; equality of epoch tags alone would not prove it. -/
private theorem previous_write {t u : RingState preset} {written : Epoch}
    (sets : t.attestingSets = u.attestingSets)
    (epoch : written.toNat = (getCurrentEpoch t.beacon).toNat + 1) :
    t.setAt (getCurrentEpoch t.beacon + 1) = u.setAt written := by
  have eq : getCurrentEpoch t.beacon + 1 = written := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_one, ← epoch, Nat.mod_eq_of_lt written.toNat_lt]
  simp [eq, RingState.setAt, sets]

/-- Build a tagged window from consecutive successful updates. Between updates the epoch
advances by one, and other operations preserve the written ring, its carry, and the fork
epoch. `Reachable` supplies the initial tag invariant, but does not itself preserve carry. -/
theorem of_updates {k : Nat} {rc : RingConfig} (states outputs : Nat → RingState preset)
    (look : preset.MIN_SEED_LOOKAHEAD = 1) (initial : Reachable config rc (states 0))
    (updates : ∀ t < k, processAttestingSetUpdate config rc (states t) = .ok (outputs t))
    (sets : ∀ t < k, (states (t+1)).attestingSets = (outputs t).attestingSets)
    (carry : ∀ t < k, (states (t+1)).coreEntryBalance = (outputs t).coreEntryBalance)
    (fork : ∀ t < k, (states (t+1)).beacon.forkVersions.epoch =
      (states t).beacon.forkVersions.epoch)
    (advance : ∀ t < k, (getCurrentEpoch (states (t+1)).beacon).toNat =
      (getCurrentEpoch (states t).beacon).toNat + 1) :
    ∃ w : CoreWindow preset config k, w.state = states ∧
      w.core = (fun t => ((states t).setAt (getCurrentEpoch (states t).beacon + 1)).core) ∧
      ∀ t < k, ((states t).setAt (w.prev t)).epoch = w.prev t := by
  let prev := fun t => getCurrentEpoch (states t).beacon + 1
  let epoch := fun t => prev t + 1
  have step (t : Nat) (ht : t < k) := update_core (updates t ht)
  have bounds (t : Nat) (ht : t < k) :
      (prev t).toNat = (getCurrentEpoch (states t).beacon).toNat + 1 ∧
      (epoch t).toNat = (prev t).toNat + 1 := by
    obtain ⟨e, _, _, h, _⟩ := processAttestingSetUpdate_eq (updates t ht)
    rw [look, UInt64.toNat_one] at h
    have room := e.toNat_lt
    simp only [epoch, prev, UInt64.toNat_add, UInt64.toNat_one]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, rfl⟩
  let cores := fun t => ((states t).setAt (prev t)).core
  have reach (t : Nat) (ht : t ≤ k) : Reachable config rc (states t) := by
    induction t with
    | zero => exact initial
    | succ t ih =>
      have h : t < k := by omega
      exact .epoch (ih (by omega)) (updates t h) (sets t h) (fork t h) (advance t h)
  have tag (t : Nat) (ht : t < k) := by
    obtain ⟨hf, hold⟩ := (reach t (Nat.le_of_lt ht)).ringHolds look
    have b := (bounds t ht).1
    have afterFork : (states t).beacon.forkVersions.epoch ≤ prev t := by
      apply UInt64.le_iff_toNat_le.mpr
      have := UInt64.le_iff_toNat_le.mp hf; omega
    exact ((hold (prev t) afterFork).mpr (by unfold inWindow; omega))
  let w : CoreWindow preset config k := {
    state := states, prev := prev, epoch := epoch, core := cores
    previous := by
      intro t ht
      refine ⟨_, ?_, rfl⟩
      have hf := ((reach t (Nat.le_of_lt ht)).ringHolds look).1
      have b := (bounds t ht).1
      have h : ¬ prev t < (states t).beacon.forkVersions.epoch := by
        rw [UInt64.lt_iff_toNat_lt]; have := UInt64.le_iff_toNat_le.mp hf; omega
      simp [getAttestingSet, h, tag t ht, pure, Except.pure]
    pred := by
      intro t ht
      apply mapError_ok_iff.mpr
      apply subChecked_ok_iff.mpr
      have h := (bounds t ht).2
      simp only [UInt64.toNat_one]; omega
    computed := by
      intro t ht
      obtain ⟨e, mid, read, computed, saved⟩ := step t ht
      rw [look] at read
      have eq : epoch t = e := by
        unfold arith at read
        have h := mapError_ok_iff.mp read
        cases h₁ : addChecked (getCurrentEpoch (states t).beacon) 1 with
        | error err => simp [h₁, bind, Except.bind] at h
        | ok v =>
          simp only [h₁, bind, Except.bind] at h
          obtain ⟨_, h₁⟩ := addChecked_ok_iff.mp h₁
          obtain ⟨_, h₂⟩ := addChecked_ok_iff.mp h
          have b := bounds t ht
          apply UInt64.toNat_inj.mp
          simp only [UInt64.toNat_one] at *; omega
      subst e
      have written := previous_write (sets t ht) (written := epoch t) (by
        rw [advance t ht]; have b := bounds t ht; omega)
      refine ⟨mid, ?_, saved.trans (carry t ht).symm⟩
      simpa only [getAttestingCandidates, cores, prev, written] using computed }
  exact ⟨w, rfl, rfl, tag⟩

variable {k : Nat} (w : CoreWindow preset config k)

def candidates (t : Nat) := (registeredIndices (w.state t)).filter
  (isAttestingCandidate (w.state t) · (w.epoch t))

def displaced (t : Nat) := missing ((w.core t).filter ((w.candidates t).contains ·)) (w.core (t+1))

def entrants (t : Nat) := missing (w.core (t+1)) (w.core t)

/-- Sum a per-call observation over `n` calls. -/
def windowSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => windowSum f n + f n

/-- Accumulate actual fresh half-churn, counting the opening credit just once. The result
retains the closing credit, so adjacent windows telescope without an extra allowance. -/
theorem turnover (rate : Nat → Gwei)
    (reads : ∀ t < k, getConsolidationChurnLimit config (w.state t) = .ok (rate t))
    (n : Nat) (within : n ≤ k) :
    let limit := (w.state 0).coreEntryBalance.toNat + windowSum (fun t => (rate t).toNat / 2) n
    let closing := (w.state n).coreEntryBalance.toNat
    windowSum (fun t => coreWeight (w.state t) (w.entrants t)) n + closing ≤ limit ∧
      windowSum (fun t => coreWeight (w.state t) (w.displaced t)) n + closing ≤ limit := by
  induction n with
  | zero => simp [windowSum]
  | succ n ih =>
    have hn : n < k := by omega
    obtain ⟨out, ok, carry⟩ := w.computed n hn
    obtain ⟨set, read, old⟩ := w.previous n hn
    obtain ⟨r, hr, h⟩ := updateCore_turnover (w.pred n hn) read ok
    rw [reads n hn] at hr
    cases hr
    simp only [old, carry] at h
    obtain ⟨ha, hd⟩ := ih (by omega)
    obtain ⟨sa, sd⟩ := h
    dsimp only [windowSum] at *
    change coreWeight _ (w.entrants n) + _ ≤ _ at sa
    change coreWeight _ (w.displaced n) + _ ≤ _ at sd
    constructor <;> omega

private theorem splitWeight (s : RingState preset) (xs : List ValidatorIndex)
    (p : ValidatorIndex → Bool) :
    coreWeight s xs = coreWeight s (xs.filter p) + coreWeight s (xs.filter (!p ·)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : p i <;> simp [coreWeight, h] at ih ⊢ <;> omega

/-- Positive excess of the ancestor weights over the call's weights on displaced keys.
Only membership turnover uses current weights; rejected keys below are already priced at
the ancestor. `balanceDrift_epoch_cut` requires a `processEpoch` trace absent here. -/
def displacementDrift (t : Nat) := coreWeight (w.state 0) (w.displaced t) -
  coreWeight (w.state t) (w.displaced t)

/-- Ancestor-weighted incumbents rejected by the candidate filter. This includes exits,
slashes and (on arbitrary states) loss of registration, registry membership, activation
or finalized eligibility. Bookings alone do not measure departing effective balance:
`departure_charges_le_window_from` requires a fork strictly before Glamsterdam. -/
def rejected (t : Nat) := missing (w.core t) (w.candidates t)

/-- Separate slashes first, then exits among unslashed incumbents. The remainder is
observable even on a sequence whose intervening beacon transitions have not been verified. -/
def rejectionWeights (t : Nat) (keys : List ValidatorIndex) : Nat × Nat × Nat :=
  let members := (w.rejected t).filter (keys.contains ·)
  let slashed := fun (i : ValidatorIndex) =>
    (((w.state t).beacon.validators.data[i.toNat]?).any (·.slashed))
  let expired := fun (i : ValidatorIndex) =>
    (((w.state t).beacon.validators.data[i.toNat]?).any (w.epoch t ≥ ·.exitEpoch))
  let clean := members.filter (!slashed ·)
  (coreWeight (w.state 0) (members.filter slashed), coreWeight (w.state 0) (clean.filter expired),
    coreWeight (w.state 0) (clean.filter (!expired ·)))

theorem rejection_split (t : Nat) (keys : List ValidatorIndex) :
    let (slashed, departed, other) := w.rejectionWeights t keys
    coreWeight (w.state 0) ((w.rejected t).filter (keys.contains ·)) =
      slashed + departed + other := by
  unfold rejectionWeights
  dsimp only
  rw [Nat.add_assoc]
  conv_rhs => rhs; rw [← splitWeight]
  exact splitWeight ..

/-- The candidate filter admits exactly registered, active, unslashed validators with
finalized eligibility. In particular a finite future exit epoch is allowed. -/
theorem candidate_iff (i : ValidatorIndex) (t : Nat) : i ∈ w.candidates t ↔
    i ∈ registeredIndices (w.state t) ∧ ∃ v, (w.state t).beacon.validators.data[i.toNat]? = some v ∧
      v.activationEpoch ≤ w.epoch t ∧ w.epoch t < v.exitEpoch ∧ v.slashed = false ∧
      v.activationEligibilityEpoch ≤ (w.state t).beacon.finalizedCheckpoint.epoch := by
  cases h : (w.state t).beacon.validators.data[i.toNat]? with
  | none => simp [candidates, isAttestingCandidate, h]
  | some v => simp [candidates, isAttestingCandidate, hasFinalizedRegistration,
      isActiveValidator, h, and_assoc]

private theorem tracked (keys : List ValidatorIndex) (nd : keys.Nodup) (n : Nat) :
    coreWeight (w.state 0) (keys.filter ((w.core 0).contains ·)) ≤
      coreWeight (w.state 0) (keys.filter ((w.core n).contains ·)) +
      windowSum (fun t => coreWeight (w.state t) (w.displaced t)) n +
      windowSum (fun t => w.displacementDrift t) n +
      windowSum (fun t => coreWeight (w.state 0) ((w.rejected t).filter (keys.contains ·))) n := by
  induction n with
  | zero => simp [windowSum]
  | succ n ih =>
    let old := keys.filter ((w.core n).contains ·)
    let left := old.filter (!(w.core (n+1)).contains ·)
    have h₁ := splitWeight (w.state 0) old ((w.core (n+1)).contains ·)
    have h₂ := splitWeight (w.state 0) left ((w.candidates n).contains ·)
    have same := weight_mono (s := w.state 0) (r := keys.filter ((w.core (n+1)).contains ·))
      ((nd.filter ((w.core n).contains ·)).filter ((w.core (n+1)).contains ·)) (by
        intro i hi; simp only [List.mem_filter] at hi ⊢; exact ⟨hi.1.1, hi.2⟩)
    have dis := weight_mono (s := w.state 0) (r := w.displaced n)
      (((nd.filter ((w.core n).contains ·)).filter (!(w.core (n+1)).contains ·)).filter
        ((w.candidates n).contains ·)) (by
        intro i hi; simp at hi; simp [displaced, missing, hi])
    have rej := weight_mono (s := w.state 0) (r := (w.rejected n).filter (keys.contains ·))
      (((nd.filter ((w.core n).contains ·)).filter (!(w.core (n+1)).contains ·)).filter
        (!(w.candidates n).contains ·)) (by
        intro i hi; simp at hi; simp [rejected, missing, hi])
    dsimp only [windowSum]
    have drift : coreWeight (w.state 0) (w.displaced n) ≤
        coreWeight (w.state n) (w.displaced n) + w.displacementDrift n := by
      unfold displacementDrift; omega
    dsimp only [left, old] at *
    omega

/-- Every honest ancestor key absent at the endpoint costs one displacement or one rejection.
The Byzantine hypothesis prices dishonest keys once, at the common ancestor. -/
theorem overlap (rate : Nat → Gwei)
    (reads : ∀ t < k, getConsolidationChurnLimit config (w.state t) = .ok (rate t))
    (honest : ValidatorIndex → Bool) (byz : Nat)
    (faults : coreWeight (w.state 0) ((w.core 0).dedup.filter (!honest ·)) ≤ byz) :
    let keys := (w.core 0).dedup.filter honest
    coreWeight (w.state 0) (w.core 0).dedup ≤
      coreWeight (w.state 0) (keys.filter ((w.core k).contains ·)) + byz +
      (w.state 0).coreEntryBalance.toNat + windowSum (fun t => (rate t).toNat / 2) k +
      windowSum (fun t => w.displacementDrift t) k +
      windowSum (fun t => coreWeight (w.state 0) ((w.rejected t).filter (keys.contains ·))) k := by
  let keys := (w.core 0).dedup.filter honest
  have init : keys.filter ((w.core 0).contains ·) = keys := List.filter_eq_self.mpr (by
    intro i hi; simp [keys] at hi; simpa using hi.1)
  have h := w.tracked keys ((List.nodup_dedup _).filter _) k
  rw [init] at h
  have split := splitWeight (w.state 0) (w.core 0).dedup honest
  have bound := (w.turnover rate reads k (Nat.le_refl _)).2
  dsimp only [keys] at *
  omega

/-- Price a branch at its opening state. `keys` restricts the rejected stake: keys lost on
the first branch need not be charged again on the second. -/
def loss (rate : Nat → Gwei) (keys : List ValidatorIndex) :=
  (w.state 0).coreEntryBalance.toNat + windowSum (fun t => (rate t).toNat / 2) k +
  windowSum (fun t => w.displacementDrift t) k +
  windowSum (fun t => coreWeight (w.state 0) ((w.rejected t).filter (keys.contains ·))) k

/-- Two branches from the same ancestor pay both paths' losses and the Byzantine allowance
once. Mere proximity of checkpoint epochs gives no such ancestry. Weights are the ancestor's. -/
theorem shared_overlap {j : Nat} (v : CoreWindow preset config j)
    (ancestor : v.state 0 = w.state 0) (sameCore : v.core 0 = w.core 0)
    (r₁ r₂ : Nat → Gwei)
    (reads₁ : ∀ t < k, getConsolidationChurnLimit config (w.state t) = .ok (r₁ t))
    (reads₂ : ∀ t < j, getConsolidationChurnLimit config (v.state t) = .ok (r₂ t))
    (honest : ValidatorIndex → Bool) (byz : Nat)
    (faults : coreWeight (w.state 0) ((w.core 0).dedup.filter (!honest ·)) ≤ byz) :
    let keys := (w.core 0).dedup.filter honest
    let first := keys.filter ((w.core k).contains ·)
    coreWeight (w.state 0) (w.core 0).dedup ≤
      coreWeight (w.state 0) (first.filter ((v.core j).contains ·)) +
        byz + w.loss r₁ keys + v.loss r₂ first := by
  let first := ((w.core 0).dedup.filter honest).filter ((w.core k).contains ·)
  have linked : first.filter ((v.core 0).contains ·) = first := List.filter_eq_self.mpr (by
    intro i hi; simp [first] at hi; simpa [sameCore] using hi.1)
  have h := v.tracked first (((List.nodup_dedup _).filter _).filter _) j
  rw [linked, ancestor] at h
  have bound := (v.turnover r₂ reads₂ j (Nat.le_refl _)).2
  have a := w.overlap r₁ reads₁ honest byz faults
  dsimp only [loss, first] at *
  rw [ancestor] at bound ⊢
  omega

end CoreWindow

/-!
## The six-day estimate measures slashability, not core membership

At 33.7M ETH ring-active, the [pinned mainnet config][config]
gives 1,028 ETH exit churn (quotient 32,768), 514 ETH consolidation churn (65,536),
and at most 256 ETH activation churn per epoch. Entry gets half the consolidation churn:
257 ETH/epoch, hence 346,950 ETH over 1,350 epochs (1.03%), plus opening credit. The
validator count does not enter these rates. The budget reads core plus orbit; taking this
total equal to core stake is the numerical approximation here.

The table in [orbit-structure.md][design] uses core stake T (33.7M, not the population's 43.8M ETH).
The [PQ formula][wsp], `computeWeakSubjectivityPeriod`, reads the attesting set's total.
It uses δ = ⌊⅔ exit⌋ + ⌊⅓ activation⌋ + consolidation + entry, with floors in Gwei.
With SAFETY_DECAY = 10 the period is 256 epochs of
withdrawability delay plus floor(T / (20 δ)), with 225 epochs/day. The continuous approximation
gives 6.97 days without the swap term and 6.00 with it. With 33,700,000 ETH and integer Gwei
the latter gives 1,348 epochs; 2 × 1,092 × δ costs about 3,367,000 ETH against 3,370,000 allowed.

The ring's safety argument relies on slashability. An unslashed validator that leaves the core
remains slashable until its withdrawable epoch. Core overlap measures how much stake the two
cores still share; no ring safety argument requires that overlap.

One branch's membership-turnover illustration is 1,350 × (1,028 + 514 + 257)
= 2,428,650 ETH. Two branches cost 4,857,300 ETH (14.41%); 936 epochs (4.16 days) fit 10%
before other debits. This illustration assumes that departures track their booking rates.
`departing_le_classified` telescopes measured changes. Its block term absorbs the entire
difference up to the start of the reward fold. It checks application of the supplied reward
arrays, not their generation, and uses b002504af stand-ins for slashings and pending deposits.
It does not bound these changes by the bookings. Add opening admission and queue credit, scheduled
departures, pending settlements, post-booking rewards and initial raw-balance headroom,
plus drift and the Byzantine allowance. The ring inherits the gap between booked and settled
stake from Electra: a pending consolidation can credit a source after it books its own
consolidation, so its next hop can move more than it booked. Even 64 bookings/epoch × 8,192 ETH
× 1,350 epochs exceeds the entire core; this
coarse capacity cannot certify a positive overlap, and excludes the opening backlog. These
unmeasured terms do not appear in the design's δ. The two observables give different margins.

The model has no beacon run between calls, no exit-booking history and no payments trace.
Consequently `rejection_split` retains the observed departure weight rather than treating
booked churn as departing stake. Even the existing queue window lemma stops before Gloas.
The bound on headroom needs the upward band at booking (or a fixed saturated cap); the
post-PQ sketch does not establish that invariant. No cap on a rejection is a premise here.

[config]: https://github.com/ethlabs-org/consensus-specs/blob/fa80959a1/configs/mainnet.yaml
[design]: https://github.com/ethlabs-org/pq-cl/tree/a28d10b/investigations/uniform-dynasties
[wsp]:
  https://github.com/ethlabs-org/consensus-specs/blob/fa80959a1/specs/_features/pq/weak-subjectivity.md
-/

/-- Mainnet constants at 33.7M ETH of attesting stake, regardless of the validator count. -/
theorem mainnet_period {state : RingState Preset.mainnet}
    (total : getTotalActiveBalance state = .ok 33700000000000000) :
    computeWeakSubjectivityPeriod Config.mainnet state = .ok 1348 := by
  have ex : getExitChurnLimit Config.mainnet state = .ok 1028000000000 := by
    rw [getExitChurnLimit, total]; rfl
  have ac : getActivationChurnLimit Config.mainnet state = .ok 256000000000 := by
    rw [getActivationChurnLimit, ex]; rfl
  have co : getConsolidationChurnLimit Config.mainnet state = .ok 514000000000 := by
    rw [getConsolidationChurnLimit, total]; rfl
  have en : getCoreEntryChurnLimit Config.mainnet state = .ok 257000000000 := by
    rw [getCoreEntryChurnLimit, co]; rfl
  rw [computeWeakSubjectivityPeriod, total, ex, ac, co, en]
  rfl

#print axioms mainnet_period
#print axioms admission_accounting
#print axioms entry_budget_eq
#print axioms updateCore_turnover
#print axioms update_core
#print axioms CoreWindow.of_updates
#print axioms CoreWindow.candidate_iff
#print axioms CoreWindow.rejection_split
#print axioms CoreWindow.turnover
#print axioms CoreWindow.overlap
#print axioms CoreWindow.shared_overlap

end EthLib.Consensus.Ring
