module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.SeatsUplifted

/-!
# A price for each orbit seat of the tail (K3)

`orbitPrice` prices a key of the orbit of an epoch, once for the whole tail.

An orbit up to the next epoch of `x` is held at `x`: each key is priced at its reserve at `x`.

A later orbit draws keys that `x` could draw.

It also draws keys that a core update popped from `x`'s next core.

A popped key is priced at its stake at the update that popped it, and one upward band.

The popped stake of the updates is at most half the entry budget.

A key that joined after `x` is priced at nothing, since it counts at most its credits.

`orbitKeys` proves `OrbitKeys`.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Uint64 StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Ledgers of a run and of its prefix -/

/-- The updates of a prefix's ledger are the first updates of the whole run's ledger. -/
theorem Run.CoreLedger.get_eq_of_prefix {fork : Fork}
    -- The fork is PQ or later.
    {pq : .pq ≤ fork}
    {x m y : BeaconState preset fork} {pre : Run config checks ⟨fork, x⟩ ⟨fork, m⟩}
    {rest : Run config checks ⟨fork, m⟩ ⟨fork, y⟩} {tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩}
    -- The prefix and the rest make up the tail.
    (split : pre.append rest = tail)
    {churn churn' : Nat} {short long : List (BeaconState preset fork)}
    -- `short` lists the inputs of the core updates of the prefix.
    (ledgerShort : Run.CoreLedger pq pre m churn short)
    -- `long` lists the inputs of the core updates of the whole run.
    (ledgerLong : Run.CoreLedger pq tail y churn' long)
    {i : Nat}
    -- The prefix has an update `i`.
    (hi : i < short.length)
    -- The whole run has an update `i`.
    (hj : i < long.length) :
    -- The two updates have the same input.
    short[i] = long[i] := by
  obtain ⟨mid, onRun, -, -⟩ := ledgerShort.onRun i hi
  have input : Run.UpdateAt tail mid short[i] := by
    obtain ⟨slotRun, next, computed, contains, more⟩ := onRun
    exact ⟨slotRun, next, computed,
      split ▸ (Run.contains_append pre rest _).mpr (.inl contains), more⟩
  obtain ⟨mid', onRun', -, -⟩ := ledgerLong.onRun i hj
  exact Run.UpdateAt.unique pq input onRun' (UInt64.toNat_inj.mp
    ((ledgerShort.epochAt i hi).trans (ledgerLong.epochAt i hj).symm))

/-- **A ledger pops at most half of the source's bank and one exit churn at `T` per update.**

`T` bounds the total at each update input of the ledger's run. -/
theorem Run.CoreLedger.popped_le_churn {fork : Fork}
    -- The fork is PQ or later.
    {pq : .pq ≤ fork}
    {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : Nat}
    {updates : List (BeaconState preset fork)}
    -- `updates` are the inputs of the core updates that `run` holds up to `state`.
    (ledger : Run.CoreLedger pq run state churn updates)
    {T : Gwei}
    -- The total active balance is at most `T` at each update input of the run.
    (ceiling : ∀ {mid u : BeaconState preset fork}, Run.UpdateAt run mid u →
      ∀ total, getTotalActiveBalance u = .ok total → total.toNat ≤ T.toNat) :
    -- Twice the popped stake fits the entry balance of the source and one churn per update.
    2 * corePoppedSum config pq updates ≤
      (source.coreEntryBalance pq).toNat + updates.length * exitChurnAt config preset T := by
  have spent := ledger.popped
  have each : ∀ y ∈ updates.map (coreEntryLimitAt config), y ≤ exitChurnAt config preset T := by
    intro y member
    obtain ⟨u, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, h, rfl⟩ := List.getElem_of_mem inside
    obtain ⟨mid, input, -, -⟩ := ledger.onRun i h
    exact coreEntryLimitAt_le_of_total (ceiling input)
  have limits : coreEntryLimitSum config updates ≤
      updates.length * exitChurnAt config preset T := by
    simpa using List.sum_le_length_nsmul _ _ each
  omega

/-- **Members charged each to an update that popped it weigh at most the popped stake.** -/
theorem sum_le_corePoppedSum {fork : Fork} (pq : .pq ≤ fork)
    (updates : List (BeaconState preset fork)) (P : Finset ValidatorIndex)
    (σ : ValidatorIndex → Nat)
    (charged : ∀ v ∈ P, ∃ h : σ v < updates.length, v ∈ updatePopped config pq updates[σ v]) :
    ∑ v ∈ P, (updates[σ v]?.map fun u => effectiveBalanceNat u v).getD 0 ≤
      corePoppedSum config pq updates := by
  classical
  have maps : ∀ v ∈ P, σ v ∈ Finset.range updates.length := fun v member =>
    Finset.mem_range.mpr (charged v member).1
  rw [← Finset.sum_fiberwise_of_maps_to maps, corePoppedSum, list_sum_map_eq_range]
  refine Finset.sum_le_sum fun i inside => ?_
  have hi := Finset.mem_range.mp inside
  rw [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  unfold corePoppedAt Models.stake
  calc ∑ v ∈ P.filter (fun v => σ v = i),
        (updates[σ v]?.map fun u => effectiveBalanceNat u v).getD 0
      = ∑ v ∈ P.filter (fun v => σ v = i), effectiveBalanceNat updates[i] v := by
        refine Finset.sum_congr rfl fun v member => ?_
        rw [(Finset.mem_filter.mp member).2, List.getElem?_eq_getElem hi, Option.map_some,
          Option.getD_some]
    _ ≤ ∑ v ∈ updatePopped config pq updates[i], effectiveBalanceNat updates[i] v := by
        refine Finset.sum_le_sum_of_subset fun v member => ?_
        obtain ⟨inP, same⟩ := Finset.mem_filter.mp member
        obtain ⟨h, popped⟩ := charged v inP
        subst same
        exact popped

/-- **A key in a ledger's first read core and out of a later written core departed in between.**

Some update up to the later one read it and did not write it. -/
theorem Run.CoreLedger.departed_at {fork : Fork}
    -- The fork is PQ or later.
    {pq : .pq ≤ fork}
    {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : Nat}
    {updates : List (BeaconState preset fork)}
    -- `updates` are the inputs of the core updates that `run` holds up to `state`.
    (ledger : Run.CoreLedger pq run state churn updates)
    {v : ValidatorIndex}
    -- `v` is in the core that the source holds for its next epoch.
    (start : v ∈ heldCore pq source (getCurrentEpoch source + 1)) :
    -- If `v` is not in the core that update `k` writes, some update up to `k` dropped it.
    ∀ k (hk : k < updates.length), v ∉ updateWritten config pq updates[k] →
      ∃ i, ∃ hi : i < updates.length, i ≤ k ∧ v ∈ updateRead pq updates[i] ∧
        v ∉ updateWritten config pq updates[i] := by
  have kept : ∀ k (hk : k < updates.length), v ∈ updateWritten config pq updates[k] ∨
      ∃ i, ∃ hi : i < updates.length, i ≤ k ∧ v ∈ updateRead pq updates[i] ∧
        v ∉ updateWritten config pq updates[i] := by
    intro k
    induction k with
    | zero =>
      intro h
      have inRead : v ∈ updateRead pq updates[0] := by
        rw [ledger.readAt 0 h]
        simpa [chainRead] using start
      by_cases written : v ∈ updateWritten config pq updates[0]
      · exact .inl written
      · exact .inr ⟨0, h, Nat.le_refl _, inRead, written⟩
    | succ k ih =>
      intro h
      rcases ih (by omega) with written | ⟨i, hi, le, gone⟩
      · have inRead : v ∈ updateRead pq updates[k + 1] := by
          rw [ledger.readAt (k + 1) h]
          have chained : chainRead config pq source updates (k + 1) =
              updateWritten config pq updates[k] := by
            unfold chainRead
            simp [List.getElem?_eq_getElem (by omega : k < updates.length)]
          rw [chained]
          exact written
        by_cases again : v ∈ updateWritten config pq updates[k + 1]
        · exact .inl again
        · exact .inr ⟨k + 1, h, Nat.le_refl _, inRead, again⟩
      · exact .inr ⟨i, hi, by omega, gone⟩
  intro k hk out
  rcases kept k hk with written | departed
  · exact absurd written out
  · exact departed

/-! ## One key of a later orbit -/

/-- **A key that an update read counts at most its stake there, one upward band and its credits.**

The state after the update's slot is within its bands, with the update's effective balances. -/
theorem update_member_le
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    {xs zs : BeaconState preset .pq} {w : ForkedBeaconState preset}
    (shared : Run config checks g ⟨.pq, xs⟩) {run : Run config checks ⟨.pq, xs⟩ ⟨.pq, zs⟩}
    (more : Run config checks ⟨.pq, zs⟩ w) {high : Nat}
    -- The epoch of `w` is at most `high + 1`.
    (cover : (getCurrentEpoch w.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of `run` and `more` together are `events`.
    (replayed : (run.append more).balanceEvents high = .ok events)
    -- The fork is PQ or later.
    {pq : (Fork.pq) ≤ .pq}
    {mid u : BeaconState preset .pq}
    -- `u` is the input of the attesting-set update in the slot step from `mid`.
    (input : Run.UpdateAt run mid u)
    {v : ValidatorIndex}
    -- The validator `v` is in the registry of the update input `u`.
    (present : v.toNat < u.validators.data.size) :
    -- The effective balance at `w` is at most the update's, one band and the credits.
    effectiveAt w v.toNat ≤
      effectiveBalanceNat u v + preset.upwardBand + credits v.toNat events := by
  obtain ⟨n, -, -, valsEq, -, -, held, slot, contains⟩ := updateAt_written bands pq input
  obtain ⟨pre, post, hsplit⟩ := Run.contains_split run (Step.slot slot) contains
  have reach := shared.append (pre.snoc (Step.slot slot))
  have inside : v.toNat < n.validators.data.size := by rw [valsEq]; exact present
  have whole : run.append more = (pre.snoc (Step.slot slot)).append (post.append more) := by
    rw [hsplit, Run.append_assoc]
  rw [whole] at replayed
  obtain ⟨first, second, -, secondOk, rfl⟩ :=
    balanceEvents_split (pre.snoc (Step.slot slot)) (post.append more) high replayed
  obtain ⟨a, paid, path⟩ := run_balancePath (post.append more) pq cover secondOk v.toNat inside
  have matched : BalancesMatch n := reachable_balancesMatch reach genesis
  have rise := effective_le_of_hysteresis_path (n := ⟨.pq, n⟩) held matched path
  have same : effectiveAt ⟨.pq, n⟩ v.toNat = effectiveBalanceNat u v := by
    rw [effectiveBalanceNat_eq_balanceAt]
    simp only [effectiveAt, balanceAt, valsEq]
  have suffix := credits_le_of_suffix v.toNat first second
  omega

/-- A member of a core that a state reads is active at its epoch. -/
theorem active_of_heldCore {fork : Fork} {pq : .pq ≤ fork} {s : BeaconState preset fork}
    (wellFormed : AttestingSetsWellFormed s) {e : Epoch} {v : ValidatorIndex}
    (member : v ∈ heldCore pq s e) :
    ∃ validator, s.validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator e = true := by
  unfold heldCore at member
  split at member
  · rename_i set read
    have inMembers : v ∈ set.members := by
      rw [AttestingSet.members_eq_mergeSort, (List.mergeSort_perm _ _).mem_iff]
      exact List.mem_append_left _ (List.mem_toFinset.mp member)
    have inside := wellFormed.inRange pq e set read v inMembers
    exact ⟨_, Array.getElem?_eq_getElem inside,
      wellFormed.active pq e set read v inMembers _ (Array.getElem?_eq_getElem inside)⟩
  · simp at member

/-- The orbit of a set that a state reads, as positions. -/
theorem orbitPositions_eq {s : ForkedBeaconState preset} {pm : .pq ≤ s.fork} {e : Epoch}
    {S : AttestingSet preset} (read : getAttestingSet s.state pm e = .ok S) :
    orbitPositions s pm e = S.orbit.data.toList.toFinset.image (·.toNat) := by
  unfold orbitPositions
  rw [read]
  ext i
  simp

/-- A set whose members repeat none keeps its orbit out of its core. -/
theorem not_core_of_orbit {S : AttestingSet preset} (nodup : S.members.Nodup)
    {v : ValidatorIndex} (inOrbit : v ∈ S.orbit.data.toList) : v ∉ S.core.data.toList := by
  rw [AttestingSet.members_eq_mergeSort] at nodup
  have whole := (List.mergeSort_perm _ _).nodup_iff.mp nodup
  exact fun inCore => List.disjoint_of_nodup_append whole inCore inOrbit

/-! ## The price -/

/-- **The price of a key of an epoch's orbit, for a tail from `x` with core updates `updates`.**

Up to the next epoch of `x`, and for a key outside `x`'s next core: its reserve at `x`, or nothing.

Otherwise: its stake at the first update up to the orbit's that popped it, and one upward band. -/
noncomputable def orbitPrice (pq : (Fork.pq) ≤ .pq) (xs : BeaconState preset .pq)
    (updates : List (BeaconState preset .pq)) (e : Epoch) (j : Nat) : Nat :=
  if e.toNat ≤ (getCurrentEpoch xs).toNat + 1 ∨
      UInt64.ofNat j ∉ heldCore pq xs (getCurrentEpoch xs + 1) then
    (if j < xs.validators.data.size then reserveAt ⟨.pq, xs⟩ j else 0)
  else @dite _ (∃ i, i ≤ e.toNat - 2 - (getCurrentEpoch xs).toNat ∧ ∃ u, updates[i]? = some u ∧
      UInt64.ofNat j ∈ updatePopped config pq u) (Classical.propDecidable _)
    (fun h => (updates[@Nat.find _ (Classical.decPred _) h]?.map
      fun u => effectiveBalanceNat u (UInt64.ofNat j)).getD 0 + preset.upwardBand)
    (fun _ => 0)

/-- Outside the later popped keys, the price is the reserve at `x`, or nothing past its registry. -/
theorem orbitPrice_eq_reserve {pq : (Fork.pq) ≤ .pq} {xs : BeaconState preset .pq}
    {updates : List (BeaconState preset .pq)} {e : Epoch} {v : ValidatorIndex}
    (plain : e.toNat ≤ (getCurrentEpoch xs).toNat + 1 ∨
      v ∉ heldCore pq xs (getCurrentEpoch xs + 1)) :
    orbitPrice (config := config) pq xs updates e v.toNat =
      if v.toNat < xs.validators.data.size then reserveAt ⟨.pq, xs⟩ v.toNat else 0 := by
  have cond : e.toNat ≤ (getCurrentEpoch xs).toNat + 1 ∨
      UInt64.ofNat v.toNat ∉ heldCore pq xs (getCurrentEpoch xs + 1) := by
    rw [UInt64.ofNat_toNat]
    exact plain
  unfold orbitPrice
  rw [ite_eq_left cond]

/-! ## The prices of one orbit -/

/-- **K3 at one state of the tail and one of its two epochs.**

The prices of the orbit sum to at most `orbitSeatPrice`.

Each key counts at most its price and its credits over the prefix replay. -/
theorem orbit_keys_at
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    {xs ys : BeaconState preset .pq} (shared : Run config checks g ⟨.pq, xs⟩)
    {tail : Run config checks ⟨.pq, xs⟩ ⟨.pq, ys⟩} {high A : Nat}
    -- The epoch of `ys` is at most `high + 1`.
    (cover : (getCurrentEpoch ys).toNat ≤ high + 1)
    -- `A` bounds the total active balance in every part of the tail before its end.
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    -- The fork is PQ or later.
    {pq : (Fork.pq) ≤ .pq}
    {updates : List (BeaconState preset .pq)}
    -- `updates` are the inputs of the core updates of the tail.
    (ledgerT : Run.CoreLedger pq tail ys (2 ^ 64) updates)
    {ms : BeaconState preset .pq} (pre : Run config checks ⟨.pq, xs⟩ ⟨.pq, ms⟩)
    (rest : Run config checks ⟨.pq, ms⟩ ⟨.pq, ys⟩)
    -- The prefix and the rest make up the tail.
    (split : pre.append rest = tail)
    {before : List (BalanceEvent preset)}
    -- The balance events of the prefix are `before`.
    (beforeOk : pre.balanceEvents high = .ok before)
    {e : Epoch}
    -- `e` is the previous or the current epoch of `ms`.
    (which : e = getPreviousEpoch ms ∨ e = getCurrentEpoch ms) :
    -- The prices of the orbit members sum to at most the price of the seats.
    (∑ j ∈ orbitPositions ⟨.pq, ms⟩ pq e, orbitPrice (config := config) pq xs updates e j ≤
        orbitSeatPrice config preset ⟨.pq, xs⟩ pq (high + 1 - (getCurrentEpoch xs).toNat) A e) ∧
      -- Each member counts at most its price and its credits over the prefix.
      ∀ j ∈ orbitPositions ⟨.pq, ms⟩ pq e,
        effectiveAt ⟨.pq, ms⟩ j ≤
          orbitPrice (config := config) pq xs updates e j + credits j before := by
  classical
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have epochXM := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  have epochMY := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  change (getCurrentEpoch xs).toNat ≤ (getCurrentEpoch ms).toNat at epochXM
  change (getCurrentEpoch ms).toNat ≤ (getCurrentEpoch ys).toNat at epochMY
  have previous : (getPreviousEpoch ms).toNat = (getCurrentEpoch ms).toNat - 1 := by
    rw [getPreviousEpoch, Uint64.toNat_saturatingSub, UInt64.toNat_one]
  have eTop : e.toNat ≤ (getCurrentEpoch ms).toNat := by rcases which with rfl | rfl <;> omega
  have eLow : (getCurrentEpoch ms).toNat ≤ e.toNat + 1 := by rcases which with rfl | rfl <;> omega
  have wfX := shared.attestingSetsWellFormed window.seedRoom (AttestingSetsWellFormed.of_lt early _)
  have wfM := (shared.append pre).attestingSetsWellFormed window.seedRoom
    (AttestingSetsWellFormed.of_lt early _)
  have sizedM := (shared.append pre).attestingSetsSized_of_lt (config := config) early
  have coverM : (getCurrentEpoch ms).toNat ≤ high + 1 := by omega
  -- A key of the registry of `x` counts its reserve there and its credits; a later one its credits.
  have old : ∀ i, i < xs.validators.data.size →
      effectiveAt ⟨.pq, ms⟩ i ≤ reserveAt ⟨.pq, xs⟩ i + credits i before := fun i inside =>
    effectiveAt_le_reserveAt_add_credits pre pq coverM beforeOk inside
  have new : ∀ i, xs.validators.data.size ≤ i → effectiveAt ⟨.pq, ms⟩ i ≤ credits i before :=
    fun i fresh => (Nat.le_max_left _ _).trans
      (new_effective_le_credits genesis delay shared pre pq coverM beforeOk fresh)
  cases readM : getAttestingSet ms pq e with
  | error _ =>
    have empty : orbitPositions ⟨.pq, ms⟩ pq e = ∅ := by
      simp only [orbitPositions, readM]
    rw [empty]
    simp
  | ok S =>
  rw [orbitPositions_eq (s := ⟨.pq, ms⟩) readM,
    Finset.sum_image fun a _ b _ same => UInt64.toNat_inj.mp same]
  have nodupS := wfM.nodup pq e S readM
  have orbitSmall := (sizedM pq e S readM).2
  have orbitCard : ∀ T : Finset ValidatorIndex, T ⊆ S.orbit.data.toList.toFinset →
      T.card ≤ config.ORBIT_SIZE.toNat := fun T sub =>
    (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans (by simpa using orbitSmall))
  by_cases low : e.toNat ≤ (getCurrentEpoch xs).toNat + 1
  · -- The orbit is held at `x`: each key costs its reserve there.
    obtain ⟨t, same, kept⟩ := runKept_of_pq (config := config) (checks := checks) pq pre
    cases same
    have apart : RingApart xs ms e :=
      RingApart.of_window window.lookahead window.three low (by omega)
    have readX : getAttestingSet xs pq e = .ok S := by
      rw [← kept.attesting pq e apart]
      exact readM
    have inRange : ∀ v ∈ S.orbit.data.toList, v.toNat < xs.validators.data.size := fun v h =>
      wfX.inRange pq e S readX v (by
        rw [AttestingSet.members_eq_mergeSort, (List.mergeSort_perm _ _).mem_iff]
        exact List.mem_append_right _ h)
    have price : ∀ v ∈ S.orbit.data.toList.toFinset,
        orbitPrice (config := config) pq xs updates e v.toNat = reserveAt ⟨.pq, xs⟩ v.toNat :=
      fun v h => by
        rw [orbitPrice_eq_reserve (.inl low), ite_eq_left (inRange v (List.mem_toFinset.mp h))]
    rw [Finset.sum_congr rfl price, sum_reserveAt_eq]
    refine ⟨?_, fun j hj => ?_⟩
    · unfold orbitSeatPrice
      by_cases past : e.toNat ≤ (getCurrentEpoch xs).toNat
      · simp only [ite_eq_left past, orbitPositions_eq (s := ⟨.pq, xs⟩) readX, le_refl]
      · rw [ite_eq_right past]
        have isNext : e = getCurrentEpoch xs + 1 := by
          apply UInt64.toNat_inj.mp
          have := e.toNat_lt
          rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
          omega
        subst isNext
        have seats : reserveOf ⟨.pq, xs⟩ (S.orbit.data.toList.toFinset.image (·.toNat)) ≤
            (stakeSeen config ⟨.pq, xs⟩ pq).seats := by
          refine reserveOf_le_largestReserve ?_ ((Finset.card_image_le).trans
            (orbitCard _ (Finset.Subset.refl _)))
          intro i hi
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ?_, fun inCore => ?_⟩
          · rw [orbitPositions_eq (s := ⟨.pq, xs⟩) readX]
            exact Finset.mem_image_of_mem _ hv
          · unfold corePositions at inCore
            obtain ⟨v', hv', same⟩ := Finset.mem_image.mp inCore
            change v' ∈ heldCore pq xs (getCurrentEpoch xs + 1) at hv'
            rw [UInt64.toNat_inj.mp same, heldCore_of_ok readX] at hv'
            exact not_core_of_orbit nodupS (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hv')
        omega
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
      rw [price v hv]
      exact old _ (inRange v (List.mem_toFinset.mp hv))
  · -- A later orbit: keys drawable at `x`, keys popped from `x`'s next core, and new keys.
    have far : (getCurrentEpoch xs).toNat + 2 ≤ e.toNat := by omega
    obtain ⟨k, hkDef⟩ : ∃ k, k = e.toNat - 2 - (getCurrentEpoch xs).toNat := ⟨_, rfl⟩
    -- The prefix up to the epoch before the orbit's, which a later step of the tail follows.
    obtain ⟨z', preZ, restZ, epochZ, hpre⟩ :=
      Run.exists_epoch_split pre (e.toNat - 1) (by change (getCurrentEpoch xs).toNat ≤ _; omega)
        (by change _ ≤ (getCurrentEpoch ms).toNat; omega)
    obtain ⟨fz, zs⟩ := z'
    obtain rfl : fz = .pq :=
      fork_eq_pq (Nat.le_trans pq (fork_le_of_chainSteps preZ.chainSteps))
    change (getCurrentEpoch zs).toNat = e.toNat - 1 at epochZ
    have tailEq : preZ.append (restZ.append rest) = tail := by
      rw [← split, hpre, Run.append_assoc]
    have ceilingZ : ∀ {mid u : BeaconState preset .pq}, Run.UpdateAt preZ mid u →
        ∀ total, getTotalActiveBalance u = .ok total → total.toNat ≤ (UInt64.ofNat A).toNat := by
      have toEnd := UInt64.le_iff_toNat_le.mp
        (currentEpoch_le_of_chainSteps (restZ.append rest).chainSteps)
      change (getCurrentEpoch zs).toNat ≤ (getCurrentEpoch ys).toNat at toEnd
      generalize restZ.append rest = R at tailEq
      cases R with
      | nil => omega
      | snoc r' s =>
        have tc := bounded (preZ.append r') s .nil (by rw [← tailEq]; rfl)
        intro mid u input total ok
        obtain ⟨slotRun, next, computed, contains, more⟩ := input
        exact tc.2 ⟨slotRun, next, computed, (Run.contains_append preZ r' _).mpr (.inl contains),
          more⟩ total ok
    have sizedX := shared.attestingSetsSized_of_lt (config := config) early
    have nodupX := shared.attestingSetsNodup_of_lt early
    obtain ⟨short, ledgerZ⟩ := Run.coreLedger (churn := 2 ^ 64) window.lookahead window.three
      pq preZ sizedX nodupX (fun _ _ limit _ => Nat.le_of_lt limit.toNat_lt)
    have lengthZ := ledgerZ.length
    have lengthT := ledgerT.length
    change (getCurrentEpoch xs).toNat + short.length = (getCurrentEpoch zs).toNat at lengthZ
    have getEq : ∀ i (hi : i < short.length) (hj : i < updates.length), short[i] = updates[i] :=
      fun i hi hj => Run.CoreLedger.get_eq_of_prefix tailEq ledgerZ ledgerT hi hj
    have hk : k < short.length := by omega
    -- The update that wrote the orbit.
    obtain ⟨midK, inputK, -, -⟩ := ledgerZ.onRun k hk
    have epochK := ledgerZ.epochAt k hk
    obtain ⟨nK, afterK, computedK, valsK, epochNK, setsK, slotK, containsK⟩ :=
      updateAt_after pq inputK
    obtain ⟨-, S', readAfter, coreEq, orbitCand⟩ := written_set window.lookahead computedK
    have eIs : getCurrentEpoch short[k] + 2 = e := by
      apply UInt64.toNat_inj.mp
      have := e.toNat_lt
      rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [eIs] at readAfter orbitCand
    obtain ⟨preK, postK, hsplitK⟩ := Run.contains_split preZ (Step.slot slotK) containsK
    obtain ⟨t, same, kept⟩ :=
      runKept_of_pq (config := config) (checks := checks) pq (postK.append restZ)
    cases same
    have apart : RingApart nK ms e :=
      RingApart.of_window window.lookahead window.three (by omega) eLow
    have sameS : S = S' := by
      have reads := kept.attesting pq e apart
      rw [readM, setsK, readAfter] at reads
      exact Except.ok.inj reads
    subst sameS
    -- A key of `x`'s next core in the orbit was popped by an update up to the orbit's.
    have poppedAt : ∀ v ∈ S.orbit.data.toList, v ∈ heldCore pq xs (getCurrentEpoch xs + 1) →
        ∃ i, ∃ hi : i < short.length, i ≤ k ∧ v ∈ updatePopped config pq short[i] := by
      intro v inOrbit inC
      have notWritten : v ∉ updateWritten config pq short[k] := by
        rw [← coreEq]
        exact fun h => not_core_of_orbit nodupS inOrbit (List.mem_toFinset.mp h)
      obtain ⟨i, hi, le, inRead, out⟩ := Run.CoreLedger.departed_at ledgerZ inC k hk notWritten
      obtain ⟨valK, foundK, activeK, -⟩ := orbitCand v inOrbit
      refine ⟨i, hi, le, ?_⟩
      unfold updatePopped
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨inRead, out⟩, ?_⟩
      by_cases same : i = k
      · subst same
        exact ⟨valK, foundK, by rw [eIs]; exact activeK⟩
      · obtain ⟨midI, inputI, -, -⟩ := ledgerZ.onRun i hi
        have epochI := ledgerZ.epochAt i hi
        obtain ⟨nI, afterI, computedI, valsI, epochNI, -, slotI, containsI⟩ :=
          updateAt_after pq inputI
        obtain ⟨fitsI, -⟩ := written_set window.lookahead computedI
        obtain ⟨preI, postI, hsplitI⟩ := Run.contains_split preZ (Step.slot slotI) containsI
        obtain ⟨valX, foundX, activeX⟩ := active_of_heldCore wfX inC
        obtain ⟨valI, foundI, cycleI⟩ := (Run.registryLifecycle_of_pq (preI.snoc (Step.slot slotI))
          (show Fork.izar ≤ Fork.pq by decide)).validators v.toNat valX foundX
        have nextNat : (getCurrentEpoch xs + 1).toNat = (getCurrentEpoch xs).toNat + 1 := by
          have := e.toNat_lt
          rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
        have twoNat : (getCurrentEpoch short[i] + 2).toNat =
            (getCurrentEpoch short[i]).toNat + 2 := by
          rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt fitsI]
        rcases Run.split_order (preI.snoc (Step.slot slotI)) postI (preK.snoc (Step.slot slotK))
            postK (hsplitI.symm.trans hsplitK) with ⟨R, -, -⟩ | ⟨R, -, -⟩
        · obtain ⟨valK', foundK', cycleK⟩ := (Run.registryLifecycle_of_pq R
            (show Fork.izar ≤ Fork.pq by decide)).validators v.toNat valI foundI
          change nK.validators.data[v.toNat]? = some valK' at foundK'
          rw [valsK, foundK] at foundK'
          cases foundK'
          refine ⟨valI, by rw [← valsI]; exact foundI, ?_⟩
          simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeX activeK ⊢
          have activationX := UInt64.le_iff_toNat_le.mp activeX.1
          rw [nextNat] at activationX
          have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
          have activationSet : valX.activationEpoch ≠ FAR_FUTURE_EPOCH := fun h => by
            rw [h] at activationX
            have := e.toNat_lt
            omega
          refine ⟨?_, ?_⟩
          · rw [cycleI.activationEpoch activationSet]
            exact UInt64.le_iff_toNat_le.mpr (by omega)
          · have exitK := UInt64.lt_iff_toNat_lt.mp activeK.2
            by_cases exitFar : valI.exitEpoch = FAR_FUTURE_EPOCH
            · rw [exitFar]
              have := e.toNat_lt
              exact UInt64.lt_iff_toNat_lt.mpr (by omega)
            · rw [← cycleK.exitEpoch exitFar]
              exact UInt64.lt_iff_toNat_lt.mpr (by omega)
        · have back := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps R.chainSteps)
          change (getCurrentEpoch nK).toNat ≤ (getCurrentEpoch nI).toNat at back
          omega
    -- The price of such a key is its popped stake and one band.
    have priceC : ∀ v ∈ S.orbit.data.toList, v ∈ heldCore pq xs (getCurrentEpoch xs + 1) →
        ∃ i, ∃ hi : i < short.length, v ∈ updatePopped config pq short[i] ∧
          orbitPrice (config := config) pq xs updates e v.toNat =
            effectiveBalanceNat short[i] v + preset.upwardBand := by
      intro v inOrbit inC
      obtain ⟨i, hi, le, popped⟩ := poppedAt v inOrbit inC
      have hiT : i < updates.length := by omega
      have hex : ∃ i, i ≤ e.toNat - 2 - (getCurrentEpoch xs).toNat ∧ ∃ u, updates[i]? = some u ∧
          UInt64.ofNat v.toNat ∈ updatePopped config pq u :=
        ⟨i, by omega, updates[i], List.getElem?_eq_getElem hiT, by
          rw [UInt64.ofNat_toNat, ← getEq i hi hiT]
          exact popped⟩
      obtain ⟨le', u, readU, poppedU⟩ := @Nat.find_spec _ (Classical.decPred _) hex
      have hfT := (List.getElem?_eq_some_iff.mp readU).1
      have hfS : @Nat.find _ (Classical.decPred _) hex < short.length := by omega
      have uEq : u = short[@Nat.find _ (Classical.decPred _) hex] := by
        rw [getEq _ hfS hfT]
        exact ((List.getElem?_eq_some_iff.mp readU).2).symm
      rw [UInt64.ofNat_toNat] at poppedU
      refine ⟨_, hfS, uEq ▸ poppedU, ?_⟩
      have cond : ¬ (e.toNat ≤ (getCurrentEpoch xs).toNat + 1 ∨
          UInt64.ofNat v.toNat ∉ heldCore pq xs (getCurrentEpoch xs + 1)) := by
        rw [UInt64.ofNat_toNat]
        rintro (h | h)
        · omega
        · exact h inC
      unfold orbitPrice
      rw [ite_eq_right cond, dite_eq_left hex, readU, Option.map_some, Option.getD_some, uEq]
      exact congrArg (· + preset.upwardBand) (congrArg (effectiveBalanceNat _) UInt64.ofNat_toNat)
    choose! σ hσ hpop hprice using priceC
    have keyRange : ∀ v ∈ S.orbit.data.toList, ∃ val, nK.validators.data[v.toNat]? = some val ∧
        isActiveValidator val e = true ∧ val.slashed = false := fun v h => by
      obtain ⟨val, found, active, clean⟩ := orbitCand v h
      exact ⟨val, by rw [valsK]; exact found, active, clean⟩
    refine ⟨?_, fun j hj => ?_⟩
    · -- The sum: drawable keys within `seats`, popped keys within half the entries and a band.
      have splitSum := Finset.sum_filter_add_sum_filter_not S.orbit.data.toList.toFinset
        (· ∈ heldCore pq xs (getCurrentEpoch xs + 1))
        (fun v => orbitPrice (config := config) pq xs updates e v.toNat)
      have popSum : ∑ v ∈ S.orbit.data.toList.toFinset.filter
          (· ∈ heldCore pq xs (getCurrentEpoch xs + 1)),
          orbitPrice (config := config) pq xs updates e v.toNat =
          ∑ v ∈ S.orbit.data.toList.toFinset.filter (· ∈ heldCore pq xs (getCurrentEpoch xs + 1)),
            (short[σ v]?.map fun u => effectiveBalanceNat u v).getD 0 +
          (S.orbit.data.toList.toFinset.filter
            (· ∈ heldCore pq xs (getCurrentEpoch xs + 1))).card * preset.upwardBand := by
        rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v h => ?_
        obtain ⟨inO, inC⟩ := Finset.mem_filter.mp h
        rw [hprice v (List.mem_toFinset.mp inO) inC,
          List.getElem?_eq_getElem (hσ v (List.mem_toFinset.mp inO) inC), Option.map_some,
          Option.getD_some]
      have popped := sum_le_corePoppedSum pq short (S.orbit.data.toList.toFinset.filter
          (· ∈ heldCore pq xs (getCurrentEpoch xs + 1))) σ fun v h => by
        obtain ⟨inO, inC⟩ := Finset.mem_filter.mp h
        exact ⟨hσ v (List.mem_toFinset.mp inO) inC, hpop v (List.mem_toFinset.mp inO) inC⟩
      have spent := Run.CoreLedger.popped_le_churn ledgerZ (T := UInt64.ofNat A)
        fun input => ceilingZ input
      have epochs : short.length ≤ high + 1 - (getCurrentEpoch xs).toNat := by omega
      have churnScaled := Nat.mul_le_mul_right (exitChurnAt config preset (UInt64.ofNat A)) epochs
      have bandCard := Nat.mul_le_mul_right preset.upwardBand
        (orbitCard (S.orbit.data.toList.toFinset.filter
          (· ∈ heldCore pq xs (getCurrentEpoch xs + 1))) (Finset.filter_subset _ _))
      have plainSum : ∑ v ∈ S.orbit.data.toList.toFinset.filter
          (¬ · ∈ heldCore pq xs (getCurrentEpoch xs + 1)),
          orbitPrice (config := config) pq xs updates e v.toNat ≤
          (stakeSeen config ⟨.pq, xs⟩ pq).seats := by
        rw [Finset.sum_congr rfl fun v h =>
          orbitPrice_eq_reserve (config := config) (updates := updates) (e := e)
            (.inr (Finset.mem_filter.mp h).2), ← Finset.sum_filter, sum_reserveAt_eq]
        refine reserveOf_le_largestReserve ?_ ((Finset.card_image_le).trans
          (orbitCard ((S.orbit.data.toList.toFinset.filter
            (¬ · ∈ heldCore pq xs (getCurrentEpoch xs + 1))).filter
              (fun v => v.toNat < xs.validators.data.size))
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))))
        intro i hi
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨hv', inside⟩ := Finset.mem_filter.mp hv
        obtain ⟨inO, notC⟩ := Finset.mem_filter.mp hv'
        obtain ⟨val, found, active, clean⟩ := keyRange v (List.mem_toFinset.mp inO)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
          (drawable_of_candidate (preK.snoc (Step.slot slotK)) far found active clean inside),
          fun inCore => ?_⟩
        unfold corePositions at inCore
        obtain ⟨v', hv'', same⟩ := Finset.mem_image.mp inCore
        rw [UInt64.toNat_inj.mp same] at hv''
        exact notC hv''
      have bankEq : (stakeSeen config ⟨.pq, xs⟩ pq).bank = (xs.coreEntryBalance pq).toNat := rfl
      have notPast : ¬ e.toNat ≤ (getCurrentEpoch xs).toNat := by omega
      refine le_trans (le_of_eq splitSum.symm) ?_
      unfold orbitSeatPrice entriesWithin
      rw [ite_eq_right notPast, bankEq]
      omega
    · -- Each key: its reserve, its popped stake and a band, or only its credits.
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
      have inO := List.mem_toFinset.mp hv
      by_cases inC : v ∈ heldCore pq xs (getCurrentEpoch xs + 1)
      · rw [hprice v inO inC]
        have hi := hσ v inO inC
        obtain ⟨midI, inputI, -, -⟩ := ledgerZ.onRun (σ v) hi
        have present : v.toNat < short[σ v].validators.data.size := by
          have member := hpop v inO inC
          unfold updatePopped at member
          obtain ⟨-, val, found, -⟩ := Finset.mem_filter.mp member
          exact (Array.getElem?_eq_some_iff.mp found).1
        have replayed : (preZ.append restZ).balanceEvents high = .ok before := by
          rw [← hpre]
          exact beforeOk
        have bound := update_member_le bands genesis shared restZ coverM replayed (pq := pq)
          inputI present
        omega
      · rw [orbitPrice_eq_reserve (.inr inC)]
        by_cases inside : v.toNat < xs.validators.data.size
        · rw [ite_eq_left inside]
          exact old _ inside
        · rw [ite_eq_right inside, Nat.zero_add]
          exact new _ (Nat.le_of_not_lt inside)

/-! ## K3 -/

/-- **K3: each orbit seat of the tail has a price, within `orbitSeatPrice` per orbit.**

The preset reads the seed one epoch ahead and keeps three sets.

The withdrawal delay is positive. -/
theorem orbitKeys (window : RingWindow preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    OrbitKeys config checks preset := by
  intro bands g x y genesis shared tail px py high A _ _ cover _ bounded
  have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := withdrawDelay
  obtain ⟨fx, xs⟩ := x
  obtain rfl : fx = .pq := fork_eq_pq px
  obtain ⟨fy, ys⟩ := y
  obtain rfl : fy = .pq := fork_eq_pq py
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  obtain ⟨updates, ledgerT⟩ := Run.coreLedger (churn := 2 ^ 64) window.lookahead window.three
    px tail (shared.attestingSetsSized_of_lt early) (shared.attestingSetsNodup_of_lt early)
    (fun _ _ limit _ => Nat.le_of_lt limit.toNat_lt)
  refine ⟨orbitPrice (config := config) px xs updates, ?_⟩
  intro m pre rest split pm before beforeOk e which
  obtain ⟨fm, ms⟩ := m
  obtain rfl : fm = .pq := fork_eq_pq pm
  exact orbit_keys_at window bands delay genesis shared cover bounded ledgerT pre rest split
    beforeOk which

end EthLib.Consensus.DirectSafety
