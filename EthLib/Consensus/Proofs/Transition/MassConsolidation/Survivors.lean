module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Accounting
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.AppliedPairs
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Threshold

/-!
# Active validators after consolidation

`compute_validators` keeps activation epochs and cuts unregistered exits to at most the fork.

See fork.md:297–334 at 05eaf56ec.

The registration flag below means an eligible self-registration after the finality and key filters.

Activity does not require positive weight or a seat on a committee.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation

/-- An active validator that holds a surviving key at the fork. -/
def ActiveSurvivor (fork activation exit : Nat) (registered : Bool) : Prop :=
  registered = true ∧ activation ≤ fork ∧ fork < exit

/-- The exit after transfers and key conversion, assuming sources do not hold a surviving key.

`moved` models a transfer that exits its source at the fork, as at 05eaf56ec (fork.md:117–130).

At d0829cea3 `apply_upgrade_consolidation` writes no epoch (izar/fork.md:82–100).

So Exit takes `moved` as false, and `compute_validators` exits an unregistered source. -/
def exitAfter (fork exit : Nat) (registered moved : Bool) : Nat :=
  if moved then fork else if registered then exit else min exit fork

/-- Exactly the active key holders survive, even when some targets have not activated. -/
theorem active_iff {registered moved : Bool} (disjoint : registered → moved = false)
    (fork activation exit : Nat) :
    (activation ≤ fork ∧ fork < exitAfter fork exit registered moved) ↔
      ActiveSurvivor fork activation exit registered := by
  cases registered <;> cases moved <;> simp [ActiveSurvivor, exitAfter] at *
  omega

/-- A late write that misses the finality cutoff removes the key even at an active index. -/
theorem cutoff_iff (fork activation exit written cutoff : Nat) (eligible : Bool) :
    ActiveSurvivor fork activation exit (eligible && decide (written ≤ cutoff)) ↔
      ActiveSurvivor fork activation exit eligible ∧ written ≤ cutoff := by
  simp [ActiveSurvivor, and_assoc, and_left_comm, and_comm]

/-- A registered validator's weight is at most its cap. -/
theorem activeWeightBound {fork activation exit : Nat} {registered : Bool}
    (active : ActiveSurvivor fork activation exit registered) (target moved : Bool)
    (inc high base balance old stored : Nat) :
    (if registered then Threshold.weight target inc high base balance old
      else if moved then 0 else old) ≤ (if registered then Threshold.cap inc high base balance
      else stored) := by
  have h := Threshold.staleExcess registered target moved inc high base balance old stored
  simp only [active.1, Bool.true_or, ↓reduceIte] at h ⊢
  omega

variable {ι : Type} {xs : List ι} {fork : Nat} {activation exit : ι → Nat}
  {registered moved : ι → Bool}

/-- This tests only for active key holders at the upgrade epoch, not readiness.

Attesting candidates must also be unslashed, with activity checked at the fork and next epoch.

See `get_attesting_candidates` (pq/beacon-chain.md:1396–1404 at 05eaf56ec). -/
theorem candidates_iff (disjoint : ∀ i ∈ xs, registered i → moved i = false) :
    (∃ i ∈ xs, activation i ≤ fork ∧ fork < exitAfter fork (exit i) (registered i) (moved i)) ↔
      ∃ i ∈ xs, ActiveSurvivor fork (activation i) (exit i) (registered i) := by
  exact exists_congr fun i => and_congr_right fun hi => active_iff (disjoint i hi) _ _ _

/-- On the upgraded snapshot, test either epoch with its own activation and exit bounds. -/
theorem attestingCandidates_iff (disjoint : ∀ i ∈ xs, registered i → moved i = false)
    (slashed : ι → Bool) {epoch : Nat} (after : fork ≤ epoch) :
    (∃ i ∈ xs, activation i ≤ epoch ∧ epoch < exitAfter fork (exit i) (registered i) (moved i) ∧
      slashed i = false) ↔
      ∃ i ∈ xs, registered i ∧ activation i ≤ epoch ∧ epoch < exit i ∧ slashed i = false := by
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  have h := disjoint i hi
  cases r : registered i <;> cases m : moved i <;> simp [r, m, exitAfter] at h ⊢ <;> omega

/-- A registration alone cannot establish readiness when every eligible key is pending. -/
theorem noCandidates (disjoint : ∀ i ∈ xs, registered i → moved i = false)
    (pending : ∀ i ∈ xs, registered i → fork < activation i) (exit : ι → Nat) :
    ¬ ∃ i ∈ xs, activation i ≤ fork ∧ fork < exitAfter fork (exit i) (registered i) (moved i) := by
  rw [candidates_iff disjoint]
  rintro ⟨i, hi, key, act, _⟩
  exact Nat.not_lt_of_le act (pending i hi key)

variable {es : List (ι × ι)}

/-- An active target suffices, even if every other active validator moves. -/
theorem targetWitness (valid : ∀ e ∈ es, e.2 ∈ xs ∧ registered e.2)
    (disjoint : ∀ i ∈ xs, registered i → moved i = false)
    {e : ι × ι} (he : e ∈ es) (act : activation e.2 ≤ fork) (live : fork < exit e.2) :
    ∃ i ∈ xs, activation i ≤ fork ∧ fork < exitAfter fork (exit i) (registered i) (moved i) := by
  rw [candidates_iff disjoint]
  exact ⟨e.2, (valid e he).1, (valid e he).2, act, live⟩

/-- A unit of original stake counts exactly when its destination survives. -/
theorem activeBalance [DecidableEq ι] (unique : xs.Nodup) (b : ι → Nat)
    (valid : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2)
    (disjoint : ∀ i ∈ xs, registered i → moved i = false)
    (activation exit : ι → Nat) (fork : Nat) :
    (xs.map fun i => if activation i ≤ fork ∧
        fork < exitAfter fork (exit i) (registered i) (moved i) then es.foldl move b i else 0).sum =
      (xs.map fun i => let j := destination es i
        if registered j ∧ activation j ≤ fork ∧ fork < exit j then b i else 0).sum := by
  let w := fun i => if registered i ∧ activation i ≤ fork ∧ fork < exit i then 1 else 0
  refine Eq.trans (b := (xs.map fun i => b i * w (destination es i)).sum) ?_ ?_
  · rw [← weighted xs unique b es valid w]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    simp only [active_iff (disjoint i hi), ActiveSurvivor, w]
    split <;> simp
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    dsimp [w]
    split <;> simp

/-- Moving to pending targets leaves the same active balance as omitting the source registrations.

This compares actual balances at active indices only, keeping all eligible self-registrations fixed.

The two cases can differ in withdrawal address and timing. -/
theorem pendingBaseline [DecidableEq ι] (unique : xs.Nodup) (b : ι → Nat)
    (valid : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2)
    (sources : (es.map Prod.fst).Nodup) (terminal : ∀ e ∈ es, e.2 ∉ es.map Prod.fst)
    (pending : ∀ e ∈ es, fork < activation e.2)
    (unregistered : ∀ e ∈ es, registered e.1 = false)
    (disjoint : ∀ i ∈ xs, registered i → moved i = false) (exit : ι → Nat) :
    (xs.map fun i => if activation i ≤ fork ∧
        fork < exitAfter fork (exit i) (registered i) (moved i) then es.foldl move b i else 0).sum =
      (xs.map fun i =>
        if registered i ∧ activation i ≤ fork ∧ fork < exit i then b i else 0).sum := by
  rw [activeBalance unique b valid disjoint]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases h : i ∈ es.map Prod.fst
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    simp [oneHop sources terminal he, unregistered e he, Nat.not_le_of_lt (pending e he)]
  · simp [stationary h]

/-- The transfer pass cannot change the balance of a validator outside all selected pairs. -/
theorem unrelatedBalance [DecidableEq ι] {i : ι} (outside : ∀ e ∈ es, i ≠ e.1 ∧ i ≠ e.2)
    (b : ι → Nat) : es.foldl move b i = b i := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨s, t⟩ := outside e (by simp)
    rw [List.foldl_cons, ih (fun a ha => outside a (by simp [ha]))]
    simp [move, s, t]

private theorem member_le_sum {f : ι → Nat} {i : ι} (hi : i ∈ xs) : f i ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · omega
    · exact Nat.le_add_left_of_le (ih h)

/-- The initial supply bound prevents overflow at every transfer, including the last. -/
theorem transferFits [DecidableEq ι] (unique : xs.Nodup) {b : ι → Nat}
    (supply : (xs.map b).sum < 2 ^ 64) {s t : ι}
    (valid : ∀ e ∈ es ++ [(s, t)], e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2) :
    es.foldl move b t + es.foldl move b s < 2 ^ 64 := by
  obtain ⟨_, ht, ne⟩ := valid (s, t) (by simp)
  rw [← conserved xs unique b _ valid] at supply
  have h := Nat.lt_of_le_of_lt (member_le_sum ht) supply
  simpa [List.foldl_append, move, Ne.symm ne] using h

/-- A source funds any whole-increment target weight up to both its balance and the base cap. -/
theorem fundedTarget [DecidableEq ι] (unique : xs.Nodup) (b : ι → Nat)
    (valid : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2)
    (sources : (es.map Prod.fst).Nodup) (terminal : ∀ e ∈ es, e.2 ∉ es.map Prod.fst)
    {e : ι × ι} (he : e ∈ es) {inc high base amount : Nat} (pos : 0 < inc)
    (aligned : inc ∣ amount) (funds : amount ≤ b e.1) (floor : amount ≤ base)
    (le : base ≤ high) (old : Nat) :
    amount ≤ Threshold.weight true inc high base (es.foldl move b e.2) old := by
  obtain ⟨hs, ht, _⟩ := valid e he
  have funded : amount ≤ es.foldl move b e.2 := by
    rw [credit xs unique b es valid e.2 ht]
    apply Nat.le_trans _ (member_le_sum hs)
    simpa [oneHop sources terminal he] using funds
  have hd := Nat.div_le_div_right (c := inc) funded
  have rounded := Nat.mul_le_mul_left inc hd
  rw [Nat.mul_div_cancel' aligned] at rounded
  have eq := Nat.mod_add_div (es.foldl move b e.2) inc
  have lower := (Threshold.bounds pos le (es.foldl move b e.2)).1
  simp only [Threshold.weight, ↓reduceIte]
  omega

/-! ## Eligible sources and skipped pairs of the merge loop

At d0829cea3 the loop of `process_validator_pq_registrations` (izar/fork.md:143–150) skips a pair
when its target has no threshold or is at it, or when its source has not activated or is slashed.

The results below need neither distinct owners nor one-hop pairs.

A source or target may repeat, a target may later be a source, and nothing excludes a pending
target. -/

section Upgrade

open Base

variable {preset : Preset}

/-- **A source is eligible when it has activated by the Heze epoch and is unslashed.**

No exit or withdrawable epoch appears: an exited or exiting source is eligible too. -/
theorem eligibleAt_iff {s : BeaconState preset .hegota} {i : ValidatorIndex} :
    eligibleAt s i = true ↔ ∃ v, s.validators.data[i.toNat]? = some v ∧
      v.activationEpoch ≤ getCurrentEpoch s ∧ v.slashed = false := by
  unfold eligibleAt
  cases h : s.validators.data[i.toNat]? <;> simp [UInt64.not_lt]

/-- Eligibility reads only the slot, and the activation epoch and slashing flag of the record. -/
theorem eligibleAt_congr {s s' : BeaconState preset .hegota} (slot : s.slot = s'.slot)
    {i : ValidatorIndex}
    (same : (s.validators.data[i.toNat]?).map (fun v => (v.activationEpoch, v.slashed)) =
      (s'.validators.data[i.toNat]?).map fun v => (v.activationEpoch, v.slashed)) :
    eligibleAt s i = eligibleAt s' i := by
  have epoch : getCurrentEpoch s = getCurrentEpoch s' := by simp [getCurrentEpoch, slot]
  unfold eligibleAt
  rw [epoch]
  revert same
  cases s.validators.data[i.toNat]? <;> cases s'.validators.data[i.toNat]? <;> simp_all

variable {b : ValidatorIndex → Nat} {active : ValidatorIndex → Bool}
  {thresholds : Std.TreeMap Nat Gwei} {acc : List Transfer} {p : ValidatorIndex × ValidatorIndex}

/-- **A pair is skipped exactly when a guard fails.**

Its target has no threshold, its source is not eligible, or its target is at its cap. -/
theorem liveStep_eq_self_iff :
    liveStep b active thresholds acc p = acc ↔
      ¬ (thresholds.contains p.2.toNat = true ∧ active p.1 = true ∧
        (acc.foldl transfer b) p.2 < mergeCap thresholds p.2) := by
  simp only [liveStep]
  split
  · rename_i holds
    refine iff_of_false (fun same => ?_) (fun fails => fails holds)
    have := congrArg List.length same
    simp at this
  · rename_i fails
    exact iff_of_true rfl fails

/-- A pair that passes every guard appends its transfer, which moves the fill. -/
theorem liveStep_of_open (target : thresholds.contains p.2.toNat = true)
    (source : active p.1 = true) (room : (acc.foldl transfer b) p.2 < mergeCap thresholds p.2) :
    liveStep b active thresholds acc p = acc ++ [(p.1, p.2,
      min ((acc.foldl transfer b) p.1) (mergeCap thresholds p.2 - (acc.foldl transfer b) p.2))] := by
  simp only [liveStep]
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨target, source, room⟩)]

/-- **A zero amount still applies.** An eligible source with no balance left appends a transfer of
zero, so its target counts among the applied targets. -/
theorem liveStep_of_zero (target : thresholds.contains p.2.toNat = true)
    (source : active p.1 = true) (room : (acc.foldl transfer b) p.2 < mergeCap thresholds p.2)
    (empty : (acc.foldl transfer b) p.1 = 0) :
    liveStep b active thresholds acc p = acc ++ [(p.1, p.2, 0)] := by
  rw [liveStep_of_open target source room, empty, Nat.zero_min]

/-- **The upgrade runs the registered prefix, then the whole queue in FIFO order.** -/
theorem appliedTransfers_live_append {pre merged creds : BeaconState preset .hegota}
    (credsOk : upgradeCredentials pre = .ok (creds, thresholds))
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    (appliedTransfers pre).map transferEvent =
      ((pre.pendingConsolidations (by decide)).data.toList.map
          fun q => (q.sourceIndex, q.targetIndex)).foldl
        (liveStep (balanceOf pre) (eligibleAt pre) thresholds)
        ((registeredPairs pre).foldl (liveStep (balanceOf pre) (eligibleAt pre) thresholds) []) := by
  rw [appliedTransfers_live credsOk ok, getConsolidationTargets_eq_append, List.foldl_append]

/-- **Applied iff, at the upgrade.** A transfer `e` applies exactly at some occurrence of its pair.

Let `now` be the balances that the earlier transfers leave. Then four things hold.

The target has a threshold. The source has activated and is unslashed, whatever its exit.

The target is below its cap under `now`. The amount is the fill under `now`, which is zero for a
source with no balance left. -/
theorem mem_appliedTransfers_iff_live {pre merged creds : BeaconState preset .hegota}
    (credsOk : upgradeCredentials pre = .ok (creds, thresholds))
    (ok : mergeConsolidationRegistrations pre = .ok merged) (e : Transfer) :
    e ∈ (appliedTransfers pre).map transferEvent ↔
      ∃ before after, getConsolidationTargets pre = before ++ e.pair :: after ∧
        let now := (before.foldl (liveStep (balanceOf pre) (eligibleAt pre) thresholds) []).foldl
          transfer (balanceOf pre)
        thresholds.contains e.2.1.toNat = true ∧
          (∃ v, pre.validators.data[e.1.toNat]? = some v ∧
            v.activationEpoch ≤ getCurrentEpoch pre ∧ v.slashed = false) ∧
          now e.2.1 < mergeCap thresholds e.2.1 ∧
          e.2.2 = min (now e.1) (mergeCap thresholds e.2.1 - now e.2.1) := by
  rw [appliedTransfers_live credsOk ok, mem_liveFold_iff]
  simp only [List.not_mem_nil, false_or, eligibleAt_iff]

/-- The upgrade's transfers, split at one occurrence of a selected pair. -/
theorem appliedTransfers_at {pre merged creds : BeaconState preset .hegota}
    (credsOk : upgradeCredentials pre = .ok (creds, thresholds))
    (ok : mergeConsolidationRegistrations pre = .ok merged)
    {before after : List (ValidatorIndex × ValidatorIndex)}
    (split : getConsolidationTargets pre = before ++ p :: after) :
    (appliedTransfers pre).map transferEvent =
      after.foldl (liveStep (balanceOf pre) (eligibleAt pre) thresholds)
        (liveStep (balanceOf pre) (eligibleAt pre) thresholds
          (before.foldl (liveStep (balanceOf pre) (eligibleAt pre) thresholds) []) p) := by
  rw [appliedTransfers_live credsOk ok, split, List.foldl_append, List.foldl_cons]

/-- **A skipped occurrence adds no transfer.** It is skipped for one of three reasons.

Its target has no threshold. Its source has not activated or is slashed. Its target already holds
its cap, counting the earlier transfers. -/
theorem appliedTransfers_skip {pre merged creds : BeaconState preset .hegota}
    (credsOk : upgradeCredentials pre = .ok (creds, thresholds))
    (ok : mergeConsolidationRegistrations pre = .ok merged)
    {before after : List (ValidatorIndex × ValidatorIndex)}
    (split : getConsolidationTargets pre = before ++ p :: after)
    (skip : thresholds.contains p.2.toNat = false ∨
      (∀ v, pre.validators.data[p.1.toNat]? = some v →
        getCurrentEpoch pre < v.activationEpoch ∨ v.slashed = true) ∨
      mergeCap thresholds p.2 ≤
        ((before.foldl (liveStep (balanceOf pre) (eligibleAt pre) thresholds) []).foldl
          transfer (balanceOf pre)) p.2) :
    (appliedTransfers pre).map transferEvent =
      after.foldl (liveStep (balanceOf pre) (eligibleAt pre) thresholds)
        (before.foldl (liveStep (balanceOf pre) (eligibleAt pre) thresholds) []) := by
  rw [appliedTransfers_at credsOk ok split, liveStep_eq_self_iff.mpr]
  rintro ⟨target, source, room⟩
  obtain ⟨v, found, act, fresh⟩ := eligibleAt_iff.mp source
  rcases skip with none | late | full
  · simp [none] at target
  · rcases late v found with early | cut
    · exact absurd act (UInt64.not_le.mpr early)
    · simp [fresh] at cut
  · exact absurd room (Nat.not_lt.mpr full)

/-- **An open occurrence appends its transfer.** Its target has a threshold and is below it, and its
source has activated and is unslashed, whatever its exit. -/
theorem appliedTransfers_apply {pre merged creds : BeaconState preset .hegota}
    (credsOk : upgradeCredentials pre = .ok (creds, thresholds))
    (ok : mergeConsolidationRegistrations pre = .ok merged)
    {before after : List (ValidatorIndex × ValidatorIndex)}
    (split : getConsolidationTargets pre = before ++ p :: after)
    (target : thresholds.contains p.2.toNat = true)
    {v : Validator} (found : pre.validators.data[p.1.toNat]? = some v)
    (act : v.activationEpoch ≤ getCurrentEpoch pre) (fresh : v.slashed = false)
    (room : ((before.foldl (liveStep (balanceOf pre) (eligibleAt pre) thresholds) []).foldl
      transfer (balanceOf pre)) p.2 < mergeCap thresholds p.2) :
    let now := (before.foldl (liveStep (balanceOf pre) (eligibleAt pre) thresholds) []).foldl
      transfer (balanceOf pre)
    (appliedTransfers pre).map transferEvent =
      after.foldl (liveStep (balanceOf pre) (eligibleAt pre) thresholds)
        (before.foldl (liveStep (balanceOf pre) (eligibleAt pre) thresholds) [] ++
          [(p.1, p.2, min (now p.1) (mergeCap thresholds p.2 - now p.2))]) := by
  intro now
  rw [appliedTransfers_at credsOk ok split,
    liveStep_of_open target (eligibleAt_iff.mpr ⟨v, found, act, fresh⟩) room]

end Upgrade

end EthLib.Consensus.MassConsolidation
