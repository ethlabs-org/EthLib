module

public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Transition.UpgradePq
import Batteries.Data.List.Perm
import Std.Data.TreeSet.Lemmas

/-!
# Proofs: the count of departed validators at PQ

The two count bounds that `ChainHolds` reads, tested at PQ: an epoch boundary and an upgrade.

The epoch bound holds for each step that keeps the validators with an exit epoch.

The upgrade to PQ can lower the count, by a registered validator that already left.
-/

@[expose] public section

namespace EthLib.Consensus.PqDepartedCounts

open Base

variable {preset : Preset} {fork : Fork}

/-! ## The counts -/

-- These two definitions copy those of `Totality/Departures.lean`, whose imports do not build here.
--
-- Review only: once they build, both equal the definitions there by `rfl`.

/-- The number of positions of the registry active at the epoch before an epoch, and not at it. -/
def departingAt (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  ((List.range state.validators.data.size).filter fun position =>
    isActiveAt state (UInt64.ofNat (epoch - 1)) position &&
      !isActiveAt state (UInt64.ofNat epoch) position).length

/-- The number of positions that left the active set from a first epoch, before the current one.
-/
def departedSince (state : BeaconState preset fork) (first : Nat) : Nat :=
  ((List.range' first ((getCurrentEpoch state).toNat - first)).map (departingAt state)).sum

/-- Whether a position leaves the active set at an epoch. -/
private abbrev Departs (state : BeaconState preset fork) (epoch position : Nat) : Bool :=
  isActiveAt state (UInt64.ofNat (epoch - 1)) position &&
    !isActiveAt state (UInt64.ofNat epoch) position

/-- A position that leaves the active set at an epoch below `2^64` holds a validator.

Its activation epoch is below that epoch and its exit epoch is that epoch. -/
private theorem departs_iff {state : BeaconState preset fork} {epoch position : Nat}
    (small : epoch < 2 ^ 64) :
    Departs state epoch position = true ↔ ∃ v, state.validators.data[position]? = some v ∧
      v.activationEpoch.toNat + 1 ≤ epoch ∧ v.exitEpoch.toNat = epoch := by
  have previous : (UInt64.ofNat (epoch - 1)).toNat = epoch - 1 :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le _ _) small)
  have now : (UInt64.ofNat epoch).toNat = epoch := UInt64.toNat_ofNat_of_lt' small
  cases found : state.validators.data[position]? with
  | none => simp [Departs, isActiveAt, found]
  | some v =>
    simp only [Departs, isActiveAt, found, Option.map_some, Option.getD_some, isActiveValidator,
      Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
      decide_eq_false_iff_not, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, previous, now,
      Option.some.injEq, exists_eq_left', Nat.not_le, Nat.not_lt]
    omega

/-- Counting the positions of a range that pass a test, against a longer count. -/
private theorem length_filter_range_le {n m : Nat} {test other : Nat → Bool}
    (implies : ∀ p, p < n → test p = true → other p = true ∧ p < m) :
    ((List.range n).filter test).length ≤ ((List.range m).filter other).length := by
  apply List.Subperm.length_le
  apply List.subperm_of_subset (List.nodup_range.filter _)
  intro p member
  obtain ⟨inside, passes⟩ := List.mem_filter.mp member
  obtain ⟨passesOther, below⟩ := implies p (List.mem_range.mp inside) passes
  exact List.mem_filter.mpr ⟨List.mem_range.mpr below, passesOther⟩

/-- A count misses one position that the longer count holds, so it is strictly smaller. -/
private theorem length_filter_range_lt {n m : Nat} {test other : Nat → Bool} {missed : Nat}
    (implies : ∀ p, p < n → test p = true → other p = true ∧ p < m)
    (absent : test missed = false) (present : missed < m ∧ other missed = true) :
    ((List.range n).filter test).length < ((List.range m).filter other).length := by
  have inBig : missed ∈ (List.range m).filter other :=
    List.mem_filter.mpr ⟨List.mem_range.mpr present.1, present.2⟩
  have sub : (List.range n).filter test ⊆ ((List.range m).filter other).erase missed := by
    intro p member
    obtain ⟨inside, passes⟩ := List.mem_filter.mp member
    obtain ⟨passesOther, below⟩ := implies p (List.mem_range.mp inside) passes
    have ne : p ≠ missed := by
      rintro rfl
      rw [absent] at passes
      cases passes
    exact (List.mem_erase_of_ne ne).mpr
      (List.mem_filter.mpr ⟨List.mem_range.mpr below, passesOther⟩)
  have le := (List.subperm_of_subset (List.nodup_range.filter _) sub).length_le
  rw [List.length_erase_of_mem inBig] at le
  have pos := List.length_pos_of_mem inBig
  omega

/-- Sums of a list taken termwise smaller are smaller. -/
private theorem sum_map_le {l : List Nat} {f g : Nat → Nat} (le : ∀ y ∈ l, f y ≤ g y) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le y (by simp)) (ih fun z member => le z (by simp [member]))

/-- Sums of a list taken termwise smaller, and strictly smaller at one term, are strictly smaller.
-/
private theorem sum_map_lt {l : List Nat} {f g : Nat → Nat} (le : ∀ y ∈ l, f y ≤ g y) {x : Nat}
    (member : x ∈ l) (lt : f x < g x) : (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => simp at member
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp member with rfl | later
    · exact Nat.add_lt_add_of_lt_of_le lt (sum_map_le fun z inside => le z (by simp [inside]))
    · exact Nat.add_lt_add_of_le_of_lt (le y (by simp))
        (ih (fun z inside => le z (by simp [inside])) later)

/-! ## An epoch boundary -/

/-- Each position with an exit epoch keeps it, and keeps an activation epoch no later. -/
def ExitedKept {other : Fork} (state : BeaconState preset fork)
    (after : BeaconState preset other) : Prop :=
  ∀ (position : Nat) (v : Validator), state.validators.data[position]? = some v →
    v.exitEpoch ≠ FAR_FUTURE_EPOCH → ∃ w, after.validators.data[position]? = some w ∧
      w.exitEpoch = v.exitEpoch ∧ w.activationEpoch ≤ v.activationEpoch

/-- A step that keeps the exited validators keeps who leaves at each epoch before the far future.
-/
theorem departingAt_le_of_exitedKept {other : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset other} (kept : ExitedKept state after) {epoch : Nat}
    (below : epoch < FAR_FUTURE_EPOCH.toNat) :
    departingAt state epoch ≤ departingAt after epoch := by
  have small : epoch < 2 ^ 64 := Nat.lt_trans below (by decide)
  apply length_filter_range_le
  intro p _ passes
  obtain ⟨v, found, activated, exits⟩ := (departs_iff small).mp passes
  have assigned : v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    intro far
    rw [far] at exits
    omega
  obtain ⟨w, read, sameExit, earlier⟩ := kept p v found assigned
  have earlier := UInt64.le_iff_toNat_le.mp earlier
  refine ⟨(departs_iff (state := after) small).mpr
    ⟨w, read, by omega, by rw [sameExit]; exact exits⟩,
    (Array.getElem?_eq_some_iff.mp read).1⟩

/-- At an epoch boundary that keeps the exited validators, the count grows by those that leave.

The first epoch of the count must be at most the epoch that ends. -/
theorem departedSince_add_departingAt_le_of_exitedKept {other : Fork}
    {state : BeaconState preset fork} {after : BeaconState preset other}
    (kept : ExitedKept state after)
    (next : (getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1) {first : Nat}
    (started : first ≤ (getCurrentEpoch state).toNat) :
    departedSince state first + departingAt state (getCurrentEpoch state).toNat ≤
      departedSince after first := by
  -- The epoch after is below `2^64`, so every epoch counted is below the far future.
  have bound := (getCurrentEpoch after).toNat_lt
  have epochs (y : Nat) (le : y ≤ (getCurrentEpoch state).toNat) :
      departingAt state y ≤ departingAt after y :=
    departingAt_le_of_exitedKept kept (by change y < 18446744073709551615; omega)
  unfold departedSince
  rw [next, show (getCurrentEpoch state).toNat + 1 - first =
      (getCurrentEpoch state).toNat - first + 1 by omega, List.range'_concat, List.map_append,
    List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  refine Nat.add_le_add (sum_map_le fun y member => epochs y ?_) ?_
  · rw [List.mem_range'_1] at member
    omega
  rw [show first + 1 * ((getCurrentEpoch state).toNat - first) = (getCurrentEpoch state).toNat
    by omega]
  exact epochs _ (Nat.le_refl _)

/-- Two steps that keep the exited validators keep them together. -/
theorem ExitedKept.trans {second third : Fork} {state : BeaconState preset fork}
    {middle : BeaconState preset second} {after : BeaconState preset third}
    (one : ExitedKept state middle) (two : ExitedKept middle after) : ExitedKept state after := by
  intro position v found assigned
  obtain ⟨u, atMiddle, sameExit, earlier⟩ := one position v found assigned
  obtain ⟨w, atAfter, sameExit', earlier'⟩ := two position u atMiddle (sameExit ▸ assigned)
  exact ⟨w, atAfter, sameExit'.trans sameExit, UInt64.le_trans earlier' earlier⟩

/-- A step that keeps the registry keeps the exited validators. -/
theorem ExitedKept.of_validators {other : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset other} (same : after.validators.data = state.validators.data) :
    ExitedKept state after := fun _ v found _ =>
  ⟨v, same ▸ found, rfl, UInt64.le_refl _⟩

/-! ## The upgrade to PQ -/

private abbrev before (a b : Validator × Nat) : Bool :=
  if a.1.effectiveBalance == b.1.effectiveBalance then decide (a.2 ≤ b.2)
  else decide (a.1.effectiveBalance > b.1.effectiveBalance)

private def winners (cap : UInt64) (pre : BeaconState preset .hegota) (keys : Std.TreeSet Nat) :=
  (((pre.validators.data.toList.zipIdx.filter fun (v, i) =>
    keys.contains i && isActiveValidator v (getCurrentEpoch pre)).mergeSort before).take
      cap.toNat).map Prod.snd

-- `PqRanking.pqSignerIndices_eligible` states this, but its imports do not build here.

/-- Each signer of the upgrade is a validator active at the current epoch. -/
private theorem signer_active {cap : UInt64} {pre : BeaconState preset .hegota}
    {keys : Std.TreeSet Nat} {i : Nat}
    (selected : (pqSignerIndices cap pre keys).contains i = true) :
    ∃ v, pre.validators.data[i]? = some v ∧ isActiveValidator v (getCurrentEpoch pre) = true := by
  have equiv : (Std.TreeSet.ofList (winners cap pre keys) compare).Equiv
      (pqSignerIndices cap pre keys) := by
    simpa only [winners, before, pqSignerIndices, List.foldl_map] using
      (Std.TreeSet.ofList_equiv_foldl (cmp := compare) (l := winners cap pre keys))
  rw [← equiv.contains_eq, Std.TreeSet.contains_ofList, List.contains_iff_mem] at selected
  obtain ⟨⟨v, j⟩, member, rfl⟩ := List.mem_map.mp selected
  obtain ⟨found, valid⟩ := List.mem_filter.mp (List.mem_mergeSort.mp (List.take_subset _ _ member))
  obtain ⟨-, active⟩ := Bool.and_eq_true_iff.mp valid
  exact ⟨v, by simpa using List.mk_mem_zipIdx_iff_getElem?.mp found, active⟩

/-- The upgrade to PQ keeps the slot, so it keeps the current epoch. -/
theorem upgradeToPq_currentEpoch {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    getCurrentEpoch post = getCurrentEpoch pre := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, rfl⟩ := ok
    rfl
  · simp [liftSsz, Except.mapError, bind, Except.bind] at ok

/-- The validator that the upgrade to PQ assigns at a position, and its role. -/
private theorem upgradeToPq_at {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {p : Nat}
    (inside : p < pre.validators.data.size) :
    ∃ inPost : p < post.validators.data.size,
      let v := pre.validators.data[p]
      let keys := pqRegisteredIndices pre
      let signer := (pqSignerIndices config.MAX_ACTIVE_VALIDATORS pre keys).contains p
      let epoch := getCurrentEpoch pre
      let delay := config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
      post.validators.data[p] = if signer then v else if keys.contains p then
          { v with activationEligibilityEpoch := epoch, activationEpoch := FAR_FUTURE_EPOCH }
        else if isActiveValidator v epoch && v.exitEpoch == FAR_FUTURE_EPOCH &&
            hasExecutionWithdrawalCredential v then { v with activationEpoch := FAR_FUTURE_EPOCH }
        else { v with exitEpoch := min v.exitEpoch epoch, withdrawableEpoch :=
          if v.slashed then v.withdrawableEpoch else min (epoch + delay) v.withdrawableEpoch } := by
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPq_validators ok)
  have inPost : p < post.validators.data.size := size ▸ inside
  exact ⟨inPost, upgradePqValidator_eq (each p inside inPost)⟩

/-- A position that leaves the active set after the upgrade to PQ, before its epoch, left before.
-/
private theorem departs_of_upgradeToPq {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {y p : Nat}
    (early : y < (getCurrentEpoch pre).toNat) (departs : Departs post y p = true) :
    Departs pre y p = true := by
  have small : y < 2 ^ 64 := Nat.lt_trans early (getCurrentEpoch pre).toNat_lt
  obtain ⟨w, found, activated, exits⟩ := (departs_iff small).mp departs
  have size := (computeValidators_spec (upgradeToPq_validators ok)).1
  have inPost := (Array.getElem?_eq_some_iff.mp found).1
  have inside : p < pre.validators.data.size := size ▸ inPost
  obtain ⟨_, assigned⟩ := upgradeToPq_at ok inside
  dsimp only at assigned
  rw [Array.getElem?_eq_getElem inPost, Option.some.injEq] at found
  subst found
  refine (departs_iff small).mpr ⟨_, Array.getElem?_eq_getElem inside, ?_⟩
  -- An activation at the far future cannot come before an epoch below `2^64`.
  have far : FAR_FUTURE_EPOCH.toNat + 1 = 2 ^ 64 := rfl
  split at assigned
  · rw [assigned] at activated exits
    exact ⟨activated, exits⟩
  split at assigned
  · rw [assigned] at activated
    simp only at activated
    omega
  split at assigned
  · rw [assigned] at activated
    simp only at activated
    omega
  · rw [assigned] at activated exits
    simp only at activated exits
    refine ⟨activated, ?_⟩
    rw [UInt64.min_def] at exits
    split at exits
    · exact exits
    · omega

/-- Before its epoch, the upgrade to PQ never adds a position that leaves the active set. -/
theorem departingAt_upgradeToPq_le {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {y : Nat}
    (early : y < (getCurrentEpoch pre).toNat) : departingAt post y ≤ departingAt pre y := by
  have size := (computeValidators_spec (upgradeToPq_validators ok)).1
  exact length_filter_range_le fun p inside passes =>
    ⟨departs_of_upgradeToPq ok early passes, size ▸ inside⟩

/-- The upgrade to PQ never raises the count of positions that left the active set. -/
theorem departedSince_upgradeToPq_le {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) (first : Nat) :
    departedSince post first ≤ departedSince pre first := by
  unfold departedSince
  rw [upgradeToPq_currentEpoch ok]
  refine sum_map_le fun y member => departingAt_upgradeToPq_le ok ?_
  rw [List.mem_range'_1] at member
  omega

/-- The upgrade to PQ lowers the count by a registered position that left the active set in it.

The upgrade sets the activation epoch of that position to the far future. -/
theorem departedSince_upgradeToPq_lt {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) {first y p : Nat}
    (registered : (pqRegisteredIndices pre).contains p = true)
    (departs : (isActiveAt pre (UInt64.ofNat (y - 1)) p &&
      !isActiveAt pre (UInt64.ofNat y) p) = true)
    (started : first ≤ y) (early : y < (getCurrentEpoch pre).toNat) :
    departedSince post first < departedSince pre first := by
  have small : y < 2 ^ 64 := Nat.lt_trans early (getCurrentEpoch pre).toNat_lt
  have size := (computeValidators_spec (upgradeToPq_validators ok)).1
  obtain ⟨v, found, activated, exits⟩ := (departs_iff small).mp departs
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨inPost, assigned⟩ := upgradeToPq_at ok inside
  dsimp only at assigned
  rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
  subst found
  -- The position is not active at the epoch of the upgrade, so it does not sign.
  have notSigner : (pqSignerIndices config.MAX_ACTIVE_VALIDATORS pre
      (pqRegisteredIndices pre)).contains p = false := by
    cases signs : (pqSignerIndices config.MAX_ACTIVE_VALIDATORS pre
      (pqRegisteredIndices pre)).contains p
    · rfl
    · obtain ⟨u, read, active⟩ := signer_active signs
      rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at read
      subst read
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
        UInt64.lt_iff_toNat_lt] at active
      omega
  simp only [notSigner, registered, Bool.false_eq_true, ↓reduceIte] at assigned
  -- So it leaves the active set before the upgrade and not after it.
  have absent : Departs post y p = false := by
    cases leaves : Departs post y p
    · rfl
    · obtain ⟨w, read, after, -⟩ := (departs_iff small).mp leaves
      rw [Array.getElem?_eq_getElem inPost, Option.some.injEq, assigned] at read
      subst read
      simp only at after
      have far : FAR_FUTURE_EPOCH.toNat + 1 = 2 ^ 64 := rfl
      omega
  unfold departedSince
  rw [upgradeToPq_currentEpoch ok]
  refine sum_map_lt (fun z member => departingAt_upgradeToPq_le ok ?_)
    (List.mem_range'_1.mpr ⟨started, by omega⟩)
    (length_filter_range_lt (fun q inside passes =>
      ⟨departs_of_upgradeToPq ok early passes, size ▸ inside⟩) absent ⟨inside, departs⟩)
  rw [List.mem_range'_1] at member
  omega

end EthLib.Consensus.PqDepartedCounts
