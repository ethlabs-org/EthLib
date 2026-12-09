module

public import EthLib.Consensus.Proofs.Transition.RegisteredValidators
public import EthLib.Consensus.Transition.UpgradePq
import Std.Data.TreeSet.Lemmas

/-!
# Candidates at the PQ fork

Registration does not require activation. Only active validators enter the ranking.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

private theorem contains_index (rs : List ValidatorPQRegistration) (keys : Std.TreeSet Nat)
    (i : Nat) : (rs.foldl (fun (s : Std.TreeSet Nat) r => s.insert r.validatorIndex.toNat)
      keys).contains i = true ↔ keys.contains i = true ∨ ∃ r ∈ rs, r.validatorIndex.toNat = i := by
  induction rs generalizing keys with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, ih, Std.TreeSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
      compare_eq_iff_eq, List.mem_cons]
    grind

/-- On a run from genesis each active registered candidate is unslashed and has no assigned exit. -/
theorem computeValidators_candidate_iff {preset : Preset} {pre : BeaconState preset .hegota}
    {g : ForkedBeaconState preset} {config : Config} {checks : SignatureChecks}
    (run : Run config checks g ⟨.hegota, pre⟩) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (v : Validator) (i : Nat) :
    let rs := (pre.validatorPqRegistrations (by decide)).data
    let keys := rs.foldl (fun (s : Std.TreeSet Nat) r => s.insert r.validatorIndex.toNat) {}
    (v, i) ∈ pre.validators.data.toList.zipIdx.filter (fun (w, j) =>
      keys.contains j && isActiveValidator w (getCurrentEpoch pre)) ↔
      pre.validators.data[i]? = some v ∧ (∃ r ∈ rs, r.validatorIndex.toNat = i) ∧
      isActiveValidator v (getCurrentEpoch pre) = true ∧ v.slashed = false ∧
      v.exitEpoch = FAR_FUTURE_EPOCH := by
  dsimp only
  simp only [List.mem_filter, List.mk_mem_zipIdx_iff_getElem?, Array.getElem?_toList,
    Bool.and_eq_true, ← Array.foldl_toList, contains_index, Std.TreeSet.contains_emptyc,
    Bool.false_eq_true, false_or, Array.mem_toList_iff]
  constructor
  · rintro ⟨found, ⟨r, mem, rfl⟩, active⟩
    obtain ⟨w, same, stays, unslashed, _⟩ := run.registeredValidator genesis caps delay r mem
    obtain rfl := Option.some.inj (same.symm.trans found)
    exact ⟨found, ⟨r, mem, rfl⟩, active, unslashed, stays⟩
  · rintro ⟨found, registered, active, _, _⟩
    exact ⟨found, registered, active⟩

/-- Testing the slashed flag and exit epoch explicitly gives the same ranked prefix at every cap. -/
theorem computeValidators_rankedPrefix {preset : Preset} {pre : BeaconState preset .hegota}
    {g : ForkedBeaconState preset} {config : Config} {checks : SignatureChecks}
    (run : Run config checks g ⟨.hegota, pre⟩) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (maxActive : UInt64) :
    let entries := pre.validators.data.toList.zipIdx
    let keys := (pre.validatorPqRegistrations (by decide)).data.foldl
      (fun (s : Std.TreeSet Nat) r => s.insert r.validatorIndex.toNat) {}
    let candidate := fun (v, i) => keys.contains i && isActiveValidator v (getCurrentEpoch pre)
    let prefixOf := fun (xs : List (Validator × Nat)) => (xs.mergeSort fun (a, i) (b, j) =>
      if a.effectiveBalance == b.effectiveBalance then i ≤ j
      else a.effectiveBalance > b.effectiveBalance).take maxActive.toNat
    prefixOf (entries.filter candidate) = prefixOf (entries.filter fun p =>
      candidate p && !p.1.slashed && p.1.exitEpoch == FAR_FUTURE_EPOCH) := by
  intro entries keys candidate prefixOf
  apply congrArg prefixOf
  apply List.filter_congr
  rintro ⟨v, i⟩ member
  cases passes : candidate (v, i) with
  | false => simp
  | true =>
    have inside := List.mem_filter.mpr ⟨member, passes⟩
    obtain ⟨_, _, _, unslashed, stays⟩ :=
      (computeValidators_candidate_iff run genesis caps delay v i).mp inside
    simp [unslashed, stays]

private abbrev before (a b : Validator × Nat) : Bool :=
  if a.1.effectiveBalance == b.1.effectiveBalance then decide (a.2 ≤ b.2)
  else decide (a.1.effectiveBalance > b.1.effectiveBalance)

private def candidates (pre : BeaconState preset .hegota) (keys : Std.TreeSet Nat) :=
  pre.validators.data.toList.zipIdx.filter fun (v, i) =>
    keys.contains i && isActiveValidator v (getCurrentEpoch pre)

private def winners (cap : UInt64) (pre : BeaconState preset .hegota) (keys : Std.TreeSet Nat) :=
  (((candidates pre keys).mergeSort before).take cap.toNat).map Prod.snd

private theorem signerSet (cap : UInt64) (pre : BeaconState preset .hegota)
    (keys : Std.TreeSet Nat) :
    (Std.TreeSet.ofList (winners cap pre keys) compare).Equiv (pqSignerIndices cap pre keys) := by
  simpa only [winners, candidates, before, pqSignerIndices, List.foldl_map] using
    (Std.TreeSet.ofList_equiv_foldl (cmp := compare) (l := winners cap pre keys))

private theorem signer_mem {cap : UInt64} {pre : BeaconState preset .hegota}
    {keys : Std.TreeSet Nat}
    {i : Nat} : (pqSignerIndices cap pre keys).contains i = true ↔ i ∈ winners cap pre keys := by
  rw [← (signerSet cap pre keys).contains_eq, Std.TreeSet.contains_ofList, List.contains_iff_mem]

/-- Even on malformed input, every selected index names an active validator in the supplied set. -/
theorem pqSignerIndices_eligible {pre : BeaconState preset .hegota} {keys : Std.TreeSet Nat}
    {cap : UInt64} {i : Nat} (selected : (pqSignerIndices cap pre keys).contains i = true) :
    keys.contains i = true ∧ ∃ v, pre.validators.data[i]? = some v ∧
      isActiveValidator v (getCurrentEpoch pre) = true := by
  obtain ⟨⟨v, j⟩, member, rfl⟩ := List.mem_map.mp (signer_mem.mp selected)
  obtain ⟨found, valid⟩ := List.mem_filter.mp (List.mem_mergeSort.mp (List.take_subset _ _ member))
  obtain ⟨registered, active⟩ := Bool.and_eq_true_iff.mp valid
  exact ⟨registered, v, by simpa using List.mk_mem_zipIdx_iff_getElem?.mp found, active⟩

/-- At the upgrade input, every signer is active, registered and within the Electra cap. -/
theorem Run.pqSigner_afterSlot {preset : Preset} {config : Config} {checks : SignatureChecks}
    {pre next : BeaconState preset .hegota} {g : ForkedBeaconState preset}
    (run : Run config checks g ⟨.hegota, pre⟩) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (slot : advanceSlot config checks pre = .ok next) {cap : UInt64} {i : Nat}
    (selected : (pqSignerIndices cap next (pqRegisteredIndices next)).contains i = true) :
    (∃ r ∈ (next.validatorPqRegistrations (by decide)).data, r.validatorIndex.toNat = i) ∧
      ∃ v, next.validators.data[i]? = some v ∧ isActiveValidator v (getCurrentEpoch next) = true ∧
        v.exitEpoch = FAR_FUTURE_EPOCH ∧ v.slashed = false ∧
        hasExecutionWithdrawalCredential v = true ∧
        v.effectiveBalance ≤ getMaxEffectiveBalance preset v ∧
        v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  obtain ⟨registered, v, found, active⟩ := pqSignerIndices_eligible selected
  simp only [pqRegisteredIndices, ← Array.foldl_toList, contains_index, Std.TreeSet.contains_emptyc,
    Bool.false_eq_true, false_or, Array.mem_toList_iff] at registered
  refine ⟨registered, v, found, active, ?_⟩
  obtain ⟨r, mem, rfl⟩ := registered
  obtain ⟨w, same, held⟩ := run.registeredValidator_afterSlot genesis caps delay slot r mem
  obtain rfl := Option.some.inj (same.symm.trans found)
  exact held

/-- The signers fill the cap, or exhaust the active candidates if fewer are available. -/
theorem pqSignerIndices_size (pre : BeaconState preset .hegota) (keys : Std.TreeSet Nat)
    (cap : UInt64) : (pqSignerIndices cap pre keys).size = min cap.toNat
      (pre.validators.data.toList.zipIdx.filter fun (v, i) =>
        keys.contains i && isActiveValidator v (getCurrentEpoch pre)).length := by
  have unique : (pre.validators.data.toList.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]; exact List.nodup_range' _
  have filtered := unique.sublist ((List.filter_sublist (l := pre.validators.data.toList.zipIdx)
    (p := fun (v, i) => keys.contains i && isActiveValidator v (getCurrentEpoch pre))).map Prod.snd)
  have permutation := (List.mergeSort_perm (candidates pre keys) before).map Prod.snd
  have sorted := permutation.nodup_iff.mpr filtered
  have taken : (winners cap pre keys).Nodup := sorted.sublist ((List.take_sublist _ _).map Prod.snd)
  rw [← (signerSet cap pre keys).size_eq, Std.TreeSet.size_ofList (by
    simp only [compare_eq_iff_eq]; exact taken)]
  simp [winners, candidates]

private theorem before_iff (a b : Validator × Nat) : before a b = true ↔
    b.1.effectiveBalance < a.1.effectiveBalance ∨
      a.1.effectiveBalance = b.1.effectiveBalance ∧ a.2 ≤ b.2 := by
  by_cases same : a.1.effectiveBalance = b.1.effectiveBalance <;> simp [before, same]

/-- Every signer outranks every excluded candidate, breaking balance ties by lower index. -/
theorem pqSignerIndices_priority {pre : BeaconState preset .hegota} {keys : Std.TreeSet Nat}
    {cap : UInt64} {i j : Nat} {v w : Validator}
    (vi : pre.validators.data[i]? = some v) (wj : pre.validators.data[j]? = some w)
    (selected : (pqSignerIndices cap pre keys).contains i = true)
    (excluded : (pqSignerIndices cap pre keys).contains j = false)
    (registered : keys.contains j = true)
    (active : isActiveValidator w (getCurrentEpoch pre) = true) :
    w.effectiveBalance < v.effectiveBalance ∨ v.effectiveBalance = w.effectiveBalance ∧ i < j := by
  let ranked := (candidates pre keys).mergeSort before
  have sorted : ranked.Pairwise (fun a b => before a b = true) := by
    apply List.pairwise_mergeSort
    · intro a b c ab bc
      simp only [before_iff] at *
      rcases ab with ab | ⟨ab, ij⟩ <;> rcases bc with bc | ⟨bc, jk⟩ <;> grind
    · intro a b
      simp only [Bool.or_eq_true, before_iff]
      grind
  obtain ⟨⟨u, k⟩, taken, rfl⟩ := List.mem_map.mp (signer_mem.mp selected)
  have lookup := List.mk_mem_zipIdx_iff_getElem?.mp
    (List.mem_filter.mp (List.mem_mergeSort.mp (List.take_subset _ _ taken))).1
  have read : pre.validators.data[k]? = some u := by simpa using lookup
  have same : u = v := Option.some.inj (read.symm.trans vi)
  subst u
  have member : (w, j) ∈ ranked := List.mem_mergeSort.mpr (List.mem_filter.mpr
    ⟨List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using wj),
      Bool.and_eq_true_iff.mpr ⟨registered, active⟩⟩)
  rw [← List.take_append_drop cap.toNat ranked, List.mem_append] at member
  rcases member with head | tail
  · have yes := signer_mem.mpr (List.mem_map.mpr ⟨(w, j), head, rfl⟩ : j ∈ winners cap pre keys)
    simp [excluded] at yes
  · have order := (before_iff _ _).mp (sorted.rel_of_mem_take_of_mem_drop taken tail)
    have ne : k ≠ j := by intro eq; subst j; simp [excluded] at selected
    exact order.imp_right fun ⟨eq, le⟩ => ⟨eq, Nat.lt_of_le_of_ne le ne⟩

end EthLib.Consensus
