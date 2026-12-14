module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Selection
public import EthLib.Consensus.Proofs.Mutators

/-!
# The checked transfers of the PQ upgrade refine `move`

`apply_upgrade_consolidation` (fork.md:117–130 at d6491af02) moves a balance in two writes.

It raises the target's balance by the source's balance, with a checked addition.

Then it sets the source's balance to zero.

A successful call is Accounting's `move` on the balances read as natural numbers.

A successful fold of such calls is the fold of `move`, in the same order.

So Accounting's `credit`, `conserved` and `orderIndependent` hold for the executable transfers.

The threshold pass of `process_validator_pq_registrations` writes only validators.

So the whole pass leaves the balances of its transfers.

The transfer and merge results assume success; none proves that a call succeeds.

The finality filter keeps every balance with no premise.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation

open Base

variable {preset : Preset}

/-- The balance at a validator index as a natural number, or zero past the balances. -/
def balanceOf (s : BeaconState preset .hegota) (i : ValidatorIndex) : Nat :=
  ((s.balances.data[i.toNat]?).getD 0).toNat

/-- The finality filter writes only the registrations. -/
theorem balanceOf_removeUnfinalizedRegistrations (pre : BeaconState preset .hegota) :
    balanceOf (removeUnfinalizedRegistrations pre) = balanceOf pre :=
  rfl

/-- Writing a validator keeps every balance. -/
private theorem balanceOf_setValidator {b b' : BeaconState preset .hegota} {i : ValidatorIndex}
    {v : Validator} (set : b.setValidator i v = .ok b') : balanceOf b' = balanceOf b := by
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

/-- A successful `apply_upgrade_consolidation` is `move` on the balances.

It needs no premise on its endpoints: when they are equal, both give that balance zero. -/
theorem balanceOf_applyUpgradeConsolidation {pre post : BeaconState preset .hegota}
    {source target : ValidatorIndex}
    (ok : applyUpgradeConsolidation pre source target = .ok post) :
    balanceOf post = move (balanceOf pre) (source, target) := by
  unfold applyUpgradeConsolidation at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨_, _, amount, read, mid, raised, cleared, zeroed, _, _, written⟩ := ok
  rw [balanceOf_setValidator written]
  obtain ⟨_, rfl⟩ := setBalance_ok zeroed
  obtain ⟨tIn, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
  rw [getBalance_eq_getBalanceAt, getBalanceAt_eq_ok_iff] at read
  have key : ∀ {a b : ValidatorIndex}, a.toNat = b.toNat ↔ a = b := UInt64.toNat_inj
  funext i
  simp only [balanceOf, move, BeaconState.putBalance, Array.getElem?_set, key]
  by_cases hs : i = source
  · subst hs
    simp
  · by_cases ht : i = target
    · subst ht
      simp [Ne.symm hs, hs, Array.getElem?_eq_getElem tIn, read, UInt64.toNat_add,
        Nat.mod_eq_of_lt fits]
    · simp [hs, ht, Ne.symm hs, Ne.symm ht]

/-- A successful fold of the transfers is the fold of `move`, in the same order. -/
theorem balanceOf_foldlM_applyUpgradeConsolidation :
    ∀ {es : List (ValidatorIndex × ValidatorIndex)} {pre post : BeaconState preset .hegota},
      es.foldlM (fun b p => applyUpgradeConsolidation b p.1 p.2) pre = .ok post →
      balanceOf post = es.foldl move (balanceOf pre)
  | [], pre, post, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    rfl
  | (s, t) :: es, pre, post, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨mid, step, rest⟩ := ok
    rw [List.foldl_cons, ← balanceOf_applyUpgradeConsolidation step]
    exact balanceOf_foldlM_applyUpgradeConsolidation rest

/-- The exact credit of a successful fold: each index holds the balances that end there. -/
theorem foldlM_credit {xs : List ValidatorIndex} (unique : xs.Nodup)
    {es : List (ValidatorIndex × ValidatorIndex)}
    (valid : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2) {pre post : BeaconState preset .hegota}
    (ok : es.foldlM (fun b p => applyUpgradeConsolidation b p.1 p.2) pre = .ok post)
    {j : ValidatorIndex} (hj : j ∈ xs) :
    balanceOf post j =
      (xs.map fun i => if destination es i = j then balanceOf pre i else 0).sum := by
  rw [balanceOf_foldlM_applyUpgradeConsolidation ok]
  exact credit xs unique _ es valid j hj

/-- A successful fold conserves the sum of the balances over `xs`. -/
theorem foldlM_conserved {xs : List ValidatorIndex} (unique : xs.Nodup)
    {es : List (ValidatorIndex × ValidatorIndex)}
    (valid : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2) {pre post : BeaconState preset .hegota}
    (ok : es.foldlM (fun b p => applyUpgradeConsolidation b p.1 p.2) pre = .ok post) :
    (xs.map (balanceOf post)).sum = (xs.map (balanceOf pre)).sum := by
  rw [balanceOf_foldlM_applyUpgradeConsolidation ok]
  exact conserved xs unique _ es valid

/-- Two successful folds of permuted transfers leave each balance in `xs` the same.

The sources must be distinct, and no target may be a source. -/
theorem foldlM_orderIndependent {xs : List ValidatorIndex} (unique : xs.Nodup)
    {es fs : List (ValidatorIndex × ValidatorIndex)} (perm : es.Perm fs)
    (valid : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2)
    (sources : (es.map Prod.fst).Nodup) (terminal : ∀ e ∈ es, e.2 ∉ es.map Prod.fst)
    {pre first second : BeaconState preset .hegota}
    (okE : es.foldlM (fun b p => applyUpgradeConsolidation b p.1 p.2) pre = .ok first)
    (okF : fs.foldlM (fun b p => applyUpgradeConsolidation b p.1 p.2) pre = .ok second)
    {j : ValidatorIndex} (hj : j ∈ xs) : balanceOf first j = balanceOf second j := by
  rw [balanceOf_foldlM_applyUpgradeConsolidation okE,
    balanceOf_foldlM_applyUpgradeConsolidation okF]
  exact orderIndependent xs unique _ perm valid sources terminal j hj

/-! ## The uncapped fold over the selected pairs

From ad64fb622 the upgrade folds only the applied pairs (`appliedConsolidations`).

These three statements are about the fold over every selected pair.

The upgrade runs that fold only when no pair is skipped. -/

/-- The transfers of every selected pair credit each index of `xs` with the balances that end there.

`xs` holds every owner of a registration of the Heze state, so the selected pairs are valid. -/
theorem upgradeTransfers_credit {pre post : BeaconState preset .hegota}
    {xs : List ValidatorIndex} (unique : xs.Nodup)
    (inside : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex ∈ xs)
    (ok : (getConsolidationTargets (removeUnfinalizedRegistrations pre)).foldlM
      (fun b p => applyUpgradeConsolidation b p.1 p.2) (removeUnfinalizedRegistrations pre) =
        .ok post)
    {j : ValidatorIndex} (hj : j ∈ xs) :
    balanceOf post j = (xs.map fun i =>
      if destination (getConsolidationTargets (removeUnfinalizedRegistrations pre)) i = j then
        balanceOf pre i else 0).sum :=
  foldlM_credit unique (getConsolidationTargets_removeUnfinalizedRegistrations_valid inside) ok hj

/-- The transfers of every selected pair conserve the sum of the balances over `xs`. -/
theorem upgradeTransfers_conserved {pre post : BeaconState preset .hegota}
    {xs : List ValidatorIndex} (unique : xs.Nodup)
    (inside : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex ∈ xs)
    (ok : (getConsolidationTargets (removeUnfinalizedRegistrations pre)).foldlM
      (fun b p => applyUpgradeConsolidation b p.1 p.2) (removeUnfinalizedRegistrations pre) =
        .ok post) :
    (xs.map (balanceOf post)).sum = (xs.map (balanceOf pre)).sum :=
  foldlM_conserved (pre := removeUnfinalizedRegistrations pre) unique
    (getConsolidationTargets_removeUnfinalizedRegistrations_valid inside) ok

/-- Any successful order of the transfers of every selected pair leaves each balance in `xs` alike.

The capped loop of ad64fb622 does depend on the order, since a skipped pair moves nothing.

Take a limit of 10, a target at 6, and sources at 4 and 3.

In that order the 4 applies at exactly 10 and the 3 is skipped.

Reversed, the 3 applies and the 4 is skipped. -/
theorem upgradeTransfers_perm {pre first second : BeaconState preset .hegota}
    {xs : List ValidatorIndex} (unique : xs.Nodup) (owners : OwnersDistinct pre (by decide))
    (inside : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex ∈ xs)
    {fs : List (ValidatorIndex × ValidatorIndex)}
    (perm : (getConsolidationTargets (removeUnfinalizedRegistrations pre)).Perm fs)
    (okE : (getConsolidationTargets (removeUnfinalizedRegistrations pre)).foldlM
      (fun b p => applyUpgradeConsolidation b p.1 p.2) (removeUnfinalizedRegistrations pre) =
        .ok first)
    (okF : fs.foldlM (fun b p => applyUpgradeConsolidation b p.1 p.2)
      (removeUnfinalizedRegistrations pre) = .ok second)
    {j : ValidatorIndex} (hj : j ∈ xs) : balanceOf first j = balanceOf second j :=
  foldlM_orderIndependent unique perm
    (getConsolidationTargets_removeUnfinalizedRegistrations_valid inside)
    (getConsolidationTargets_sources_nodup _)
    (getConsolidationTargets_target_not_mem_sources
      (ownersDistinct_removeUnfinalizedRegistrations owners))
    okE okF hj

/-! ## The whole registration pass -/

/-- The threshold pass writes only validators, so it keeps every balance. -/
private theorem balanceOf_upgradeRegistrationSteps {targets : List ValidatorIndex} :
    ∀ {regs : List ValidatorPQRegistration} {first second : BeaconState preset .hegota},
      regs.foldlM (upgradeRegistrationStep targets) first = .ok second →
      balanceOf second = balanceOf first
  | [], first, second, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    rfl
  | r :: regs, first, second, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨mid, step, rest⟩ := ok
    obtain ⟨_, _, _, _, _, set, -⟩ := upgradeRegistrationStep_ok step
    rw [balanceOf_upgradeRegistrationSteps rest, balanceOf_setValidator set]

/-- After `process_validator_pq_registrations`, the balances are those of its applied transfers.

The pass succeeds only if its transfers succeed, and its threshold pass keeps every balance.

From ad64fb622 a transfer that would leave its target above the cap is skipped. -/
theorem balanceOf_mergeConsolidationRegistrations {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    balanceOf merged = (appliedConsolidations pre).foldl move (balanceOf pre) := by
  obtain ⟨_, -, transfers, steps⟩ := mergeConsolidationRegistrations_ok ok
  rw [balanceOf_upgradeRegistrationSteps steps,
    balanceOf_foldlM_applyUpgradeConsolidation transfers]

end EthLib.Consensus.MassConsolidation
