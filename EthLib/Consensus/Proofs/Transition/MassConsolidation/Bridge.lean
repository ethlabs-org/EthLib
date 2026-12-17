module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Selection
public import EthLib.Consensus.Proofs.Mutators

/-!
# The checked transfers of the PQ upgrade refine `transfer`

`apply_upgrade_consolidation` (fork.md :104–123 at b2ac52cef) moves an amount in two writes.

It raises the target's balance by the amount, with a checked addition.

Then it lowers the source's balance by the amount, stopping at zero.

A successful call is Accounting's `transfer` on the balances read as natural numbers.

A successful fold of such calls is the fold of `transfer`, in the same order.

So Accounting's `foldl_transfer_apply` and `transfer_perm` hold for the executable transfers.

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

/-- An executable transfer as an Accounting event: its source, its target and its amount in Gwei. -/
def transferEvent (t : ValidatorIndex × ValidatorIndex × Gwei) :
    ValidatorIndex × ValidatorIndex × Nat :=
  (t.1, t.2.1, t.2.2.toNat)

/-- **A successful `apply_upgrade_consolidation` is `transfer` on the balances** (b2ac52cef).

The target gains `amount`, then the source loses it, stopping at zero.

It needs no premise on its endpoints or the amount. -/
theorem balanceOf_applyUpgradeConsolidation {pre post : BeaconState preset .hegota}
    {source target : ValidatorIndex} {amount : Gwei}
    (ok : applyUpgradeConsolidation pre source target amount = .ok post) :
    balanceOf post = transfer (balanceOf pre) (source, target, amount.toNat) := by
  obtain ⟨b1, b2, sv, bal, raised, lowered, -, -, -, written⟩ := applyUpgradeConsolidation_ok ok
  rw [balanceOf_setValidator written]
  unfold decreaseBalance at lowered
  simp only [bind_ok_iff] at lowered
  obtain ⟨cur, curOk, zeroed⟩ := lowered
  obtain ⟨sIn, rfl⟩ := setBalance_ok zeroed
  obtain ⟨tIn, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
  rw [getBalance_eq_getBalanceAt, getBalanceAt_eq_ok_iff] at curOk
  have key : ∀ {a b : ValidatorIndex}, a.toNat = b.toNat ↔ a = b := UInt64.toNat_inj
  have added : (pre.balances.data[target.toNat] + amount).toNat =
      pre.balances.data[target.toNat].toNat + amount.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt fits
  funext i
  simp only [balanceOf, transfer, BeaconState.putBalance, Array.getElem?_set, key]
  by_cases hs : i = source
  · subst hs
    -- The source loses the amount from what it holds after the target's gain.
    simp only [↓reduceIte, Option.getD_some]
    rw [Uint64.toNat_saturatingSub]
    simp only [BeaconState.putBalance, Array.getElem?_set, key] at curOk
    by_cases ht : i = target
    · subst ht
      simp only [↓reduceIte, Option.some.injEq] at curOk
      rw [← curOk, added]
      simp [Array.getElem?_eq_getElem tIn]
    · simp only [Ne.symm ht, ↓reduceIte] at curOk
      simp [ht, curOk]
  · by_cases ht : i = target
    · subst ht
      simp [Ne.symm hs, hs, Array.getElem?_eq_getElem tIn, added]
    · simp [hs, ht, Ne.symm hs, Ne.symm ht]

/-- A successful fold of the transfers is the fold of `transfer`, in the same order. -/
theorem balanceOf_foldlM_applyUpgradeConsolidation :
    ∀ {es : List (ValidatorIndex × ValidatorIndex × Gwei)} {pre post : BeaconState preset .hegota},
      es.foldlM (fun b t => applyUpgradeConsolidation b t.1 t.2.1 t.2.2) pre = .ok post →
      balanceOf post = (es.map transferEvent).foldl transfer (balanceOf pre)
  | [], pre, post, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    rfl
  | t :: es, pre, post, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨mid, step, rest⟩ := ok
    rw [List.map_cons, List.foldl_cons, transferEvent, ← balanceOf_applyUpgradeConsolidation step]
    exact balanceOf_foldlM_applyUpgradeConsolidation rest

/-! ## The whole registration pass -/

/-- The third loop writes only validators, so it keeps every balance. -/
private theorem balanceOf_upgradeRegistrationSteps {targets : List ValidatorIndex}
    {thresholds out : Std.TreeMap Nat Gwei} {first second : BeaconState preset .hegota}
    (ok : raiseThresholds targets thresholds first = .ok (second, out)) :
    balanceOf second = balanceOf first :=
  raiseThresholds_writes (fun b => balanceOf b = balanceOf first)
    (fun _ _ _ _ held set => (balanceOf_setValidator set).trans held) rfl ok

/-- After `process_validator_pq_registrations`, the balances are those of its applied transfers.

The pass succeeds only if its transfers succeed, and its other loops keep every balance.

From b2ac52cef each transfer moves its own amount, which it carries. -/
theorem balanceOf_mergeConsolidationRegistrations {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    balanceOf merged = ((appliedTransfers pre).map transferEvent).foldl transfer (balanceOf pre) := by
  obtain ⟨creds, thresholds, first, credsOk, sub, transfers, steps⟩ :=
    mergeConsolidationRegistrations_ok ok
  have same : balanceOf creds = balanceOf pre := by
    unfold balanceOf
    rw [(upgradeCredentials_frame credsOk).2.2.2.2.1]
  obtain ⟨out, steps⟩ := steps
  rw [balanceOf_upgradeRegistrationSteps steps,
    balanceOf_foldlM_applyUpgradeConsolidation transfers, same]

/-! ## The transfers of the applied pairs -/

/-- The events of the applied transfers name the applied pairs. -/
theorem map_fst_transferEvents (pre : BeaconState preset .hegota) :
    ((appliedTransfers pre).map transferEvent).map (fun e => (e.1, e.2.1)) =
      appliedConsolidations pre := by
  simp [appliedConsolidations, transferEvent, List.map_map, Function.comp_def]

/-- One-hop accounting requires the queue as well as the registrations to respect this shape. -/
structure OneHopPairs (pre : BeaconState preset .hegota) : Prop where
  sources : ((getConsolidationTargets pre).map Prod.fst).Nodup
  terminal : ∀ p ∈ getConsolidationTargets pre, p.2 ∉ (getConsolidationTargets pre).map Prod.fst

/-- Filtering to applied pairs preserves the one-hop shape. -/
theorem appliedTransfers_sources_terminal {pre : BeaconState preset .hegota}
    (shape : OneHopPairs pre) :
    (((appliedTransfers pre).map transferEvent).map Prod.fst).Nodup ∧
      ∀ e ∈ (appliedTransfers pre).map transferEvent,
        e.2.1 ∉ ((appliedTransfers pre).map transferEvent).map Prod.fst := by
  have sub := appliedConsolidations_sublist pre
  have firsts : ((appliedTransfers pre).map transferEvent).map Prod.fst =
      (appliedConsolidations pre).map Prod.fst := by
    rw [← map_fst_transferEvents pre]; simp [List.map_map, Function.comp_def]
  rw [firsts]
  refine ⟨shape.sources.sublist (sub.map _), fun e member named => ?_⟩
  have pair : (e.1, e.2.1) ∈ appliedConsolidations pre := by
    rw [← map_fst_transferEvents pre]; exact List.mem_map_of_mem member
  exact shape.terminal _ (sub.subset pair)
    ((sub.map _).subset named)

/-- **After the registration pass, each balance is the Heze one, plus inflows, less outflows.**

With one-hop pairs, a source receives nothing and sends its amount, stopping at zero.

A target receives the amounts of its sources, and every other index keeps its balance. -/
theorem upgradeTransfers_balance {pre merged : BeaconState preset .hegota}
    (shape : OneHopPairs pre)
    (ok : mergeConsolidationRegistrations pre = .ok merged) (x : ValidatorIndex) :
    balanceOf merged x = balanceOf pre x +
        inflowOf ((appliedTransfers pre).map transferEvent) x -
      outflowOf ((appliedTransfers pre).map transferEvent) x := by
  obtain ⟨sources, terminal⟩ := appliedTransfers_sources_terminal shape
  rw [balanceOf_mergeConsolidationRegistrations ok, foldl_transfer_apply _ sources terminal]

/-- **Any successful order of the applied transfers leaves every balance as the pass leaves it.**

Each transfer keeps its amount; with one-hop pairs the sources are distinct, and no target is
a source.

Which transfers apply, and their amounts, still depend on the order of the merge loop. -/
theorem upgradeTransfers_perm {pre merged second : BeaconState preset .hegota}
    (shape : OneHopPairs pre)
    (ok : mergeConsolidationRegistrations pre = .ok merged)
    {fs : List (ValidatorIndex × ValidatorIndex × Gwei)} (perm : (appliedTransfers pre).Perm fs)
    (okF : fs.foldlM (fun b t => applyUpgradeConsolidation b t.1 t.2.1 t.2.2) pre = .ok second) :
    balanceOf merged = balanceOf second := by
  obtain ⟨sources, terminal⟩ := appliedTransfers_sources_terminal shape
  rw [balanceOf_mergeConsolidationRegistrations ok, balanceOf_foldlM_applyUpgradeConsolidation okF]
  exact transfer_perm _ (perm.map _) sources terminal

end EthLib.Consensus.MassConsolidation
