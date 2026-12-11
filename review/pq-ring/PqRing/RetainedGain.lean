import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.Totality.Supply
import EthLib.Consensus.Proofs.Transition.BlockCreditBound
import EthLib.Consensus.Proofs.DirectSafety.BalanceSources

/-!
# Effective stake of retained core members

The drift counts effective balances, while issuance and transfers credit actual balances.
The phase0 `process_effective_balance_updates` rule can realize a surplus from before the window.
-/

namespace EthLib.Consensus.Models.Network.RetainedGain

open Base Models

/-- Positive actual-balance gains on retained positions, measured from a fixed opening.

A loss at another position cannot offset one of these gains.
-/
def retainedCredits {preset : Preset} {fork : Base.Fork} (kept : Finset Nat)
    (opening : Nat → Nat) (s : BeaconState preset fork) : Nat :=
  ∑ i ∈ kept, ((s.balances.data[i]?.map (·.toNat)).getD 0 - opening i)

/-- This measure can be used in the PQ epoch issuance law `measure_le_of_head_slack`. -/
theorem retainedCredits_issuance {preset : Preset} {fork : Base.Fork} (kept : Finset Nat)
    (opening : Nat → Nat) :
    DeltasRaise (preset := preset) (fork := fork) (retainedCredits kept opening) ∧
    ReadsSupply (preset := preset) (fork := fork) (retainedCredits kept opening) := by
  refine ⟨?_, fun _ balances _ => by simp only [retainedCredits, balances]⟩
  intro rewards penalties index s after ok
  obtain ⟨_, inside, fits, rfl⟩ := applyDeltas_eq_ok_iff.mp ok
  unfold retainedCredits
  -- Only `index` can gain, and its actual balance grows by at most its reward.
  calc
    _ ≤ ∑ j ∈ kept, (((s.balances.data[j]?.map (·.toNat)).getD 0 - opening j) +
        (if index = j then (rewards.getD index 0).toNat else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases same : index = j
      · subst j
        simp only [BeaconState.putBalance, Array.getElem?_set, ↓reduceIte,
          Array.getElem?_eq_getElem inside, Option.map_some, Option.getD_some,
          Uint64.toNat_saturatingSub, Uint64.toNat_add_of_lt fits]
        omega
      · simp [BeaconState.putBalance, same]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Nat.add_le_add_iff_left]
      split <;> omega

/-- Positive changes on the retained keys increase the measure by at most all actual credits. -/
private theorem retainedCredits_step {preset : Preset} {fork : Base.Fork}
    (s t : BeaconState preset fork) (kept : Finset Nat) (opening : Nat → Nat) :
    retainedCredits kept opening t ≤ retainedCredits kept opening s + balanceCredits s t := by
  let delta := fun i => actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i
  have onKept : retainedCredits kept opening t ≤ retainedCredits kept opening s + ∑ i ∈ kept, delta i := by
    unfold retainedCredits
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    dsimp only [delta, actualBalanceAt]
    omega
  have allCredits : ∑ i ∈ kept, delta i ≤ balanceCredits s t := by
    unfold balanceCredits
    apply Finset.sum_le_sum_of_ne_zero
    intro i _ ne
    by_contra outside
    have miss : t.balances.data.size ≤ i := Nat.le_of_not_gt (fun h => outside (Finset.mem_range.mpr h))
    exact ne (by simp [delta, actualBalanceAt, Array.getElem?_eq_none miss])
  omega

/-- PQ `process_attestation` pays for newly set flags, and `slash_validator` pays for fresh slashings.

Only the proposer can gain, so the positive changes across all balances spend these rewards once.
-/
theorem blockCredits_le_flagGain {preset : Preset} {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset .pq} {block : BeaconBlock preset .pq}
    {s t : BeaconState preset .pq} (sets : AttestingSetsWellFormed s) (matched : BalancesMatch s)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (ok : processBlock config checks engine s block = .ok t) {base : Nat → Nat}
    (reads : BlockCredits.Reads s base) (outside : ∀ i, s.validators.data.size ≤ i → base i = 0) :
    balanceCredits s t ≤ (recentFlagSum t (by decide) base (2^64) -
      recentFlagSum s (by decide) base (2^64)) / 448 + newlySlashedShare s t := by
  obtain ⟨credit, flags, balances⟩ := processBlock_balance_rise_le (by decide : Base.Fork.pq ≤ .pq)
    apart lookahead sets matched ok
  have flagBound := flags (by decide) base (2^64) (by rfl) reads outside
  have den : BlockCredits.proposerDenominator = 448 := by decide
  rw [den] at flagBound
  -- The sum contains the proposer at most once, even if several attestations pay it.
  unfold balanceCredits
  calc
    _ ≤ ∑ i ∈ Finset.range t.balances.data.size,
        (if i = block.proposerIndex.toNat then credit + newlySlashedShare s t else 0) := by
      apply Finset.sum_le_sum
      intro i _
      have bound := balances i
      omega
    _ ≤ _ := by
      rw [Finset.sum_ite_eq']
      split <;> omega

/-- The two pending queues charge actual amounts consumed during this epoch.

Deposit consumption includes the opening carry and any withdrawn-key bypasses.
Consolidation consumption prices the unslashed sources of the removed prefix at maturity.
-/
theorem retainedCredits_queues {preset : Preset} {fork : Base.Fork} {config : Config}
    {checks : SignatureChecks} {s d t : BeaconState preset fork} (electra : .pectra ≤ fork)
    (matched : BalancesMatch s) (deposits : processPendingDepositsAtFork config checks s electra = .ok d)
    (consolidations : processPendingConsolidations d electra = .ok t)
    (kept : Finset Nat) (opening : Nat → Nat) :
    retainedCredits kept opening t ≤ retainedCredits kept opening s +
      consumedDeposits s d electra + consumedConsolidations d t electra := by
  have dep := (pending_deposit_bound_atFork s d matched electra deposits).2
  have con := (consolidation_transfer_bound d t electra consolidations).1
  have one := retainedCredits_step s d kept opening
  have two := retainedCredits_step d t kept opening
  omega

/-- Regardless of intervening transfers, retained members can gain only their opening headroom.

Use the cap at the end fork: at PQ the Electra maximum is not a bound for every credential.
-/
theorem retained_endpoint_gain_le {preset : Preset} {fork : Base.Fork}
    {config : Config} {checks : SignatureChecks} {g : ForkedBeaconState preset}
    {source counted : BeaconState preset fork} (kept : Finset ValidatorIndex)
    (run : Run config checks g ⟨fork, counted⟩) (genesis : Genesis config checks g)
    (caps : CapOrder preset) :
    stake (fun i => balanceAt counted i.toNat - balanceAt source i.toNat) kept ≤
      stake (fun i => (capMaxAt preset fork).toNat - balanceAt source i.toNat) kept := by
  apply Finset.sum_le_sum
  intro i _
  apply Nat.sub_le_sub_right
  unfold balanceAt
  cases found : counted.validators.data[i.toNat]? with
  | none => simp
  | some v =>
    have mem := Array.mem_of_getElem? found
    exact UInt64.le_iff_toNat_le.mp (run.effectiveBalance_capped genesis caps v mem)

/-- At an effective update, charge opening actual-over-effective surplus once per retained key.

The second term is the positive part of the change in actual balance since the opening.
It does not cancel credits to one key against debits to another.
-/
theorem retained_update_gain_le {preset : Preset} (kept : Finset ValidatorIndex)
    (cap opening input old updated : ValidatorIndex → Gwei)
    (ok : ∀ i ∈ kept, updatedEffectiveBalance preset (cap i) (input i) (old i) = .ok (updated i)) :
    stake (fun i => (updated i).toNat - (old i).toNat) kept ≤
      stake (fun i => (opening i).toNat - (old i).toNat) kept +
      stake (fun i => (input i).toNat - (opening i).toNat) kept := by
  unfold stake
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have bound := updatedEffectiveBalance_le_max (ok i hi)
  omega

/-- One extra Gwei crosses the mainnet upward threshold and realizes one ETH of effective gain.

These are two evaluations of the protocol update, not a run from genesis.
-/
theorem mainnet_retained_crossing :
    updatedEffectiveBalance Preset.mainnet 8192000000000 2049250000000 2048000000000 =
        .ok 2048000000000 ∧
    updatedEffectiveBalance Preset.mainnet 8192000000000 2049250000001 2048000000000 =
        .ok 2049000000000 := by decide

/-- Mainnet headroom of a 2048 ETH member under the two fork caps, in Gwei.

Ring spec `30c8fc45e`, `get_max_effective_balance`, permits the larger PQ cap.
The whole-core calculation assumes every seat has that credential and opening balance.
-/
theorem mainnet_core_headroom :
    (Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - 2048 * 10^9) = 0 ∧
    Config.mainnet.CORE_SIZE.toNat * ((capMaxAt Preset.mainnet .pq).toNat - 2048 * 10^9) =
      37748736 * 10^9 := by decide

/-- The least reserve valid for every subset of eligible voters at fixed endpoints.

The worst subset takes exactly the voters whose effective balances fell.
This calculation makes no claim that arbitrary endpoint pairs are reachable.
-/
theorem reserve_for_all_voters_iff (eligible : Finset ValidatorIndex)
    (old new : ValidatorIndex → ℕ) (source counted reserve : ℕ) :
    (∀ voters ⊆ eligible, 2 * counted + 3 * stake old voters ≤
        2 * source + 3 * stake new voters + reserve) ↔
      2 * counted + 3 * stake (fun i => old i - new i) eligible - 2 * source ≤ reserve := by
  let losers := eligible.filter fun i => new i < old i
  have loss : stake (fun i => old i - new i) eligible = stake (fun i => old i - new i) losers := by
    unfold stake losers
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    split <;> omega
  constructor
  · intro all
    have worst := all losers (Finset.filter_subset _ _)
    have exactLoss : stake old losers = stake new losers + stake (fun i => old i - new i) losers := by
      unfold stake
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have := (Finset.mem_filter.mp hi).2
      omega
    omega
  · intro bound voters sub
    have le : stake old voters ≤ stake new voters + stake (fun i => old i - new i) voters := by
      unfold stake
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by omega
    have := stake_mono (w := fun i => old i - new i) sub
    omega

end EthLib.Consensus.Models.Network.RetainedGain
