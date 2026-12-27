module

public import EthLib.Consensus.Proofs.SlashingCount
public import EthLib.Consensus.Proofs.AccountableSafetyPq.RefillTargets
public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingFunded
public import EthLib.Consensus.Proofs.HonestCoreQuorumRiseFall
import EthLib.Consensus.Proofs.AccountableSafetyPq.NewKeysCredited

/-!
# Proofs: what a core can be credited in two epochs

The honest core quorum allows for the balances that rise in the two epochs after a state `x`.

From PQ four things credit a balance: rewards, slashing rewards, deposits and consolidations.

The deposit churn does not limit deposits to a validator that can withdraw.

A core member cannot withdraw yet, so for it each of the four has a bound of its own:

- The rewards are priced by the caps and by the number of blocks.
- A block slashes at most 80 validators, and each pays 1 / 4096 of its balance.
- The deposits pass the churn, and the churn left unused at `x`.
- A consolidation needs a source that can withdraw, and only one queued at `x` can in time.

The last point holds since a source booked after `x` waits the whole withdrawal delay.
-/

@[expose] public section

namespace EthLib.Consensus

open Base StakeFall DirectSafety DirectSafety.Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The credits of validators that cannot withdraw -/

/-- The sources queued at `x` that can withdraw within `W` epochs. -/
def soonSources (x : ForkedBeaconState preset) (px : .pq ≤ x.fork) (W : Nat) : Finset Nat :=
  ((queuedEntries x px W).map (·.sourceIndex.toNat)).toFinset

/-- The deposits and consolidations that can credit such validators in the `W` epochs after `x`.

They are the deposit churn left unused at `x`, and the churn cap of each epoch.

The consolidations are the reserves of the sources queued at `x` that can withdraw in time. -/
noncomputable def soonFunded (config : Config) (x : ForkedBeaconState preset) (px : .pq ≤ x.fork)
    (W : Nat) : Nat :=
  (x.state.depositBalanceToConsume (Nat.le_trans (by decide) px)).toNat +
    W * depositChurnCap config .pq + (stakeSeen config x px).queuedBy W

open _root_.EthLib.Consensus.Internal in
/-- **Within the withdrawal delay, a source that moves was queued at `x`.**

A source booked after `x` exits after the seed lookahead, and withdraws after the delay.

So it cannot move in a shorter window.

The source moves at most its reserve at `x` and its credits since. -/
private theorem soon_source_gain {g x y u n : ForkedBeaconState preset}
    -- A run leads from a genesis state to `x`, and `tail` leads on to `y`.
    (genesis : Genesis config checks g) (history : Run config checks g x)
    -- The tail starts from PQ, and the caps of the preset are in order.
    (tail : Run config checks x y) (px : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The withdrawal delay is positive, and it fits the upgrade to PQ.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The replay covers the epoch of `y`.
    {high : Nat} (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- A consolidation requested after `x` cannot take effect by its last epoch.
    (short : high + 1 < (getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The events are those of the replay.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The tail crosses into a new epoch at the slot after `u`.
    (first : Run config checks x u) (ok : advanceSlotAcross config checks u = .ok n)
    -- The three pieces make up the tail.
    (second : Run config checks n y) (split : (first.snoc (.slot ok)).append second = tail)
    -- The state `u` is from PQ, at the last slot of an epoch.
    (pqU : .pq ≤ u.fork) (cross : (u.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    {e : PendingConsolidation}
    -- There the pending consolidation `e` can move a balance.
    (member : e ∈ (u.state.pendingConsolidations (Nat.le_trans (by decide) pqU)).data.toList)
    -- The balance that it moves is positive.
    (positive : 0 < consolidationGain u.state (getCurrentEpoch u.state + 1) e) :
    -- Then its source was queued at `x` and can withdraw in time.
    e.sourceIndex.toNat ∈ soonSources x px (high + 1 - (getCurrentEpoch x.state).toNat) ∧
      -- It moves at most its reserve at `x` and what it was credited since.
      consolidationGain u.state (getCurrentEpoch u.state + 1) e ≤
        reserveAt x e.sourceIndex.toNat +
          DirectSafety.sourceCredits (withdrawableAt y e.sourceIndex.toNat)
            e.sourceIndex.toNat events := by
  have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  obtain ⟨w, read, unslashed, ready, gainEq⟩ := gain_pos positive
  rw [gainEq]
  have tailEq : tail = first.append ((Run.nil.snoc (.slot ok)).append second) := by
    rw [← split, Run.snoc_append_eq]
  obtain ⟨before, beforeOk, prefix_⟩ := Run.balanceEvents_prefix first
    ((Run.nil.snoc (.slot ok)).append second) high events (by rw [← tailEq]; exact replayed)
  have stepped := crossing_epoch ok cross
  have ny := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps second.chainSteps)
  have xu := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps first.chainSteps)
  have coverU : (getCurrentEpoch u.state).toNat ≤ high + 1 := by omega
  have reach := history.append first
  have electraX : .pectra ≤ x.fork := Nat.le_trans (by decide) px
  have electraU : .pectra ≤ u.fork := Nat.le_trans (by decide) pqU
  -- The source has an assigned exit, at least the delay before its withdrawable epoch.
  obtain ⟨w', read', -, delayed, assigned⟩ :=
    (reach.pendingConsolidation_invariant genesis electraU delayPos (fun _ => delays)).2 e member
  have sameW : w' = w := Option.some.inj (read'.symm.trans read)
  rw [sameW] at delayed assigned
  have queuedLate := ((reach.pendingConsolidationsOrdered genesis delayPos
    (fun _ => delays.delay)).2 electraU).2.1 e member w read
  have lateU : (getCurrentEpoch u.state).toNat < w.withdrawableEpoch.toNat := queuedLate.2.2
  have readyNat : w.withdrawableEpoch.toNat ≤ (getCurrentEpoch u.state).toNat + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp ready)
      (by rw [UInt64.toNat_add, UInt64.toNat_one]; exact Nat.mod_le _ _)
  -- The slot keeps its withdrawable epoch, and from there to the end it is frozen.
  obtain ⟨wn, readN, -, keptN⟩ := Step.slot_withdrawalKept ok pqU _ w read assigned
  have flag := slashedFlagAt_advanceSlotAcross ok e.sourceIndex.toNat
  simp only [slashedFlagAt, readN, read, Option.map_some, Option.getD_some] at flag
  obtain ⟨-, sameN⟩ := keptN (by rw [flag]; exact unslashed)
  have pqN : .pq ≤ n.fork := Nat.le_trans pqU (Step.slot ok).chainStep.fork_le
  have insideN := (Array.getElem?_eq_some_iff.mp readN).1
  have readyN : withdrawableAt n e.sourceIndex.toNat ≤ (getCurrentEpoch n.state).toNat := by
    simp only [withdrawableAt, readN, Option.map_some, Option.getD_some, sameN]
    omega
  have frozen := withdrawable_frozen genesis (reach.snoc (.slot ok)) second pqN caps delayPos
    twoSlots insideN readyN
  have cutoff : withdrawableAt y e.sourceIndex.toNat = w.withdrawableEpoch.toNat := by
    rw [frozen]
    simp [withdrawableAt, readN, sameN]
  have funded := credits_le_sourceCredits genesis history first px beforeOk prefix_
    e.sourceIndex.toNat (withdrawableAt y e.sourceIndex.toNat) (by rw [cutoff]; exact lateU)
  have effU : effectiveAt u e.sourceIndex.toNat = w.effectiveBalance.toNat := by
    simp [effectiveAt, read]
  -- The entry was queued at `x`, or a call of the window booked it.
  obtain ⟨removed, added, cons, queue, index, trace, fromX, ratesC, exitC, total, books,
    prefixes⟩ := Run.consLedger px (2 ^ 64) tail fun _ _ rate _ => Nat.le_of_lt rate.toNat_lt
  obtain ⟨k, -, removedFirst, queueFirst, -, -, -⟩ :=
    prefixes first ((Run.nil.snoc (.slot ok)).append second) tailEq.symm
  have mem : e ∈ (x.state.pendingConsolidations electraX).data.toList ++ added.take k := by
    rw [← queueFirst]
    exact List.mem_append_right _ member
  have inX : e ∈ (x.state.pendingConsolidations electraX).data.toList := by
    refine (List.mem_append.mp mem).resolve_right fun inAdded => ?_
    -- A booked source would withdraw past the window.
    obtain ⟨p, at_⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take inAdded)
    obtain ⟨called, found, named⟩ : ∃ called, cons[p]? = some called ∧
        called.index = some e.sourceIndex.toNat := by
      have mapped := congrArg (·[p]?) index
      simp only [List.getElem?_map, at_, Option.map_some] at mapped
      cases foundC : cons[p]? with
      | none => simp [foundC] at mapped
      | some called =>
        simp only [foundC, Option.map_some, Option.some.injEq] at mapped
        exact ⟨called, rfl, mapped⟩
    have calledIn := List.mem_of_getElem? found
    obtain ⟨exitY, fits⟩ := exitC called calledIn _ named
    have notFar : called.call.epoch ≠ FAR_FUTURE_EPOCH := by
      intro far
      rw [far] at fits
      have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      omega
    obtain ⟨wy, readY, exitEq⟩ := exitY notFar
    obtain ⟨later, readL, keptL⟩ :=
      (((Run.nil (first := u)).snoc (.slot ok)).append second).registryLifecycle_of_pq
        (Nat.le_trans (by decide) pqU) |>.validators _ w read
    have sameL : later = wy := Option.some.inj (readL.symm.trans readY)
    rw [sameL] at keptL
    have exitSame := keptL.exitEpoch assigned
    have starts := fromX called calledIn
    have placed := call_first_le called.call
    rw [← exitEq, exitSame] at placed
    omega
  -- So the source counts at its reserve at `x`.
  have inside := history.pendingConsolidation_sources genesis delayPos electraX e inX
  have counts := effectiveAt_le_reserveAt_add_credits first px coverU beforeOk inside
  obtain ⟨vx, readX, -, -, assignedX⟩ :=
    (history.pendingConsolidation_invariant genesis electraX delayPos (fun _ => delays)).2 e inX
  obtain ⟨wu, readU, -, keptU⟩ := first.withdrawableKept_pq px _ vx readX assignedX
  have sameU : wu = w := Option.some.inj (readU.symm.trans read)
  rw [sameU] at keptU
  obtain ⟨-, sameX⟩ := keptU unslashed
  refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨e, List.mem_filter.mpr ⟨inX, ?_⟩, rfl⟩), by omega⟩
  simp only [readX, Option.any_some, decide_eq_true_eq]
  rw [← sameX]
  omega

open _root_.EthLib.Consensus.Internal in
/-- **From PQ, the credits of validators that cannot withdraw at the end of a short tail.**

They are the rewards, the slashing rewards, and `soonFunded`.

The rewards are those of the validators and of the queued sources whose balance moves to them.

The tail is shorter than the seed lookahead and the withdrawal delay together. -/
theorem Run.unwithdrawnCredits_le {g x y : ForkedBeaconState preset}
    -- A run leads from a genesis state to `x`, and `tail` leads on to `y`.
    (genesis : Genesis config checks g) (history : Run config checks g x)
    -- The tail starts from PQ.
    (tail : Run config checks x y) (px : .pq ≤ x.fork)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawal delay is positive, and it fits the upgrade to PQ.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The replay covers the epoch of `y`.
    {high : Nat} (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- A consolidation requested after `x` cannot take effect by its last epoch.
    (short : high + 1 < (getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The events are those of the replay.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The validators cannot withdraw yet at `y`.
    (P : Finset Nat) (held : P ⊆ unwithdrawn y) :
    -- Then their credits are at most these three terms.
    ∑ j ∈ P, credits j events ≤
      ∑ j ∈ P ∪ soonSources x px (high + 1 - (getCurrentEpoch x.state).toNat),
          creditsAtOf .rewards j events +
        creditsOf .slashings events +
        soonFunded config x px (high + 1 - (getCurrentEpoch x.state).toNat) := by
  classical
  have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  have xy := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  set W := high + 1 - (getCurrentEpoch x.state).toNat with hW
  set Src := (Finset.range y.state.validators.data.size).filter (SourceGains tail) with hSrc
  have after : ∀ j ∈ P, (getCurrentEpoch y.state).toNat < withdrawableAt y j := fun j inP => by
    have late := (Finset.mem_filter.mp (held inP)).2
    obtain ⟨v, found, later⟩ := (Option.any_eq_true _ _).mp late
    simp only [withdrawableAt, found, Option.map_some, Option.getD_some]
    exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true later)
  -- A source whose balance moved can withdraw by the end, so it is not among the validators.
  have disjoint : Disjoint P Src := Finset.disjoint_left.mpr fun j inP inS => by
    have := gainer_withdrawable genesis history tail caps delayPos delays twoSlots
      (Finset.mem_filter.mp inS).2
    have := after j inP
    omega
  -- Each source that moves was queued at `x`, and moves its reserve there and its credits.
  let qpart := fun j => if j ∈ (queuedEntries x px W).map (·.sourceIndex.toNat) then
    reserveAt x j else 0
  let B := fun j => qpart j + DirectSafety.sourceCredits (withdrawableAt y j) j events
  have gains := Run.gains_le_sources genesis history tail px delayPos delays B
    fun first ok second split pqU cross e member positive => by
      obtain ⟨queued, moved⟩ := soon_source_gain genesis history tail px caps delay delays twoSlots
        cover short replayed first ok second split pqU cross member positive
      have listed : e.sourceIndex.toNat ∈ (queuedEntries x px W).map (·.sourceIndex.toNat) :=
        List.mem_toFinset.mp queued
      have value : qpart e.sourceIndex.toNat = reserveAt x e.sourceIndex.toNat :=
        ite_eq_left listed
      simp only [B, value]
      exact moved
  have srcSoon : Src ⊆ soonSources x px W := fun j inS => by
    obtain ⟨u, n, first, ok, second, split, pqU, cross, e, member, rfl, positive⟩ :=
      (Finset.mem_filter.mp inS).2
    exact (soon_source_gain genesis history tail px caps delay delays twoSlots cover short replayed
      first ok second split pqU cross member positive).1
  have consK := Run.consolidations_le_gains genesis history tail px delayPos delays replayed
    (P ∪ Src)
  rw [Finset.sum_union disjoint] at consK
  -- The credits of the validators, by source.
  obtain ⟨boundedE, sourcesE⟩ := events_pq genesis history tail px replayed
  have fourP : ∑ j ∈ P, credits j events ≤
      ∑ j ∈ P, creditsAtOf .rewards j events + ∑ j ∈ P, creditsAtOf .slashings j events +
        ∑ j ∈ P, creditsAtOf .deposits j events + ∑ j ∈ P, consolidationCreditsAt j events := by
    have each := Finset.sum_le_sum (s := P) fun j _ => credits_le_four j events boundedE sourcesE
    simp only [Finset.sum_add_distrib, creditsAtOf_consolidations] at each
    exact each
  -- The deposits of the validators and the sources, each up to its own cutoff.
  let Wk := fun j => if j ∈ P then high + 3 else withdrawableAt y j
  have depAll := Run.depositCreditsBefore_le genesis history tail px cover replayed delay (P ∪ Src)
    Wk fun {m' n'} pre ok rest split j memK early crossed v found => by
      have pqM : Fork.pq ≤ m'.fork := Nat.le_trans px (fork_le_of_chainSteps pre.chainSteps)
      -- A key that could withdraw by the slot's epoch keeps that withdrawable epoch to the end.
      by_contra notLate
      have pqN : Fork.pq ≤ n'.fork := Nat.le_trans pqM (Step.slot ok).chainStep.fork_le
      have insideN := (Array.getElem?_eq_some_iff.mp found).1
      have readyN : withdrawableAt n' j ≤ (getCurrentEpoch n'.state).toNat := by
        simp only [withdrawableAt, found, Option.map_some, Option.getD_some]
        omega
      have frozen := withdrawable_frozen genesis ((history.append pre).snoc (.slot ok)) rest
        pqN caps delayPos twoSlots insideN readyN
      have atN : withdrawableAt n' j = v.withdrawableEpoch.toNat := by
        simp only [withdrawableAt, found, Option.map_some, Option.getD_some]
      by_cases inP : j ∈ P
      · have late := after j inP
        have ny := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
        omega
      · simp only [Wk, inP, ↓reduceIte] at early
        omega
  rw [Finset.sum_union disjoint] at depAll
  have depP : ∑ j ∈ P, creditsAtOf .deposits j events =
      ∑ j ∈ P, depositCreditsBefore (Wk j) j events := by
    have epochs := Run.deposit_epochs genesis history tail px replayed
    refine Finset.sum_congr rfl fun j inP => ?_
    simp only [Wk, inP, ↓reduceIte]
    exact (depositCreditsBefore_eq_of_all _ j events fun e member source => by
      have := epochs e member source
      omega).symm
  have depS : ∑ j ∈ Src, depositCreditsBefore (Wk j) j events =
      ∑ j ∈ Src, depositCreditsBefore (withdrawableAt y j) j events :=
    Finset.sum_congr rfl fun j inS => by
      have outside : j ∉ P := Finset.disjoint_right.mp disjoint inS
      simp only [Wk, outside, ↓reduceIte]
  -- The rewards and slashing rewards of the validators and the sources.
  have rewK : ∑ j ∈ P ∪ Src, creditsAtOf .rewards j events ≤
      ∑ j ∈ P ∪ soonSources x px W, creditsAtOf .rewards j events :=
    Finset.sum_le_sum_of_subset (Finset.union_subset_union_right srcSoon)
  have slashK := sum_creditsAtOf_le .slashings (P ∪ Src) events
  rw [Finset.sum_union disjoint] at rewK slashK
  -- What the sources gain, by term.
  have Bsplit : ∑ j ∈ Src, B j = ∑ j ∈ Src, qpart j + ∑ j ∈ Src, creditsAtOf .rewards j events +
      ∑ j ∈ Src, creditsAtOf .slashings j events +
      ∑ j ∈ Src, consolidationCreditsAt j events +
      ∑ j ∈ Src, depositCreditsBefore (withdrawableAt y j) j events := by
    simp only [B, DirectSafety.sourceCredits, Finset.sum_add_distrib, creditsAtOf_consolidations]
    ring
  -- The queue names each source once.
  have nodupX : ((x.state.pendingConsolidations (Nat.le_trans (by decide) px)).data.toList.map
      (·.sourceIndex.toNat)).Nodup := by
    have invX := (history.pendingConsolidation_invariant genesis (Nat.le_trans (by decide) px)
      delayPos (fun _ => delays)).1
    have mapped := List.Nodup.map (f := UInt64.toNat) (fun _ _ same => UInt64.toNat_inj.mp same)
      invX
    simpa [List.map_map, Function.comp_def] using mapped
  have qS : ∑ j ∈ Src, qpart j ≤ (stakeSeen config x px).queuedBy W :=
    queuedReserves_le (config := config) px W nodupX Src
  have depositWindow : ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
      depositChurnCap config .pq ≤ W * depositChurnCap config .pq :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Bsplit] at gains
  unfold soonFunded
  omega

/-! ## The slashing rewards, from the balances at `x` -/

/-- A total stake is a 64-bit amount, so the largest one bounds every total. -/
private theorem boundedBefore_max {x y : ForkedBeaconState preset} (tail : Run config checks x y) :
    BoundedBefore tail (UInt64.ofNat (2 ^ 64 - 1)) := by
  have top : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := by decide
  intro m n pre step rest _
  exact ⟨fun _ _ _ total _ => by have := total.toNat_lt; omega,
    fun _ total _ => by have := total.toNat_lt; omega⟩

/-- **From PQ, the slashing rewards of a short tail are at most a share of the stake slashed.**

`N` bounds the number of validators slashed, and `R` the rewards of any `N` validators.

A slashed validator counts at most its reserve at `x` and its credits since.

It cannot withdraw yet, so `Run.unwithdrawnCredits_le` bounds those credits.

They include the slashing rewards themselves, so the quotient falls by one. -/
theorem Run.slashedBalances_mul_le {g x y : ForkedBeaconState preset}
    -- A run leads from a genesis state to `x`, and `tail` leads on to `y`.
    (genesis : Genesis config checks g) (history : Run config checks g x)
    -- The tail starts from PQ, and the caps of the preset are in order.
    (tail : Run config checks x y) (px : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The withdrawal delay is positive, and it fits the upgrade to PQ.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The quotient of a slashing reward is positive.
    (quotient : 0 < preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    -- The replay covers the epoch of `y`.
    {high : Nat} (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- A consolidation requested after `x` cannot take effect by its last epoch.
    (short : high + 1 < (getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The window is shorter than the slashings vector.
    (vector : high + 1 - (getCurrentEpoch x.state).toNat <
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    -- The events are those of the replay.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The tail slashes at most `N` validators.
    {N R : Nat} (count : (newlySlashed x y).card ≤ N)
    -- They and the queued sources earn at most `R` in rewards.
    (rewards : ∑ j ∈ newlySlashed x y ∪
        soonSources x px (high + 1 - (getCurrentEpoch x.state).toNat),
      creditsAtOf .rewards j events ≤ R) :
    -- Then their slashing rewards, times the quotient less one, are at most these terms.
    (∑ i ∈ newlySlashed x y,
        tail.slashedBalance i / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) *
        (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1) ≤
      largestReserve x N (Finset.range x.state.validators.data.size) + R +
        soonFunded config x px (high + 1 - (getCurrentEpoch x.state).toNat) := by
  classical
  have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  set q := preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat
  set Slashed := newlySlashed x y
  -- Each position slashed over the run is slashed by one step of it.
  have site : ∀ {z : ForkedBeaconState preset} (r : Run config checks x z) (i : Nat),
      i ∈ newlySlashed x z → ∃ (a b : ForkedBeaconState preset) (step : Step config checks a b),
        r.Contains step ∧ NewlySlashed (a := a) (b := b) i := by
    intro z r
    induction r with
    | nil =>
      intro i member
      obtain ⟨before, after⟩ := mem_newlySlashed.mp member
      rw [before] at after
      cases after
    | @snoc middle last pre step ih =>
      intro i member
      obtain ⟨before, after⟩ := mem_newlySlashed.mp member
      cases flag : (middle.state.validators.data[i]?.map (·.slashed)).getD false with
      | true =>
        obtain ⟨a, b, inner, inside, flip⟩ := ih i (mem_newlySlashed.mpr ⟨before, flag⟩)
        exact ⟨a, b, inner, .earlier inside step, flip⟩
      | false => exact ⟨middle, last, step, .last pre step, by simp [NewlySlashed, flag, after]⟩
  have newKeys : NewKeysCredited config checks preset := newKeysCredited delayPos
  have each : ∀ i ∈ Slashed, tail.slashedBalance i ≤ reserveAt x i + credits i events :=
    fun i member => by
      obtain ⟨a, b, step, inside, flip⟩ := site tail i member
      rw [tail.slashedBalance_eq step inside flip]
      exact newlySlashed_effective_le newKeys genesis history tail px (by omega) cover replayed
        (boundedBefore_max tail) step inside i
  have heldS : Slashed ⊆ unwithdrawn y := fun i member => by
    obtain ⟨a, b, step, inside, flip⟩ := site tail i member
    exact newlySlashed_mem_unwithdrawn tail px caps delayPos cover vector step inside flip
  have credited := Run.unwithdrawnCredits_le genesis history tail px caps delay delays twoSlots
    cover short replayed Slashed heldS
  have paid := Run.slashingRewards_le genesis history tail px cover replayed
  -- The reserves of the slashed validators are at most the `N` largest at `x`.
  have matched := (Run.invariant (Genesis.invariant genesis) history).balancesMatch
  have reserves : ∑ i ∈ Slashed, reserveAt x i ≤
      largestReserve x N (Finset.range x.state.validators.data.size) := by
    set All := Finset.range x.state.validators.data.size
    refine le_trans (b := reserveOf x (Slashed ∩ All)) ?_ ?_
    · unfold reserveOf
      refine Finset.sum_le_sum_of_ne_zero fun j member nonzero => ?_
      refine Finset.mem_inter.mpr ⟨member, Finset.mem_range.mpr ?_⟩
      by_contra outside
      exact nonzero (reserveAt_eq_zero matched (Nat.le_of_not_lt outside))
    · unfold largestReserve
      exact Finset.le_sup (f := reserveOf x) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          (Finset.card_le_card Finset.inter_subset_left).trans count⟩)
  set S := ∑ i ∈ Slashed, tail.slashedBalance i / q
  have total := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib] at total
  have pooled : S * q ≤ ∑ i ∈ Slashed, tail.slashedBalance i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
  have less : S * q = S * (q - 1) + S := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  omega

/-! ## The bound of the honest core quorum -/

/-- The rewards of at most `c` validators in the `n` epochs after a state, at most.

They are the attesters' rewards at each epoch's end and the proposers' rewards in blocks.

`T` is a floor on the total stake, and `U` the most candidates for a seat of an orbit. -/
def windowRewardPrice (preset : Preset) (config : Config) (T U n c : Nat) : Nat :=
  blockRewardPrice preset config T U n +
    n * epochRewardPrice preset (c * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
      (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T U

/-- The most validators that blocks can slash by the second epoch after a state.

The state's own epoch counts too, so there are blocks of three epochs. -/
def maxSlashedInWindow (preset : Preset) : Nat :=
  maxSlashedPerBlock preset * (3 * preset.SLOTS_PER_EPOCH.toNat)

/-- On mainnet that is 7,680 validators. -/
theorem maxSlashedInWindow_mainnet : maxSlashedInWindow Preset.mainnet = 7680 := by decide

/-- The credits of at most `K` core members in the two epochs after `x`, at most.

`Slash` bounds the slashing rewards.

The rewards also count the sources queued at `x` that can withdraw in time.

A source passes its own rewards on with its balance. -/
noncomputable def coreCreditPrice (config : Config) (x : BeaconState preset .pq)
    (T U K Slash : Nat) : Nat :=
  windowRewardPrice preset config T U 2
      (K + (queuedEntries (⟨.pq, x⟩ : ForkedBeaconState preset) (Nat.le_refl _) 2).length) +
    Slash + soonFunded config (⟨.pq, x⟩ : ForkedBeaconState preset) (Nat.le_refl _) 2

/-- The rewards of at most `c` positions over a tail that ends by epoch `x + 2`. -/
private theorem windowRewards_le {g : ForkedBeaconState preset} {x t : BeaconState preset .pq}
    -- A run from a genesis state reaches `x`, and `tail` leads on to `t`.
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, x⟩)
    -- The caps of the preset are in order.
    (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩) (caps : CapOrder preset)
    -- Izar's maximum is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The attesting sets have the lengths of both presets, and an epoch at least two slots.
    (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Until epoch `x + 2`, the total stake that sets the base reward is at least `T`.
    {T U : Nat} (positive : 0 < T)
    -- The floor holds for every configuration that reads the total.
    (floor : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    -- Until then each recent orbit was drawn from at most `U` candidates a seat.
    --
    -- An orbit with no seat must have no candidate either.
    (uplift : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (late : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state late epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    -- The tail ends at most two epochs after `x`.
    (within : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2)
    -- The events are those of its replay.
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The positions `P` are at most `c`, each a 64-bit index.
    (replayed : tail.balanceEvents high = .ok events) (P : Finset Nat)
    -- An index of 64 bits is what a block can name as its proposer.
    (fits : ∀ i ∈ P, i < 2 ^ 64) {c : Nat} (few : P.card ≤ c) :
    -- Then their rewards are at most the price.
    ∑ j ∈ P, creditsAtOf .rewards j events ≤ windowRewardPrice preset config T U 2 c := by
  have epochs : epochAt (⟨.pq, t⟩ : ForkedBeaconState preset) -
      epochAt (⟨.pq, x⟩ : ForkedBeaconState preset) ≤ 2 := by
    simp only [epochAt]
    omega
  -- A state from which the tail goes on is in the window too.
  have early : ∀ {m : ForkedBeaconState preset}, Run config checks m ⟨.pq, t⟩ →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 := fun rest =>
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)) within
  have all := Run.rewardCredits_le_capped genesis history tail (Nat.le_refl _) caps
    (fun _ => raised) window.seedRoom window replayed P few positive
    (fun pre rest _ => floor pre (early rest) config)
    (fun pre rest _ late set read => uplift pre (early rest) late _ set (.inl rfl) read)
  have blocks := Run.blockRewardCredits_le_price genesis history tail (Nat.le_refl _) caps
    (fun _ => raised) window twoSlots P fits positive
    (fun pre rest _ => floor pre (early rest)) (fun pre rest _ => uplift pre (early rest)) epochs
  have same : ∀ j, creditsAtOf .rewards j events = (events.map (rewardCredit j)).sum :=
    fun _ => rfl
  simp only [same]
  exact all.trans (Nat.add_le_add blocks (Nat.mul_le_mul_right _ epochs))

/-- **From PQ, the credits of a core over the two epochs after `x`, on a run from genesis.**

They are at most `coreCreditPrice`, for any bound `Slash` on the slashing rewards.

Each validator slashed after `x` pays a fraction of its effective balance just before.

`coreCreditsWithin_card` prices those balances at the cap.

`coreCreditsWithin_of_reserves` prices them at the largest reserves of `x`. -/
theorem coreCreditsWithin_of_genesis {g : ForkedBeaconState preset} {x : BeaconState preset .pq}
    -- A run from a genesis state reaches `x`.
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, x⟩)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- Balances from `x` on are within Izar's maximum only if that is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The ring of attesting sets has the lengths of both presets.
    (window : RingWindow preset)
    -- The withdrawal delay is positive.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The delays fit an upgrade to PQ, which assigns exits outside the exit queue.
    (delays : config.UpgradeDelayFits)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Until epoch `x + 2`, the total stake that sets the base reward is at least `T`.
    {T U : Nat} (positive : 0 < T)
    -- The floor holds for every configuration that reads the total.
    (floor : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    -- Until then each recent orbit was drawn from at most `U` candidates a seat.
    --
    -- An orbit with no seat must have no candidate either.
    (uplift : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (late : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state late epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    -- The rewards for the validators slashed by epoch `x + 2` are at most `Slash`.
    {Slash : Nat} (slashed : ∀ {t : BeaconState preset .pq}
      (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∑ i ∈ newlySlashed (⟨.pq, x⟩ : ForkedBeaconState preset) ⟨.pq, t⟩,
        tail.slashedBalance i / preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat ≤ Slash)
    -- The honest validators and the number of core members are free.
    (honest : Finset ValidatorIndex) (K : Nat) :
    -- Then `K` validators that exit in the last epoch or later gain at most the price.
    CoreCreditsWithin config checks x honest K (coreCreditPrice config x T U K Slash) := by
  classical
  intro t tail events replayed within _ S card late
  have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  have lookahead := window.seedRoom
  have reach := history.append tail
  have cover : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 1 + 1 := by omega
  have two : (getCurrentEpoch x).toNat + 1 + 1 - (getCurrentEpoch x).toNat = 2 := by omega
  -- A validator that has not exited before `t`'s epoch cannot withdraw there.
  set P := S.image UInt64.toNat
  have held : P ⊆ unwithdrawn (⟨.pq, t⟩ : ForkedBeaconState preset) := by
    intro j member
    obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨w, found, alive⟩ := late v inS
    have ordered := UInt64.le_iff_toNat_le.mp
      ((reach.invariant genesis.invariant).exitsOrdered w (Array.mem_of_getElem? found))
    have top := getCurrentEpoch_succ_lt_farFuture twoSlots t
    have after : getCurrentEpoch t < w.withdrawableEpoch := UInt64.lt_iff_toNat_lt.mpr (by
      by_cases far : w.exitEpoch = FAR_FUTURE_EPOCH
      · rw [far] at ordered
        omega
      · have waits := reach.exit_withdrawable_delay_all genesis delays v.toNat w found far
        omega)
    simp only [unwithdrawn, Finset.mem_filter, Finset.mem_range, found, Option.any_some,
      decide_eq_true_eq]
    exact ⟨(Array.getElem?_eq_some_iff.mp found).1, after⟩
  have main := Run.unwithdrawnCredits_le genesis history tail (Nat.le_refl _) caps delay delays
    twoSlots cover (by dsimp only; omega) replayed P held
  simp only [two] at main
  have rewards := windowRewards_le genesis history tail caps raised window twoSlots positive floor
    uplift within replayed (P ∪ soonSources (⟨.pq, x⟩ : ForkedBeaconState preset)
      (Nat.le_refl _) 2)
    (fun i member => by
      rcases Finset.mem_union.mp member with one | other
      · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp one
        exact v.toNat_lt
      · obtain ⟨e, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp other)
        exact e.sourceIndex.toNat_lt)
    (c := K + (queuedEntries (⟨.pq, x⟩ : ForkedBeaconState preset) (Nat.le_refl _) 2).length)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans card)
      ((List.toFinset_card_le _).trans (le_of_eq (List.length_map _)))))
  have paid := (Run.slashingRewards_le genesis history tail (Nat.le_refl _) cover replayed).trans
    (slashed tail within)
  have image : ∑ v ∈ S, credits v.toNat events = ∑ j ∈ P, credits j events :=
    (Finset.sum_image (f := fun j => credits j events)
      (fun a _ b _ same => UInt64.toNat_inj.mp same)).symm
  rw [image]
  unfold coreCreditPrice
  omega

/-- **`coreCreditsWithin_of_genesis` with each slashed validator at the cap.**

Blocks slash at most `maxSlashedInWindow` validators in time, 7,680 on mainnet.

At 8,192 ETH each and a quotient of 4,096, their slashing rewards are at most 15,360 ETH. -/
theorem coreCreditsWithin_card {g : ForkedBeaconState preset} {x : BeaconState preset .pq}
    -- A run from a genesis state reaches `x`.
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, x⟩)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- Balances from `x` on are within Izar's maximum only if that is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The ring of attesting sets has the lengths of both presets.
    (window : RingWindow preset)
    -- The withdrawal delay is positive, and it fits the upgrade to PQ.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Until epoch `x + 2`, the total stake that sets the base reward is at least `T`.
    {T U : Nat} (positive : 0 < T)
    -- The floor holds for every configuration that reads the total.
    (floor : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    -- Until then each recent orbit was drawn from at most `U` candidates a seat.
    --
    -- An orbit with no seat must have no candidate either.
    (uplift : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (late : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state late epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    -- The honest validators and the number of core members are free.
    (honest : Finset ValidatorIndex) (K : Nat) :
    -- Then `K` validators that exit in the last epoch or later gain at most the price.
    CoreCreditsWithin config checks x honest K (coreCreditPrice config x T U K
      (maxSlashedInWindow preset * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
        preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat))) := by
  refine coreCreditsWithin_of_genesis genesis history caps raised window delay delays twoSlots
    positive floor uplift (fun tail within => ?_) honest K
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Nat.div_le_div_right
    (Run.slashedBalance_le_max genesis history tail (Nat.le_refl _) caps raised i)).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _
    (tail.newlySlashed_card_le_epochs (Nat.le_refl _) (by omega) (n := 2) within)

/-- **`coreCreditsWithin_of_genesis` with the slashed validators at the largest reserves of `x`.**

A validator's reserve is the larger of its balance and its effective balance.

The bound takes the `maxSlashedInWindow` largest reserves of the registry, whoever is slashed.

To these come what the slashed validators are credited after `x`.

The quotient falls by one, since that includes the slashing rewards.

On mainnet it is about 62 ETH if each of the 7,680 largest reserves is 32 ETH. -/
theorem coreCreditsWithin_of_reserves {g : ForkedBeaconState preset}
    {x : BeaconState preset .pq}
    -- A run from a genesis state reaches `x`.
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, x⟩)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- Balances from `x` on are within Izar's maximum only if that is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The ring of attesting sets has the lengths of both presets.
    (window : RingWindow preset)
    -- The withdrawal delay is positive, and it fits the upgrade to PQ.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The quotient exceeds one, as in both presets.
    (quotient : 2 ≤ preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    -- The slashings vector is longer than two epochs.
    (vector : 2 < preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    -- Until epoch `x + 2`, the total stake that sets the base reward is at least `T`.
    {T U : Nat} (positive : 0 < T)
    -- The floor holds for every configuration that reads the total.
    (floor : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    -- Until then each recent orbit was drawn from at most `U` candidates a seat.
    --
    -- An orbit with no seat must have no candidate either.
    (uplift : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (late : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state late epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    -- The honest validators and the number of core members are free.
    (honest : Finset ValidatorIndex) (K : Nat) :
    -- Then `K` validators that exit in the last epoch or later gain at most the price.
    CoreCreditsWithin config checks x honest K (coreCreditPrice config x T U K
      ((largestReserve (⟨.pq, x⟩ : ForkedBeaconState preset) (maxSlashedInWindow preset)
          (Finset.range x.validators.data.size) +
        coreCreditPrice config x T U (maxSlashedInWindow preset) 0) /
          (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1))) := by
  classical
  refine coreCreditsWithin_of_genesis genesis history caps raised window delay delays twoSlots
    positive floor uplift (@fun t tail within => ?_) honest K
  have lookahead := window.seedRoom
  have count : (newlySlashed (⟨.pq, x⟩ : ForkedBeaconState preset) ⟨.pq, t⟩).card ≤
      maxSlashedInWindow preset :=
    tail.newlySlashed_card_le_epochs (Nat.le_refl _) (by omega) (n := 2) within
  obtain ⟨events, replayed, -⟩ :=
    history.balanceEvents_bounded tail genesis ((getCurrentEpoch x).toNat + 1)
  have two : (getCurrentEpoch x).toNat + 1 + 1 - (getCurrentEpoch x).toNat = 2 := by omega
  have rewards := windowRewards_le genesis history tail caps raised window twoSlots positive floor
    uplift within replayed (newlySlashed (⟨.pq, x⟩ : ForkedBeaconState preset) ⟨.pq, t⟩ ∪
      soonSources (⟨.pq, x⟩ : ForkedBeaconState preset) (Nat.le_refl _) 2)
    (fun i member => by
      rcases Finset.mem_union.mp member with one | other
      · -- A slashed validator is in the registry, which 64-bit positions index.
        have inside := Finset.mem_range.mp (Finset.mem_filter.mp one).1
        exact Nat.lt_of_lt_of_le inside
          ((history.append tail).invariant genesis.invariant).registryIndexable
      · obtain ⟨e, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp other)
        exact e.sourceIndex.toNat_lt)
    (c := maxSlashedInWindow preset +
      (queuedEntries (⟨.pq, x⟩ : ForkedBeaconState preset) (Nat.le_refl _) 2).length)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add count
      ((List.toFinset_card_le _).trans (le_of_eq (List.length_map _)))))
  have bound := Run.slashedBalances_mul_le genesis history tail (Nat.le_refl _) caps delay delays
    twoSlots (by omega) (high := (getCurrentEpoch x).toNat + 1) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) replayed count (by simpa only [two] using rewards)
  simp only [two] at bound
  refine (Nat.le_div_iff_mul_le (by omega)).mpr (bound.trans ?_)
  unfold coreCreditPrice
  omega

end EthLib.Consensus
