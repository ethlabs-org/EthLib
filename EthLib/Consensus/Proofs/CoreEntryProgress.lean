module

public import EthLib.Consensus.Proofs.CoreRankedUpdate
public import EthLib.Consensus.Proofs.Transition.CoreEntryBound
public import EthLib.Consensus.Proofs.Churn
import Batteries.Data.UInt

/-!
# Proofs: core entry makes progress while an entrant waits

pq-orbit-swarm task 411, for `compute_core_indices_and_update_churn` at pq-orbit 5f07d0fe8.

A *stall* is a ranked core update whose entrant list is non-empty and that admits nobody.

The walk then stops at its first entrant, so the carry it writes is its whole budget.

That budget is the carry it read plus the churn it read, and it is below the first entrant's cost.

That cost is at most three effective balances, or one when no member is retained.

So over consecutive stalls the carry grows by each churn read and stays below that cost.

Once the churns read reach it, the next ranked update with an entrant admits someone.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config}

/-! ## One stalled walk -/

/-- **A walk that admits nobody keeps its whole budget, which is below the first entrant's cost.**

The cost is at most `3 * B` when every effective balance read is at most `B`.

With no staying member and `0 < CORE_SIZE` the first entrant takes a free seat.

Then its cost is its effective balance, at most `B`. -/
theorem walkCoreEntrants_stall {state : BeaconState preset fork}
    {staying entrants staying' : List ValidatorIndex} {budget left : Gwei}
    (walked : walkCoreEntrants config state staying [] entrants budget = .ok (staying', [], left))
    (waiting : entrants ≠ []) :
    left = budget ∧ staying' = staying ∧
      (∀ B, (∀ index balance, effectiveBalanceAt state index = .ok balance →
          balance.toNat ≤ B) →
        budget.toNat < 3 * B ∧
          (staying = [] → 0 < config.CORE_SIZE.toNat → budget.toNat < B)) := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil waiting
  unfold walkCoreEntrants at walked
  obtain ⟨balance, balanceOk, walked⟩ := bind_ok_iff.mp walked
  obtain ⟨cost, costOk, walked⟩ := bind_ok_iff.mp walked
  obtain ⟨free, displacing⟩ := coreEntrantCost_ok costOk
  split at walked
  · -- The first entrant waits: the walk returns its inputs.
    rename_i waits
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at walked
    obtain ⟨rfl, -, rfl⟩ := walked
    refine ⟨rfl, rfl, fun B bounded => ⟨?_, fun empty positive => ?_⟩⟩
    · have below := UInt64.lt_iff_toNat_lt.mp waits
      have own := bounded first balance balanceOk
      cases displaces :
          decide (config.CORE_SIZE.toNat ≤ staying.length + ([] : List ValidatorIndex).length)
      · rw [free displaces] at below
        omega
      · obtain ⟨-, lowest, -, displaced, displacedOk, costNat⟩ := displacing displaces
        have other := bounded lowest displaced displacedOk
        omega
    · subst empty
      have below := UInt64.lt_iff_toNat_lt.mp waits
      have own := bounded first balance balanceOk
      have open' : decide (config.CORE_SIZE.toNat ≤
          ([] : List ValidatorIndex).length + ([] : List ValidatorIndex).length) = false := by
        simp only [List.length_nil, Nat.add_zero, decide_eq_false_iff_not, Nat.not_le]
        exact positive
      rw [free open'] at below
      omega
  · -- The first entrant enters, so the walk admits someone.
    have spec := walkCoreEntrants_spec walked
    obtain ⟨entered, -, -, admittedEq, -⟩ := spec
    simp at admittedEq

/-! ## One ranked update with a waiting entrant -/

/-- The entrants of a ranked core update: the first `CORE_SIZE` ranked outside the retained core. -/
abbrev rankedEntrants (config : Config) (sorted retained : List ValidatorIndex) :
    List ValidatorIndex :=
  (sorted.take config.CORE_SIZE.toNat).filter (!retained.contains ·)

/-- A ranked core update whose entrant list is non-empty: an entrant waits to be ranked in.

`retained` is the retained core, the previous core's members active at the epoch, without repeats.

The update is ranked, as pq-orbit-swarm task 410 defines it.

That is, it is not in an inactivity leak, or `retained` is empty.

It reads the churn `churn`, and its budget is the carry it reads plus `churn`.

Its entrants are the first `CORE_SIZE` of the ranked eligible validators outside `retained`.

`computeCoreIndicesFrom_ranked` gives these facts for every successful ranked update. -/
def RankedWithEntrant (config : Config) (state after : BeaconState preset fork) (pq : .pq ≤ fork)
    (epoch : Epoch) (core : List ValidatorIndex) (churn : Gwei)
    (retained : List ValidatorIndex) : Prop :=
  ∃ (budget : Gwei) (nonExiting sorted staying staying' admitted : List ValidatorIndex)
    (left : Gwei),
    (inInactivityLeak state = .ok false ∨ retained = []) ∧
    getCoreEntryChurnLimit config state = .ok churn ∧
    budget.toNat = (state.coreEntryBalance pq).toNat + churn.toNat ∧
    sortByCoreRank state epoch (retained ++ nonExiting.filter (!retained.contains ·)) =
      .ok sorted ∧
    sortByCoreRank state epoch retained = .ok staying ∧
    rankedEntrants config sorted retained ≠ [] ∧
    walkCoreEntrants config state staying [] (rankedEntrants config sorted retained) budget =
      .ok (staying', admitted, left) ∧
    after = { state with coreEntryBalance := fun _ =>
      if admitted.length < (rankedEntrants config sorted retained).length then left else 0 } ∧
    sortByCoreRank state epoch (staying' ++ admitted) = .ok core

/-- A successful ranked core update with a non-empty entrant list is `RankedWithEntrant`.

Its retained core is `active.eraseDups`, from `computeCoreIndicesFrom_ranked`. -/
theorem RankedWithEntrant.of_computed {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core)) :
    ∃ (previousEpoch : Epoch) (previousSet : AttestingSet preset) (active : List ValidatorIndex),
      liftArith (subChecked epoch 1) = .ok previousEpoch ∧
      getAttestingSet state pq previousEpoch = .ok previousSet ∧
      (∀ index, index ∈ active ↔ index ∈ previousSet.core.data.toList ∧
        ∃ validator, state.validators.data[index.toNat]? = some validator ∧
          isActiveValidator validator epoch = true) ∧
      ((inInactivityLeak state = .ok true ∧ active.eraseDups ≠ [] ∧ after = state) ∨
        (∃ churn, RankedWithEntrant config state after pq epoch core churn active.eraseDups) ∨
        ((inInactivityLeak state = .ok false ∨ active.eraseDups = []) ∧
          (after.coreEntryBalance pq).toNat = 0)) := by
  obtain ⟨previousEpoch, previousSet, active, epochOk, setOk, -, activeMem, cases⟩ :=
    computeCoreIndicesFrom_ranked computed
  refine ⟨previousEpoch, previousSet, active, epochOk, setOk, activeMem, ?_⟩
  rcases cases with ⟨leak, nonEmpty, same, -⟩ |
    ⟨ranked, churn, budget, nonExiting, sorted, staying, staying', admitted, left, churnOk,
      budgetNat, -, -, -, sortedOk, stayingOk, walkOk, afterEq, coreOk⟩
  · exact .inl ⟨leak, nonEmpty, same⟩
  by_cases waiting : rankedEntrants config sorted active.eraseDups = []
  · -- With no entrant the carry resets.
    refine .inr (.inr ⟨ranked, ?_⟩)
    subst afterEq
    show (if admitted.length < (rankedEntrants config sorted active.eraseDups).length then left
      else 0 : Gwei).toNat = 0
    rw [waiting]
    simp
  · exact .inr (.inl ⟨churn, budget, nonExiting, sorted, staying, staying', admitted, left, ranked,
      churnOk, budgetNat, sortedOk, stayingOk, waiting, walkOk, afterEq, coreOk⟩)

/-! ## A stall -/

/-- **A ranked update with a waiting entrant that admits nobody keeps its whole budget.**

The carry it writes is the carry it read plus the churn it read.

That carry is below `3 * B` when every effective balance it reads is at most `B`.

With an empty retained core and `0 < CORE_SIZE` it is below `B`. -/
theorem RankedWithEntrant.stall {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {core : List ValidatorIndex} {churn : Gwei} {retained : List ValidatorIndex}
    (ranked : RankedWithEntrant config state after pq epoch core churn retained)
    (nobody : ∀ index ∈ core, index ∈ retained) :
    (after.coreEntryBalance pq).toNat = (state.coreEntryBalance pq).toNat + churn.toNat ∧
      ∀ B, (∀ index balance, effectiveBalanceAt state index = .ok balance →
          balance.toNat ≤ B) →
        (after.coreEntryBalance pq).toNat < 3 * B ∧
          (retained = [] → 0 < config.CORE_SIZE.toNat →
            (after.coreEntryBalance pq).toNat < B) := by
  obtain ⟨budget, nonExiting, sorted, staying, staying', admitted, left, -, -, budgetNat, -,
    stayingOk, waiting, walkOk, rfl, coreOk⟩ := ranked
  -- An admitted entrant is in the core and outside the retained core, so there is none.
  obtain ⟨entered, -, prefixOk, admittedEq, -⟩ := walkCoreEntrants_spec walkOk
  simp only [List.nil_append] at admittedEq
  subst admittedEq
  have none : admitted = [] := by
    cases admitted with
    | nil => rfl
    | cons first rest =>
      exfalso
      have inCore : first ∈ core :=
        (sortByCoreRank_perm coreOk).mem_iff.mpr (List.mem_append_right _ List.mem_cons_self)
      have inEntrants := prefixOk.subset List.mem_cons_self
      have outside : (!retained.contains first) = true := (List.mem_filter.mp inEntrants).2
      have inRetained : retained.contains first = true :=
        List.contains_iff_mem.mpr (nobody first inCore)
      rw [inRetained] at outside
      exact Bool.false_ne_true outside
  subst none
  obtain ⟨rfl, -, bounds⟩ := walkCoreEntrants_stall walkOk waiting
  have longer :
      ([] : List ValidatorIndex).length < (rankedEntrants config sorted retained).length := by
    cases h : rankedEntrants config sorted retained with
    | nil => exact absurd h waiting
    | cons _ _ => simp
  simp only [longer, ↓reduceIte]
  refine ⟨budgetNat, fun B bounded => ⟨(bounds B bounded).1, fun empty positive => ?_⟩⟩
  have stayingNil : staying = [] := by
    subst empty
    exact List.Perm.nil_eq ((sortByCoreRank_perm stayingOk).symm) |>.symm
  exact (bounds B bounded).2 stayingNil positive

/-- **Progress in one update.** A ranked update with a waiting entrant admits someone.

That holds when its budget, the carry it reads plus its churn, reaches `3 * B`.

With an empty retained core and `0 < CORE_SIZE` it holds once the budget reaches `B`. -/
theorem RankedWithEntrant.admits {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {core : List ValidatorIndex} {churn : Gwei} {retained : List ValidatorIndex}
    (ranked : RankedWithEntrant config state after pq epoch core churn retained) (B : Nat)
    (bounded : ∀ index balance, effectiveBalanceAt state index = .ok balance → balance.toNat ≤ B)
    (reached : 3 * B ≤ (state.coreEntryBalance pq).toNat + churn.toNat ∨
      (retained = [] ∧ 0 < config.CORE_SIZE.toNat ∧
        B ≤ (state.coreEntryBalance pq).toNat + churn.toNat)) :
    ∃ index ∈ core, index ∉ retained := by
  by_contra nobody
  simp only [not_exists, not_and, not_not] at nobody
  obtain ⟨grows, below⟩ := ranked.stall nobody
  obtain ⟨three, one⟩ := below B bounded
  rcases reached with high | ⟨empty, positive, high⟩
  · omega
  · have := one empty positive
    omega

/-! ## Consecutive stalls -/

/-- The churns of the first `n` updates of a sequence, summed. -/
def churnsRead (churns : Nat → Gwei) (n : Nat) : Nat :=
  ((List.range n).map fun j => (churns j).toNat).sum

theorem churnsRead_succ (churns : Nat → Gwei) (n : Nat) :
    churnsRead churns (n + 1) = churnsRead churns n + (churns n).toNat := by
  simp [churnsRead, List.range_succ]

/-- `n` consecutive stalls of the core update.

Update `k` reads `states k` and writes `afters k`, with its core, its churn and its retained core.

Each is ranked, has a waiting entrant and admits nobody (`RankedWithEntrant.stall`). -/
def Stalls (config : Config) (pq : .pq ≤ fork) (states afters : Nat → BeaconState preset fork)
    (epochs : Nat → Epoch) (cores retained : Nat → List ValidatorIndex) (churns : Nat → Gwei)
    (n : Nat) : Prop :=
  ∀ k < n, RankedWithEntrant config (states k) (afters k) pq (epochs k) (cores k) (churns k)
      (retained k) ∧ ∀ index ∈ cores k, index ∈ retained k

/-- Each update reads the carry that the one before it wrote.

Between two set updates the carry is kept: blocks keep it (`processBlock_coreEntryBalance`).

So do the epoch stages before the update (`coreKept_epochTrace`) and the two after it.

This premise names that link; the run form is not proved here. -/
def CarryLinked (pq : .pq ≤ fork) (states afters : Nat → BeaconState preset fork) (n : Nat) :
    Prop :=
  ∀ k, k + 1 < n → (states (k + 1)).coreEntryBalance pq = (afters k).coreEntryBalance pq

/-- **Carry growth (task 411, item 1).** Over consecutive stalls the carry grows by each churn read.

After stall `k` it is the first carry read plus the churns of stalls `0` to `k`.

It stays below `3 * B` when every effective balance the stalls read is at most `B`. -/
theorem Stalls.carry {pq : .pq ≤ fork} {states afters : Nat → BeaconState preset fork}
    {epochs : Nat → Epoch} {cores retained : Nat → List ValidatorIndex} {churns : Nat → Gwei}
    {n : Nat} (stalls : Stalls config pq states afters epochs cores retained churns n)
    (linked : CarryLinked pq states afters n) :
    ∀ k < n, ((afters k).coreEntryBalance pq).toNat =
        ((states 0).coreEntryBalance pq).toNat + churnsRead churns (k + 1) ∧
      ∀ B, (∀ index balance, effectiveBalanceAt (states k) index = .ok balance →
          balance.toNat ≤ B) →
        ((afters k).coreEntryBalance pq).toNat < 3 * B ∧
          (retained k = [] → 0 < config.CORE_SIZE.toNat →
            ((afters k).coreEntryBalance pq).toNat < B) := by
  intro k
  induction k with
  | zero =>
    intro within
    obtain ⟨grows, below⟩ := (stalls 0 within).1.stall (stalls 0 within).2
    refine ⟨?_, below⟩
    rw [grows, churnsRead_succ]
    simp [churnsRead]
  | succ k ih =>
    intro within
    obtain ⟨before, -⟩ := ih (by omega)
    obtain ⟨grows, below⟩ := (stalls (k + 1) within).1.stall (stalls (k + 1) within).2
    refine ⟨?_, below⟩
    rw [grows, linked k within, before, churnsRead_succ (n := k + 1)]
    omega

/-- **Progress (task 411, item 2).** After `n` stalls, a ranked update with an entrant admits.

Admitting means its core has a member outside its retained core.

That holds once the churns of the `n` stalls and of the update reach `3 * B`.

It holds once they reach `B` when the update's retained core is empty and `0 < CORE_SIZE`. -/
theorem Stalls.progress {pq : .pq ≤ fork} {states afters : Nat → BeaconState preset fork}
    {epochs : Nat → Epoch} {cores retained : Nat → List ValidatorIndex} {churns : Nat → Gwei}
    {n : Nat} (stalls : Stalls config pq states afters epochs cores retained churns n)
    (linked : CarryLinked pq states afters (n + 1))
    (last : RankedWithEntrant config (states n) (afters n) pq (epochs n) (cores n) (churns n)
      (retained n))
    (B : Nat)
    (bounded : ∀ index balance, effectiveBalanceAt (states n) index = .ok balance →
      balance.toNat ≤ B)
    (reached : 3 * B ≤ churnsRead churns (n + 1) ∨
      (retained n = [] ∧ 0 < config.CORE_SIZE.toNat ∧ B ≤ churnsRead churns (n + 1))) :
    ∃ index ∈ cores n, index ∉ retained n := by
  -- The carry the update reads is at least the churns of the stalls before it.
  have carried : churnsRead churns n ≤ ((states n).coreEntryBalance pq).toNat := by
    cases n with
    | zero => simp [churnsRead]
    | succ m =>
      have link := linked m (by omega)
      obtain ⟨grows, -⟩ := Stalls.carry stalls (fun k within => linked k (by omega)) m (by omega)
      rw [link, grows]
      omega
  rw [churnsRead_succ] at reached
  refine last.admits B bounded ?_
  rcases reached with high | ⟨empty, positive, high⟩
  · exact .inl (by omega)
  · exact .inr ⟨empty, positive, by omega⟩

/-! ## The churn floor and the figures -/

/-- The core entry churn is at least `MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA`.

That holds when that floor is a whole number of increments, as on mainnet and minimal. -/
theorem getCoreEntryChurnLimit_ge {state : BeaconState preset fork} {churn : Gwei}
    (computed : getCoreEntryChurnLimit config state = .ok churn)
    (aligned : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat %
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0) :
    config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ churn.toNat := by
  unfold getCoreEntryChurnLimit getExitChurnLimit at computed
  obtain ⟨total, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨share, -, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  rw [toNat_roundToIncrement, UInt64.toNat_max]
  generalize config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat = least at aligned ⊢
  generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat = step at aligned ⊢
  generalize share.toNat = rest
  -- Rounding down to a multiple of `step` keeps a multiple of `step` below it.
  have floor : least ≤ max least rest - max least rest % step := by
    have high : least ≤ max least rest := Nat.le_max_left _ _
    rcases Nat.eq_zero_or_pos step with zero | positive
    · subst zero
      simp only [Nat.mod_zero] at aligned ⊢
      omega
    have whole : step ∣ least := Nat.dvd_of_mod_eq_zero aligned
    have := Nat.mod_add_div (max least rest) step
    have := Nat.mod_add_div least step
    have below : least / step ≤ max least rest / step := Nat.div_le_div_right high
    have := Nat.mul_le_mul_left step below
    omega
  exact floor

/-- **Figures (task 411, item 3).** The stall counts that the churn floors leave.

They are read at the Electra cap.

Three times `MAX_EFFECTIVE_BALANCE_ELECTRA` is 6,144 ETH on both presets, and the cap is 2,048 ETH.

- 16 updates at 384 ETH, 48 at the mainnet floor of 128 ETH, 96 at the minimal floor of 64 ETH.
- With an empty retained core: 6, 16 and 32 updates. -/
theorem coreEntry_figures :
    3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ 16 * 384000000000 ∧
      3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤
        48 * Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ∧
      3 * Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤
        96 * Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ∧
      Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ 6 * 384000000000 ∧
      Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤
        16 * Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ∧
      Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤
        32 * Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ∧
      -- Each count is the least: one update fewer does not reach the cost.
      15 * 384000000000 < 3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ∧
      47 * Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat <
        3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ∧
      95 * Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat <
        3 * Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ∧
      5 * 384000000000 < Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ∧
      15 * Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat <
        Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ∧
      31 * Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat <
        Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ∧
      Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat %
        Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 ∧
      Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat %
        Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
  decide

/-- With every churn at least `c`, `n` updates read at least `n * c`. -/
theorem churnsRead_ge {churns : Nat → Gwei} {c : Nat} (each : ∀ j, c ≤ (churns j).toNat) :
    ∀ n, n * c ≤ churnsRead churns n
  | 0 => by simp [churnsRead]
  | n + 1 => by
    rw [churnsRead_succ, Nat.succ_mul]
    have := churnsRead_ge each n
    have := each n
    omega

/-- **On mainnet an entrant is admitted by the 48th ranked update with an entrant.**

That is after at most 47 stalls, at the floor of 128 ETH.

It is 16 updates when the retained core of the last one is empty.

The effective balances are at most `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem Stalls.progress_mainnet {fork : Fork} {pq : .pq ≤ fork}
    {states afters : Nat → BeaconState Preset.mainnet fork} {epochs : Nat → Epoch}
    {cores retained : Nat → List ValidatorIndex} {churns : Nat → Gwei} {n : Nat}
    (stalls : Stalls Config.mainnet pq states afters epochs cores retained churns n)
    (linked : CarryLinked pq states afters (n + 1))
    (last : RankedWithEntrant Config.mainnet (states n) (afters n) pq (epochs n) (cores n)
      (churns n) (retained n))
    (bounded : ∀ index balance, effectiveBalanceAt (states n) index = .ok balance →
      balance.toNat ≤ Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    (floor : ∀ j, Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ (churns j).toNat)
    (late : 47 ≤ n ∨ (retained n = [] ∧ 15 ≤ n)) :
    ∃ index ∈ cores n, index ∉ retained n := by
  have read := churnsRead_ge floor (n + 1)
  obtain ⟨-, a, -, -, b, -, -, -, -, -, -, -, -, -⟩ := coreEntry_figures
  refine stalls.progress linked last _ bounded ?_
  rcases late with high | ⟨empty, high⟩
  · refine .inl ?_
    have := Nat.mul_le_mul_right Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
      (show 48 ≤ n + 1 by omega)
    omega
  · refine .inr ⟨empty, by decide, ?_⟩
    have := Nat.mul_le_mul_right Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
      (show 16 ≤ n + 1 by omega)
    omega

end EthLib.Consensus
