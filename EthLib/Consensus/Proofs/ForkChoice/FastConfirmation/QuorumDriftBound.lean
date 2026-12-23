module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.Transition.BranchLedger
public import EthLib.Consensus.Proofs.Transition.EffectiveFall
public import EthLib.Consensus.Proofs.Transition.EffectiveRise
public import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ActiveKeptPq
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.CoreEntryStep
import EthLib.Consensus.Proofs.StakeFall.EpochCapRaises
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
public import EthLib.Consensus.Proofs.Transition.RingHolds

/-!
# The quorum of a fast-confirmation call drifts by at most its reserve

A call of the fast confirmation rule counts honest stake in its pulled-up head state.

A later state that counts the same voters is in the call's epoch or the next one.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}


/-- A sum over some voters of a function of their positions is at most its sum over positions.

Each voter's position must be one of those positions. -/
theorem voters_sum_le {voters : Finset ValidatorIndex} {positions : Finset ℕ}
    (f : ℕ → ℕ) (inside : ∀ v ∈ voters, v.toNat ∈ positions) :
    ∑ v ∈ voters, f v.toNat ≤ ∑ i ∈ positions, f i := by
  rw [← Finset.sum_image (g := UInt64.toNat) fun a _ b _ same => UInt64.toNat_inj.mp same]
  exact Finset.sum_le_sum_of_subset fun i member => by
    obtain ⟨v, voter, rfl⟩ := Finset.mem_image.mp member
    exact inside v voter

/-- The validators active in the next epoch weigh at most those active now and those joining. -/
private theorem sum_upcoming_le (s : Finset ℕ) (current upcoming : ℕ → Bool) (f : ℕ → ℕ) :
    ∑ i ∈ s with upcoming i = true, f i ≤
      ∑ i ∈ s with current i = true, f i +
        ∑ i ∈ s with current i = false ∧ upcoming i = true, f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (s.filter fun i => upcoming i = true)
    (fun i => current i = true)]
  refine Nat.add_le_add (Finset.sum_le_sum_of_subset fun i member => ?_) (le_of_eq ?_)
  · simp only [Finset.mem_filter] at member ⊢
    exact ⟨member.1.1, member.2⟩
  · rw [Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    cases current i <;> simp [and_comm]

/-- A count of the blocks of a branch, kept or replaced by a larger count, bounds the credited. -/
private theorem credited_mono {c : Prop} [Decidable c] {m n a b : ℕ} (counts : m ≤ n)
    (deposits : a ≤ b) : (if c then 0 else m) + a ≤ (if c then 0 else n) + b := by
  split <;> omega

/-- The credited count grows with the blocks, and with a guard that holds less often. -/
private theorem credited_mono_of_imp {c c' : Prop} [Decidable c] [Decidable c'] {m n a b : ℕ}
    (imp : c' → c) (counts : m ≤ n) (deposits : a ≤ b) :
    (if c then 0 else m) + a ≤ (if c' then 0 else n) + b := by
  by_cases hc : c <;> by_cases hc' : c' <;> simp only [hc, hc', ↓reduceIte]
  · omega
  · omega
  · exact absurd (imp hc') hc
  · omega

/-- The deposits read before Electra grow with the count of the blocks. -/
private theorem blockDeposits_mono {c d : Prop} [Decidable c] [Decidable d] {k m n : ℕ}
    {index : c → ℕ} (counts : m ≤ n) :
    (if h : c then (if d then 0 else min (k * m) (index h)) else 0) ≤
      (if h : c then (if d then 0 else min (k * n) (index h)) else 0) := by
  split
  · split
    · exact Nat.le_refl _
    · exact min_le_min (Nat.mul_le_mul_left _ counts) (Nat.le_refl _)
  · exact Nat.le_refl _

/-- Before PQ, the quorum of a call drifts by at most the reserve from its state to a later state.

From PQ the total is the core's, which `quorumDrift_le_quorumReserve_of_pq` reads. -/
theorem quorumDrift_le_quorumReserve
    {g : ForkedBeaconState preset}
    {boundary middle pulled anc state : BeaconState preset fork}
    -- Genesis reaches the boundary state.
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, boundary⟩)
    -- A middle state follows the boundary state.
    (edge : Run config checks ⟨fork, boundary⟩ ⟨fork, middle⟩)
    -- The call's state and the later state both follow the middle state.
    (tailP : Run config checks ⟨fork, middle⟩ ⟨fork, pulled⟩)
    (tailS : Run config checks ⟨fork, middle⟩ ⟨fork, state⟩)
    -- The counting state's registry is within the limit.
    --
    -- From Gloas the type of the registry does not give it.
    --
    -- An assumption on the run: its fork is Altair or later.
    --
    -- The bounds read the epoch transition from Altair on.
    (within : state.RegistryWithinLimit) (altair : .altair ≤ fork)
    -- The run is before PQ; `quorumDrift_le_quorumReserve_of_pq` covers PQ.
    (early : fork < .pq)
    -- From Izar the upgrade delays fit.
    (delays : .izar ≤ fork → config.UpgradeDelayFits)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The seed lookahead covers at least one epoch.
    --
    -- So activity in the next epoch is fixed in the current.
    (caps : CapOrder preset) (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The bands of hysteresis hold at the boundary state.
    --
    -- At most one block lies between the boundary state and the middle state.
    (hysteresis : Hysteresis boundary) (single : edge.blockCount ≤ 1)
    -- The blocks from the boundary state to the call's state number at most one per slot.
    (counted : edge.blockCount + tailP.blockCount ≤
      pulled.slot.toNat - currentEpochStart pulled + 1)
    -- The middle state holds the queue of partial withdrawals of the ancestor.
    --
    -- The reserve reads the ancestor's state.
    (queue : ∀ electra : .pectra ≤ fork,
      middle.pendingPartialWithdrawals electra = anc.pendingPartialWithdrawals electra)
    (middleEpoch : getCurrentEpoch middle = getCurrentEpoch boundary)
    -- The call's state is in the epoch of a boundary state.
    --
    -- The boundary state is right after its epoch transition.
    (callEpoch : getCurrentEpoch pulled = getCurrentEpoch boundary)
    -- The later state is in the call's epoch or the next one.
    (later : getCurrentEpoch pulled ≤ getCurrentEpoch state)
    (near : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {voters : Finset ValidatorIndex} {total pulledTotal : Gwei}
    -- Take voters that are active at the call's state and not slashed at the later state.
    (voting : ∀ v ∈ voters,
      v ∈ activeVoters pulled ∧ (slashedFlagAt state v.toNat).getD false = false)
    (totalOk : getTotalActiveBalance state = .ok total)
    (pulledOk : getTotalActiveBalance pulled = .ok pulledTotal) :
    -- Twice the later total and three times their stake at the call add up to at most a bound.
    --
    -- That bound is twice the total at the call, three times their later stake, and the reserve.
    2 * total.toNat + 3 * stake (fun v => balanceAt pulled v.toNat) voters ≤
      2 * pulledTotal.toNat + 3 * stake (fun v => balanceAt state v.toNat) voters +
        quorumReserve config pulled anc := by
  -- The reserve reads the queue of the ancestor, which the middle state holds.
  have sameQueue : quorumReserve config pulled anc = quorumReserve config pulled middle := by
    unfold quorumReserve
    simp only [queue]
  rw [sameQueue]
  -- Each voter is active in the epoch of the call.
  have voterActive : ∀ v ∈ voters, isActiveAt pulled (getCurrentEpoch pulled) v.toNat = true := by
    intro v voter
    obtain ⟨indices, checked, -⟩ := bind_ok_iff.mp pulledOk
    obtain ⟨validator, found, active⟩ :=
      (mem_iff_of_getActiveValidatorIndicesChecked_ok (.of_lt early _) checked).mp
      ((getActiveValidatorIndicesChecked_ok checked) ▸ List.mem_toFinset.mp (voting v voter).1)
    exact isActiveAt_eq_true_iff.mpr
      ⟨validator, found, (isAttestingAtFork_of_lt early ..).symm.trans active⟩
  have fixed : getCurrentEpoch boundary ≤ activityFixedEpoch boundary :=
    getCurrentEpoch_le_activityFixedEpoch boundary
  have activeP : ∀ i, isActiveAt pulled (getCurrentEpoch boundary) i =
      isActiveAt boundary (getCurrentEpoch boundary) i :=
    activeKept_of_chainSteps_of_fork_eq (edge.append tailP).chainSteps rfl _ fixed
  have keptP : EffectiveKept boundary pulled :=
    (edge.append tailP).effectiveKept_of_same_epoch callEpoch
  have insideR {i : ℕ} (active : isActiveAt boundary (getCurrentEpoch boundary) i = true) :
      i < boundary.validators.data.size := by
    obtain ⟨_, found, -⟩ := isActiveAt_eq_true_iff.mp active
    exact (Array.getElem?_eq_some_iff.mp found).1
  rcases Nat.lt_or_ge (getCurrentEpoch pulled).toNat (getCurrentEpoch state).toNat with
    advanced | stayed
  rotate_left
  · -- The state is in the epoch of the call: the active set and its effective balances stay.
    have sameEpoch : getCurrentEpoch state = getCurrentEpoch boundary :=
      (UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr stayed) later).trans callEpoch
    have activeS : ∀ i, isActiveAt state (getCurrentEpoch boundary) i =
        isActiveAt boundary (getCurrentEpoch boundary) i :=
      activeKept_of_chainSteps_of_fork_eq (edge.append tailS).chainSteps rfl _ fixed
    have keptS : EffectiveKept boundary state :=
      (edge.append tailS).effectiveKept_of_same_epoch sameEpoch
    have totals : total.toNat = pulledTotal.toNat := by
      rw [getTotalActiveBalance_toNat_of_lt_pq early totalOk,
        getTotalActiveBalance_toNat_of_lt_pq early pulledOk, sameEpoch, callEpoch]
      -- Both totals sum the effective balances that the boundary state holds.
      congr 1
      exact (activeSum_eq activeS keptS
          ((edge.append tailS).registryLifecycle_of_fork_eq rfl).size_le).trans
        (activeSum_eq activeP keptP
          ((edge.append tailP).registryLifecycle_of_fork_eq rfl).size_le).symm
    have stakes : stake (fun v => balanceAt state v.toNat) voters =
        stake (fun v => balanceAt pulled v.toNat) voters := by
      refine Finset.sum_congr rfl fun v voter => ?_
      have active := voterActive v voter
      rw [callEpoch, activeP] at active
      exact (keptS _ (insideR active)).trans (keptP _ (insideR active)).symm
    omega
  -- The state is in the next epoch.
  have next : (getCurrentEpoch state).toNat = (getCurrentEpoch boundary).toNat + 1 := by
    rw [← callEpoch]; omega
  -- The invariant of the transition holds from genesis along the history.
  have invG : Invariant g.state := genesis.invariant
  have invR := Run.invariant invG history
  have invM := Run.invariant invG (history.append edge)
  -- No run from genesis is at Izar before PQ, so no request moves a stored maximum.
  have beforeIzar : fork < .izar := by
    have other : fork ≠ .izar := history.fork_ne_izar genesis
    clear * - other early
    revert other early
    cases fork <;> decide
  -- Inside the epoch, the balances at the call differ from those at its start.
  --
  -- Bounded corrections cover the difference.
  --
  -- The branch corrections from the boundary state, and from the middle state.
  obtain ⟨debitedKeys, -, -, -, debitedCard, -, gainSide, -, -, -, -, -, -, -, capsKept, -, -⟩ :=
    (edge.append tailP).balanceCorrections_of_same_epoch callEpoch invR.balancesMatch
      invR.exitsOrdered (fun pq => absurd pq (Nat.not_le_of_lt early)) (.of_lt early _)
  obtain ⟨-, creditedKeys, pc, deposit, -, creditedCard, -, lossSide, zeroOff, electraZero, budget,
    -, -, -, -, -, -⟩ := tailP.balanceCorrections_of_same_epoch
      (callEpoch.trans middleEpoch.symm) invM.balancesMatch invM.exitsOrdered
      (fun pq => absurd pq (Nat.not_le_of_lt early)) (.of_lt early _)
  -- Before PQ the ledger's base rewards read the total active balance, and sync rewards count.
  --
  -- An attester's reward is then its base reward, at either epoch.
  simp only [getBaseRewardTotal_of_lt_pq early, altair, attesterRewardAt_of_lt_pq early,
    max_self] at creditedCard budget
  have blocksLe : (edge.append tailP).blockCount ≤
      pulled.slot.toNat - currentEpochStart pulled + 1 := by
    rw [Run.blockCount_append]; exact counted
  -- The reserve, term by term.
  unfold quorumReserve
  -- Before PQ the cap is Electra's or earlier, no core joins and no delta is scaled.
  simp (config := { zeta := false }) only [show ¬ Fork.pq ≤ fork from Nat.not_le_of_lt early,
    show ¬ Fork.izar ≤ fork from Nat.not_le_of_lt beforeIzar, ↓reduceIte,
    coreJoining_of_lt_pq early, orbitScaleAt_of_lt_pq early, attesterScaleAt_of_lt_pq early,
    Nat.mul_one, Nat.zero_add]
  extract_lets epoch inc slots p positions validator effective actual cap capMax current upcoming
    before recent slashed totalGwei' total' baseTotal base num den flagWeight seatReward seats sync
    depositChurn score delay inactivity credit penalty syncProposer proposerCredit
    whistleblower depositCredit due dueStake proposers depositRecipients recipients nP debited
    transfers depositGain slashBack syncP blockDeposits creditedP creditMax joining crossing
    headroom gain partials fall syncPMax whistleblowerP maskBudget loss
  -- Before PQ the base reward curve reads the total active balance.
  have baseEq : base = fun i =>
      ((getBaseReward pulled totalGwei' (UInt64.ofNat i)).toOption.getD 0).toNat := by
    funext i
    simp only [base, baseTotal, totalGwei', getBaseRewardTotal_of_lt_pq early]
  clear_value base
  subst baseEq
  have gainEq : gain = joining + min headroom (crossing + (recipients + debited) *
      preset.upwardBand + debited * creditMax + transfers + depositGain) := rfl
  have lossEq : loss = ∑ i ∈ positions with current i = true, fall i +
      creditedP * (inc + 2 * preset.downwardBand + syncPMax) + maskBudget := rfl
  have nPLe : edge.blockCount + tailP.blockCount ≤ nP := counted
  -- Across one epoch transition the total rises by at most the reserve's gain.
  --
  -- The rise of the total: the active set of the next epoch is fixed at the boundary state.
  have nextEpoch : getCurrentEpoch state = epoch + 1 := by
    apply UInt64.toNat_inj.mp
    have small := (getCurrentEpoch state).toNat_lt
    rw [UInt64.toNat_add, UInt64.toNat_one, show epoch = getCurrentEpoch pulled from rfl]
    omega
  have fixedNext : epoch + 1 ≤ activityFixedEpoch boundary := by
    have small := (getCurrentEpoch state).toNat_lt
    rw [← nextEpoch, UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    omega
  have nextS : ∀ i, isActiveAt state (epoch + 1) i = isActiveAt boundary (epoch + 1) i :=
    activeKept_of_chainSteps_of_fork_eq (edge.append tailS).chainSteps rfl _ fixedNext
  have nextP : ∀ i, isActiveAt pulled (epoch + 1) i = isActiveAt boundary (epoch + 1) i :=
    activeKept_of_chainSteps_of_fork_eq (edge.append tailP).chainSteps rfl _ fixedNext
  have totalS : total.toNat = max inc
      (∑ i ∈ positions with upcoming i = true, effectiveAt ⟨fork, state⟩ i) := by
    rw [getTotalActiveBalance_toNat_of_lt_pq early totalOk, nextEpoch]
    -- Before PQ the active set is read through plain activity.
    show max _ (∑ i ∈ (Finset.range state.validators.data.size).filter
        (fun i => isActiveAt state (epoch + 1) i = true),
      ((state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) = _
    -- Both states take their active set in the next epoch from the boundary state.
    rw [activeFilter_eq nextS ((edge.append tailS).registryLifecycle_of_fork_eq rfl).size_le,
      activeFilter_eq nextP ((edge.append tailP).registryLifecycle_of_fork_eq rfl).size_le]
    rfl
  have totalP : pulledTotal.toNat = total' := by
    simp only [total', totalGwei', pulledOk, Except.toOption, Option.getD_some]
  have rise : ∑ i ∈ positions with upcoming i = true, (effectiveAt ⟨fork, state⟩ i - effective i) ≤
      min headroom (crossing + (recipients + debited) * preset.upwardBand + debited * creditMax +
        transfers + depositGain) := by
    have bound := effectiveRise_le genesis history (edge.append tailP) (edge.append tailS) caps
      withdrawDelay
      bands maxLookahead hysteresis within altair early delays callEpoch next (.refl _)
      (n := nP) debitedKeys
      (debitedCard.trans (Nat.mul_le_mul_left _ blocksLe))
      (fun v off => by
        -- Before PQ the ledger's seats are the sync committee's seats.
        have gain := (gainSide v off).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ blocksLe) _)
        by_cases izar : fork < .izar
        · simp only [altair, izar, and_self, syncSeats, ↓reduceDIte, ↓reduceIte] at gain ⊢
          exact gain
        · -- From Izar the sync committee is gone, and the ledger has no seats.
          simp only [izar, and_false, syncSeats, ↓reduceDIte, ↓reduceIte, Nat.zero_mul,
            Nat.mul_zero, Nat.add_zero] at gain ⊢
          exact gain)
      (capsKept beforeIzar)
    exact bound
  have split : ∑ i ∈ positions with upcoming i = true, effectiveAt ⟨fork, state⟩ i ≤
      ∑ i ∈ positions with upcoming i = true, effective i +
        ∑ i ∈ positions with upcoming i = true, (effectiveAt ⟨fork, state⟩ i - effective i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by omega
  have joined := sum_upcoming_le positions current upcoming effective
  change _ ≤ (∑ i ∈ positions with current i = true, effective i) + joining at joined
  have totalEq : total' = max inc (∑ i ∈ positions with current i = true, effective i) := by
    rw [← totalP, getTotalActiveBalance_toNat_of_lt_pq early pulledOk]
    rfl
  have riseBound : total.toNat ≤ pulledTotal.toNat + gain := by
    rw [totalS, totalP, totalEq, gainEq]
    omega
  -- Across it the voters' stake falls by at most the reserve's loss.
  --
  -- The fall of the voters.
  obtain ⟨below, owed, belowOff, belowSum, falls⟩ : ∃ (below : ValidatorIndex → ℕ)
      (owed : Finset ValidatorIndex), (∀ v, v ∉ owed → below v = 0) ∧
      ∑ v ∈ owed, below v ≤ (if Fork.pectra ≤ fork then
        preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat *
          (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - preset.MIN_ACTIVATION_BALANCE.toNat)
        else 0) ∧
      ∀ v : ValidatorIndex, current v.toNat = true →
        ((state.validators.data[v.toNat]?).map (·.slashed)).getD false = false →
        effective v.toNat - effectiveAt ⟨fork, state⟩ v.toNat ≤ fall v.toNat +
          (if pc v + deposit v = 0 then 0
           else inc + 2 * preset.downwardBand + syncP v.toNat +
             min (pc v + deposit v) (below v)) :=
    by
      have fallLe := effectiveFall_le (scale := 1) genesis history edge tailP tailS caps bands
        withdrawDelay delays
        (fun izar => absurd izar (Nat.not_le_of_lt beforeIzar))
        (fun izar => absurd izar (Nat.not_le_of_lt beforeIzar))
        (fun izar => absurd izar (Nat.not_le_of_lt beforeIzar))
        (fun izar => absurd izar (Nat.not_le_of_lt beforeIzar))
        (fun pq => absurd pq (Nat.not_le_of_lt early))
        (fun pq => absurd pq (Nat.not_le_of_lt early)) hysteresis within middleEpoch callEpoch next
        (.refl _) single counted (fun v => pc v + deposit v)
        (fun v => (lossSide v).trans (by
          -- Before PQ the ledger's seats are the sync committee's seats.
          by_cases izar : fork < .izar
          · simp only [altair, izar, and_self, syncSeats, ↓reduceDIte, ↓reduceIte]
            rw [Nat.add_assoc]
          · simp only [izar, and_false, syncSeats, ↓reduceDIte, ↓reduceIte, Nat.zero_mul,
              Nat.mul_zero, Nat.add_zero]
            omega))
      -- Before PQ the base rewards read the total active balance, and no cap is exceeded.
      simp only [getBaseRewardTotal_of_lt_pq early,
        show ¬ Fork.pq ≤ fork from Nat.not_le_of_lt early,
        show ¬ Fork.izar ≤ fork from Nat.not_le_of_lt beforeIzar, capMaxAt, ↓reduceIte,
        Nat.add_zero] at fallLe
      obtain ⟨below, owed, belowOff, belowSum, falls⟩ := fallLe
      refine ⟨below, owed, belowOff, belowSum.trans ?_, falls⟩
      -- From Electra the largest cap before Izar is Electra's.
      by_cases electra : Fork.pectra ≤ fork <;> simp only [electra, ↓reduceIte, Nat.le_refl]
  -- Each voter loses at most its computed fall, and a band and its share if it was credited.
  have each : ∀ v ∈ voters, balanceAt pulled v.toNat ≤ balanceAt state v.toNat + fall v.toNat +
      ((if v ∈ creditedKeys then inc + 2 * preset.downwardBand + syncPMax else 0) +
        min (pc v + deposit v) (below v)) := by
    intro v voter
    have active : current v.toNat = true := voterActive v voter
    have bound := falls v active (voting v voter).2
    have fallen : balanceAt pulled v.toNat - balanceAt state v.toNat ≤ fall v.toNat +
        (if pc v + deposit v = 0 then 0
         else inc + 2 * preset.downwardBand + syncP v.toNat +
           min (pc v + deposit v) (below v)) := bound
    split at fallen
    · omega
    · rename_i credited
      have member : v ∈ creditedKeys := by
        by_contra outside
        exact credited (by rw [(zeroOff v outside).1, (zeroOff v outside).2])
      have position : v.toNat ∈ positions := by
        obtain ⟨_, found, -⟩ := isActiveAt_eq_true_iff.mp active
        exact Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1
      have largest := Finset.le_sup (f := fun i => if current i = true then syncP i else 0)
        position
      simp only [active, ↓reduceIte] at largest
      have most : syncP v.toNat ≤ syncPMax := largest
      simp only [member, ↓reduceIte]
      omega
  have voterSum := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at voterSum
  have fallSum := voters_sum_le fall (positions := positions.filter fun i => current i = true)
    fun v voter => by
      have active : current v.toNat = true := voterActive v voter
      obtain ⟨_, found, -⟩ := isActiveAt_eq_true_iff.mp active
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1, active⟩
  -- The credited voters number at most the credited validators of the branch.
  have creditedLe : creditedKeys.card ≤ creditedP := by
    simp only [creditedP, proposerCredit, syncProposer, seatReward, altair, ↓reduceIte]
    refine creditedCard.trans (credited_mono_of_imp (fun res => ?_)
      ((Nat.le_add_left _ _).trans nPLe) (blockDeposits_mono ((Nat.le_add_left _ _).trans nPLe)))
    -- From Izar the ledger pays no sync reward, so a zero reserve credit is a zero ledger credit.
    by_cases izar : fork < .izar
    · simp only [izar, true_and, ↓reduceIte]
      exact res
    · simp only [izar, and_false, ↓reduceIte, Nat.add_zero, true_and]
      exact ⟨(Nat.add_eq_zero_iff.mp res.1).1, res.2.2⟩
  have bandSum : ∑ v ∈ voters, (if v ∈ creditedKeys then
      inc + 2 * preset.downwardBand + syncPMax else 0) ≤
      creditedP * (inc + 2 * preset.downwardBand + syncPMax) := by
    refine (Finset.sum_le_sum_of_ne_zero (t := creditedKeys) fun v _ nonzero =>
      by_contra fun outside => nonzero (by simp [outside])).trans ?_
    rw [Finset.sum_ite_of_true fun v member => member, Finset.sum_const,
      nsmul_eq_mul, Nat.cast_id]
    exact Nat.mul_le_mul_right _ creditedLe
  -- The credits that hide a queued payment fit the mask budget.
  have maskSum : ∑ v ∈ voters, min (pc v + deposit v) (below v) ≤ maskBudget := by
    have byBelow : ∑ v ∈ voters, min (pc v + deposit v) (below v) ≤ ∑ v ∈ owed, below v :=
      (Finset.sum_le_sum fun v _ => Nat.min_le_right _ _).trans
        (Finset.sum_le_sum_of_ne_zero fun v _ nonzero =>
          by_contra fun outside => nonzero (belowOff v outside))
    by_cases electra : Fork.pectra ≤ fork
    · have byCredit : ∑ v ∈ voters, min (pc v + deposit v) (below v) ≤
          ∑ v ∈ creditedKeys, pc v := by
        refine (Finset.sum_le_sum fun v _ => Nat.min_le_left _ _).trans ?_
        refine (Finset.sum_le_sum_of_ne_zero (f := fun v => pc v + deposit v) (t := creditedKeys)
          fun v _ nonzero => by_contra fun outside =>
            nonzero (by simp [(zeroOff v outside).1, (zeroOff v outside).2])).trans
          (Finset.sum_le_sum fun v _ => by rw [electraZero electra v, Nat.add_zero])
      have budget' : ∑ v ∈ creditedKeys, pc v ≤ proposerCredit + whistleblowerP := by
        simp only [proposerCredit, syncProposer, seatReward, altair, ↓reduceIte]
        -- From Izar the ledger pays no sync reward, and the reserve still counts one.
        by_cases izar : fork < .izar
        · simp only [izar, true_and, ↓reduceIte] at budget
          exact budget
        · simp only [izar, and_false, ↓reduceIte, Nat.add_zero] at budget
          exact budget.trans (Nat.add_le_add_right (Nat.le_add_right _ _) _)
      have maskEq : maskBudget = min (proposerCredit + whistleblowerP)
          (preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat *
            (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat -
              preset.MIN_ACTIVATION_BALANCE.toNat)) := by
        simp only [maskBudget, capMax, electra, ↓reduceIte]
      simp only [electra, ↓reduceIte] at belowSum
      rw [maskEq]
      exact le_min (byCredit.trans budget') (byBelow.trans belowSum)
    · simp only [electra, ↓reduceIte] at belowSum
      exact (byBelow.trans belowSum).trans (Nat.zero_le _)
  have fallBound : stake (fun v => balanceAt pulled v.toNat) voters ≤
      stake (fun v => balanceAt state v.toNat) voters + loss := by
    simp only [stake]
    rw [lossEq]
    omega
  omega

/-! ## The drift from PQ -/

/-- `⌈C / K⌉` times `K` covers `C`, for an orbit of positive size `K`. -/
private theorem le_ceil_mul {C K : ℕ} (positive : 0 < K) : C ≤ (C + K - 1) / K * K := by
  have split := Nat.div_add_mod (C + K - 1) K
  have small := Nat.mod_lt (C + K - 1) positive
  rw [Nat.mul_comm] at split
  omega

/-- A floor of a base reward scaled by `C / K` is at most the base reward times `⌈C / K⌉`. -/
private theorem scaled_le_ceil {b C K : ℕ} : b * C / K ≤ b * ((C + K - 1) / K) := by
  rcases Nat.eq_zero_or_pos K with zero | positive
  · simp [zero]
  refine Nat.div_le_of_le_mul ?_
  calc b * C ≤ b * ((C + K - 1) / K * K) := Nat.mul_le_mul_left _ (le_ceil_mul positive)
    _ = K * (b * ((C + K - 1) / K)) := by ac_rfl

/-- The orbit factor of the reserve is at least one. -/
private theorem one_le_orbitScaleAt (state : BeaconState preset fork) (i : ℕ) :
    1 ≤ orbitScaleAt state i := by
  unfold orbitScaleAt
  split
  · split
    · split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- The attester factor of the reserve is at least one. -/
private theorem one_le_attesterScaleAt (state : BeaconState preset fork) (i : ℕ) :
    1 ≤ attesterScaleAt state i := by
  unfold attesterScaleAt
  split
  · refine (Nat.le_max_left _ _).trans' ?_
    dsimp only
    split
    · split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- From PQ, the attester factor covers `C / K` of each orbit that holds the attester. -/
private theorem le_attesterScaleAt (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {epoch : Epoch} (which : epoch = getPreviousEpoch state ∨ epoch = getCurrentEpoch state)
    {set : AttestingSet preset} (read : getAttestingSet state pq epoch = .ok set) {i : ℕ}
    (member : UInt64.ofNat i ∈ set.orbit.data) :
    set.orbitCandidateCount.toNat ≤ attesterScaleAt state i * set.orbit.data.size := by
  have positive : 0 < set.orbit.data.size := Array.size_pos_of_mem member
  have factor : (set.orbitCandidateCount.toNat + set.orbit.data.size - 1) /
      set.orbit.data.size ≤ attesterScaleAt state i := by
    unfold attesterScaleAt
    rw [dite_eq_left pq]
    dsimp only
    have hit : max 1 ((set.orbitCandidateCount.toNat + set.orbit.data.size - 1) /
        set.orbit.data.size) ≤ (match getAttestingSet state pq epoch with
        | .ok set => if set.orbit.data.contains (UInt64.ofNat i) then
            max 1 ((set.orbitCandidateCount.toNat + set.orbit.data.size - 1) /
              set.orbit.data.size) else 1
        | .error _ => 1) := by
      rw [read]
      simp only [Array.contains_iff_mem.mpr member, ↓reduceIte, le_refl]
    rcases which with rfl | rfl
    · exact (Nat.le_max_right _ _).trans (hit.trans (Nat.le_max_left _ _))
    · exact (Nat.le_max_right _ _).trans (hit.trans (Nat.le_max_right _ _))
  exact (le_ceil_mul positive).trans (Nat.mul_le_mul_right _ factor)

/-- From PQ, an attester's reward at a recent target is at most its base reward times its factor. -/
private theorem attesterReward_le (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {total : Gwei} {i : ℕ} {epoch : Epoch}
    (which : epoch = getPreviousEpoch state ∨ epoch = getCurrentEpoch state) :
    ((attesterRewardAt state total (UInt64.ofNat i) epoch).toOption.getD 0).toNat ≤
      ((getBaseReward state total (UInt64.ofNat i)).toOption.getD 0).toNat *
        attesterScaleAt state i := by
  unfold attesterRewardAt
  rw [dite_eq_left pq]
  cases read : getAttesterBaseReward state pq total (UInt64.ofNat i) epoch with
  | error => exact Nat.zero_le _
  | ok reward =>
    simp only [Except.toOption, Option.getD_some]
    unfold getAttesterBaseReward at read
    obtain ⟨b, bOk, rest⟩ := bind_ok_iff.mp read
    obtain ⟨set, setOk, rest⟩ := bind_ok_iff.mp rest
    rw [bOk]
    simp only [Option.getD_some]
    have floor : b.toNat ≤ b.toNat * attesterScaleAt state i :=
      Nat.le_mul_of_pos_right _ (one_le_attesterScaleAt state i)
    split at rest
    · cases rest
      exact floor
    rename_i named
    have member : UInt64.ofNat i ∈ set.orbit.data := by simpa using named
    have fit := le_attesterScaleAt pq which setOk member
    simp only [liftArith, mapError_ok_iff, bind_ok_iff] at rest
    obtain ⟨product, productOk, size, sizeOk, quotientOk⟩ := rest
    obtain ⟨-, productValue⟩ := mulChecked_ok_iff.mp productOk
    obtain ⟨-, sizeValue⟩ := ofNatChecked_ok_iff.mp sizeOk
    obtain ⟨-, quotientValue⟩ := divChecked_ok_iff.mp quotientOk
    rw [quotientValue, productValue, sizeValue]
    rcases Nat.eq_zero_or_pos set.orbit.data.size with empty | nonempty
    · rw [empty, Nat.div_zero]
      exact Nat.zero_le _
    refine Nat.div_le_of_le_mul ?_
    calc b.toNat * set.orbitCandidateCount.toNat ≤
        b.toNat * (attesterScaleAt state i * set.orbit.data.size) := Nat.mul_le_mul_left _ fit
      _ = set.orbit.data.size * (b.toNat * attesterScaleAt state i) := by ac_rfl

/-- A balance rounded down to an increment grows with the balance. -/
private theorem floor_mono {a b inc : ℕ} (le : a ≤ b) : a - a % inc ≤ b - b % inc := by
  rw [Nat.sub_eq_of_eq_add (Nat.div_add_mod a inc).symm,
    Nat.sub_eq_of_eq_add (Nat.div_add_mod b inc).symm]
  exact Nat.mul_le_mul_left _ (Nat.div_le_div_right le)

/-- The fall that a larger charge allows is larger. -/
private theorem fall_mono {E A band inc p q : ℕ} (le : p ≤ q) :
    (if E ≤ A - p + band then 0 else E - (A - p - (A - p) % inc)) ≤
      (if E ≤ A - q + band then 0 else E - (A - q - (A - q) % inc)) := by
  have floors := floor_mono (inc := inc) (Nat.sub_le_sub_left le A)
  split
  · exact Nat.zero_le _
  · split <;> omega

/-- A credit guard that reads a smaller credit, and the same slashed set, counts fewer blocks. -/
private theorem credited_guard {S P sr b n bd : ℕ} {E : Prop} [Decidable E] (le : S ≤ P)
    (counts : b ≤ n) :
    (if S = 0 ∧ E then 0 else b) ≤ (if P = 0 ∧ sr = 0 ∧ E then 0 else n) + bd := by
  split
  · exact Nat.zero_le _
  · rename_i notLeft
    split
    · rename_i right
      exact absurd ⟨by omega, right.2.2⟩ notLeft
    · omega

/-- The stored maximum at each position of a state with the invariant is whole increments. -/
private theorem capAligned_of_invariant {s : BeaconState preset fork} (izar : .izar ≤ fork)
    (holds : Invariant s) (aligned : MaxEffectiveBalancesAligned preset)
    (params : IzarAlignment preset fork) (i : ℕ) :
    StakeFall.capAt ⟨fork, s⟩ i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
  have whole := (holds.aligned aligned params).2 izar
  cases found : s.validators.data[i]? with
  | none => simp [StakeFall.capAt, capAt, found]
  | some v =>
    have := congrArg UInt64.toNat (whole v (Array.mem_of_getElem? found))
    simpa [StakeFall.capAt, capAt, found, withdrawalMaxEffectiveBalance, izar,
      UInt64.toNat_mod] using this

/-- From PQ, the quorum of a call drifts by at most two reserves from its state to a later state.

One is the call's quorum reserve.

The other is what stored maxima can move, read at the start of the call's epoch.

The start is the middle state, which holds the target's block.

The total is the balance of the core. -/
theorem quorumDrift_le_quorumReserve_of_pq
    {g : ForkedBeaconState preset}
    {boundary middle pulled anc state : BeaconState preset fork} (pq : .pq ≤ fork)
    -- Genesis reaches the boundary state.
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, boundary⟩)
    -- A middle state follows the boundary state.
    (edge : Run config checks ⟨fork, boundary⟩ ⟨fork, middle⟩)
    -- The call's state and the later state both follow the middle state.
    (tailP : Run config checks ⟨fork, middle⟩ ⟨fork, pulled⟩)
    (tailS : Run config checks ⟨fork, middle⟩ ⟨fork, state⟩)
    (within : state.RegistryWithinLimit)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The preset has the ring window, an epoch has two slots, and a full set fits 64 bits.
    (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (fits : preset.ATTESTING_SET_LIMIT.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 64)
    -- Four downward bands fit an increment, and the caps are whole numbers of increments.
    (quarter : 4 * preset.downwardBand ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (maxAligned : MaxEffectiveBalancesAligned preset) (params : IzarAlignment preset fork)
    -- The withdrawability delays fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    -- The bands of hysteresis hold at the boundary state.
    --
    -- At most one block lies between the boundary state and the middle state.
    (hysteresis : Hysteresis boundary) (single : edge.blockCount ≤ 1)
    (counted : edge.blockCount + tailP.blockCount ≤
      pulled.slot.toNat - currentEpochStart pulled + 1)
    (queue : ∀ electra : .pectra ≤ fork,
      middle.pendingPartialWithdrawals electra = anc.pendingPartialWithdrawals electra)
    (middleEpoch : getCurrentEpoch middle = getCurrentEpoch boundary)
    (callEpoch : getCurrentEpoch pulled = getCurrentEpoch boundary)
    (later : getCurrentEpoch pulled ≤ getCurrentEpoch state)
    (near : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {voters : Finset ValidatorIndex} {total pulledTotal : Gwei}
    -- Take voters of the call's core that are not slashed at the later state.
    (voting : ∀ v ∈ voters, v ∈ (justificationVoters pulled (getCurrentEpoch pulled)).toFinset ∧
      (slashedFlagAt state v.toNat).getD false = false)
    (totalOk : getTotalCoreBalance state pq = .ok total)
    (pulledOk : getTotalCoreBalance pulled pq = .ok pulledTotal) :
    2 * total.toNat + 3 * stake (fun v => balanceAt pulled v.toNat) voters ≤
      2 * pulledTotal.toNat + 3 * stake (fun v => balanceAt state v.toNat) voters +
        (quorumReserve config pulled anc + sweepDrift middle) := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  have sameQueue : quorumReserve config pulled anc = quorumReserve config pulled middle := by
    unfold quorumReserve
    simp only [queue]
  rw [sameQueue]
  have genesisBefore : g.fork < .pq := by rw [genesis.phase0]; decide
  have wfOf : ∀ {x : ForkedBeaconState preset}, Run config checks g x →
      AttestingSetsWellFormed x.state := fun run =>
    AttestingSetsWellFormed.of_run_of_lt window.seedRoom run genesisBefore
  have toMiddle := history.append edge
  have wfM : AttestingSetsWellFormed middle := wfOf toMiddle
  have wfP : AttestingSetsWellFormed pulled := wfOf (toMiddle.append tailP)
  have callM : getCurrentEpoch pulled = getCurrentEpoch middle := callEpoch.trans middleEpoch.symm
  -- The call's state reads the current set, whose core holds the voters.
  obtain ⟨cur, curOk, curTotal⟩ := bind_ok_iff.mp pulledOk
  have voterCore : ∀ v ∈ voters, v ∈ cur.core.data.toList := by
    intro v voter
    have listed := List.mem_toFinset.mp (voting v voter).1
    simpa only [justificationVoters, dite_eq_left pq, curOk] using listed
  have voterMember : ∀ v ∈ voters, v ∈ cur.members := fun v voter =>
    (Base.mergeSort_perm _ _).mem_iff.mpr (List.mem_append_left _ (voterCore v voter))
  have voterInside : ∀ v ∈ voters, v.toNat < pulled.validators.data.size := fun v voter =>
    wfP.inRange pq _ cur curOk v (voterMember v voter)
  have voterActive : ∀ v ∈ voters,
      isActiveAt pulled (getCurrentEpoch pulled) v.toNat = true := by
    intro v voter
    obtain ⟨validator, found⟩ : ∃ w, pulled.validators.data[v.toNat]? = some w :=
      ⟨_, Array.getElem?_eq_getElem (voterInside v voter)⟩
    exact isActiveAt_eq_true_iff.mpr
      ⟨validator, found, wfP.active pq _ cur curOk v (voterMember v voter) validator found⟩
  rcases Nat.lt_or_ge (getCurrentEpoch pulled).toNat (getCurrentEpoch state).toNat with
    advanced | stayed
  rotate_left
  · -- The state is in the call's epoch: both read the same core, at the same effective balances.
    have sameEpoch : getCurrentEpoch state = getCurrentEpoch pulled :=
      UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr stayed) later
    have stateM : getCurrentEpoch state = getCurrentEpoch middle := sameEpoch.trans callM
    have setsS := tailS.setsKept_of_same_epoch stateM pq pq
    have setsP := tailP.setsKept_of_same_epoch callM pq pq
    have keptS : EffectiveKept middle state := tailS.effectiveKept_of_same_epoch stateM
    have keptP : EffectiveKept middle pulled := tailP.effectiveKept_of_same_epoch callM
    have curM : getAttestingSet middle pq (getCurrentEpoch pulled) = .ok cur := by
      rw [← setsP]; exact curOk
    have curS : getAttestingSet state pq (getCurrentEpoch state) = .ok cur := by
      rw [sameEpoch, setsS]; exact curM
    have insideM : ∀ v ∈ cur.members, v.toNat < middle.validators.data.size :=
      wfM.inRange pq _ cur curM
    have weightEq : ∀ v ∈ cur.members, balanceAt state v.toNat = balanceAt pulled v.toNat :=
      fun v member => (keptS _ (insideM v member)).trans (keptP _ (insideM v member)).symm
    obtain ⟨set', curS', stateTotal⟩ := bind_ok_iff.mp totalOk
    rw [curS] at curS'
    cases curS'
    have totals : total.toNat = pulledTotal.toNat := by
      rw [(getTotalBalance_ok_iff_stake.mp stateTotal).2.2,
        (getTotalBalance_ok_iff_stake.mp curTotal).2.2]
      congr 1
      exact Finset.sum_congr rfl fun v member => weightEq v
        ((Base.mergeSort_perm _ _).mem_iff.mpr
          (List.mem_append_left _ (List.mem_toFinset.mp member)))
    have stakes : stake (fun v => balanceAt state v.toNat) voters =
        stake (fun v => balanceAt pulled v.toNat) voters :=
      Finset.sum_congr rfl fun v voter => weightEq v (voterMember v voter)
    omega
  -- The state is in the next epoch.
  have next : (getCurrentEpoch state).toNat = (getCurrentEpoch boundary).toNat + 1 := by
    rw [← callEpoch]; omega
  have nextP : (getCurrentEpoch state).toNat = (getCurrentEpoch pulled).toNat + 1 := by omega
  have nextNat : (getCurrentEpoch pulled + 1).toNat = (getCurrentEpoch pulled).toNat + 1 := by
    have := (getCurrentEpoch state).toNat_lt
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  -- The invariant of the transition holds from genesis along the history.
  have invG : Invariant g.state := genesis.invariant
  have invR := Run.invariant invG history
  have invM := Run.invariant invG toMiddle
  -- The branch corrections from the boundary state, and from the middle state.
  obtain ⟨debitedKeys, -, -, -, debitedCard, -, gainSide, -, -, -, -, -, -, -, capsKept, capsStored,
    -⟩ := (edge.append tailP).balanceCorrections_of_same_epoch callEpoch invR.balancesMatch
      invR.exitsOrdered (fun _ => window.seedRoom) (wfOf history)
  obtain ⟨-, creditedKeys, pc, deposit, -, creditedCard, -, lossSide, zeroOff, electraZero, budget,
    -, -, -, -, -, -⟩ := tailP.balanceCorrections_of_same_epoch callM invM.balancesMatch
      invM.exitsOrdered (fun _ => window.seedRoom) wfM
  have blocksLe : (edge.append tailP).blockCount ≤
      pulled.slot.toNat - currentEpochStart pulled + 1 := by
    rw [Run.blockCount_append]; exact counted
  -- The core-entry step: the counting total is the call's total, the joining core and the rises.
  have entry := Run.coreTotal_le_coreJoining_add_rises window twoSlots caps pq izarCap fits genesis
    toMiddle tailP tailS callM nextP totalOk pulledOk
  -- The call's state holds its next epoch's set.
  have ringP : RingHolds pulled (getCurrentEpoch pulled).toNat :=
    (toMiddle.append tailP).ringHolds window.lookahead window.three
      (RingHolds.of_lt genesisBefore g.state _)
  obtain ⟨nextSet, nextOk⟩ := (ringP pq (getCurrentEpoch pulled + 1)).mpr ⟨by omega, by omega⟩
  -- The rises of the next core are rises of positions active in the next epoch.
  let keys := (coreSetAt pulled pq (getCurrentEpoch pulled + 1)).image UInt64.toNat
  have keyCore : ∀ i ∈ keys, UInt64.ofNat i ∈ nextSet.core.data := by
    intro i key
    obtain ⟨v, listed, rfl⟩ := Finset.mem_image.mp key
    simp only [coreSetAt, nextOk] at listed
    rw [UInt64.ofNat_toNat]
    exact Array.mem_toList_iff.mp (List.mem_toFinset.mp listed)
  have entryKeys : ∑ v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1),
      (balanceAt state v.toNat - balanceAt pulled v.toNat) ≤
      ∑ i ∈ Finset.range pulled.validators.data.size with
        isActiveAt pulled (getCurrentEpoch pulled + 1) i = true ∧ i ∈ keys,
        (effectiveAt ⟨fork, state⟩ i - balanceAt pulled i) := by
    change ∑ v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1),
      (effectiveAt ⟨fork, state⟩ v.toNat - balanceAt pulled v.toNat) ≤ _
    rw [← Finset.sum_image (g := UInt64.toNat) (f := fun i =>
      effectiveAt ⟨fork, state⟩ i - balanceAt pulled i)
      fun a _ b _ same => UInt64.toNat_inj.mp same]
    refine Finset.sum_le_sum_of_subset fun i key => ?_
    have core := keyCore i key
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp key
    rw [UInt64.ofNat_toNat] at core
    have inSet : v ∈ nextSet.members :=
      (Base.mergeSort_perm _ _).mem_iff.mpr
        (List.mem_append_left _ (Array.mem_toList_iff.mpr core))
    have inside := wfP.inRange pq _ nextSet nextOk v inSet
    obtain ⟨validator, found⟩ : ∃ w, pulled.validators.data[v.toNat]? = some w :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    have active := wfP.active pq _ nextSet nextOk v inSet validator found
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr inside,
      isActiveAt_eq_true_iff.mpr ⟨validator, found, active⟩, key⟩
  -- The reserve's orbit factors cover the epoch end's scaling of the next core's members.
  have orbitFit : ∀ (pq' : .pq ≤ fork) set,
      getAttestingSet pulled pq' (getPreviousEpoch pulled) = .ok set →
      ∀ i ∈ keys, UInt64.ofNat i ∈ set.orbit.data →
        set.orbitCandidateCount.toNat ≤ orbitScaleAt pulled i * set.orbit.data.size := by
    intro pq' set read i key member
    have positive : 0 < set.orbit.data.size := Array.size_pos_of_mem member
    have factor : (set.orbitCandidateCount.toNat + set.orbit.data.size - 1) /
        set.orbit.data.size ≤ orbitScaleAt pulled i := by
      unfold orbitScaleAt
      rw [dite_eq_left pq]
      simp only [read, curOk, nextOk, Array.contains_iff_mem.mpr member,
        Array.contains_iff_mem.mpr (keyCore i key), Bool.or_true, Bool.and_self, ↓reduceIte]
      exact Nat.le_max_right _ _
    exact (le_ceil_mul positive).trans (Nat.mul_le_mul_right _ factor)
  -- Facts of the fork that the reserve's terms read.
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) pq
  have notEarly : ¬ fork < .pq := Nat.not_lt.mpr pq
  have notIzar : ¬ fork < .izar := fun izar => notEarly (Nat.lt_trans izar (by decide))
  have notHeze : ¬ fork < .hegota := Nat.not_lt.mpr (Nat.le_trans (by decide) pq)
  have maxOrbit : ∀ i, max 1 (orbitScaleAt pulled i) = orbitScaleAt pulled i :=
    fun i => Nat.max_eq_right (one_le_orbitScaleAt pulled i)
  have maxAttester : ∀ i, max 1 (attesterScaleAt pulled i) = attesterScaleAt pulled i :=
    fun i => Nat.max_eq_right (one_le_attesterScaleAt pulled i)
  -- The reserve, term by term.
  unfold quorumReserve
  extract_lets epoch inc slots p positions validator effective actual cap capMax current upcoming
    before recent slashed totalGwei' total' baseTotal base num den flagWeight seatReward seats sync
    depositChurn score delay inactivity credit penalty syncProposer proposerCredit
    whistleblower depositCredit due dueStake proposers depositRecipients recipients nP debited
    transfers depositGain slashBack syncP blockDeposits creditedP creditMax joining crossing
    headroom gain partials fall syncPMax whistleblowerP maskBudget loss
  have gainEq : gain = joining + (coreJoining pulled + min headroom (crossing +
      (recipients + debited) * preset.upwardBand + debited * creditMax + transfers +
        depositGain)) := by
    simp only [gain]
  have lossEq : loss = ∑ i ∈ positions with current i = true, fall i +
      creditedP * (inc + 2 * preset.downwardBand + syncPMax) + maskBudget := rfl
  have nPLe : edge.blockCount + tailP.blockCount ≤ nP := counted
  -- The later state's branch leaves the epoch at one slot, from its last state `z` there.
  obtain ⟨z, z', middleToZ, atEdge, fromZ', splitS, zEpochN, z'EpochN⟩ :=
    tailS.cross_split (getCurrentEpoch middle).toNat (Nat.le_refl _) (by
      change (getCurrentEpoch middle).toNat < (getCurrentEpoch state).toNat
      rw [← callM]
      omega)
  replace zEpochN : (getCurrentEpoch z.state).toNat = (getCurrentEpoch boundary).toNat :=
    zEpochN.trans (congrArg UInt64.toNat middleEpoch)
  replace z'EpochN : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch boundary).toNat + 1 :=
    z'EpochN.trans (congrArg (fun epoch : Epoch => epoch.toNat + 1) middleEpoch)
  let toZ := edge.append middleToZ
  have split : edge.append tailS = (toZ.snoc (Step.slot atEdge)).append fromZ' := by
    rw [splitS, Run.append_assoc]
    rfl
  -- At most one epoch's requests move a maximum on the way to `z`.
  obtain ⟨moved, movedCard, unmoved⟩ := toZ.exists_capsMoved_epoch izar
    (UInt64.toNat_inj.mp zEpochN) (by omega)
  --
  -- The rise bound charges only positions in `moved`, so the count bounds the charge.
  --
  -- It asks that a maximum outside `moved` does not rise only for positions at the boundary state.
  --
  -- A validator that joins the registry later is no riser: none is active in the next epoch yet.
  let raised (i : ℕ) : Bool := decide (i ∈ moved)
  let marked := moved.filter (· < boundary.validators.data.size)
  have growsM : boundary.validators.data.size ≤ middle.validators.data.size :=
    registryGrows_of_chainSteps edge.chainSteps
  have keptMP : EffectiveKept middle pulled := tailP.effectiveKept_of_same_epoch callM
  let raises := ∑ i ∈ marked, ((actualBalanceAt (⟨fork, middle⟩ : ForkedBeaconState preset) i -
    (balanceAt pulled i + preset.upwardBand)) + 2 * preset.upwardBand)
  have raisesLe : 2 * raises ≤
      2 * StakeFall.registrySurplus ⟨fork, middle⟩ + sweepRaiseCharge preset := by
    have charged := raised_charge_le (s := (⟨fork, middle⟩ : ForkedBeaconState preset)) izar
      (raised := marked) (fun i member => Finset.mem_range.mpr
        (Nat.lt_of_lt_of_le (Finset.mem_filter.mp member).2 growsM))
      ((Finset.card_filter_le _ _).trans movedCard)
    have same : raises = ∑ i ∈ marked,
        ((actualBalanceAt (⟨fork, middle⟩ : ForkedBeaconState preset) i -
          (effectiveAt (⟨fork, middle⟩ : ForkedBeaconState preset) i + preset.upwardBand)) +
            2 * preset.upwardBand) := by
      refine Finset.sum_congr rfl fun i member => ?_
      have kept : balanceAt pulled i = effectiveAt (⟨fork, middle⟩ : ForkedBeaconState preset) i :=
        keptMP i (Nat.lt_of_lt_of_le (Finset.mem_filter.mp member).2 growsM)
      rw [kept]
    rw [same]
    exact charged
  -- Across one epoch transition the next core rises by at most the reserve's crossings.
  --
  -- The raised maxima add their own charge.
  have rise : ∑ i ∈ positions with upcoming i = true ∧ i ∈ keys,
      (effectiveAt ⟨fork, state⟩ i - effective i) ≤
      min headroom (crossing + (recipients + debited) * preset.upwardBand + debited * creditMax +
        transfers + depositGain) + raises := by
    have bound := effectiveRise_le_pq genesis history (edge.append tailP) (edge.append tailS) caps
      withdrawDelay bands maxLookahead hysteresis within altair (fun _ => window.seedRoom)
      (fun _ => delays) izarCap callEpoch next (.refl _) toZ atEdge fromZ' split zEpochN z'EpochN
      (n := nP) debitedKeys keys
      (scale := orbitScaleAt pulled) (attesterScale := attesterScaleAt pulled) orbitFit
      (fun _ _ _ which read _ member => le_attesterScaleAt pq which read member)
      raised ⟨fork, middle⟩
      (fun _ => by
        rw [show toZ = edge.append middleToZ from rfl, Run.balancePath_append]
        exact List.mem_append_left _ (List.mem_of_getLast? edge.balancePath_ends.2))
      (fun _ i inside off => Nat.le_of_eq (unmoved i inside (of_decide_eq_false off)))
      (debitedCard.trans (Nat.mul_le_mul_left _ blocksLe))
      (fun v off => by
        -- From PQ no validator has a sync seat.
        have gain := (gainSide v off).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ blocksLe) _)
        simp only [altair, notIzar, and_false, ↓reduceIte, ↓reduceDIte, syncSeats,
          Nat.mul_zero, Nat.zero_mul] at gain ⊢
        exact gain)
      capsKept
      (fun _ => capsStored izar caps withdrawDelay)
    simp only [Nat.add_zero, pq, altair, electra, capella, notIzar, and_false,
      izar, ↓reduceIte, ↓reduceDIte, maxOrbit, maxAttester, capMaxAt, Nat.zero_mul, Nat.mul_zero]
      at bound
    simp (config := { zetaDelta := true }) only [pq, izar, altair, electra, capella, notIzar,
      and_false, ↓reduceIte, ↓reduceDIte, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
    have widen : ∀ {a h b s r : ℕ}, a ≤ min h (b + s) → s ≤ r → a ≤ min h b + r := by
      intro a h b s r le small
      omega
    refine widen bound (Finset.sum_le_sum_of_subset fun i member => ?_)
    obtain ⟨-, active, mark, -⟩ := Finset.mem_filter.mp member
    -- A riser is active in the next epoch, which the boundary state fixes.
    have fixedNext : getCurrentEpoch pulled + 1 ≤ activityFixedEpoch boundary := by
      have := (getCurrentEpoch state).toNat_lt
      rw [UInt64.le_iff_toNat_le, nextNat, activityFixedEpoch_toNat, callEpoch]
      omega
    have atBoundary := ((activeKept_of_chainSteps_of_pq (edge.append tailP).chainSteps
      (Nat.le_trans (by decide) pq)) _ fixedNext i).symm.trans active
    obtain ⟨_, found, -⟩ := isActiveAt_eq_true_iff.mp atBoundary
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    exact Finset.mem_filter.mpr
      ⟨of_decide_eq_true mark, inside⟩
  -- Across one epoch transition the total rises by at most the reserve's gain.
  have sameSum : ∑ i ∈ positions with upcoming i = true ∧ i ∈ keys,
      (effectiveAt ⟨fork, state⟩ i - effective i) =
      ∑ i ∈ Finset.range pulled.validators.data.size with
        isActiveAt pulled (getCurrentEpoch pulled + 1) i = true ∧ i ∈ keys,
        (effectiveAt ⟨fork, state⟩ i - balanceAt pulled i) := rfl
  have riseBound : total.toNat ≤ pulledTotal.toNat + gain + raises := by
    rw [gainEq]
    omega
  -- The epoch end scales the previous orbit's deltas by `C / K`, rounded up here.
  obtain ⟨sc, scEq⟩ : ∃ sc : ValidatorIndex → ℕ, ∀ v, sc v =
      match getAttestingSet pulled pq (getPreviousEpoch pulled) with
      | .ok set => if set.orbit.data.contains v then
          (set.orbitCandidateCount.toNat + set.orbit.data.size - 1) / set.orbit.data.size else 0
      | .error _ => 0 := ⟨_, fun _ => rfl⟩
  have scFit : ∀ (pq' : .pq ≤ fork) set,
      getAttestingSet pulled pq' (getPreviousEpoch pulled) = .ok set → ∀ i ∈ set.orbit.data,
        set.orbitCandidateCount.toNat ≤ max 1 (sc i) * set.orbit.data.size := by
    intro pq' set read i member
    rw [scEq]
    simp only [read, Array.contains_iff_mem.mpr member, ↓reduceIte]
    exact (le_ceil_mul (Array.size_pos_of_mem member)).trans
      (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
  -- For a voter, a member of the current core, the reserve's factor covers it.
  have scLe : ∀ v ∈ voters, max 1 (sc v) ≤ orbitScaleAt pulled v.toNat := by
    intro v voter
    rw [scEq]
    cases readPrev : getAttestingSet pulled pq (getPreviousEpoch pulled) with
    | error => exact one_le_orbitScaleAt pulled _
    | ok prev =>
      dsimp only
      by_cases member : v ∈ prev.orbit.data
      · simp only [Array.contains_iff_mem.mpr member, ↓reduceIte]
        unfold orbitScaleAt
        rw [dite_eq_left pq]
        simp only [readPrev, curOk, nextOk, UInt64.ofNat_toNat, Array.contains_iff_mem.mpr member,
          Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (voterCore v voter)),
          Bool.true_or, Bool.and_self, ↓reduceIte, le_refl]
      · have absent : prev.orbit.data.contains v = false := by simpa using member
        simp only [absent, Bool.false_eq_true, ↓reduceIte]
        exact one_le_orbitScaleAt pulled _
  -- Across it the voters' stake falls by at most the reserve's loss.
  obtain ⟨below, owed, belowOff, belowSum, falls⟩ := effectiveFall_le_of_scales (scale := sc)
    genesis history edge tailP tailS caps bands withdrawDelay (fun _ => delays) izarCap
    (fun _ => by have := bands.1; omega) (fun _ => maxAligned) params
    (fun _ => window.seedRoom) scFit hysteresis within middleEpoch callEpoch next (.refl _) single
    counted
    (fun v => pc v + deposit v)
    (fun v => (lossSide v).trans (by
      -- From PQ no validator has a sync seat.
      simp only [altair, notIzar, and_false, ↓reduceIte, ↓reduceDIte, syncSeats, Nat.mul_zero,
        Nat.zero_mul]
      omega))
  have syncZero : ∀ i, syncP i = 0 := by
    intro i
    simp only [syncP, sync, seats, notIzar, and_false, ↓reduceDIte, Nat.zero_mul, Nat.mul_zero]
  -- What a maximum below the effective balance can still take from a voter.
  let gap (i : ℕ) := if effectiveAt (⟨fork, middle⟩ : ForkedBeaconState preset) i ≤
      actualBalanceAt (⟨fork, middle⟩ : ForkedBeaconState preset) i + preset.downwardBand then
      effectiveAt (⟨fork, middle⟩ : ForkedBeaconState preset) i -
        EthLib.Consensus.capAt (⟨fork, middle⟩ : ForkedBeaconState preset) i
    else actualBalanceAt (⟨fork, middle⟩ : ForkedBeaconState preset) i -
      EthLib.Consensus.capAt (⟨fork, middle⟩ : ForkedBeaconState preset) i
  -- A voter is active at the middle state, so it is a position there.
  have voterMiddle : ∀ v ∈ voters, v.toNat < middle.validators.data.size := by
    intro v voter
    have active := voterActive v voter
    rw [callM] at active
    have back := ((activeKept_of_chainSteps_of_pq tailP.chainSteps (Nat.le_trans (by decide) pq)) _
      (getCurrentEpoch_le_activityFixedEpoch middle) v.toNat).symm.trans active
    obtain ⟨_, found, -⟩ := isActiveAt_eq_true_iff.mp back
    exact (Array.getElem?_eq_some_iff.mp found).1
  -- Each voter loses at most its computed fall and its gap.
  --
  -- It also loses a band and its share if it was credited.
  have each : ∀ v ∈ voters, balanceAt pulled v.toNat ≤ balanceAt state v.toNat + fall v.toNat +
      ((if v ∈ creditedKeys then inc + 2 * preset.downwardBand + syncPMax else 0) +
        min (pc v + deposit v) (below v)) + gap v.toNat := by
    intro v voter
    have active : current v.toNat = true := voterActive v voter
    have bound := falls v active (voting v voter).2
    simp only [izar, ↓reduceIte] at bound
    have kept : balanceAt pulled v.toNat =
        effectiveAt (⟨fork, middle⟩ : ForkedBeaconState preset) v.toNat :=
      keptMP _ (voterMiddle v voter)
    have fallen : balanceAt pulled v.toNat - balanceAt state v.toNat ≤ fall v.toNat +
        (if pc v + deposit v = 0 then 0
         else inc + 2 * preset.downwardBand + syncP v.toNat +
           min (pc v + deposit v) (below v)) + gap v.toNat := by
      refine bound.trans (Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.le_of_eq ?_))
      rotate_left 2
      · change (if balanceAt pulled v.toNat ≤ _ then balanceAt pulled v.toNat - _ else _) = _
        rw [kept]
      · -- The fall at the voter's factor is at most the fall at the reserve's factor.
        have factor := Nat.mul_le_mul_left
          ((getBaseReward pulled baseTotal (UInt64.ofNat v.toNat)).toOption.getD 0).toNat
          (scLe v voter)
        simp (config := { zetaDelta := true }) only [pq, altair, notIzar, and_false, ↓reduceIte,
          ↓reduceDIte, UInt64.ofNat_toNat] at factor ⊢
        exact fall_mono (by omega)
      · rw [syncZero]
        simp (config := { zetaDelta := true }) only [notIzar, and_false, ↓reduceDIte,
          Nat.zero_mul, Nat.mul_zero, Nat.add_zero, le_refl]
    split at fallen
    · omega
    · rename_i credited
      have member : v ∈ creditedKeys := by
        by_contra outside
        exact credited (by rw [(zeroOff v outside).1, (zeroOff v outside).2])
      have position : v.toNat ∈ positions := by
        obtain ⟨_, found, -⟩ := isActiveAt_eq_true_iff.mp active
        exact Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1
      have largest := Finset.le_sup (f := fun i => if current i = true then syncP i else 0)
        position
      simp only [active, ↓reduceIte] at largest
      have most : syncP v.toNat ≤ syncPMax := largest
      simp only [member, ↓reduceIte]
      omega
  -- From PQ the ledger's proposer credit reads each attester's scaled base reward.
  simp only [notIzar, notHeze, and_false, ↓reduceIte, ↓reduceDIte, Nat.add_zero, true_and]
    at creditedCard budget
  have voterSum := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at voterSum
  -- The voters' gaps fit the excess of the maxima.
  have gapSum : 3 * ∑ v ∈ voters, gap v.toNat ≤
      4 * StakeFall.registrySweepExcess ⟨fork, middle⟩ := by
    rw [← Finset.sum_image (g := UInt64.toNat) (f := gap)
      fun a _ b _ same => UInt64.toNat_inj.mp same]
    refine three_mul_open_gaps_le izar quarter
      (invM.effective_aligned maxAligned params)
      (capAligned_of_invariant izar invM maxAligned params) fun i member => ?_
    obtain ⟨v, voter, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_range.mpr (voterMiddle v voter)
  have fallSum := voters_sum_le fall (positions := positions.filter fun i => current i = true)
    fun v voter => by
      have active : current v.toNat = true := voterActive v voter
      obtain ⟨_, found, -⟩ := isActiveAt_eq_true_iff.mp active
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1, active⟩
  -- The credited voters number at most the credited validators of the branch.
  have creditedLe : creditedKeys.card ≤ creditedP := by
    refine creditedCard.trans ?_
    show _ ≤ (if proposerCredit = 0 ∧ seatReward = 0 ∧ positions.filter (slashed ·) = ∅ then 0
      else nP) + blockDeposits
    refine credited_guard ((Finset.sum_le_sum fun i _ => ?_).trans (Nat.le_add_right _ _))
      ((Nat.le_add_left _ _).trans nPLe)
    exact Nat.max_le.mpr ⟨attesterReward_le pq (.inl rfl), attesterReward_le pq (.inr rfl)⟩
  have bandSum : ∑ v ∈ voters, (if v ∈ creditedKeys then
      inc + 2 * preset.downwardBand + syncPMax else 0) ≤
      creditedP * (inc + 2 * preset.downwardBand + syncPMax) := by
    refine (Finset.sum_le_sum_of_ne_zero (t := creditedKeys) fun v _ nonzero =>
      by_contra fun outside => nonzero (by simp [outside])).trans ?_
    rw [Finset.sum_ite_of_true fun v member => member, Finset.sum_const,
      nsmul_eq_mul, Nat.cast_id]
    exact Nat.mul_le_mul_right _ creditedLe
  -- The credits that hide a queued payment fit the mask budget.
  have budget' : ∑ v ∈ creditedKeys, pc v ≤ proposerCredit + whistleblowerP := by
    refine budget.trans (Nat.add_le_add
      ((Finset.sum_le_sum fun i _ => ?_).trans (Nat.le_add_right _ _)) (le_refl _))
    exact Nat.max_le.mpr ⟨attesterReward_le pq (.inl rfl), attesterReward_le pq (.inr rfl)⟩
  have maskSum : ∑ v ∈ voters, min (pc v + deposit v) (below v) ≤ maskBudget := by
    have byBelow : ∑ v ∈ voters, min (pc v + deposit v) (below v) ≤ ∑ v ∈ owed, below v :=
      (Finset.sum_le_sum fun v _ => Nat.min_le_right _ _).trans
        (Finset.sum_le_sum_of_ne_zero fun v _ nonzero =>
          by_contra fun outside => nonzero (belowOff v outside))
    have byCredit : ∑ v ∈ voters, min (pc v + deposit v) (below v) ≤
        ∑ v ∈ creditedKeys, pc v := by
      refine (Finset.sum_le_sum fun v _ => Nat.min_le_left _ _).trans ?_
      refine (Finset.sum_le_sum_of_ne_zero (f := fun v => pc v + deposit v) (t := creditedKeys)
        fun v _ nonzero => by_contra fun outside =>
          nonzero (by simp [(zeroOff v outside).1, (zeroOff v outside).2])).trans
        (Finset.sum_le_sum fun v _ => by rw [electraZero electra v, Nat.add_zero])
    have maskEq : maskBudget = min (proposerCredit + whistleblowerP)
        (preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat *
          (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat - preset.MIN_ACTIVATION_BALANCE.toNat)) := by
      simp only [maskBudget, capMax, izar, electra, ↓reduceIte]
    simp only [capMaxAt, izar, electra, ↓reduceIte] at belowSum
    rw [maskEq]
    exact le_min (byCredit.trans budget') (byBelow.trans belowSum)
  have fallBound : stake (fun v => balanceAt pulled v.toNat) voters ≤
      stake (fun v => balanceAt state v.toNat) voters + loss + ∑ v ∈ voters, gap v.toNat := by
    simp only [stake]
    rw [lossEq]
    omega
  rw [sweepDrift, ite_eq_left izar]
  omega

end EthLib.Consensus.Models.Network
