module

public import EthLib.Consensus.Proofs.HonestCoreQuorumLight
public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalance
public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalancePricing
public import EthLib.Consensus.Proofs.AccountableSafetyPq.ProposerCreditTight
public import Mathlib.Order.Lattice.Nat
import EthLib.Consensus.Proofs.Transition.RunAttestingSets

/-!
# The rise and fall premises of the honest core quorum (pq-orbit-swarm task 457)

`quorum_of_x` and `quorum_of_genesis_top` take the rise and the fall as premises over all runs.

This module discharges them on a run from genesis, through the window ledger of task 381.

A core of a later state `t` within two epochs of `s` has each member in the registry at `s`.

That comes from the activity that a run from PQ keeps up to `activityFixedEpoch s`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## A core member of a later state is in the registry at an earlier one -/

/-- From PQ, a position active at an epoch at most two after `s` at a later state is active at `s`.

A run from PQ keeps the activity of each epoch up to `activityFixedEpoch s`.

With `2 ≤ MAX_SEED_LOOKAHEAD`, that fixed epoch is at least two epochs after `s`. -/
theorem Run.isActiveAt_of_late {s t : ForkedBeaconState preset} (run : Run config checks s t)
    (pq : .pq ≤ s.fork) (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) {epoch : Epoch}
    (early : epoch.toNat ≤ (getCurrentEpoch s.state).toNat + 2) {i : Nat}
    (active : isActiveAt t.state epoch i = true) : isActiveAt s.state epoch i = true := by
  have kept := activeKept_of_chainSteps_of_pq run.chainSteps (Nat.le_trans (by decide) pq)
  have fixed : epoch ≤ activityFixedEpoch s.state := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := epoch.toNat_lt
    omega
  rw [← kept epoch fixed i]
  exact active

/-- From PQ, each member of the core of `t`'s epoch is in the registry at an earlier `s`.

`t` is within two epochs of `s`, and its attesting sets are well formed, as a run keeps them.

A validator added after `s` is not active by then, so it is in no core. -/
theorem Run.core_lt_size {s t : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, s⟩ ⟨.pq, t⟩)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (sets : AttestingSetsWellFormed t)
    (early : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch s).toNat + 2)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {v : ValidatorIndex} (member : v ∈ attestingSet.core.data) :
    v.toNat < s.validators.data.size := by
  have listed : v ∈ attestingSet.members := by
    unfold AttestingSet.members
    exact Base.mem_mergeSort.mpr (List.mem_append_left _ (by simpa using member))
  have inside := sets.inRange (by decide) _ attestingSet read v listed
  obtain ⟨w, found⟩ : ∃ w, t.validators.data[v.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  have activeT : isActiveAt t (getCurrentEpoch t) v.toNat = true :=
    isActiveAt_eq_true_iff.mpr
      ⟨w, found, sets.active (by decide) _ attestingSet read v listed w found⟩
  have activeS := run.isActiveAt_of_late (Nat.le_refl _) seedLookahead early activeT
  obtain ⟨_, foundS, -⟩ := isActiveAt_eq_true_iff.mp activeS
  exact (Array.getElem?_eq_some_iff.mp foundS).1

/-! ## The rise of a validator at its cap -/

/-- From Electra, a registered position's cap is the activation balance or the compounding cap. -/
theorem capAt_cases {s : ForkedBeaconState preset} (electra : .pectra ≤ s.fork) {i : Nat}
    (inside : i < s.state.validators.data.size) :
    StakeFall.capAt s i = preset.MIN_ACTIVATION_BALANCE.toNat ∨
      StakeFall.capAt s i = preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
  rw [StakeFall.capAt, Array.getElem?_eq_getElem inside]
  simp only [Option.map_some, Option.getD_some, withdrawalMaxEffectiveBalance, electra,
    ↓reduceIte, getMaxEffectiveBalance]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- From PQ, a slot keeps the cap of each position of its first state's registry.

The epoch keeps every withdrawal credential, and from PQ no upgrade runs. -/
theorem capAt_of_slot {m n : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks m = .ok n) (pq : .pq ≤ m.fork) {i : Nat}
    (inside : i < m.state.validators.data.size) : StakeFall.capAt n i = StakeFall.capAt m i := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  obtain rfl := processUpgrades_eq_of_pq (forked := ⟨m.fork, advanced⟩) pq upgraded
  have found : m.state.validators.data[i]? = some m.state.validators.data[i] :=
    Array.getElem?_eq_getElem inside
  obtain ⟨w, read, sameW⟩ : ∃ w, advanced.validators.data[i]? = some w ∧
      w.withdrawalCredentials = m.state.validators.data[i].withdrawalCredentials := by
    obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rcases epochIfLast_cases run.epochedOk with ⟨_, epochOk⟩ | ⟨_, same⟩
    · have altair : .altair ≤ m.fork := Nat.le_trans (by decide) pq
      rw [cachedEq, processEpoch_of_altair altair] at epochOk
      exact processEpochAltair_credentials epochOk found
    · rw [AdvanceSlotRun.result, same, cachedEq]
      exact ⟨_, found, rfl⟩
  simp only [StakeFall.capAt, read, found, Option.map_some, Option.getD_some,
    withdrawalMaxEffectiveBalance, getMaxEffectiveBalance, hasCompoundingWithdrawalCredential,
    isCompoundingWithdrawalCredential, sameW]
  rfl

/-- Whether the validator at position `i` of `s` is slashed; no validator counts as unslashed. -/
def slashedAt (s : ForkedBeaconState preset) (i : Nat) : Bool :=
  ((s.state.validators.data[i]?).map (·.slashed)).getD false

/-- The effective balance at `y` of the validators slashed at `y` and not at `m`. -/
noncomputable def newlySlashedStake (m y : ForkedBeaconState preset) : Nat :=
  ∑ i ∈ Finset.range y.state.validators.data.size with slashedAt y i = true ∧ slashedAt m i = false,
    balanceAt y.state i

/-! ## The flag credit of a block -/

/-- The credits `c` that a block from `s` to `t` pays from its flags.

Take every weight `base` that bounds the attester rewards `s` reads, zero off its registry.

At each, `c · 448` is within the growth of the recent flag sum. -/
def FlagPaid {fork : Fork} (s t : BeaconState preset fork) (c : Nat) : Prop :=
  ∀ (altair : .altair ≤ fork) (base : Nat → Nat) (count : Nat), 2 ^ 64 ≤ count →
    BlockCredits.Reads s base → (∀ i, s.validators.data.size ≤ i → base i = 0) →
      c * BlockCredits.proposerDenominator + recentFlagSum s altair base count ≤
        recentFlagSum t altair base count

/-- The flag credit of a block from `s` to `t`: the largest credit its flags pay (`FlagPaid`).

It bounds the attestation credit of the block to its proposer (`credit_le_flagCredit`). -/
noncomputable def flagCredit {fork : Fork} (s t : BeaconState preset fork) : Nat :=
  sSup {c | FlagPaid s t c}

/-- The credits that the flags of a block pay are bounded: by the growth at weight `2 ^ 64`. -/
theorem flagPaid_bddAbove {fork : Fork} (altair : .altair ≤ fork) (s t : BeaconState preset fork) :
    BddAbove {c | FlagPaid s t c} := by
  let base (i : Nat) : Nat := if i < s.validators.data.size then 2 ^ 64 else 0
  have reads : BlockCredits.Reads s base := by
    intro index total reward target _ active _ _
    -- An active validator is in the registry.
    have inside : index.toNat < s.validators.data.size := by
      by_contra outside
      simp [isActiveAt, Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at active
    simp only [base, inside, ↓reduceIte]
    exact Nat.le_of_lt reward.toNat_lt
  have support : ∀ i, s.validators.data.size ≤ i → base i = 0 := fun i outside => by
    simp [base, Nat.not_lt.mpr outside]
  refine ⟨recentFlagSum t altair base (2 ^ 64), fun c paid => ?_⟩
  have grown := paid altair base _ (Nat.le_refl _) reads support
  have : c ≤ c * BlockCredits.proposerDenominator := Nat.le_mul_of_pos_right _ (by decide)
  change c ≤ recentFlagSum t altair base (2 ^ 64)
  omega

/-- A block credit that the growth of the recent flag sum weighs is at most its `flagCredit`. -/
theorem credit_le_flagCredit {fork : Fork} {s t : BeaconState preset fork} {credit : Nat}
    (altair : .altair ≤ fork) (flagged : FlagPaid s t credit) : credit ≤ flagCredit s t :=
  le_csSup (flagPaid_bddAbove altair s t) flagged

/-- A sum of quotients is at most the quotient of the sum. -/
private theorem sum_div_le_div_sum {ι : Type} (S : Finset ι) (f : ι → Nat) (q : Nat) :
    ∑ x ∈ S, f x / q ≤ (∑ x ∈ S, f x) / q := by
  rcases Nat.eq_zero_or_pos q with rfl | positive
  · simp
  apply (Nat.le_div_iff_mul_le positive).mpr
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ => Nat.div_mul_le_self _ _

/-- From PQ, a block leaves at most one position whose cap it changes above the activation balance.

That position is the proposer. It is above by at most the block's flag credit and slashing share.

The share is the whistleblower reward of the validators the block slashes.

The other positions whose cap the block changes are within the activation balance. -/
theorem processBlock_capChanged_le {fork : Fork} (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork} (sets : AttestingSetsWellFormed s) (matched : BalancesMatch s)
    (ok : processBlock config checks engine s block = .ok t) :
    ∃ proposer : ValidatorIndex, ∀ v : ValidatorIndex, v.toNat < s.validators.data.size →
      StakeFall.capAt ⟨fork, t⟩ v.toNat ≠ StakeFall.capAt ⟨fork, s⟩ v.toNat →
      actualBalanceAt ⟨fork, t⟩ v.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat +
        if v = proposer then flagCredit s t +
          newlySlashedStake ⟨fork, s⟩ ⟨fork, t⟩ /
            (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
        else 0 := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨paid, conv, slashed, keys, sync, other, slash, deposit, proposer, credit, share,
    ledger, -, -, credited, undeposited, keysCount, -, -, newly, syncs, -, noShare, -,
    flagged, -, -, -⟩ := BlockCredits.block_balances sets matched ok
  have creditLe := credit_le_flagCredit altair flagged
  refine ⟨proposer, fun v inside changed => ?_⟩
  obtain ⟨w, found⟩ : ∃ w, s.validators.data[v.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  -- Off the converted validators the cap stays.
  have member : v ∈ conv := by
    by_contra notConv
    obtain ⟨later, foundT, -, same⟩ := ledger.kept v w notConv found
    exact changed (by
      simp only [StakeFall.capAt, found, foundT, Option.map_some, Option.getD_some, same])
  have bound := ledger.converted v member
  -- From PQ no validator has a sync seat, and no block credits a deposit.
  have syncZero : sync v = 0 := by
    have seat := (syncs altair).1 v
    have none : ¬ fork < .izar := fun izar => Nat.not_lt_of_le pq (Nat.lt_trans izar (by decide))
    simp only [syncSeats, none, ↓reduceDIte, Nat.zero_mul] at seat
    omega
  have depositZero : deposit v = 0 := by
    have empty : keys = ∅ := by
      simp only [electra, ↓reduceIte] at keysCount
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp keysCount)
    exact undeposited _ (by simp [empty])
  -- The validators the block slashes are unslashed before it and slashed after it.
  have whistle : ∑ x ∈ slashed, effectiveAt ⟨fork, t⟩ x.toNat /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤
      newlySlashedStake ⟨fork, s⟩ ⟨fork, t⟩ /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by
    refine (sum_div_le_div_sum _ _ _).trans (Nat.div_le_div_right ?_)
    change ∑ x ∈ slashed, balanceAt t x.toNat ≤ newlySlashedStake ⟨fork, s⟩ ⟨fork, t⟩
    unfold newlySlashedStake
    rw [← Finset.sum_image (g := UInt64.toNat) (f := fun i => balanceAt t i)
      (fun a _ b _ same => UInt64.toNat_inj.mp same)]
    refine Finset.sum_le_sum_of_subset fun i mem => ?_
    obtain ⟨x, inSlashed, rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨before, later, foundX, flag⟩ := newly x inSlashed
    have insideX := (Array.getElem?_eq_some_iff.mp foundX).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr insideX, ?_, ?_⟩
    · simp [slashedAt, foundX, flag]
    · cases old : s.validators.data[x.toNat]? with
      | none => simp [slashedAt, old]
      | some u => simp [slashedAt, old, before u old]
  have bounded := credited v
  have shareZero := noShare (Nat.le_trans (by decide) pq)
  simp only [Pi.add_apply] at bound
  by_cases atProposer : v = proposer
  · subst atProposer
    simp only [↓reduceIte] at bounded ⊢
    omega
  · simp only [atProposer, ↓reduceIte] at bounded ⊢
    omega

/-! ## The reward credit of a block -/

/-- Every position that a validator index names: the numbers below `2 ^ 64`.

A block's reward credits over it count each block's proposer, whatever the registry's size. -/
def allPositions : Finset Nat := Finset.range (2 ^ 64)

/-- A fold of recorded passes runs the passes themselves on the states it carries. -/
theorem recordFold_states {f : Fork} {α : Type} (source : BalanceSource)
    (limits : α → BeaconState preset f → Except TransitionError (Nat × Nat))
    (action : α → BeaconState preset f → Except TransitionError (BeaconState preset f)) :
    ∀ (items : List α) {pre post : BalanceReplay preset f},
      items.foldlM (fun pre x => recordBalance source (limits x) (action x) pre) pre = .ok post →
      items.foldlM (fun a x => action x a) pre.1 = .ok post.1
  | [], pre, post, ok => by
    cases ok
    rfl
  | x :: rest, pre, post, ok => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok ⊢
    obtain ⟨middle, first, tail⟩ := ok
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at first
    obtain ⟨_, -, after, acted, rfl⟩ := first
    exact ⟨after, acted, recordFold_states source limits action rest tail⟩

/-- From Altair, recorded attestations raise a balance only at the proposer of the slot.

There the rise is at most what their events credit over `allPositions`.

The attestations keep the registry and the proposer that the state reads. -/
theorem attestations_rise_le {f : Fork} (altair : .altair ≤ f) (parent : Slot)
    (limits : Attestation preset f → BeaconState preset f → Except TransitionError (Nat × Nat)) :
    ∀ (atts : List (Attestation preset f)) {pre post : BalanceReplay preset f},
      atts.foldlM (fun pre att => recordBalance .rewards (limits att)
        (processAttestation config checks · parent att) pre) pre = .ok post →
      ∃ added, post.2 = pre.2 ++ added ∧ (∀ e ∈ added, e.source = .rewards) ∧
        post.1.validators = pre.1.validators ∧
        getBeaconProposerIndex post.1 = getBeaconProposerIndex pre.1 ∧
        ∀ v : ValidatorIndex, actualBalanceAt ⟨f, post.1⟩ v.toNat ≤
          actualBalanceAt ⟨f, pre.1⟩ v.toNat +
            if getBeaconProposerIndex pre.1 = .ok v then
              (added.map fun e => ∑ i ∈ allPositions, StakeFall.creditAt i e).sum
            else 0
  | [], pre, post, ok => by
    cases ok
    exact ⟨[], by simp, by simp, rfl, rfl, fun v => by split <;> simp⟩
  | att :: rest, pre, post, ok => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, tail⟩ := ok
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at first
    obtain ⟨⟨credit, debit⟩, -, after, acted, rfl⟩ := first
    obtain ⟨added, split, sources, validators, proposerSame, rises⟩ :=
      attestations_rise_le altair parent limits rest tail
    dsimp only at split validators proposerSame rises
    obtain ⟨p, c, read, ledger, -⟩ := BlockCredits.attestation_credit altair acted
    have kept := BlockCredits.kept_processAttestation acted
    refine ⟨⟨.rewards, ⟨f, pre.1⟩, ⟨f, after⟩, credit, debit⟩ :: added, by simpa using split,
      fun e member => ?_, ?_, ?_, fun v => ?_⟩
    · rcases List.mem_cons.mp member with rfl | member
      · rfl
      · exact sources e member
    · rw [validators]
      exact (processAttestation_registry acted).1
    · rw [proposerSame, kept.proposer]
    · have up := ledger.up v
      have later := rises v
      rw [kept.proposer] at later
      simp only [Pi.zero_apply, Nat.add_zero] at up
      by_cases here : v = p
      · subst here
        simp only [read, ↓reduceIte, List.map_cons, List.sum_cons] at later ⊢
        have single := Finset.single_le_sum
          (f := fun i => StakeFall.creditAt i
            (⟨.rewards, ⟨f, pre.1⟩, ⟨f, after⟩, credit, debit⟩ : BalanceEvent preset))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr v.toNat_lt)
        have rise : actualBalanceAt ⟨f, after⟩ v.toNat ≤ actualBalanceAt ⟨f, pre.1⟩ v.toNat +
            StakeFall.creditAt v.toNat
              (⟨.rewards, ⟨f, pre.1⟩, ⟨f, after⟩, credit, debit⟩ : BalanceEvent preset) := by
          simp only [StakeFall.creditAt]
          omega
        simp only [allPositions] at single later ⊢
        omega
      · have notRead : getBeaconProposerIndex pre.1 ≠ .ok v := by
          rw [read]
          exact fun same => here (Except.ok.inj same).symm
        simp only [notRead, ↓reduceIte, Nat.add_zero, here] at later up ⊢
        omega

/-- **From PQ, a block leaves at most its proposer above the activation balance after a switch.**

It is above by at most the block's reward credits and its whistleblower share.

This is `processBlock_capChanged_le` with the block's reward events in place of its `flagCredit`. -/
theorem processBlock_capChanged_le_rewards {fork : Fork} (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork} {events : List (BalanceEvent preset)}
    (replayed : gloasBlockBalanceReplay (config := config) (checks := checks)
      (Nat.le_trans (by decide) pq) engine s block = .ok (t, events)) :
    ∃ proposer : ValidatorIndex, ∀ v : ValidatorIndex, v.toNat < s.validators.data.size →
      StakeFall.capAt ⟨fork, t⟩ v.toNat ≠ StakeFall.capAt ⟨fork, s⟩ v.toNat →
      actualBalanceAt ⟨fork, t⟩ v.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat +
        if v = proposer then
          ((events.filter fun e => decide (e.source = .rewards)).map
              fun e => ∑ i ∈ allPositions, StakeFall.creditAt i e).sum +
            newlySlashedStake ⟨fork, s⟩ ⟨fork, t⟩ /
              (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
        else 0 := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) pq
  have ok := replayed
  simp only [gloasBlockBalanceReplay, bind_ok_iff] at ok
  obtain ⟨paid, paidOk, headed, headedOk, executed, executedOk, randao, randaoOk, voted,
    votedOk, proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, rest⟩ := ok
  -- From PQ the block ends with its attestations.
  have notEarly : ¬ fork < .izar := fun izar => Nat.not_lt_of_le pq (Nat.lt_trans izar (by decide))
  simp only [notEarly, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  -- The steps before the operations.
  have parent := parentBalanceReplay_parent paidOk
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at headedOk randaoOk
  obtain ⟨headedState, headerOk, rfl⟩ := headedOk
  obtain ⟨randaoState, revealOk, rfl⟩ := randaoOk
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at executedOk
  obtain ⟨⟨wCredit, wDebit⟩, -, executedState, executionOk, rfl⟩ := executedOk
  have notHeze : ¬ fork < .hegota := Nat.not_lt_of_le (Nat.le_trans (by decide) pq)
  simp only [notHeze, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at votedOk
  subst votedOk
  have started : OperationsInput config checks engine s block randaoState :=
    ⟨paid.1, headedState, executedState, randaoState,
      by simp only [gloas, ↓reduceDIte]; exact parent, headerOk,
      by simp only [bellatrix, ↓reduceDIte]; exact executionOk, revealOk,
      by simp only [notHeze, ↓reduceDIte, pure, Except.pure]⟩
  -- The ledger up to the attestations, and the attestations' own events.
  obtain ⟨_, conv, slashed, other, _, prop, ledger, credited, read, newly, -⟩ :=
    BlockCredits.ledger_beforeAttestations started
      (recordFold_states .slashings _ (fun sl a => processProposerSlashing config checks a sl) _
        proposedOk)
      (recordFold_states .slashings _ (fun sl a => processAttesterSlashing config checks a sl) _
        attestedOk)
  obtain ⟨added, split, sources, validators, -, rises⟩ :=
    attestations_rise_le altair _ _ _ rewardedOk
  dsimp only at split validators rises
  -- No event before the attestations is a reward.
  obtain ⟨-, addedP, splitP, sourcesP⟩ := recordFold_rel .slashings _ _ (fun _ _ => True)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial) _ proposedOk
  obtain ⟨-, addedA, splitA, sourcesA⟩ := recordFold_rel .slashings _ _ (fun _ _ => True)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial) _ attestedOk
  have quiet : ∀ e ∈ attested.2, e.source ≠ .rewards := by
    intro e member
    rw [splitA, splitP] at member
    simp only [List.mem_append] at member
    rcases member with ((parentEv | withdrawal) | slashing) | slashing
    · rcases parentBalanceReplay_sources paidOk e parentEv with none | excess
      · cases none
      · rw [excess]; decide
    · simp only [List.mem_singleton] at withdrawal
      subst withdrawal
      simp
    · rw [sourcesP e slashing]; decide
    · rw [sourcesA e slashing]; decide
  have rewardsEq : events.filter (fun e => decide (e.source = .rewards)) = added := by
    rw [split, List.filter_append,
      List.filter_eq_nil_iff.mpr fun e member => by simpa using quiet e member, List.nil_append,
      List.filter_eq_self.mpr fun e member => by simpa using sources e member]
  rw [rewardsEq]
  -- One proposer for the slashings and the attestations.
  obtain ⟨proposer, readOnly, slashedRead⟩ : ∃ proposer : ValidatorIndex,
      (∀ q, getBeaconProposerIndex attested.1 = .ok q → q = proposer) ∧
        (slashed.Nonempty → prop = proposer) := by
    cases found : getBeaconProposerIndex attested.1 with
    | ok q =>
      refine ⟨q, fun q' same => (Except.ok.inj same).symm, fun nonempty => ?_⟩
      have := read nonempty
      rw [found] at this
      exact (Except.ok.inj this).symm
    | error _ => exact ⟨prop, ⟨fun q' same => by simp at same, fun _ => rfl⟩⟩
  refine ⟨proposer, fun v inside changed => ?_⟩
  -- The attestations keep the registry, so the cap of `v` changed before them.
  have capSame :
      StakeFall.capAt ⟨fork, t⟩ v.toNat = StakeFall.capAt ⟨fork, attested.1⟩ v.toNat := by
    simp only [StakeFall.capAt, validators]
  rw [capSame] at changed
  obtain ⟨w, found⟩ : ∃ w, s.validators.data[v.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  have member : v ∈ conv := by
    by_contra notConv
    obtain ⟨later, foundT, -, same⟩ := ledger.kept v w notConv found
    exact changed (by
      simp only [StakeFall.capAt, found, foundT, Option.map_some, Option.getD_some, same])
  -- From PQ a switch to compounding runs only in the parent's payload, before the slashings.
  --
  -- It leaves the position at most at the activation balance, plus what the slashings credit.
  have bound := ledger.converted v member
  simp only [Pi.zero_apply, Nat.add_zero] at bound
  -- The attestations then credit only the proposer, by what their reward events credit.
  have rise := rises v
  -- The validators the slashings slash are unslashed at the block's start and slashed at its end.
  have whistle : ∑ x ∈ slashed, effectiveAt ⟨fork, attested.1⟩ x.toNat /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤
      newlySlashedStake ⟨fork, s⟩ ⟨fork, t⟩ /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by
    refine (sum_div_le_div_sum _ _ _).trans (Nat.div_le_div_right ?_)
    change ∑ x ∈ slashed, balanceAt attested.1 x.toNat ≤ newlySlashedStake ⟨fork, s⟩ ⟨fork, t⟩
    unfold newlySlashedStake
    simp only [balanceAt, ← validators]
    change ∑ x ∈ slashed, balanceAt t x.toNat ≤ _
    rw [← Finset.sum_image (g := UInt64.toNat) (f := fun i => balanceAt t i)
      (fun a _ b _ same => UInt64.toNat_inj.mp same)]
    refine Finset.sum_le_sum_of_subset fun i mem => ?_
    obtain ⟨x, inSlashed, rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨before, later, foundX, flag⟩ := newly x inSlashed
    rw [← validators] at foundX
    have insideX := (Array.getElem?_eq_some_iff.mp foundX).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr insideX, ?_, ?_⟩
    · simp [slashedAt, foundX, flag]
    · cases old : s.validators.data[x.toNat]? with
      | none => simp [slashedAt, old]
      | some u => simp [slashedAt, old, before u old]
  have bounded := credited v
  by_cases atProposer : v = proposer
  · subst atProposer
    simp only [↓reduceIte]
    have creditLe : (if v = prop then ∑ x ∈ slashed, effectiveAt ⟨fork, attested.1⟩ x.toNat /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0) ≤
        newlySlashedStake ⟨fork, s⟩ ⟨fork, t⟩ /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by
      split
      · exact whistle
      · exact Nat.zero_le _
    have riseLe : (if getBeaconProposerIndex attested.1 = .ok v then
        (added.map fun e => ∑ i ∈ allPositions, StakeFall.creditAt i e).sum else 0) ≤
        (added.map fun e => ∑ i ∈ allPositions, StakeFall.creditAt i e).sum := by
      split
      · exact le_rfl
      · exact Nat.zero_le _
    omega
  · simp only [atProposer, ↓reduceIte]
    have notRead : getBeaconProposerIndex attested.1 ≠ .ok v :=
      fun same => atProposer (readOnly v same)
    simp only [notRead, ↓reduceIte, Nat.add_zero] at rise
    have otherZero : other v = 0 := by
      by_cases atProp : v = prop
      · rcases slashed.eq_empty_or_nonempty with empty | nonempty
        · rw [ite_eq_left atProp, empty, Finset.sum_empty] at bounded
          omega
        · exact absurd (atProp.trans (slashedRead nonempty)) atProposer
      · simp only [atProp, ↓reduceIte] at bounded
        omega
    omega

/-- The flag credit of one step: `flagCredit` for a block, nothing for a slot. -/
noncomputable def stepFlagCredit (config : Config) {m n : ForkedBeaconState preset} :
    Step config checks m n → Nat
  | .slot _ => 0
  | .block (before := b) (after := a) .. => flagCredit b a

/-- The whistleblower part of a step's block credit: nothing for a slot. -/
noncomputable def stepWhistleblower {m n : ForkedBeaconState preset} :
    Step config checks m n → Nat
  | .slot _ => 0
  | .block (fork := f) (before := b) (after := a) .. =>
    newlySlashedStake (⟨f, b⟩ : ForkedBeaconState preset) ⟨f, a⟩ /
      (parameters preset f).WHISTLEBLOWER_REWARD_QUOTIENT.toNat

/-- The block credit of one step: its reward credits and its whistleblower part.

The reward credits are what the block's reward events credit over `allPositions`.

From PQ they are the proposer rewards of its attestations, which pay only its proposer. -/
noncomputable def stepBlockCredit (config : Config) {m n : ForkedBeaconState preset}
    (step : Step config checks m n) : Nat :=
  Step.blockRewardCredits allPositions step + stepWhistleblower step

/-- The block credits of a run: `stepBlockCredit` summed over its steps. -/
noncomputable def blockCredits (config : Config) {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | _, .snoc pre step => blockCredits config pre + stepBlockCredit config step

/-- The flag credits of a run's blocks, each the growth of the flags that block sets. -/
noncomputable def blockFlagCredits (config : Config) {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | _, .snoc pre step => blockFlagCredits config pre + stepFlagCredit config step

/-- The whistleblower rewards of a run's blocks, each over the validators that block slashes. -/
noncomputable def blockWhistleblower {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | _, .snoc pre step => blockWhistleblower pre + stepWhistleblower step

/-- A run's block credits are its blocks' reward credits and their whistleblower rewards. -/
theorem blockCredits_eq {x : ForkedBeaconState preset} :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
      blockCredits config tail = Run.blockRewardCredits allPositions tail + blockWhistleblower tail
  | _, .nil => rfl
  | _, .snoc pre step => by
    have stepped : Run.blockRewardCredits allPositions (pre.snoc step) =
        Run.blockRewardCredits allPositions pre + Step.blockRewardCredits allPositions step := rfl
    simp only [blockCredits, blockWhistleblower, stepBlockCredit, blockCredits_eq pre, stepped]
    omega

/-- The positions newly slashed over two pieces of a run are newly slashed over the whole.

They are disjoint, since the first piece's are slashed at its end and the second's are not. -/
theorem newlySlashed_card_add {x z w : ForkedBeaconState preset}
    (xz : SlashedPersistence x.state z.state) (zw : SlashedPersistence z.state w.state) :
    (newlySlashed x z).card + (newlySlashed z w).card ≤ (newlySlashed x w).card := by
  -- A position slashed at a state is in its registry.
  have present : ∀ (s : ForkedBeaconState preset) i,
      (s.state.validators.data[i]?.map (·.slashed)).getD false = true →
        i < s.state.validators.data.size := fun s i flag => by
    by_contra outside
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at flag
    simp at flag
  have disjoint : Disjoint (newlySlashed x z) (newlySlashed z w) := by
    refine Finset.disjoint_left.mpr fun i first second => ?_
    simp only [newlySlashed, Finset.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at first second
    rw [first.2.2] at second
    exact Bool.noConfusion second.2.1
  rw [← Finset.card_union_of_disjoint disjoint]
  refine Finset.card_le_card fun i member => ?_
  simp only [newlySlashed, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
    Bool.not_eq_true'] at member ⊢
  rcases member with ⟨-, atX, atZ⟩ | ⟨inside, atZ, atW⟩
  · have atW := zw.flag i atZ
    exact ⟨present w i atW, atX, atW⟩
  · refine ⟨inside, ?_, atW⟩
    cases atX : (x.state.validators.data[i]?.map (·.slashed)).getD false with
    | false => rfl
    | true => rw [xz.flag i atX] at atZ; exact Bool.noConfusion atZ

/-- With effective balances at most the cap at `n`, its newly slashed stake is a cap each. -/
theorem newlySlashedStake_le {m n : ForkedBeaconState preset}
    (capped : ∀ v ∈ n.state.validators.data,
      v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) :
    newlySlashedStake m n ≤
      (newlySlashed m n).card * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
  have same : ((Finset.range n.state.validators.data.size).filter fun i =>
      slashedAt n i = true ∧ slashedAt m i = false) = newlySlashed m n := by
    unfold newlySlashed
    refine Finset.filter_congr fun i _ => ?_
    simp only [slashedAt, Bool.and_eq_true, Bool.not_eq_true']
    exact And.comm
  unfold newlySlashedStake
  rw [same]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i member => ?_).trans (by rw [smul_eq_mul])
  have inside : i < n.state.validators.data.size := by
    simp only [newlySlashed, Finset.mem_filter, Finset.mem_range] at member
    exact member.1
  simp only [balanceAt, Array.getElem?_eq_getElem inside, Option.map_some, Option.getD_some]
  exact capped _ (Array.getElem_mem inside)

/-- **From PQ, a tail's whistleblower shares, times the quotient, are a cap per newly slashed.**

The positions are those unslashed at `x` and slashed at `y` (task 459's `newlySlashed`).

Each is newly slashed by one step at most, and its effective balance is at most the cap. -/
theorem blockWhistleblower_mul_le {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) {y : ForkedBeaconState preset} (tail : Run config checks x y) :
    blockWhistleblower tail * preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat ≤
      (newlySlashed x y).card * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
  induction tail with
  | nil =>
    simp only [blockWhistleblower, Nat.zero_mul]
    exact Nat.zero_le _
  | @snoc z w pre step ih =>
    have counts := newlySlashed_card_add pre.slashedPersistence
      (Run.nil.snoc step).slashedPersistence
    have share : stepWhistleblower step * preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat ≤
        (newlySlashed z w).card * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
      have pqW : .pq ≤ w.fork := Nat.le_trans pq (fork_le_of_chainSteps (pre.snoc step).chainSteps)
      have capped : ∀ v ∈ w.state.validators.data,
          v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
        intro v member
        have le := (history.append (pre.snoc step)).effectiveBalance_capped genesis caps v member
        rw [capMaxAt_of_pq pqW] at le
        exact UInt64.le_iff_toNat_le.mp le
      cases step with
      | slot => simp only [stepWhistleblower, Nat.zero_mul]; exact Nat.zero_le _
      | @block f s t =>
        have quotient : (parameters preset f).WHISTLEBLOWER_REWARD_QUOTIENT =
            preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA := by
          have electra : Fork.pectra ≤ f := Nat.le_trans (by decide) pqW
          simp [parameters, electra]
        simp only [stepWhistleblower, quotient]
        exact (Nat.div_mul_le_self _ _).trans (newlySlashedStake_le capped)
    simp only [blockWhistleblower, Nat.add_mul]
    calc _ ≤ (newlySlashed x z).card * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
          (newlySlashed z w).card * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat :=
          Nat.add_le_add ih share
      _ = ((newlySlashed x z).card + (newlySlashed z w).card) *
          preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := (Nat.add_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ counts

/-- **From PQ, a tail's whistleblower shares are at most a cap's reward per newly slashed.**

It is `blockWhistleblower_mul_le` divided by `WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA`.

It gives the `whistle` input of `blockCreditWithin_of_window` from a count of newly slashed. -/
theorem blockWhistleblower_le {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) {y : ForkedBeaconState preset} (tail : Run config checks x y) :
    blockWhistleblower tail ≤ (newlySlashed x y).card * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat /
      preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat := by
  have main := blockWhistleblower_mul_le genesis history pq caps tail
  rcases Nat.eq_zero_or_pos preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat with zero | positive
  · cases tail with
    | nil => exact Nat.zero_le _
    | snoc pre step =>
      -- A zero quotient makes each share zero.
      have none : ∀ {y : ForkedBeaconState preset} (run : Run config checks x y),
          blockWhistleblower run = 0 := by
        intro y run
        induction run with
        | nil => rfl
        | @snoc z w pre step ih =>
          have pqW : .pq ≤ w.fork :=
            Nat.le_trans pq (fork_le_of_chainSteps (pre.snoc step).chainSteps)
          simp only [blockWhistleblower, ih, Nat.zero_add]
          cases step with
          | slot => rfl
          | @block f s t =>
            have electra : Fork.pectra ≤ f := Nat.le_trans (by decide) pqW
            simp [stepWhistleblower, parameters, electra, zero]
      rw [none]
      exact Nat.zero_le _
  · exact (Nat.le_div_iff_mul_le positive).mpr main

/-- A heavier weight weighs a list of flags at least as much. -/
private theorem flagSumOf_base_mono {fork : Fork} {low high : Nat → Nat}
    (le : ∀ j, low j ≤ high j) (count : Nat) (participation : EpochParticipation preset fork) :
    flagSumOf low count participation ≤ flagSumOf high count participation := by
  unfold flagSumOf
  refine List.sum_le_sum fun j _ => ?_
  rw [BlockCredits.flagTerm, BlockCredits.flagTerm]
  unfold flagValue
  refine List.sum_le_sum fun flag _ => ?_
  split
  · exact Nat.mul_le_mul_right _ (le j)
  · exact Nat.le_refl _

/-- A list of at most `n` flags weighs the same at a weight cut to zero from `n` on. -/
private theorem flagSumOf_cut {fork : Fork} (base : Nat → Nat) (count n : Nat)
    (participation : EpochParticipation preset fork) (sized : participation.data.size ≤ n) :
    flagSumOf (fun j => if j < n then base j else 0) count participation =
      flagSumOf base count participation := by
  unfold flagSumOf
  congr 1
  refine List.map_congr_left fun j _ => ?_
  by_cases inside : j < n
  · simp only [inside, ↓reduceIte]
  · rw [Array.getElem?_eq_none (by omega)]
    rfl

/-- **From PQ, a block's flags pay its flag credit at any weight that `s` reads.**

`flagCredit` is the largest credit its flags pay at the weights zero off `s`'s registry.

`s` has one flag entry per validator, so past its registry the weight reads nothing at `s`.

When no credit is paid, the credit is zero, and the flags still grow (`block_rewards_le_flags`). -/
theorem flagCredit_paid {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
    {signed : SignedBeaconBlock preset f}
    (ok : applySignedBlock config checks engine s signed true = .ok t) (pq : .pq ≤ f)
    (base : Nat → Nat) {count : Nat} (big : 2 ^ 64 ≤ count) (reads : BlockCredits.Reads s base)
    (members : BlockCredits.MembersActive s) (sized : ParticipationMatches s)
    {due : upgradeDue config ⟨f, s⟩ = false} :
    stepFlagCredit config (Step.block engine signed due ok) * 448 +
        recentFlagSum s (Nat.le_trans (by decide) pq) base count ≤
      recentFlagSum t (Nat.le_trans (by decide) pq) base count := by
  have altair : .altair ≤ f := Nat.le_trans (by decide) pq
  change flagCredit s t * BlockCredits.proposerDenominator + recentFlagSum s altair base count ≤
    recentFlagSum t altair base count
  by_cases paidSome : {c | FlagPaid s t c}.Nonempty
  · have paid : FlagPaid s t (flagCredit s t) :=
      Nat.sSup_mem paidSome (flagPaid_bddAbove altair s t)
    set n := s.validators.data.size
    let cut (j : Nat) : Nat := if j < n then base j else 0
    have readsCut : BlockCredits.Reads s cut := by
      intro index total reward target recent active found rewardOk
      -- An active validator is in the registry.
      have inside : index.toNat < n := by
        by_contra outside
        simp [isActiveAt, Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at active
      simp only [cut, inside, ↓reduceIte]
      exact reads index total reward target recent active found rewardOk
    have support : ∀ i, n ≤ i → cut i = 0 := fun i outside => by
      simp [cut, Nat.not_lt.mpr outside]
    have grown := paid altair cut count big readsCut support
    have atS : recentFlagSum s altair cut count = recentFlagSum s altair base count := by
      unfold recentFlagSum
      rw [flagSumOf_cut base count n _ (sized altair).1.le,
        flagSumOf_cut base count n _ (sized altair).2.le]
    have atT : recentFlagSum t altair cut count ≤ recentFlagSum t altair base count := by
      have le : ∀ j, cut j ≤ base j := fun j => by
        simp only [cut]
        split <;> omega
      unfold recentFlagSum
      exact Nat.add_le_add (flagSumOf_base_mono le count _) (flagSumOf_base_mono le count _)
    omega
  · have empty : {c | FlagPaid s t c} = ∅ := Set.not_nonempty_iff_eq_empty.mp paidSome
    have zero : flagCredit s t = 0 := by
      simp only [flagCredit, empty, csSup_empty, Nat.bot_eq_zero]
    rw [zero, Nat.zero_mul, Nat.zero_add]
    have gloas : .glamsterdam ≤ f := Nat.le_trans (by decide) pq
    obtain ⟨events, replayed⟩ := (Step.block engine signed due ok).balanceEvents_ok_any_fork
    have replay := Step.balanceEvents_block_gloas gloas replayed
    have grows := block_rewards_le_flags pq gloas engine signed.message replay ∅
      (fun _ none => absurd none (Finset.notMem_empty _)) base big reads members sized
    dsimp only at grows
    omega

/-- A run's block flag credits are `stepFlagCredit` summed by `Run.stepSum`. -/
theorem blockFlagCredits_eq_stepSum {x : ForkedBeaconState preset} :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
      blockFlagCredits config tail =
        Run.stepSum (fun _ _ step => stepFlagCredit config step) tail
  | _, .nil => rfl
  | _, .snoc pre step => by
    simp only [blockFlagCredits, Run.stepSum, blockFlagCredits_eq_stepSum pre]

/-- `stepFlagCredit` is paid by a block's flags at every weight: task 459's `StepFlagPaid`. -/
theorem stepFlagCredit_flagPaid :
    StepFlagPaid (preset := preset) (config := config) (checks := checks)
      fun _ _ step => stepFlagCredit config step := by
  intro base count big f s t engine signed due ok pqF reads members sized
  exact flagCredit_paid ok pqF base big reads members sized

/-- **From PQ, the flag credits of a tail from `x` by epoch `x + 2`, priced a priori.**

It is task 459's `Run.stepSum_le_window_orbit` for `stepFlagCredit`, over at most two epochs.

`N` bounds the registry at the tail's end, and `Orb` holds the orbits of the window's epochs.

`Orb` and that coverage are inputs: the lemma does not prove `Orb.card ≤ 4 · ORBIT_SIZE`.

At each state from `x` the base-reward total is at least `T > 0`.

There the sets of the previous and current epochs have at most `U` candidates a seat. -/
theorem flagCreditsWithin_of_orbit {g : ForkedBeaconState preset} {x : BeaconState preset .pq}
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, x⟩)
    (caps : CapOrder preset)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {T U N : Nat} (positive : 0 < T) (Orb : Finset Nat)
    (sized : ∀ {t : BeaconState preset .pq}, Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩ →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 → t.validators.data.size ≤ N)
    (floor : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      ∀ (late : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state late epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (orbit : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (late : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state late epoch = .ok set →
        ∀ index : ValidatorIndex, set.orbit.data.contains index = true → index.toNat ∈ Orb)
    {t : BeaconState preset .pq} (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩)
    (within : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2) :
    blockFlagCredits config tail ≤ 4 * ((N * capRewardAt preset T +
      Orb.card * ((max U 1 - 1) * capRewardAt preset T)) * flagWeightTotal Fork.pq) / 448 := by
  have main := Run.stepSum_le_window_orbit genesis history tail (Nat.le_refl _) caps lookahead _
    (fun _ => rfl) stepFlagCredit_flagPaid positive (sized tail within)
    (fun pre _ _ => floor pre) (fun pre _ _ => uplift pre) Orb
    (fun pre rest _ => orbit pre (Nat.le_trans
      (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)) within))
  rw [← blockFlagCredits_eq_stepSum] at main
  have epochs : epochAt (⟨.pq, t⟩ : ForkedBeaconState preset) -
      epochAt (⟨.pq, x⟩ : ForkedBeaconState preset) ≤ 2 := by
    simp only [epochAt]
    omega
  refine (Nat.le_div_iff_mul_le (by decide)).mpr (main.trans (Nat.mul_le_mul_right _ ?_))
  omega

/-- From PQ, a step leaves at most one position whose cap it changes above the activation balance.

That position is the proposer of a block step, above by at most the step's block credit.

A slot changes no cap of a registered position. -/
theorem cap_step_proposer {g m n : ForkedBeaconState preset}
    (_genesis : Genesis (config := config) (checks := checks) g)
    (_history : Run config checks g m) (step : Step config checks m n) (pq : .pq ≤ m.fork)
    (_lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    ∃ proposer : ValidatorIndex, ∀ v : ValidatorIndex, v.toNat < m.state.validators.data.size →
      StakeFall.capAt n v.toNat ≠ StakeFall.capAt m v.toNat →
      actualBalanceAt n v.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat +
        (if v = proposer then stepBlockCredit config step else 0) := by
  cases step with
  | slot ok => exact ⟨0, fun v inside changed => absurd (capAt_of_slot ok pq inside) changed⟩
  | block engine signed due ok =>
    -- The block's replay holds its reward events, which `stepBlockCredit` counts.
    obtain ⟨events, replayed⟩ := (Step.block engine signed due ok).balanceEvents_ok_any_fork
    have replay := Step.balanceEvents_block_gloas (Nat.le_trans (by decide) pq) replayed
    obtain ⟨proposer, bound⟩ := processBlock_capChanged_le_rewards pq replay
    have credit : Step.blockRewardCredits allPositions (Step.block engine signed due ok) =
        ((events.filter fun e => decide (e.source = .rewards)).map
          fun e => ∑ i ∈ allPositions, StakeFall.creditAt i e).sum := by
      simp only [Step.blockRewardCredits, replayed, Except.toOption, Option.getD_some]
    refine ⟨proposer, fun v inside changed => ?_⟩
    simp only [stepBlockCredit, stepWhistleblower, credit]
    exact bound v inside changed

/-- The largest balance above the activation balance that a step of a run leaves at position `i`.

Only a step that changes the cap of `i` counts. From Electra that is a switch to compounding.

`queueExcessActiveBalance` queues the balance above `MIN_ACTIVATION_BALANCE` as a pending deposit.

So only the credits of the same step leave a balance above it. -/
def conversionExcess (i : Nat) {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | y, .snoc (middle := m) pre _ =>
    max (conversionExcess i pre)
      (if StakeFall.capAt y i = StakeFall.capAt m i then 0
        else actualBalanceAt y i - preset.MIN_ACTIVATION_BALANCE.toNat)

/-- The conversion excess of two runs in sequence is the larger of theirs. -/
theorem conversionExcess_append (i : Nat) {x m : ForkedBeaconState preset}
    (first : Run config checks x m) :
    ∀ {y : ForkedBeaconState preset} (second : Run config checks m y),
      conversionExcess i (first.append second) =
        max (conversionExcess i first) (conversionExcess i second)
  | _, .nil => by simp [Run.append, conversionExcess]
  | _, .snoc pre step => by
    simp only [Run.append, conversionExcess, conversionExcess_append i first pre]
    omega

/-- From PQ, the conversion excesses of first-state positions take one block credit per block.

That credit is the block's `stepBlockCredit`, whatever the number of positions in `S`.

A block keeps a positive excess only at its proposer (`cap_step_proposer`), and a slot at none.

So the count is the run's blocks, not the members of `S`. -/
theorem sum_conversionExcess_le {g x : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {S : Finset ValidatorIndex} (inside : ∀ v ∈ S, v.toNat < x.state.validators.data.size) :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
      ∑ v ∈ S, conversionExcess v.toNat tail ≤ blockCredits config tail
  | _, .nil => by simp [conversionExcess]
  | y, .snoc (middle := m) pre step => by
    have earlier := sum_conversionExcess_le genesis history pq lookahead inside pre
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨p, bound⟩ := cap_step_proposer genesis (history.append pre) step pqM lookahead
    -- The excess of the last step is within the step's block credit at `p`, and zero elsewhere.
    have stepSum : ∑ v ∈ S, (if StakeFall.capAt y v.toNat = StakeFall.capAt m v.toNat then 0
        else actualBalanceAt y v.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) ≤
        stepBlockCredit config step := by
      calc _ ≤ ∑ v ∈ S, (if v = p then stepBlockCredit config step else 0) :=
            Finset.sum_le_sum fun v member => by
              split
              · exact Nat.zero_le _
              · rename_i changed
                have one := bound v (Nat.lt_of_lt_of_le (inside v member)
                  (registryGrows_of_chainSteps pre.chainSteps)) changed
                omega
        _ ≤ stepBlockCredit config step := by
            rw [Finset.sum_ite_eq']
            split <;> omega
    have split : ∑ v ∈ S, conversionExcess v.toNat (pre.snoc step) ≤
        ∑ v ∈ S, conversionExcess v.toNat pre +
          ∑ v ∈ S, (if StakeFall.capAt y v.toNat = StakeFall.capAt m v.toNat then 0
            else actualBalanceAt y v.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      simp only [conversionExcess]
      omega
    show _ ≤ blockCredits config pre + stepBlockCredit config step
    omega

/-- From PQ, once the cap of `i` has changed, its balance is within the activation balance.

It is above it by at most the conversion excess and the credits of the replay. -/
theorem actualBalanceAt_le_of_converted {g R : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (pq : .pq ≤ R.fork) {high : Nat} (i : Nat) :
    ∀ {y : ForkedBeaconState preset} (seg : Run config checks R y),
      (getCurrentEpoch y.state).toNat ≤ high + 1 →
      ∀ {events : List (BalanceEvent preset)}, seg.balanceEvents high = .ok events →
      StakeFall.capAt y i ≠ StakeFall.capAt R i →
      actualBalanceAt y i ≤ preset.MIN_ACTIVATION_BALANCE.toNat + conversionExcess i seg +
        StakeFall.credits i events
  | _, .nil, _, _, _, changed => absurd rfl changed
  | y, .snoc (middle := m) pre step, cover, events, replayed, changed => by
    have epochMY := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨first, firstOk, -⟩ := history.balanceEvents_bounded pre genesis high
    obtain ⟨second, secondOk, -⟩ :=
      (history.append pre).balanceEvents_bounded (Run.nil.snoc step) genesis high
    have whole := Apriori.Internal.balanceEvents_append pre (Run.nil.snoc step) high firstOk
      secondOk
    have split : events = first ++ second := by
      have same : pre.append (Run.nil.snoc step) = pre.snoc step := rfl
      rw [same, replayed, Except.ok.injEq] at whole
      exact whole
    subst split
    rw [StakeFall.credits_append]
    have level := StakeFall.run_level (Run.nil.snoc step) pqM cover secondOk i
    simp only [conversionExcess]
    by_cases keptM : StakeFall.capAt m i = StakeFall.capAt R i
    · -- The last step changes the cap: its excess covers the balance.
      have stepChanged : ¬ StakeFall.capAt y i = StakeFall.capAt m i := by
        rw [keptM]
        exact changed
      simp only [stepChanged, ↓reduceIte]
      omega
    · have earlier := actualBalanceAt_le_of_converted genesis history pq i pre (by omega)
        firstOk keptM
      omega

/-- From PQ, a validator at its cap at `R` rises to `y` by its credits, a band and its excess.

Its cap rises only at a switch to compounding, which leaves it the activation balance at most.

That is its cap at `R`, so its effective balance at `R`, and the cap's rise does not enter. -/
theorem window_rise_converted {g R y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (seg : Run config checks R y) (pq : .pq ≤ R.fork)
    (caps : CapOrder preset) {i : Nat} (inside : i < R.state.validators.data.size)
    (atCap : StakeFall.capAt R i ≤ effectiveAt R i) (atY : Hysteresis y.state)
    {high : Nat} (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : seg.balanceEvents high = .ok events) :
    effectiveAt y i ≤ effectiveAt R i + StakeFall.credits i events + preset.downwardBand +
      conversionExcess i seg := by
  have capY := StakeFall.effectiveAt_le_capAt genesis (history.append seg) caps i
  have mono := StakeFall.capAt_mono seg caps i
  by_cases same : StakeFall.capAt y i = StakeFall.capAt R i
  · omega
  have converted := actualBalanceAt_le_of_converted genesis history pq i seg cover replayed same
  have matchedY := ((history.append seg).invariant genesis.invariant).balancesMatch
  have down := StakeFall.effectiveAt_le_of_hysteresis atY matchedY i
  -- The cap at `R` is the activation balance, since a cap rises only from it.
  have electraR : .pectra ≤ R.fork := Nat.le_trans (by decide) pq
  have electraY : .pectra ≤ y.fork := Nat.le_trans electraR (fork_le_of_chainSteps seg.chainSteps)
  have insideY := Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps seg.chainSteps)
  have order := caps.compounding
  rw [UInt64.le_iff_toNat_le] at order
  rcases capAt_cases electraR inside with capR | capR <;>
    rcases capAt_cases electraY insideY with capY' | capY' <;> omega

/-- Task 381's `window_rise_of_surplus` with the capped branch of `window_rise_converted`.

Below its cap the rise is at most its credits, the window term and the surplus `d`.

At its cap the rise is at most its credits, the window term and its conversion excess. -/
theorem window_rise_of_surplus_converted {g R y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (seg : Run config checks R y) (pq : .pq ≤ R.fork)
    (caps : CapOrder preset) {i d : Nat} (inside : i < R.state.validators.data.size)
    (atR : effectiveAt R i < StakeFall.capAt R i →
      actualBalanceAt R i ≤ effectiveAt R i + preset.upwardBand + d)
    (atY : Hysteresis y.state) {high : Nat} (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : seg.balanceEvents high = .ok events) :
    effectiveAt y i ≤ effectiveAt R i + StakeFall.credits i events + StakeFall.windowTerm preset +
      d + conversionExcess i seg := by
  unfold StakeFall.windowTerm
  by_cases below : effectiveAt R i < StakeFall.capAt R i
  · have ledger := StakeFall.run_level seg pq cover replayed i
    have matchedY := ((history.append seg).invariant genesis.invariant).balancesMatch
    have down := StakeFall.effectiveAt_le_of_hysteresis atY matchedY i
    have up := atR below
    omega
  · have capped := window_rise_converted genesis history seg pq caps inside
      (Nat.le_of_not_lt below) atY cover replayed
    omega

/-- Task 381's `position_rise` with the capped branch of `window_rise_converted`.

From PQ, a position rises from a state `m` of the tail to its end `u` by at most its charges.

They are its credits, the window term, its opening surplus at `x` and its conversion excess. -/
theorem position_rise_converted {g x m u : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x m) (rest : Run config checks m u)
    (pq : .pq ≤ x.fork) (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    {i : Nat} (insideM : i < m.state.validators.data.size)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events) :
    effectiveAt u i ≤ effectiveAt m i + StakeFall.credits i events + StakeFall.windowTerm preset +
      openingSurplusAt x i + conversionExcess i (pre.append rest) := by
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  by_cases laterU : getCurrentEpoch m.state < getCurrentEpoch u.state
  swap
  · -- In one epoch the effective balance stays.
    have same : getCurrentEpoch u.state = getCurrentEpoch m.state :=
      UInt64.le_antisymm (UInt64.not_lt.mp laterU) (currentEpoch_le_of_chainSteps rest.chainSteps)
    have kept : effectiveAt u i = effectiveAt m i := rest.effectiveKept_of_same_epoch same i insideM
    omega
  -- The tail enters the epoch of `u` at `Ru`, where the bands hold.
  obtain ⟨u', Ru, r1, okU, r2, splitR, enteredU, epochRu⟩ := rest.lastEpochEntry laterU
  have pqU' : .pq ≤ u'.fork := Nat.le_trans pqM (fork_le_of_chainSteps r1.chainSteps)
  have atY := StakeFall.hysteresis_of_pq_boundary okU pqU' bands enteredU
  have insideRu : i < Ru.state.validators.data.size :=
    Nat.lt_of_lt_of_le insideM (registryGrows_of_chainSteps (r1.snoc (.slot okU)).chainSteps)
  have keptU : effectiveAt u i = effectiveAt Ru i :=
    r2.effectiveKept_of_same_epoch epochRu.symm i insideRu
  have coverRu : (getCurrentEpoch Ru.state).toNat ≤ high + 1 := by rw [epochRu]; exact cover
  have capU := StakeFall.capAt_mono r2 caps i
  by_cases laterM : getCurrentEpoch x.state < getCurrentEpoch m.state
  · -- The epoch of `m` starts at `Rm` inside the tail, where the bands hold.
    obtain ⟨m', Rm, p1, okM, p2, splitP, enteredM, epochRm⟩ := pre.lastEpochEntry laterM
    have pqM' : .pq ≤ m'.fork := Nat.le_trans pq (fork_le_of_chainSteps p1.chainSteps)
    have pqRm : .pq ≤ Rm.fork :=
      Nat.le_trans pq (fork_le_of_chainSteps (p1.snoc (.slot okM)).chainSteps)
    have atR := StakeFall.hysteresis_of_pq_boundary okM pqM' bands enteredM
    have reachRm := history.append (p1.snoc (.slot okM))
    have matchedRm := (reachRm.invariant genesis.invariant).balancesMatch
    have insideRm : i < Rm.state.validators.data.size :=
      Nat.lt_of_lt_of_le insideM (size_le_of_same_epoch p2 pqRm epochRm.symm)
    have keptM : effectiveAt m i = effectiveAt Rm i :=
      p2.effectiveKept_of_same_epoch epochRm.symm i insideRm
    let seg := p2.append (r1.snoc (.slot okU))
    obtain ⟨inner, innerOk, -⟩ := reachRm.balanceEvents_bounded seg genesis high
    have rise := window_rise_of_surplus_converted genesis reachRm seg pqRm caps insideRm (d := 0)
      (fun below => by
        have := StakeFall.actualBalanceAt_le_of_hysteresis atR matchedRm below
        omega) atY coverRu innerOk
    have whole : (p1.snoc (.slot okM)).append (seg.append r2) = pre.append rest := by
      simp only [seg, ← Run.append_assoc]
      rw [Run.append_assoc (p1.snoc (.slot okM)) p2, splitP, splitR]
    have credits := credits_middle_le genesis history (p1.snoc (.slot okM)) seg r2
      (by rw [whole]; exact replayed) innerOk i
    have excess : conversionExcess i seg ≤ conversionExcess i (pre.append rest) := by
      have one := conversionExcess_append i (p1.snoc (.slot okM)) (seg.append r2)
      have two := conversionExcess_append i seg r2
      rw [whole] at one
      omega
    omega
  · -- `m` is in the epoch of `x`, so the rise starts at `x` with its surplus.
    have sameM : getCurrentEpoch m.state = getCurrentEpoch x.state :=
      UInt64.le_antisymm (UInt64.not_lt.mp laterM) (currentEpoch_le_of_chainSteps pre.chainSteps)
    have inside : i < x.state.validators.data.size :=
      Nat.lt_of_lt_of_le insideM (size_le_of_same_epoch pre pq sameM)
    have keptM : effectiveAt m i = effectiveAt x i := pre.effectiveKept_of_same_epoch sameM i inside
    let seg := pre.append (r1.snoc (.slot okU))
    obtain ⟨inner, innerOk, -⟩ := history.balanceEvents_bounded seg genesis high
    have rise := window_rise_of_surplus_converted genesis history seg pq caps inside
      (d := openingSurplusAt x i) (fun below => by
        unfold openingSurplusAt
        split
        · omega
        · contradiction) atY coverRu innerOk
    have whole : (Run.nil : Run config checks x x).append (seg.append r2) = pre.append rest := by
      rw [Run.nil_append]
      simp only [seg, ← Run.append_assoc]
      rw [splitR]
    have credits := credits_middle_le genesis history .nil seg r2
      (by rw [whole]; exact replayed) innerOk i
    have excess : conversionExcess i seg ≤ conversionExcess i (pre.append rest) := by
      have one := conversionExcess_append i (Run.nil : Run config checks x x) (seg.append r2)
      have two := conversionExcess_append i seg r2
      rw [whole] at one
      omega
    omega

/-! ## The rise of each subset of a core -/

/-- The charges of the rise of the members `S` over a tail from `x`, per `position_rise_converted`.

Each member pays its credits, the window term, its opening surplus at `x` and its conversion excess.
-/
noncomputable def subsetRiseCharges {x t : BeaconState preset .pq}
    (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩) (events : List (BalanceEvent preset))
    (S : Finset ValidatorIndex) : Nat :=
  ∑ v ∈ S, (StakeFall.credits v.toNat events + StakeFall.windowTerm preset +
    DirectSafety.openingSurplusAt ⟨.pq, x⟩ v.toNat + conversionExcess v.toNat tail)

/-- From PQ, each subset `S` of the core of `t` rises from `s` by at most its charges from `x`.

`s` is on a run from `x`, and `t` is within two epochs of `s` on a run from `s`.

The events are the replay of the run from `x` to `t`.

This is the shape of `subsetRises`; `S` the whole core gives the net `rises`. -/
theorem subsetRise_le_charges {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) {x s t : BeaconState preset .pq}
    (history : Run config checks g ⟨.pq, x⟩) (pre : Run config checks ⟨.pq, x⟩ ⟨.pq, s⟩)
    (rest : Run config checks ⟨.pq, s⟩ ⟨.pq, t⟩) (caps : CapOrder preset)
    (bands : preset.IncrementWithinUpwardBand)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (sets : AttestingSetsWellFormed t)
    (early : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch s).toNat + 2)
    {high : Nat} (cover : (getCurrentEpoch t).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {S : Finset ValidatorIndex} (sub : S ⊆ attestingSet.core.data.toList.toFinset) :
    stake (fun v => balanceAt t v.toNat) S ≤
      stake (fun v => balanceAt s v.toNat) S + subsetRiseCharges (pre.append rest) events S := by
  unfold stake subsetRiseCharges
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v member => ?_
  have inCore : v ∈ attestingSet.core.data := by simpa using sub member
  have inside := rest.core_lt_size seedLookahead sets early read inCore
  have one := position_rise_converted genesis history pre rest (Nat.le_refl _) caps bands
    inside cover replayed
  show effectiveAt ⟨.pq, t⟩ v.toNat ≤ effectiveAt ⟨.pq, s⟩ v.toNat + _
  omega

/-! ## The fall of the honest members of a core -/

/-- The penalties and partials of the middle of three runs are at most those of all three. -/
theorem charged_middle_le {g a b c d : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g a) (first : Run config checks a b)
    (middle : Run config checks b c) (last : Run config checks c d) {high : Nat}
    {events inner : List (BalanceEvent preset)}
    (replayed : (first.append (middle.append last)).balanceEvents high = .ok events)
    (innerOk : middle.balanceEvents high = .ok inner) (i : Nat) :
    StakeFall.penalties i inner ≤ StakeFall.penalties i events ∧
      StakeFall.partials i inner ≤ StakeFall.partials i events := by
  obtain ⟨one, oneOk, -⟩ := history.balanceEvents_bounded first genesis high
  obtain ⟨three, threeOk, -⟩ :=
    (history.append (first.append middle)).balanceEvents_bounded last genesis high
  have two := Apriori.Internal.balanceEvents_append middle last high innerOk threeOk
  have whole := Apriori.Internal.balanceEvents_append first (middle.append last) high oneOk two
  rw [replayed, Except.ok.injEq] at whole
  subst whole
  simp only [StakeFall.penalties, StakeFall.partials, List.map_append, List.sum_append]
  omega

/-- From PQ, a position falls from a state `s` of a tail from `x` to its end `t` by its charges.

They are its penalties and partials in the tail's replay, the window term and its deficit at `x`.

This is task 381's `position_fall`, started at a later state `s`.

At the first state of `t`'s epoch the position is present and cannot withdraw.

The registry there is within its limit. -/
theorem position_fall_between {g x s t : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x s) (rest : Run config checks s t)
    (pq : .pq ≤ x.fork) (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    {i : Nat} (insideS : i < s.state.validators.data.size)
    {high : Nat} (cover : (getCurrentEpoch t.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events)
    (entry : ∀ {R : ForkedBeaconState preset}, Run config checks x R → Run config checks R t →
      getCurrentEpoch R.state = getCurrentEpoch t.state →
      i < R.state.validators.data.size ∧ (∀ w, R.state.validators.data[i]? = some w →
        getCurrentEpoch R.state < w.withdrawableEpoch ∧
          (w.slashed = true → getCurrentEpoch R.state < w.exitEpoch)) ∧
        R.state.RegistryWithinLimit) :
    effectiveAt s i ≤ effectiveAt t i + StakeFall.penalties i events +
      StakeFall.partials i events + StakeFall.windowTerm preset + openingDeficitAt x i := by
  by_cases laterS : getCurrentEpoch x.state < getCurrentEpoch s.state
  · -- The epoch of `s` starts at `Rs` inside the tail, where the bands hold.
    obtain ⟨s', Rs, p1, okS, p2, splitP, enteredS, epochRs⟩ := pre.lastEpochEntry laterS
    have pqS' : .pq ≤ s'.fork := Nat.le_trans pq (fork_le_of_chainSteps p1.chainSteps)
    have pqRs : .pq ≤ Rs.fork :=
      Nat.le_trans pq (fork_le_of_chainSteps (p1.snoc (.slot okS)).chainSteps)
    have atR := StakeFall.hysteresis_of_pq_boundary okS pqS' bands enteredS
    have reachRs := history.append (p1.snoc (.slot okS))
    have matchedRs := (reachRs.invariant genesis.invariant).balancesMatch
    have insideRs : i < Rs.state.validators.data.size :=
      Nat.lt_of_lt_of_le insideS (size_le_of_same_epoch p2 pqRs epochRs.symm)
    have keptS : effectiveAt s i = effectiveAt Rs i :=
      p2.effectiveKept_of_same_epoch epochRs.symm i insideRs
    have down := StakeFall.effectiveAt_le_of_hysteresis atR matchedRs i
    obtain ⟨R, seg, post, inner, splitM, innerOk, fall⟩ := position_fall genesis reachRs
      (p2.append rest) pqRs caps bands (d := 0) (by omega) insideRs cover
      (fun first second same => entry ((p1.snoc (.slot okS)).append first) second same)
    have whole : (p1.snoc (.slot okS)).append (seg.append post) = pre.append rest := by
      rw [splitM, Run.append_assoc, splitP]
    obtain ⟨pen, par⟩ := charged_middle_le genesis history (p1.snoc (.slot okS)) seg post
      (by rw [whole]; exact replayed) innerOk i
    omega
  · -- `s` is in the epoch of `x`, so the fall starts at `x` with its deficit.
    have sameS : getCurrentEpoch s.state = getCurrentEpoch x.state :=
      UInt64.le_antisymm (UInt64.not_lt.mp laterS) (currentEpoch_le_of_chainSteps pre.chainSteps)
    have inside : i < x.state.validators.data.size :=
      Nat.lt_of_lt_of_le insideS (size_le_of_same_epoch pre pq sameS)
    have keptS : effectiveAt s i = effectiveAt x i := pre.effectiveKept_of_same_epoch sameS i inside
    obtain ⟨R, seg, post, inner, splitM, innerOk, fall⟩ := position_fall genesis history
      (pre.append rest) pq caps bands (d := openingDeficitAt x i)
      (by unfold openingDeficitAt; omega) inside cover entry
    have whole : (Run.nil : Run config checks x x).append (seg.append post) = pre.append rest := by
      rw [Run.nil_append, splitM]
    obtain ⟨pen, par⟩ := charged_middle_le genesis history .nil seg post
      (by rw [whole]; exact replayed) innerOk i
    omega

/-- From PQ, a member of the core of `t` meets the entry condition of `position_fall_between`.

At the first state `R` of `t`'s epoch it is present and active.

Exits are ordered, so it cannot withdraw there.

The registry at `R` fits the limit by `x`'s room. -/
theorem core_entry {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) {x t : BeaconState preset .pq}
    (history : Run config checks g ⟨.pq, x⟩)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (sets : AttestingSetsWellFormed t)
    {horizon : Epoch} (room : AnchorRegistryRoom preset x horizon)
    (inHorizon : (getCurrentEpoch t).toNat ≤ horizon.toNat)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {v : ValidatorIndex} (member : v ∈ attestingSet.core.data)
    {R : ForkedBeaconState preset} (first : Run config checks ⟨.pq, x⟩ R)
    (second : Run config checks R ⟨.pq, t⟩) (same : getCurrentEpoch R.state = getCurrentEpoch t) :
    v.toNat < R.state.validators.data.size ∧ (∀ w, R.state.validators.data[v.toNat]? = some w →
      getCurrentEpoch R.state < w.withdrawableEpoch ∧
        (w.slashed = true → getCurrentEpoch R.state < w.exitEpoch)) ∧
      R.state.RegistryWithinLimit := by
  have pqR : .pq ≤ R.fork := fork_le_of_chainSteps first.chainSteps
  have listed : v ∈ attestingSet.members := by
    unfold AttestingSet.members
    exact Base.mem_mergeSort.mpr (List.mem_append_left _ (by simpa using member))
  have insideT := sets.inRange (by decide) _ attestingSet read v listed
  obtain ⟨w, foundT⟩ : ∃ w, t.validators.data[v.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem insideT⟩
  have activeT : isActiveAt t (getCurrentEpoch t) v.toNat = true :=
    isActiveAt_eq_true_iff.mpr
      ⟨w, foundT, sets.active (by decide) _ attestingSet read v listed w foundT⟩
  have activeR := second.isActiveAt_of_late pqR seedLookahead (by rw [same]; omega) activeT
  rw [← same] at activeR
  obtain ⟨wR, foundR, isActive⟩ := isActiveAt_eq_true_iff.mp activeR
  have ordered := ((history.append first).invariant genesis.invariant).exitsOrdered wR
    (Array.mem_of_getElem? foundR)
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at isActive
  refine ⟨(Array.getElem?_eq_some_iff.mp foundR).1, fun w' found' => ?_, ?_⟩
  · rw [foundR, Option.some.injEq] at found'
    subst found'
    exact ⟨UInt64.lt_of_lt_of_le isActive.2 ordered, fun _ => isActive.2⟩
  · have forkLe : R.fork ≤ Fork.pq := by
      have atR := pqR
      revert atR
      cases R.fork <;> decide
    have size := (run_validators_size_le_of_gloas (x := ⟨.pq, x⟩)
      (show Fork.glamsterdam ≤ Fork.pq by decide) first forkLe).2
    have epochs : (getCurrentEpoch R.state).toNat ≤ horizon.toNat := by rw [same]; exact inHorizon
    have more : preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        ((getCurrentEpoch R.state).toNat - (getCurrentEpoch x).toNat) ≤
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * (horizon.toNat - (getCurrentEpoch x).toNat) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold AnchorRegistryRoom at room
    show R.state.validators.data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat
    simp only at size
    omega

/-- The charges of the fall of the members `S`, per `position_fall_between`.

Each member pays its penalties, its partials, the window term and its opening deficit at `x`. -/
noncomputable def subsetFallCharges (x : BeaconState preset .pq)
    (events : List (BalanceEvent preset)) (S : Finset ValidatorIndex) : Nat :=
  ∑ v ∈ S, (StakeFall.penalties v.toNat events + StakeFall.partials v.toNat events +
    StakeFall.windowTerm preset + openingDeficitAt ⟨.pq, x⟩ v.toNat)

/-- From PQ, each subset `S` of the core of `t` falls from `s` by at most its charges from `x`.

`s` is on a run from `x` and `t` on a run from `s`, by epoch `horizon`, with `x`'s registry room.

`S` as the honest members of the core gives the premise `falls` of `quorum_of_x`. -/
theorem subsetFall_le_charges {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) {x s t : BeaconState preset .pq}
    (history : Run config checks g ⟨.pq, x⟩) (pre : Run config checks ⟨.pq, x⟩ ⟨.pq, s⟩)
    (rest : Run config checks ⟨.pq, s⟩ ⟨.pq, t⟩) (caps : CapOrder preset)
    (bands : preset.IncrementWithinUpwardBand)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (sets : AttestingSetsWellFormed t)
    (early : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch s).toNat + 2)
    {horizon : Epoch} (room : AnchorRegistryRoom preset x horizon)
    (inHorizon : (getCurrentEpoch t).toNat ≤ horizon.toNat)
    {high : Nat} (cover : (getCurrentEpoch t).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {S : Finset ValidatorIndex} (sub : ∀ v ∈ S, v ∈ attestingSet.core.data) :
    stake (fun v => balanceAt s v.toNat) S ≤
      stake (fun v => balanceAt t v.toNat) S + subsetFallCharges x events S := by
  unfold stake subsetFallCharges
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v member => ?_
  have inside := rest.core_lt_size seedLookahead sets early read (sub v member)
  have one := position_fall_between genesis history pre rest (Nat.le_refl _) caps bands inside
    cover replayed fun first second same =>
      core_entry genesis history seedLookahead sets room inHorizon read (sub v member) first
        second same
  show effectiveAt ⟨.pq, s⟩ v.toNat ≤ effectiveAt ⟨.pq, t⟩ v.toNat + _
  omega

/-! ## The premises of the honest core quorum, from the window sums

The run-level sums of task 459 enter as named predicates, so its lemmas replace them unchanged.

Each takes a tail from `x` that ends by epoch `x + 2`, and its replay.

It bounds a sum over a set `S` of at most `K` members by a constant. -/

/-- Task 459's `Run.penalties_sum_le`, unslashed form: the penalties of `S` are at most `Pen`.

`S` has at most `K` members, all in the registry of `x`, none slashed at the tail's end. -/
def PenaltiesWithin (config : Config) (checks : SignatureChecks) (x : BeaconState preset .pq)
    (K Pen : Nat) : Prop :=
  ∀ {t : BeaconState preset .pq} (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩) {high : Nat}
    {events : List (BalanceEvent preset)}, tail.balanceEvents high = .ok events →
    (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
    ∀ S : Finset ValidatorIndex, S.card ≤ K → (∀ v ∈ S, v.toNat < x.validators.data.size) →
      (∀ v ∈ S, ∀ w, t.validators.data[v.toNat]? = some w → w.slashed = false) →
      ∑ v ∈ S, StakeFall.penalties v.toNat events ≤ Pen

/-- Task 459's `Run.partials_sum_le`: the partial withdrawals paid to `S` are at most `Par`. -/
def PartialsWithin (config : Config) (checks : SignatureChecks) (x : BeaconState preset .pq)
    (K Par : Nat) : Prop :=
  ∀ {t : BeaconState preset .pq} (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩) {high : Nat}
    {events : List (BalanceEvent preset)}, tail.balanceEvents high = .ok events →
    (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
    ∀ S : Finset ValidatorIndex, S.card ≤ K → ∑ v ∈ S, StakeFall.partials v.toNat events ≤ Par

/-- Task 459's `Run.credits_sum_le`: the credits of `S` are at most `Cred`. -/
def CreditsWithin (config : Config) (checks : SignatureChecks) (x : BeaconState preset .pq)
    (K Cred : Nat) : Prop :=
  ∀ {t : BeaconState preset .pq} (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩) {high : Nat}
    {events : List (BalanceEvent preset)}, tail.balanceEvents high = .ok events →
    (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
    ∀ S : Finset ValidatorIndex, S.card ≤ K → ∑ v ∈ S, StakeFall.credits v.toNat events ≤ Cred

/-- The block credits (`blockCredits`) of a tail from `x` by epoch `x + 2` are at most `B`.

By `blockCredits_eq` they are the blocks' reward credits and their whistleblower rewards.

On a run from genesis the reward credits are at most the flag credits.

`Run.blockRewardCredits_le_blockFlagCredits` compares them, reading `caps` and `lookahead`. -/
def BlockCreditWithin (config : Config) (checks : SignatureChecks) (x : BeaconState preset .pq)
    (B : Nat) : Prop :=
  ∀ {t : BeaconState preset .pq} (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩),
    (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 → blockCredits config tail ≤ B

/-- **From PQ, `PenaltiesWithin` on a run from genesis.**

It follows from task 459's `Run.penalties_sum_le_of_room`.

The window is at most two epochs, so its penalties are at most two epoch prices read at two.

The scores at `x` are at most `bound`, and the eligible weight of `K` positions is at most `E`.

The registry of `x` leaves room for the deposits up to `horizon`, two epochs or more past `x`.

At each state from `x` the base-reward total is at least `T > 0`.

There the previous set has at most `U ≥ 1` candidates a seat. -/
theorem penaltiesWithin_of_genesis {g : ForkedBeaconState preset} {x : BeaconState preset .pq}
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, x⟩)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {horizon : Epoch} (room : AnchorRegistryRoom preset x horizon)
    (inHorizon : (getCurrentEpoch x).toNat + 2 ≤ horizon.toNat)
    {K bound E O T U : Nat} (scored : ScoresAtMost bound ⟨.pq, x⟩) (positive : 0 < T)
    (weight : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      ∀ S : Finset ValidatorIndex, S.card ≤ K →
        ∑ v ∈ S, Apriori.Internal.eligibleWeight m.state v.toNat ≤ E)
    (orbitLe : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      ∀ S : Finset ValidatorIndex, S.card ≤ K → ∀ (late : .pq ≤ m.fork) set,
        getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
          orbitWeight m.state set (S.image UInt64.toNat) ≤ O)
    (floor : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      ∀ (late : .pq ≤ m.fork) set,
        getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
          set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    PenaltiesWithin config checks x K (2 * epochPenaltyPrice preset config E O T U bound 2) := by
  intro t tail high events replayed within S card inside unslashed
  have sum := Run.penalties_sum_le_of_room genesis history tail lookahead room
    (UInt64.le_iff_toNat_le.mpr (by omega)) replayed S inside (fun v member flagged => by
      unfold slashedFlagAt at flagged
      obtain ⟨w, found, isSlashed⟩ := Option.map_eq_some_iff.mp flagged
      rw [unslashed v member w found] at isSlashed
      cases isSlashed)
    scored positive (fun pre _ _ => weight pre S card) (fun pre _ _ => orbitLe pre S card)
    (fun pre _ _ => floor pre) (fun pre _ _ => uplift pre)
  have epochs : epochAt (⟨.pq, t⟩ : ForkedBeaconState preset) -
      epochAt (⟨.pq, x⟩ : ForkedBeaconState preset) ≤ 2 := by
    simp only [epochAt]
    omega
  exact sum.trans (Nat.mul_le_mul epochs (epochPenaltyPrice_monotone E O T U bound epochs))

/-- **From PQ, `PenaltiesWithin` with `E` from the caps and `O` from the orbit's size.**

On a run from genesis each eligible weight is at most the cap, so `E` is `K` caps.

The previous orbit has at most `ORBIT_SIZE` members, so `O` is `ORBIT_SIZE` caps.

That is task 459's `eligibleWeight_le_max`. -/
theorem penaltiesWithin_card {g : ForkedBeaconState preset} {x : BeaconState preset .pq}
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, x⟩)
    (caps : CapOrder preset)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {horizon : Epoch} (room : AnchorRegistryRoom preset x horizon)
    (inHorizon : (getCurrentEpoch x).toNat + 2 ≤ horizon.toNat)
    {K bound T U : Nat} (scored : ScoresAtMost bound ⟨.pq, x⟩) (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      ∀ (late : .pq ≤ m.fork) set,
        getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
          set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    PenaltiesWithin config checks x K
      (2 * epochPenaltyPrice preset config (K * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
        (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) T U bound 2) := by
  -- Each eligible weight of a state from `x` is at most the cap.
  have capped : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m → ∀ j,
      Apriori.Internal.eligibleWeight m.state j ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat :=
    fun run j => eligibleWeight_le_max genesis (history.append run) caps
      (fork_le_of_chainSteps run.chainSteps) j
  intro t tail
  refine penaltiesWithin_of_genesis (K := K) (E := K * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    (O := config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) genesis history
    lookahead room inHorizon scored positive (fun {m} run S card => ?_)
    (fun {m} run S _ late set read => orbitWeight_le_orbitSize genesis (history.append run) caps
      late read _) floor uplift tail
  · calc ∑ v ∈ S, Apriori.Internal.eligibleWeight m.state v.toNat
        ≤ ∑ _v ∈ S, preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat :=
          Finset.sum_le_sum fun v _ => capped run _
      _ = S.card * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ K * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := Nat.mul_le_mul_right _ card

/-- **From PQ, a run's block reward credits are at most its blocks' flag credits.**

Each block's reward credits, times 448, are paid by its flags (`Step.blockRewardCredits_paid`).

So each is a credit that its flags pay, at most the block's `flagCredit` (`credit_le_flagCredit`).

The run keeps the attesting sets well formed and the flag lists the size of the registry. -/
theorem Run.blockRewardCredits_le_blockFlagCredits {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
      Run.blockRewardCredits allPositions tail ≤ blockFlagCredits config tail
  | _, .nil => Nat.le_refl 0
  | _, .snoc (middle := m) pre step => by
    have earlier := Run.blockRewardCredits_le_blockFlagCredits genesis history pq caps lookahead pre
    have stepped : Run.blockRewardCredits allPositions (pre.snoc step) =
        Run.blockRewardCredits allPositions pre + Step.blockRewardCredits allPositions step := rfl
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have reach := history.append pre
    have members := BlockCredits.MembersActive.of_wellFormed
      (reach.attestingSetsWellFormed lookahead (.of_lt (by rw [genesis.phase0]; decide) _))
    have sized := (reach.shaped genesis caps).participationMatches
    have stepLe : Step.blockRewardCredits allPositions step ≤ stepFlagCredit config step := by
      cases step with
      | slot ok => exact Nat.le_refl 0
      | block engine signed due ok =>
        have denominator : BlockCredits.proposerDenominator = 448 := by decide
        refine credit_le_flagCredit (Nat.le_trans (by decide) pqM)
          fun _ base _ big reads _ => ?_
        rw [denominator]
        exact Step.blockRewardCredits_paid allPositions
          (fun i member => Finset.mem_range.mp member) base big pqM reads members sized
    rw [stepped]
    exact Nat.add_le_add earlier stepLe

/-- `BlockCreditWithin` from window bounds on the flag credits and on the whistleblower rewards.

A block's reward credits are at most its flag credit (`Run.blockRewardCredits_le_blockFlagCredits`).

`flagCreditsWithin_of_orbit` gives the first, and `Run.blockWhistleblower_le` the second. -/
theorem blockCreditWithin_of_window {g : ForkedBeaconState preset} {x : BeaconState preset .pq}
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, x⟩)
    (caps : CapOrder preset)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {W Wh : Nat}
    (flags : ∀ {t : BeaconState preset .pq} (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 → blockFlagCredits config tail ≤ W)
    (whistle : ∀ {t : BeaconState preset .pq} (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 → blockWhistleblower tail ≤ Wh) :
    BlockCreditWithin config checks x (W + Wh) := fun tail within => by
  rw [blockCredits_eq]
  exact Nat.add_le_add
    ((Run.blockRewardCredits_le_blockFlagCredits genesis history (Nat.le_refl _) caps lookahead
      tail).trans (flags tail within))
    (whistle tail within)

/-- **`BlockCreditWithin` at task 492's attesting-set price.**

It reads `Run.proposerCredits_le_attesting_cap` over a window of at most two epochs.

At mainnet, `T` = 34,000,000 ETH and `U` = 1,036 give 379,501,674,496 Gwei. -/
theorem blockCreditWithin_of_attesting {g : ForkedBeaconState preset} {x : BeaconState preset .pq}
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, x⟩)
    (caps : CapOrder preset) (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {T U Wh : Nat} (positive : 0 < T)
    -- At each state of the window the base-reward total is at least `T`.
    (floor : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    -- There the sets of the previous and current epochs have at most `U` candidates a seat.
    (uplift : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (late : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state late epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    -- `Wh` bounds the whistleblower rewards; with no position newly slashed it is zero.
    (whistle : ∀ {t : BeaconState preset .pq} (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 → blockWhistleblower tail ≤ Wh) :
    BlockCreditWithin config checks x
      (4 * ((config.CORE_SIZE.toNat * capRewardAt preset T +
        config.ORBIT_SIZE.toNat * (max U 1 * capRewardAt preset T)) *
          flagWeightTotal Fork.pq) / 448 + Wh) := fun {t} tail within => by
  -- Each state of the tail is at most at the tail's epoch, so within the window.
  have early : ∀ {m : ForkedBeaconState preset} (rest : Run config checks m ⟨.pq, t⟩),
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 := fun rest =>
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)) within
  have main := Run.proposerCredits_le_attesting_cap genesis history tail (Nat.le_refl _) caps window
    twoSlots allPositions (fun i member => Finset.mem_range.mp member) positive
    (fun pre rest _ => floor pre (early rest)) (fun pre rest _ => uplift pre (early rest))
  have epochs : epochAt (⟨.pq, t⟩ : ForkedBeaconState preset) -
      epochAt (⟨.pq, x⟩ : ForkedBeaconState preset) ≤ 2 := by
    simp only [epochAt]
    omega
  rw [blockCredits_eq]
  refine Nat.add_le_add ((Nat.le_div_iff_mul_le (by decide)).mpr
    (main.trans (Nat.mul_le_mul_right _ ?_))) (whistle tail within)
  omega

/-- The opening deficits of the registry positions of `x`. -/
noncomputable def positionsDeficit (x : ForkedBeaconState preset) : Nat :=
  ∑ i ∈ Finset.range x.state.validators.data.size, openingDeficitAt x i

/-- A sum over validator indices within `n` is at most the sum over the positions below `n`. -/
theorem sum_toNat_le_range {S : Finset ValidatorIndex} {n : Nat} (f : Nat → Nat)
    (inside : ∀ v ∈ S, v.toNat < n) : ∑ v ∈ S, f v.toNat ≤ ∑ i ∈ Finset.range n, f i := by
  rw [← Finset.sum_image (g := UInt64.toNat) (fun a _ b _ same => UInt64.toNat_inj.mp same)]
  refine Finset.sum_le_sum_of_subset fun i member => ?_
  obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member
  exact Finset.mem_range.mpr (inside v inS)

/-- A subset of a core within the sizes has at most `CORE_SIZE` members. -/
theorem card_le_coreSize {t : BeaconState preset .pq} (sized : AttestingSetsSized config t)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {S : Finset ValidatorIndex} (sub : S ⊆ attestingSet.core.data.toList.toFinset) :
    S.card ≤ config.CORE_SIZE.toNat := by
  have size := (sized (by decide) _ attestingSet read).1
  have list := List.toFinset_card_le attestingSet.core.data.toList
  rw [Array.length_toList] at list
  exact (Finset.card_le_card sub).trans (list.trans size)

/-- From genesis, `MIN_SEED_LOOKAHEAD = 1` and `2 ≤ MAX_SEED_LOOKAHEAD` order the lookaheads. -/
theorem lookahead_order (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := by
  rw [lookahead]
  exact seedLookahead

/-- **The premise `subsetRises` of `quorum_of_genesis_top`, from the window sums.**

`R` is the credits `Cred`, `x`'s opening surplus, and the window term of `CORE_SIZE` members.

It adds `B`, the block credits of the window (`sum_conversionExcess_le`). -/
theorem subsetRises_of_sums (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (caps : CapOrder preset)
    (bands : preset.IncrementWithinUpwardBand) {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) {x : BeaconState preset .pq}
    (history : Run config checks g ⟨.pq, x⟩) {Cred B : Nat}
    (credits : CreditsWithin config checks x config.CORE_SIZE.toNat Cred)
    (blocks : BlockCreditWithin config checks x B) :
    ∀ (s u : BeaconState preset .pq), Nonempty (Run config checks ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config checks ⟨.pq, s⟩ ⟨.pq, u⟩) →
      (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet u (by decide) (getCurrentEpoch u) = .ok attestingSet →
      ∀ S ⊆ attestingSet.core.data.toList.toFinset,
        stake (fun v => balanceAt u v.toNat) S ≤ stake (fun v => balanceAt s v.toNat) S +
          (Cred + config.CORE_SIZE.toNat * StakeFall.windowTerm preset +
            B + openingSurplus (⟨.pq, x⟩ : ForkedBeaconState preset)) := by
  intro s u ⟨pre⟩ ⟨rest⟩ within attestingSet read S sub
  have order := lookahead_order lookahead seedLookahead
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have reach := history.append (pre.append rest)
  have sets : AttestingSetsWellFormed u := reach.attestingSetsWellFormed order (.of_lt early _)
  have sized : AttestingSetsSized config u := reach.attestingSetsSized_of_lt early
  have card := card_le_coreSize sized read sub
  have epochXS : (getCurrentEpoch x).toNat ≤ (getCurrentEpoch s).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  obtain ⟨events, replayed, -⟩ :=
    history.balanceEvents_bounded (pre.append rest) genesis ((getCurrentEpoch x).toNat + 1)
  have rise := subsetRise_le_charges genesis history pre rest caps bands seedLookahead sets
    (by omega) (by omega) replayed read sub
  -- Each member of the core of `u` is a position of `x`'s registry.
  have inside : ∀ v ∈ S, v.toNat < x.validators.data.size := fun v member =>
    (pre.append rest).core_lt_size seedLookahead sets within read (by simpa using sub member)
  have creditSum := credits (pre.append rest) replayed within S card
  have surplus : ∑ v ∈ S, openingSurplusAt (⟨.pq, x⟩ : ForkedBeaconState preset) v.toNat ≤
      openingSurplus (⟨.pq, x⟩ : ForkedBeaconState preset) :=
    sum_toNat_le_range _ inside
  -- One block credit per block of the window, not per member.
  have excess : ∑ v ∈ S, conversionExcess v.toNat (pre.append rest) ≤ B :=
    (sum_conversionExcess_le genesis history (Nat.le_refl _) order inside _).trans
      (blocks _ within)
  have mulW := Nat.mul_le_mul_right (StakeFall.windowTerm preset) card
  unfold subsetRiseCharges at rise
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul] at rise
  omega

/-- The honest validators are unslashed at every state of the window from `x` to epoch `x + 2`.

This is a premise of the honesty model, not a protocol fact.

An honest validator signs no slashable message, and `Run` has no notion of honesty.

It covers only the honest set. -/
def HonestUnslashed (config : Config) (checks : SignatureChecks) (x : BeaconState preset .pq)
    (honest : Finset ValidatorIndex) : Prop :=
  ∀ (t : BeaconState preset .pq), Nonempty (Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩) →
    (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
    ∀ v ∈ honest, ∀ w, t.validators.data[v.toNat]? = some w → w.slashed = false

/-- **The premise `falls` of `quorum_of_genesis_top`, from the window sums.**

`F` is the penalties `Pen`, the partials `Par` and the opening deficits of `x`'s positions.

It adds the window term of each of `CORE_SIZE` members.

The honest members are unslashed at every state of the window, and `x` has the registry room. -/
theorem falls_of_sums (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (caps : CapOrder preset)
    (bands : preset.IncrementWithinUpwardBand) {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) {x : BeaconState preset .pq}
    (history : Run config checks g ⟨.pq, x⟩) (honest : Finset ValidatorIndex)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (room : AnchorRegistryRoom preset x (getCurrentEpoch x + 2))
    (unslashed : HonestUnslashed config checks x honest)
    {Pen Par : Nat} (penalties : PenaltiesWithin config checks x config.CORE_SIZE.toNat Pen)
    (partials : PartialsWithin config checks x config.CORE_SIZE.toNat Par) :
    ∀ (s u : BeaconState preset .pq), Nonempty (Run config checks ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config checks ⟨.pq, s⟩ ⟨.pq, u⟩) →
      (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet u (by decide) (getCurrentEpoch u) = .ok attestingSet →
        stake (fun v => balanceAt s v.toNat) (honest.filter (· ∈ attestingSet.core.data)) ≤
          stake (fun v => balanceAt u v.toNat) (honest.filter (· ∈ attestingSet.core.data)) +
            (Pen + Par + config.CORE_SIZE.toNat * StakeFall.windowTerm preset +
              positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset)) := by
  intro s u ⟨pre⟩ ⟨rest⟩ within attestingSet read
  set S := honest.filter (· ∈ attestingSet.core.data) with hS
  have order := lookahead_order lookahead seedLookahead
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have reach := history.append (pre.append rest)
  have sets : AttestingSetsWellFormed u := reach.attestingSetsWellFormed order (.of_lt early _)
  have sized : AttestingSetsSized config u := reach.attestingSetsSized_of_lt early
  have inCore : ∀ v ∈ S, v ∈ attestingSet.core.data := fun v member =>
    (Finset.mem_filter.mp member).2
  have card := card_le_coreSize sized read (S := S) fun v member => by
    simpa using inCore v member
  have epochXS : (getCurrentEpoch x).toNat ≤ (getCurrentEpoch s).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  have horizon : (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x + 2).toNat := by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by
        have succ := getCurrentEpoch_succ_lt_farFuture twoSlots x
        have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
        omega)]
    exact within
  obtain ⟨events, replayed, -⟩ :=
    history.balanceEvents_bounded (pre.append rest) genesis ((getCurrentEpoch x).toNat + 1)
  have fall := subsetFall_le_charges genesis history pre rest caps bands seedLookahead sets
    (by omega) room horizon (by omega) replayed read inCore
  have inside : ∀ v ∈ S, v.toNat < x.validators.data.size := fun v member =>
    (pre.append rest).core_lt_size seedLookahead sets within read (inCore v member)
  have penaltySum := penalties (pre.append rest) replayed within S card inside fun v member =>
    unslashed u ⟨pre.append rest⟩ within v (Finset.mem_filter.mp member).1
  have partialSum := partials (pre.append rest) replayed within S card
  have deficit : ∑ v ∈ S, openingDeficitAt (⟨.pq, x⟩ : ForkedBeaconState preset) v.toNat ≤
      positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset) :=
    sum_toNat_le_range _ inside
  have mulW := Nat.mul_le_mul_right (StakeFall.windowTerm preset) card
  unfold subsetFallCharges at fall
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul] at fall
  omega

/-- **The honest core quorum for light cores, with its rise and fall premises discharged.**

This is `quorum_of_genesis_top`, with `subsetRises` and `falls` proved from window sums.

They are task 459's sums (`CreditsWithin`, `PenaltiesWithin`, `PartialsWithin`) and the credit `B`.

`R` bounds the credits, the window term of `CORE_SIZE` members, the block credits `B`, and more.

The last is `x`'s opening surplus.

`F` bounds the penalties, partials and window term of `CORE_SIZE` members, and `x`'s deficits.

The honest members are unslashed through the window, and `x` has the registry room to `e + 2`. -/
theorem quorum_of_genesis_sums (caps : CapOrder preset)
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (bands : preset.IncrementWithinUpwardBand) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    {x : BeaconState preset .pq} (shared : Run config .bls g ⟨.pq, x⟩)
    (honest : Finset ValidatorIndex)
    (room : AnchorRegistryRoom preset x (getCurrentEpoch x + 2))
    (unslashed : HonestUnslashed config .bls x honest)
    {Cred Pen Par B R F : Nat}
    (credits : CreditsWithin config .bls x config.CORE_SIZE.toNat Cred)
    (penalties : PenaltiesWithin config .bls x config.CORE_SIZE.toNat Pen)
    (partials : PartialsWithin config .bls x config.CORE_SIZE.toNat Par)
    (blocks : BlockCreditWithin config .bls x B)
    (riseBound : Cred + config.CORE_SIZE.toNat * StakeFall.windowTerm preset +
      B + openingSurplus (⟨.pq, x⟩ : ForkedBeaconState preset) ≤ R)
    (fallBound : Pen + Par + config.CORE_SIZE.toNat * StakeFall.windowTerm preset +
      positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset) ≤ F)
    (active : ∀ v ∈ honest.filter
      (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)),
      isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    (margin : 2 * stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset) + (2 * R + 3 * F) +
        (2 * R + 3 * F + 3 * (topStake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))
          ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
            (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat) + 2 * R +
          (x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset)) ≤
      3 * stake (fun v => balanceAt x v.toNat)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    ∀ (t : BeaconState preset .pq) (_ : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (attestingSet : AttestingSet preset),
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
      ∀ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
        3 * stake (fun index => balanceAt t index.toNat)
          (honest.filter (· ∈ attestingSet.core.data) \
            (committees.flatMap Array.toList).toFinset) :=
  quorum_of_genesis_top caps lookahead three seedLookahead genesis shared honest
    (fun s u first second within set read S sub =>
      (subsetRises_of_sums lookahead seedLookahead caps bands genesis shared credits
        blocks s u first second within set read S sub).trans (Nat.add_le_add_left riseBound _))
    (fun s u first second within set read =>
      (falls_of_sums lookahead seedLookahead caps bands genesis shared honest twoSlots room
        unslashed penalties partials s u first second within set read).trans
        (Nat.add_le_add_left fallBound _))
    active margin

end EthLib.Consensus
