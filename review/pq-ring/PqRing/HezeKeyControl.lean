import PqRing.Upgrade
import EthLib.Consensus.Proofs.Transition.Totality.UpgradeNext
import EthLib.Consensus.Proofs.Transition.Totality.ProposerLookahead
import EthLib.Consensus.Proofs.Transition.Totality.SyncCommittee
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.RingHolds
import EthLib.Consensus.Proofs.UpgradeAttestingSets
import EthLib.Consensus.Proofs.Transition.Totality.Bound

/-!
# Control: a Heze key registered after the last pre-fork finalized checkpoint is a ring candidate
on two branches under two keys

Ring lane R2 (#13 r586). It witnesses the Heze tail of U4.5 (`carried_keys_agree_ring` in
`PqRing.Upgrade`): two branches that share a finalized checkpoint before `PQ_FORK_EPOCH` can carry
different keys for one validator into PQ.

The common state `heze` is a constructed minimal Heze state at slot 80, the first slot of epoch 10,
with `PQ_FORK_EPOCH = 10` and finalized epoch 5 (the FFG boundary control's state, finalized
later). It is not a run from genesis. Validator 0 is registered and at the PQ cap of the draw, 8192 ETH.
Validator 1 is active from epoch 0, with eligibility epoch 0, `0x01` credentials, no exit and no
registration.

On each branch, validator 1 registers under EthLib's Heze rule `processValidatorPqRegistrationRequest`
(heze/beacon-chain.md at b002504af), key A on one and key B on the other. The Heze rule writes no
eligibility epoch (`branch_eq`). The upgrade to PQ succeeds on both (`upgrade_ok`), carries the
registrations and the finalized checkpoint, and keeps the eligibility epoch 0.

So after the upgrade, on both branches, validator 1 holds a key and is an attesting candidate
(`getAttestingCandidates`, active and unslashed) at the upgrade epoch and the next, under key A on
one branch and key B on the other, while both share the finalized checkpoint at epoch 5
(`heze_keys_split`). At the ring pin 0272625d3 the candidate check reads only activity and
slashing (53bf6bfad); fa80959a1's `has_finalized_registration` would also pass, with eligibility 0.

The upgrade is EthLib's `upgradeToPq` at the ring mirror. Its success is proved from
`upgradeToPq_exists_ok` (`Totality.UpgradeNext`): the attesting sets of epochs 10 and 11 read only
the registry and the mixes (`computeUpgradeAttestingSet_eq`), which the kernel evaluates on the
common state; the departure queues restart because the merged upgrade holds the set of its epoch
(`ringHolds_of_upgradeToPqMerged`, `restart_ok`).

**The caveat this control supports (option (a), #13 r586).** Key agreement holds from the first
PQ-era finalized checkpoint on. The exposed tail is the Heze registrations written or rewritten
after the last pre-fork finalized checkpoint: normally about two epochs, longer under pre-fork
non-finality. A tail validator's double votes on two branches whose last shared finalized
checkpoint is before the fork are not attributable under one key, so accountable safety excludes
the tail's stake from such conflicts. A tail validator cannot re-register under PQ, since
registration by request ends at the upgrade (e181c0d1e). The clean fix is to activate the upgrade
on a finalized epoch, a fork-scheduling choice.

Registering at slot 80 stands for a Heze block of epoch 6 to 9; the Heze rule reads no epoch, so
the slot does not change its result.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.HezeKeyControl

open Base Uint64 EthLib.Consensus.Ring

/-- The PQ data of validator 0. -/
def signerKey : Vector UInt8 64 := Vector.replicate 64 7

/-- A registered validator at the cap of the draw, active from epoch 0. -/
def signer : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 2, 8192000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- An unregistered validator, active from epoch 0, with an execution address and no exit. -/
def reserve : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 1, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- A bid with no value, to fill the bid field of the state. -/
def anyBid : ExecutionPayloadBid Preset.minimal .hegota where
  parentBlockHash := Vector.replicate 32 9
  parentBlockRoot := Vector.replicate 32 4
  blockHash := Vector.replicate 32 1
  prevRandao := Vector.replicate 32 5
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 79
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], Nat.zero_le _⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- The common Heze state, as in the FFG boundary control but finalized at epoch 5 and with
nonzero PQ data for validator 0.

Only validator 0 registered a PQ key. -/
def heze : BeaconState Preset.minimal .hegota where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 0,
    Vector.replicate 32 8⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[signer, reserve] (fun h => absurd h (by decide))
  balances := ⟨#[8192000000000, 32000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨5, Vector.replicate 32 3⟩
  currentJustifiedCheckpoint := ⟨5, Vector.replicate 32 3⟩
  finalizedCheckpoint := ⟨5, Vector.replicate 32 3⟩
  inactivityScores := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun _ => .of (SyncCommittee.empty Preset.minimal)
  nextSyncCommittee := fun _ => .of (SyncCommittee.empty Preset.minimal)
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 9
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], Nat.zero_le _⟩
  depositRequestsStartIndex := fun h => absurd h.2 (by decide)
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => anyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[⟨0, signerKey⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  attestingSets := fun h => absurd h (by decide)
  coreEntryBalance := fun h => absurd h (by decide)

/-- The minimal config with the PQ fork at epoch 10. -/
def config : Config := { Config.minimal with PQ_FORK_EPOCH := 10 }

/-- Key A: PQ data that is not a consolidation entry. -/
def keyA : Vector UInt8 64 := Vector.replicate 64 0xAA

/-- Key B: other PQ data that is not a consolidation entry. -/
def keyB : Vector UInt8 64 := Vector.replicate 64 0xBB

/-- The Heze registration of validator 1, from the address of its credentials. -/
def requestOf (key : Vector UInt8 64) : ValidatorPQRegistrationRequest :=
  ⟨Vector.replicate 20 1, reserve.pubkey, key⟩

/-- The common state with validator 1 registered under `key`. -/
def hezeWith (key : Vector UInt8 64) : BeaconState Preset.minimal .hegota :=
  { heze with validatorPqRegistrations := fun _ => ⟨#[⟨0, signerKey⟩, ⟨1, key⟩]⟩ }

/-- In the common state validator 1 is unregistered, and the finalized epoch 5 is before the
upgrade epoch 10. -/
theorem common_reads :
    1 ∉ pqRegisteredIndices heze ∧ heze.finalizedCheckpoint.epoch = 5 ∧
      getCurrentEpoch heze = 10 ∧ upgradeDue config ⟨.hegota, heze⟩ = true := by
  refine ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

/-- Branch A: the Heze rule registers key A and changes nothing else. -/
theorem branchA_eq :
    processValidatorPqRegistrationRequest heze (by decide) (requestOf keyA) = .ok (hezeWith keyA) := by
  with_unfolding_all rfl

/-- Branch B: the Heze rule registers key B and changes nothing else. -/
theorem branchB_eq :
    processValidatorPqRegistrationRequest heze (by decide) (requestOf keyB) = .ok (hezeWith keyB) := by
  with_unfolding_all rfl

/-! ## Closed facts of the common state -/

/-- `x` is `.ok` when its success test is. -/
theorem exists_ok_of_isOk {ε α : Type} {x : Except ε α} (ok : x.isOk = true) : ∃ a, x = .ok a := by
  cases x with
  | error => cases ok
  | ok a => exact ⟨a, rfl⟩

/-- The merge keeps the state with key A: it holds no consolidation entry. -/
theorem mergeA : mergeConsolidationRegistrations (hezeWith keyA) = .ok (hezeWith keyA) := by
  with_unfolding_all rfl

/-- The merge keeps the state with key B: it holds no consolidation entry. -/
theorem mergeB : mergeConsolidationRegistrations (hezeWith keyB) = .ok (hezeWith keyB) := by
  with_unfolding_all rfl

/-- The upgrade's attesting set of an epoch, read on the common state. -/
def hezeUpgradeSet (e : Epoch) : Except AccessorError (AttestingSet Preset.minimal) := do
  let candidates ← getAttestingCandidates heze e
  let core := (← getCoreEntrants heze [] candidates).take config.CORE_SIZE.toNat
  computeAttestingSet config heze e core.mergeSort candidates

/-- Both validators are candidates at epochs 10 and 11. -/
theorem heze_candidates (e : Epoch) (member : e ∈ [(10 : Epoch), 11]) :
    getAttestingCandidates heze e = .ok [0, 1] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> rfl

/-- Both validators enter the core, the larger first, the lower index first on a tie. -/
theorem heze_entrants : getCoreEntrants heze [] [0, 1] = .ok [0, 1] := by
  have listed : ([0, 1] : List ValidatorIndex).filterMapM (m := Except AccessorError)
      (fun index => do
        if ([] : List ValidatorIndex).contains index then return none
        let validator ← getValidator heze index
        return if validator.exitEpoch == FAR_FUTURE_EPOCH then
          some (validator.effectiveBalance, index) else none) =
      .ok [(8192000000000, 0), (32000000000, 1)] := rfl
  unfold getCoreEntrants
  rw [listed]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [List.mergeSort_of_pairwise (by decide)]
  rfl

/-- The upgrade's attesting sets of epochs 10 and 11 are computed on the common state. -/
theorem hezeUpgradeSet_ok (e : Epoch) (member : e ∈ [(10 : Epoch), 11]) :
    ∃ attestingSet, hezeUpgradeSet e = .ok attestingSet := by
  unfold hezeUpgradeSet
  rw [heze_candidates e member]
  simp only [bind, Except.bind]
  rw [heze_entrants]
  have taken : List.take config.CORE_SIZE.toNat ([0, 1] : List ValidatorIndex) = [0, 1] := rfl
  simp only [taken]
  rw [List.mergeSort_of_pairwise (by decide)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact exists_ok_of_isOk (by decide +kernel)
  · exact exists_ok_of_isOk (by decide +kernel)

/-! ## The upgrade's sets read only the registry and the mixes -/

/-- The upgrade's set of an epoch, on a PQ state with the registry and the mixes of the common
state, is the one read on the common state. -/
theorem computeUpgradeAttestingSet_eq {post : BeaconState Preset.minimal .pq} (e : Epoch)
    (validators : post.validators.data = heze.validators.data)
    (mixes : post.randaoMixes.elements = heze.randaoMixes.elements) :
    computeUpgradeAttestingSet config post e = hezeUpgradeSet e := by
  have candidates : getAttestingCandidates post e = getAttestingCandidates heze e := by
    unfold getAttestingCandidates
    rw [validators]
  have entrants : ∀ core candidates,
      getCoreEntrants post core candidates = getCoreEntrants heze core candidates := by
    intro core candidates
    unfold getCoreEntrants getValidator
    rw [validators]
  have computed : ∀ core candidates, computeAttestingSet config post e core candidates =
      computeAttestingSet config heze e core candidates := by
    intro core candidates
    unfold computeAttestingSet computeOrbit getSeed getRandaoMix
    rw [mixes]
  unfold computeUpgradeAttestingSet hezeUpgradeSet
  simp only [candidates, entrants, computed]

/-- The upgrade's sets are written on a PQ state at slot 80 with the registry and the mixes of
the common state. -/
theorem upgradeAttestingSets_ok {post : BeaconState Preset.minimal .pq}
    (validators : post.validators.data = heze.validators.data)
    (mixes : post.randaoMixes.elements = heze.randaoMixes.elements) (slot : post.slot = 80) :
    ∃ written, upgradeAttestingSets config post = .ok written := by
  obtain ⟨set₁, ok₁⟩ := hezeUpgradeSet_ok 10 (by simp)
  obtain ⟨set₂, ok₂⟩ := hezeUpgradeSet_ok 11 (by simp)
  have epoch : getCurrentEpoch post = 10 := by
    unfold getCurrentEpoch
    rw [slot]
    rfl
  have add : liftArith (addChecked (10 : Epoch) 1) = (.ok 11 : Except AccessorError Epoch) := rfl
  have second : ∀ v, computeUpgradeAttestingSet config
      { post with attestingSets := fun _ => v } 11 = hezeUpgradeSet 11 :=
    fun _ => computeUpgradeAttestingSet_eq 11 validators mixes
  have nonzero : ¬ Preset.minimal.ATTESTING_SET_EPOCHS = 0 := by decide
  unfold upgradeAttestingSets
  rw [epoch]
  simp only [add, List.foldlM, writeUpgradeAttestingSet, bind, Except.bind, pure, Except.pure,
    computeUpgradeAttestingSet_eq 10 validators mixes, ok₁, second, ok₂, writeCircular, nonzero,
    dite_false]
  exact ⟨_, rfl⟩

/-! ## The upgrade from `hezeWith key` -/

/-- Both validators of `hezeWith key` are registered, so the upgrade keeps the registry. -/
theorem computeValidators_eq {key : Vector UInt8 64}
    (registered₀ : (pqRegisteredIndices (hezeWith key)).contains 0 = true)
    (registered₁ : (pqRegisteredIndices (hezeWith key)).contains 1 = true)
    {delay : Epoch} {out : Array Validator}
    (ok : computeValidators delay (hezeWith key) = .ok out) : out = heze.validators.data := by
  have size : out.size = 2 := (computeValidators_spec ok).1
  have first : out[0]? = some signer := computeValidators_registered ok rfl registered₀
  have second : out[1]? = some reserve := computeValidators_registered ok rfl registered₁
  apply Array.ext_getElem?
  intro i
  match i with
  | 0 => exact first
  | 1 => exact second
  | i + 2 =>
    have long : heze.validators.data.size = 2 := rfl
    rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- The merged upgrade holds the window of its epoch, as the upgrade to PQ does
(`RingHolds.of_upgradeToPq`, before the restart). -/
theorem ringHolds_of_upgradeToPqMerged {pre : BeaconState Preset.minimal .hegota}
    {mid : BeaconState Preset.minimal .pq} (ok : upgradeToPqMerged config pre = .ok mid) :
    RingHolds mid (getCurrentEpoch mid).toNat := by
  unfold upgradeToPqMerged at ok
  obtain ⟨validators, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i sets setsOk
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  obtain ⟨versions, slot, hold⟩ := RingHolds.of_upgradeAttestingSets rfl setsOk (fun _ => rfl) rfl
  refine RingHolds.window_eq ?_ (hold.of_setsKept .of_eq)
  simp only [getCurrentEpoch, slot]

/-- The departure queues restart after the merged upgrade of `hezeWith key`. -/
theorem restart_ok {key : Vector UInt8 64}
    (registered₀ : (pqRegisteredIndices (hezeWith key)).contains 0 = true)
    (registered₁ : (pqRegisteredIndices (hezeWith key)).contains 1 = true)
    {mid : BeaconState Preset.minimal .pq}
    (ok : upgradeToPqMerged config (hezeWith key) = .ok mid) :
    ∃ post, restartDepartureQueues config mid = .ok post := by
  obtain ⟨_, _, computed, -, -, -, slot, -⟩ := upgradeToPqMerged_steps ok
  have validators := computeValidators_eq registered₀ registered₁ computed
  have wellFormed := upgradeToPqMerged_attestingSetsWellFormed ok
  have hold := ringHolds_of_upgradeToPqMerged ok
  have epoch : getCurrentEpoch mid = 10 := by
    unfold getCurrentEpoch
    rw [slot]
    show computeEpochAtSlot _ 80 = 10
    rfl
  have first : liftAccessor (liftArith (computeActivationExitEpoch Preset.minimal (10 : Epoch))) =
      (.ok 15 : Except TransitionError Epoch) := by with_unfolding_all rfl
  let queued : BeaconState Preset.minimal .pq := { mid with
    exitBalanceToConsume := fun _ => 0, earliestExitEpoch := fun _ => 15
    consolidationBalanceToConsume := fun _ => 0, earliestConsolidationEpoch := fun _ => 15 }
  obtain ⟨total, totalOk, -⟩ := getTotalActiveBalance_exists_ok (state := queued)
    (by
      show mid.validators.data.size ≤ _
      rw [validators]
      decide)
    (by
      show (mid.validators.data.toList.map (·.effectiveBalance.toNat)).sum < _
      rw [validators]
      decide +kernel)
    wellFormed.inRange
    (by
      show AttestingSetHeld mid (getCurrentEpoch mid)
      exact hold.held_current)
  have exitQ : ¬ config.CHURN_LIMIT_QUOTIENT_GLOAS = 0 := by decide
  have consolidationQ : ¬ config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT = 0 := by decide
  have gloas : Fork.glamsterdam ≤ Fork.pq := by decide
  have exitOk : ∃ x, getExitChurnLimit config queued = .ok x := by
    unfold getExitChurnLimit
    simp only [totalOk, bind, Except.bind, liftArith, divChecked, exitQ, ↓reduceIte,
      Except.mapError, pure, Except.pure]
    exact ⟨_, rfl⟩
  have consolidationOk : ∃ x, getConsolidationChurnLimit config queued = .ok x := by
    unfold getConsolidationChurnLimit
    simp only [gloas, ↓reduceIte, totalOk, bind, Except.bind, liftArith, divChecked,
      consolidationQ, Except.mapError, pure, Except.pure]
    exact ⟨_, rfl⟩
  obtain ⟨exit, exitEq⟩ := exitOk
  obtain ⟨consolidation, consolidationEq⟩ := consolidationOk
  unfold restartDepartureQueues
  rw [epoch]
  simp only [first, bind, Except.bind]
  simp only [liftAccessor, Except.mapError]
  rw [show getExitChurnLimit config _ = _ from exitEq,
    show getConsolidationChurnLimit config _ = _ from consolidationEq]
  exact ⟨_, rfl⟩

/-- The upgrade to PQ of `hezeWith key` succeeds when the merge keeps it and both validators are
registered.

Validator 0 is active and at the cap of the draw, so the proposer draws end. -/
theorem upgrade_ok {key : Vector UInt8 64}
    (merged : mergeConsolidationRegistrations (hezeWith key) = .ok (hezeWith key))
    (registered₀ : (pqRegisteredIndices (hezeWith key)).contains 0 = true)
    (registered₁ : (pqRegisteredIndices (hezeWith key)).contains 1 = true)
    (inRegistry : ∀ r ∈ ((hezeWith key).validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat < (hezeWith key).validators.data.size) :
    ∃ post, upgradeToPq config (hezeWith key) = .ok post := by
  have epoch : getCurrentEpoch (hezeWith key) = 10 := by
    show computeEpochAtSlot _ 80 = 10
    rfl
  have capped : ∀ v ∈ heze.validators.data,
      v.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by decide +kernel
  refine upgradeToPq_exists_ok (by decide) (by decide) (by decide)
    (show heze.balances.data.size = heze.validators.data.size from rfl) (show heze.validators.data.size ≤ 2 ^ 64 by decide)
    inRegistry (show 2 * balanceSum heze < 2 ^ 64 by decide +kernel)
    (by rw [epoch]; decide) (by decide) (by rw [epoch]; decide) (by decide) (by rw [epoch]; decide)
    ?_ ?_
  · intro m mergeOk
    rw [merged, Except.ok.injEq] at mergeOk
    subst mergeOk
    refine ⟨show ∀ payment ∈ (heze.builderPendingPayments (by decide)).elements.toArray,
        payment.withdrawal.amount ≠ 0 →
          payment.withdrawal.builderIndex.toNat < (heze.builders (by decide)).data.size by
        decide +kernel,
      exists_ok_of_isOk (show (getBuilderPaymentQuorumThreshold heze).isOk = true by
        decide +kernel), ?_, ?_⟩
    · intro delay out outOk post validators slot mixes _
      exact upgradeAttestingSets_ok
        (validators.trans (computeValidators_eq registered₀ registered₁ outOk)) mixes slot
    · intro delay out outOk post validators mixes _ offset within
      have registry : post.validators.data = heze.validators.data :=
        validators.trans (computeValidators_eq registered₀ registered₁ outOk)
      have few : post.validators.data.size ≤ 2 ^ 40 := by rw [registry]; decide
      have offsetLe : offset ≤ 1 := within
      rw [epoch]
      refine ⟨few, ProposersDrawEnd.of_atCap (drawFits_presets .pq).2 (registry ▸ capped)
        ⟨signer, registry ▸ (by simp [heze] : signer ∈ heze.validators.data), ?_, fun _ => rfl,
          by decide⟩ few⟩
      have cases : offset = 0 ∨ offset = 1 := by omega
      rcases cases with rfl | rfl <;> decide +kernel
  · intro m mid mergeOk upgraded
    rw [merged, Except.ok.injEq] at mergeOk
    subst mergeOk
    exact restart_ok registered₀ registered₁ upgraded

theorem upgrade_okA : ∃ post, upgradeToPq config (hezeWith keyA) = .ok post :=
  upgrade_ok mergeA (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem upgrade_okB : ∃ post, upgradeToPq config (hezeWith keyB) = .ok post :=
  upgrade_ok mergeB (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- After the upgrade of `hezeWith key`, validator 1 holds `key`, the finalized checkpoint is the
common one, and both validators are the attesting candidates of epochs 10 and 11. -/
theorem candidate_after_upgrade {key : Vector UInt8 64}
    (merged : mergeConsolidationRegistrations (hezeWith key) = .ok (hezeWith key))
    (registered₀ : (pqRegisteredIndices (hezeWith key)).contains 0 = true)
    (registered₁ : (pqRegisteredIndices (hezeWith key)).contains 1 = true)
    (filtered : ((hezeWith key).validatorPqRegistrations (by decide)).data.filter
      (!isPqConsolidation ·.pqData) = #[⟨0, signerKey⟩, ⟨1, key⟩])
    {post : BeaconState Preset.minimal .pq} (ok : upgradeToPq config (hezeWith key) = .ok post) :
    keyOf post 1 = some key ∧ post.finalizedCheckpoint = heze.finalizedCheckpoint ∧
      ∀ e ∈ [(10 : Epoch), 11], getAttestingCandidates post e = .ok [0, 1] := by
  obtain ⟨regs, finalized⟩ := upgradeToPq_carries ok
  obtain ⟨m, mid, mergeOk, upgraded, restarted⟩ := upgradeToPq_merged ok
  rw [merged, Except.ok.injEq] at mergeOk
  subst mergeOk
  obtain ⟨_, _, _, _, rfl⟩ := restartDepartureQueues_frame restarted
  obtain ⟨_, _, computed, -⟩ := upgradeToPqMerged_steps upgraded
  have registry := computeValidators_eq registered₀ registered₁ computed
  refine ⟨?_, finalized, fun e member => ?_⟩
  · unfold keyOf regsOf
    rw [regs, filtered]
    rfl
  · rw [← heze_candidates e member]
    unfold getAttestingCandidates
    exact congrArg _ (by rw [show _ = heze.validators.data from registry])

/-- **The control.** From one Heze state finalized at epoch 5, before the upgrade epoch 10,
validator 1 registers key A on one branch and key B on the other under the Heze rule. Both
upgrades succeed, both branches keep the finalized checkpoint of epoch 5, and on both validator 1
is a registered attesting candidate at epochs 10 and 11, under different keys. -/
theorem heze_keys_split : ∃ postA postB,
    processValidatorPqRegistrationRequest heze (by decide) (requestOf keyA) = .ok (hezeWith keyA) ∧
    processValidatorPqRegistrationRequest heze (by decide) (requestOf keyB) = .ok (hezeWith keyB) ∧
    upgradeToPq config (hezeWith keyA) = .ok postA ∧
    upgradeToPq config (hezeWith keyB) = .ok postB ∧
    keyOf postA 1 = some keyA ∧ keyOf postB 1 = some keyB ∧ keyA ≠ keyB ∧
    postA.finalizedCheckpoint = heze.finalizedCheckpoint ∧
    postB.finalizedCheckpoint = heze.finalizedCheckpoint ∧
    heze.finalizedCheckpoint.epoch < config.PQ_FORK_EPOCH ∧
    ∀ e ∈ [(10 : Epoch), 11],
      getAttestingCandidates postA e = .ok [0, 1] ∧ getAttestingCandidates postB e = .ok [0, 1] := by
  obtain ⟨postA, okA⟩ := upgrade_okA
  obtain ⟨postB, okB⟩ := upgrade_okB
  obtain ⟨keyA', finA, candA⟩ := candidate_after_upgrade mergeA (by decide +kernel)
    (by decide +kernel) (by decide +kernel) okA
  obtain ⟨keyB', finB, candB⟩ := candidate_after_upgrade mergeB (by decide +kernel)
    (by decide +kernel) (by decide +kernel) okB
  exact ⟨postA, postB, branchA_eq, branchB_eq, okA, okB, keyA', keyB', by decide, finA, finB,
    by decide, fun e member => ⟨candA e member, candB e member⟩⟩

#print axioms common_reads
#print axioms branchA_eq
#print axioms branchB_eq
#print axioms upgrade_okA
#print axioms upgrade_okB
#print axioms heze_keys_split

end EthLib.Consensus.HezeKeyControl
