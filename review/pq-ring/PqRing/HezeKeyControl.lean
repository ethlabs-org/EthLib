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

The upgrade is EthLib's `upgradeToPq` at the ring mirror.

Its success is proved from `upgradeToPq_exists_ok` (`Totality.UpgradeNext`).

That computes the attesting sets of epochs 10 and 11 from `AttestingSetFits` on the minimal preset.

`upgradeAttestingSets_ok` applies it to the common state.

At the same upgrade epoch the sets read only the registry and the mixes.

The kernel evaluates them on the common state (`computeUpgradeAttestingSet_eq`).

The upgrade carries the departure queues (spec 1747ff569), so it needs no churn of its own.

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
def signerKey : Vector UInt8 72 := Vector.replicate 72 7

/-- A registered validator at the cap of the draw, active from epoch 0. -/
def signer : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 2, 8192000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH,
    Validator.zeroKey, Validator.zeroKey⟩

/-- An unregistered validator, active from epoch 0, with an execution address and no exit. -/
def reserve : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 1, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH,
    Validator.zeroKey, Validator.zeroKey⟩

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
  builderPreregistrations := fun h => absurd h (by decide)
  attestingSets := fun h => absurd h (by decide)
  coreEntryBalance := fun h => absurd h (by decide)

/-- The minimal config with the PQ fork at epoch 10. -/
def config : Config := { Config.minimal with PQ_FORK_EPOCH := 10 }

/-- Key A: PQ data that is not a consolidation entry. -/
def keyA : Vector UInt8 72 := Vector.replicate 72 0xAA

/-- Key B: other PQ data that is not a consolidation entry. -/
def keyB : Vector UInt8 72 := Vector.replicate 72 0xBB

/-- The Heze registration of validator 1, from the address of its credentials. -/
def requestOf (key : Vector UInt8 72) : ValidatorPQRegistrationRequest :=
  ⟨Vector.replicate 20 1, reserve.pubkey, key⟩

/-- The common state with validator 1 registered under `key`. -/
def hezeWith (key : Vector UInt8 72) : BeaconState Preset.minimal .hegota :=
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

/-- The candidates of the upgrade epoch, on the common state, that are not exiting. -/
def hezeEligible : Except AccessorError (List ValidatorIndex) := do
  let upgradeCandidates ← getAttestingCandidates heze (getCurrentEpoch heze)
  upgradeCandidates.filterMapM fun index => do
    return if (← getValidator heze index).exitEpoch == FAR_FUTURE_EPOCH then some index else none

/-- The upgrade core on the common state.

Spec 4f23e3e64 ranks the upgrade epoch's candidates once. -/
def hezeCore : Except AccessorError (List ValidatorIndex) := do
  return (← sortByCoreRank heze (getCurrentEpoch heze) (← hezeEligible)).take config.CORE_SIZE.toNat

/-- The upgrade's attesting set of an epoch, read on the common state. -/
def hezeUpgradeSet (e : Epoch) : Except AccessorError (AttestingSet Preset.minimal) := do
  let core ← hezeCore
  let candidates ← getAttestingCandidates heze e
  -- Since spec 6a19d9df1 the core keeps the rank order.
  computeAttestingSet config heze e (core.filter (candidates.contains ·)) candidates

/-- Neither validator is exiting at the upgrade epoch. -/
theorem heze_eligible : hezeEligible = .ok [0, 1] := rfl

/-- Both validators are candidates at epochs 10 and 11. -/
theorem heze_candidates (e : Epoch) (member : e ∈ [(10 : Epoch), 11]) :
    getAttestingCandidates heze e = .ok [0, 1] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> rfl

/-- The 8192 ETH validator outranks the 32 ETH validator at the upgrade epoch. -/
theorem heze_ranked : sortByCoreRank heze (getCurrentEpoch heze) [0, 1] = .ok [0, 1] := by
  -- The deficits differ, so neither hash is needed to compare the two ranks.
  have listed : ∃ h k : Nat, ([0, 1] : List ValidatorIndex).mapM
      (getCoreRank heze (getCurrentEpoch heze)) = .ok [(0, h, 0), (8160000000000, k, 1)] :=
    ⟨_, _, rfl⟩
  obtain ⟨h, k, ranked⟩ := listed
  unfold sortByCoreRank
  rw [ranked]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [List.mergeSort_of_pairwise (by simp [List.pairwise_cons, coreRankBefore])]
  rfl

/-- The upgrade core holds both validators, the 8192 ETH one first. -/
theorem heze_core : hezeCore = .ok [0, 1] := by
  unfold hezeCore
  rw [heze_eligible]
  show (sortByCoreRank heze (getCurrentEpoch heze) [0, 1] >>= fun s =>
    pure (s.take config.CORE_SIZE.toNat) : Except AccessorError _) = _
  rw [heze_ranked]
  rfl

/-- The upgrade's attesting sets of epochs 10 and 11 are computed on the common state. -/
theorem hezeUpgradeSet_ok (e : Epoch) (member : e ∈ [(10 : Epoch), 11]) :
    ∃ attestingSet, hezeUpgradeSet e = .ok attestingSet := by
  unfold hezeUpgradeSet
  rw [heze_core, heze_candidates e member]
  simp only [bind, Except.bind]
  rw [show ([0, 1] : List ValidatorIndex).filter (([0, 1] : List ValidatorIndex).contains ·) =
    [0, 1] from rfl]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact exists_ok_of_isOk (by decide +kernel)
  · exact exists_ok_of_isOk (by decide +kernel)

/-! ## At the upgrade epoch the sets read only the registry and the mixes -/

/-- The upgrade's set of an epoch, on a PQ state with the registry and the mixes of the common
state, is the one read on the common state. -/
theorem computeUpgradeAttestingSet_eq {post : BeaconState Preset.minimal .pq} (e : Epoch)
    (epoch : getCurrentEpoch post = getCurrentEpoch heze)
    (validators : post.validators.data = heze.validators.data)
    (mixes : post.randaoMixes.elements = heze.randaoMixes.elements) :
    computeUpgradeAttestingSet config post e = hezeUpgradeSet e := by
  have candidates (target : Epoch) :
      getAttestingCandidates post target = getAttestingCandidates heze target := by
    unfold getAttestingCandidates
    rw [validators]
  have read : ∀ index, getValidator post index = getValidator heze index := by
    intro index
    unfold getValidator
    rw [validators]
  have sorted : ∀ indices, sortByCoreRank post (getCurrentEpoch post) indices =
      sortByCoreRank heze (getCurrentEpoch heze) indices := by
    intro indices
    unfold sortByCoreRank getCoreRank effectiveBalanceAt getValidator coreRank getSeed
      getRandaoMix
    rw [epoch, validators, mixes]
  have computed : ∀ core candidates, computeAttestingSet config post e core candidates =
      computeAttestingSet config heze e core candidates := by
    intro core candidates
    unfold computeAttestingSet computeOrbitIndices getSeed getRandaoMix
    rw [mixes]
  unfold computeUpgradeAttestingSet computeUpgradeAttestingSetWith computeUpgradeCore
    hezeUpgradeSet hezeCore hezeEligible
  simp only [candidates, read, sorted, computed]
  simp only [epoch, bind_assoc, pure_bind]

/-- The upgrade's sets are written on a PQ state at slot 80 with the registry of the common
state (`upgradeAttestingSets_exists_ok`). -/
theorem upgradeAttestingSets_ok {post : BeaconState Preset.minimal .pq}
    (validators : post.validators.data = heze.validators.data) (slot : post.slot = 80) :
    ∃ written, upgradeAttestingSets config post = .ok written := by
  have epoch : getCurrentEpoch post = 10 := by
    unfold getCurrentEpoch
    rw [slot]
    rfl
  exact upgradeAttestingSets_exists_ok (by rw [epoch]; decide) (by decide)
    (by rw [validators]; decide) (by decide +kernel) (by rw [validators]; decide +kernel) (by decide)

/-! ## The upgrade from `hezeWith key` -/

/-- The registry after the upgrade of `hezeWith key`: the validators of the common state.

Each holds the XMSS key and VRF root of its registration. -/
def registryWith (key : Vector UInt8 72) : Array Validator :=
  #[upgradePqKeys (some signerKey) signer, upgradePqKeys (some key) reserve]

/-- The registry after the upgrade has two validators. -/
theorem registryWith_size (key : Vector UInt8 72) : (registryWith key).size = 2 := rfl

/-- The registry after the upgrade, as a list. -/
theorem registryWith_toList (key : Vector UInt8 72) : (registryWith key).toList =
    [upgradePqKeys (some signerKey) signer, upgradePqKeys (some key) reserve] := rfl

/-- Both validators of `hezeWith key` are registered, so the upgrade keeps their records.

It writes the keys of their registrations. -/
theorem computeValidators_eq {key : Vector UInt8 72}
    (registered₀ : (pqRegisteredIndices (hezeWith key)).contains 0 = true)
    (registered₁ : (pqRegisteredIndices (hezeWith key)).contains 1 = true)
    (data : upgradeValidatorRegistrations (hezeWith key) = #[⟨0, signerKey⟩, ⟨1, key⟩])
    {delay : Epoch} {out : Array Validator}
    (ok : computeValidators delay (hezeWith key) = .ok out) : out = registryWith key := by
  have size : out.size = 2 := (computeValidators_spec ok).1
  have data₀ : upgradePqData (hezeWith key) 0 = some signerKey := by
    unfold upgradePqData
    rw [data]
    rfl
  have data₁ : upgradePqData (hezeWith key) 1 = some key := by
    unfold upgradePqData
    rw [data]
    rfl
  have first := computeValidators_registered (v := signer) ok rfl registered₀
  have second := computeValidators_registered (v := reserve) ok rfl registered₁
  rw [data₀] at first
  rw [data₁] at second
  apply Array.ext_getElem?
  intro i
  match i with
  | 0 => exact first
  | 1 => exact second
  | i + 2 =>
    have long : (registryWith key).size = 2 := rfl
    rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- The merged upgrade holds the window of its epoch, as `RingHolds.of_upgradeToPq` does. -/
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
  obtain ⟨versions, slot, hold⟩ := RingHolds.of_upgradeAttestingSets rfl setsOk (fun _ => rfl)
  refine RingHolds.window_eq ?_ (hold.of_setsKept .of_eq)
  simp only [getCurrentEpoch, slot]

/-- The upgrade to PQ of `hezeWith key` succeeds when the merge keeps it and both validators are
registered.

Validator 0 is active and at the cap of the draw, so the proposer draws end. -/
theorem upgrade_ok {key : Vector UInt8 72}
    (merged : mergeConsolidationRegistrations (hezeWith key) = .ok (hezeWith key))
    (registered₀ : (pqRegisteredIndices (hezeWith key)).contains 0 = true)
    (registered₁ : (pqRegisteredIndices (hezeWith key)).contains 1 = true)
    (data : upgradeValidatorRegistrations (hezeWith key) = #[⟨0, signerKey⟩, ⟨1, key⟩])
    (inRegistry : ∀ r ∈ ((hezeWith key).validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat < (hezeWith key).validators.data.size) :
    ∃ post, upgradeToPq config (hezeWith key) = .ok post := by
  have epoch : getCurrentEpoch (hezeWith key) = 10 := by
    show computeEpochAtSlot _ 80 = 10
    rfl
  have capped : ∀ v ∈ heze.validators.data,
      v.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by decide +kernel
  refine upgradeToPq_exists_ok (show ∀ v ∈ heze.validators.data,
      v.effectiveBalance ≤ Preset.minimal.MAX_EFFECTIVE_BALANCE_PQ by decide +kernel)
    (by decide) (by decide) (by decide)
    (show heze.balances.data.size = heze.validators.data.size from rfl) (show heze.validators.data.size ≤ 2 ^ 64 by decide)
    inRegistry (show 2 * balanceSum heze < 2 ^ 64 by decide +kernel)
    (by rw [epoch]; decide) (by decide) (by rw [epoch]; decide) (by decide) (by rw [epoch]; decide)
    (by rw [epoch]; decide) (by decide +kernel) (by decide) ?_
  · intro m mergeOk
    rw [merged, Except.ok.injEq] at mergeOk
    subst mergeOk
    refine ⟨show ∀ payment ∈ (heze.builderPendingPayments (by decide)).elements.toArray,
        payment.withdrawal.amount ≠ 0 →
          payment.withdrawal.builderIndex.toNat < (heze.builders (by decide)).data.size by
        decide +kernel,
      exists_ok_of_isOk (show (getBuilderPaymentQuorumThreshold heze).isOk = true by
        decide +kernel), ?_⟩
    · intro delay out outOk post validators mixes _ offset within
      have registry : post.validators.data = registryWith key :=
        validators.trans (computeValidators_eq registered₀ registered₁ data outOk)
      have few : post.validators.data.size ≤ 2 ^ 40 := by
        rw [registry, registryWith_size]
        decide
      -- The upgrade writes only keys, so each validator keeps its effective balance.
      have cappedPost : ∀ v ∈ post.validators.data,
          v.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by
        intro v member
        rw [← Array.mem_toList_iff, registry, registryWith_toList] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · rw [upgradePqKeys_effectiveBalance]
          exact capped signer (by simp [heze])
        · rw [upgradePqKeys_effectiveBalance]
          exact capped reserve (by simp [heze])
      have offsetLe : offset ≤ 1 := within
      rw [epoch]
      refine ⟨few, ProposersDrawEnd.of_atCap (drawFits_presets .pq).2 cappedPost
        ⟨upgradePqKeys (some signerKey) signer,
          by rw [← Array.mem_toList_iff, registry, registryWith_toList]; simp, ?_,
          fun _ => by rw [upgradePqKeys_slashed]; rfl,
          by rw [upgradePqKeys_effectiveBalance]; decide⟩ few⟩
      have cases : offset = 0 ∨ offset = 1 := by omega
      rcases cases with rfl | rfl <;> decide +kernel

theorem upgrade_okA : ∃ post, upgradeToPq config (hezeWith keyA) = .ok post :=
  upgrade_ok mergeA (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem upgrade_okB : ∃ post, upgradeToPq config (hezeWith keyB) = .ok post :=
  upgrade_ok mergeB (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- After the upgrade of `hezeWith key`, validator 1 holds `key`, the finalized checkpoint is the
common one, and both validators are the attesting candidates of epochs 10 and 11. -/
theorem candidate_after_upgrade {key : Vector UInt8 72}
    (merged : mergeConsolidationRegistrations (hezeWith key) = .ok (hezeWith key))
    (registered₀ : (pqRegisteredIndices (hezeWith key)).contains 0 = true)
    (registered₁ : (pqRegisteredIndices (hezeWith key)).contains 1 = true)
    (data : upgradeValidatorRegistrations (hezeWith key) = #[⟨0, signerKey⟩, ⟨1, key⟩])
    {post : BeaconState Preset.minimal .pq} (ok : upgradeToPq config (hezeWith key) = .ok post) :
    keyOf post 1 = some key ∧ post.finalizedCheckpoint = heze.finalizedCheckpoint ∧
      ∀ e ∈ [(10 : Epoch), 11], getAttestingCandidates post e = .ok [0, 1] := by
  obtain ⟨-, finalized⟩ := upgradeToPq_carries ok
  obtain ⟨m, mid, mergeOk, upgraded, midPost⟩ := upgradeToPq_merged ok
  rw [merged, Except.ok.injEq] at mergeOk
  subst mergeOk
  subst midPost
  obtain ⟨_, _, computed, -⟩ := upgradeToPqMerged_steps upgraded
  have registry := computeValidators_eq registered₀ registered₁ data computed
  refine ⟨?_, finalized, fun e member => ?_⟩
  · -- The record of validator 1 holds the XMSS key and the VRF root of `key`.
    have record : mid.validators.data[1]? = some (upgradePqKeys (some key) reserve) := by
      rw [registry, ← Array.getElem?_toList, registryWith_toList]
      rfl
    unfold keyOf
    show (mid.validators.data[(1 : ValidatorIndex).toNat]?).map _ = _
    rw [show ((1 : ValidatorIndex).toNat) = 1 from rfl, record, Option.map_some]
    refine congrArg some (Vector.ext fun i hi => ?_)
    simp only [upgradePqKeys, pqKey]
    by_cases low : i < 36
    · rw [Vector.getElem_append_left low, Vector.getElem_ofFn]
    · rw [Vector.getElem_append_right hi (by omega), Vector.getElem_extract]
      have back : 36 + (i - 36) = i := by omega
      simp only [back]
  · -- The upgrade writes only keys, so the candidates are those of the common state.
    unfold getAttestingCandidates
    rw [registry, registryWith_toList]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.filterMap_cons, List.filterMap_nil,
      isActiveValidator, upgradePqKeys_activationEpoch, upgradePqKeys_exitEpoch,
      upgradePqKeys_slashed]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl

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
