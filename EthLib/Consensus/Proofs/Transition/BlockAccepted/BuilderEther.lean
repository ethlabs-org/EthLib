module

public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ParentPayload
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseRun
public import EthLib.Consensus.Proofs.Transition.Totality.ChainBlock
-- The proofs use the private balances of the builders across an exit request.
import all EthLib.Consensus.Proofs.Transition.BuilderRequests
-- The proofs use the private frames of the steps of a block after its bid.
import all EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts

/-!
# Proofs: the balances of the builders grow by at most the builder deposits

Only a builder deposit raises the balance of a builder.

So the balances after a chain of blocks are at most those at its start plus all builder deposits.

One bound on that sum then rules out an overflow in every block of the chain.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- The Gwei that a block body deposits to builders, which a block can do from Gloas. -/
def blockBuilderDeposits (body : BeaconBlockBody preset fork) : Nat :=
  if gloas : .glamsterdam ≤ fork then
    (((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList.map
      (·.amount.toNat)).sum
  else 0

/-- When the balances of the builders fit with the deposits of a block, no deposit overflows. -/
theorem BuilderDepositsFit.of_sum {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (fits : builderBalanceSum state gloas + blockBuilderDeposits body < 2 ^ 64) :
    BuilderDepositsFit state gloas body := by
  rw [blockBuilderDeposits, dite_eq_left gloas] at fits
  refine ⟨Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fits, fun builder member => ?_⟩
  have one : builder.balance.toNat ≤ builderBalanceSum state gloas :=
    List.le_sum_of_mem (List.mem_map_of_mem (Array.mem_toList_iff.mpr member))
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right one _) fits

/-- Two states with the same builders have the same sum of balances. -/
private theorem builderBalanceSum_congr {gloas : .glamsterdam ≤ fork}
    (same : after.builders = state.builders) :
    builderBalanceSum after gloas = builderBalanceSum state gloas := by
  simp only [builderBalanceSum, same]

/-! ## The parts of a block -/

/-- A builder deposit raises the sum by at most its amount. -/
private theorem builderBalanceSum_deposit_le {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    builderBalanceSum after gloas ≤ builderBalanceSum state gloas + request.amount.toNat := by
  by_cases credential : isBuilderWithdrawalCredential request.withdrawalCredentials = true
  · by_cases izar : .izar ≤ fork
    · rcases builderBalanceSum_processBuilderDepositRequest_pq izar credential computed with
        raised | ⟨rfl, -⟩
      · exact Nat.le_of_eq raised
      · exact Nat.le_add_right _ _
    have before := Nat.lt_of_not_le izar
    -- Before Izar the deposit tops up a builder, adds one, or has an invalid signature.
    cases found : findBuilderByPubkey state gloas request.pubkey with
    | some index =>
      exact Nat.le_of_eq
        (builderBalanceSum_processBuilderDepositRequest_known before credential found computed)
    | none =>
      cases verdict : isValidBuilderDepositSignature config checks request with
      | error _ =>
        simp [processBuilderDepositRequest, credential, applyBuilderDepositRequest, found, verdict,
          izar, bind, Except.bind] at computed
      | ok valid =>
        cases valid
        · rw [processBuilderDepositRequest_of_invalid before found verdict] at computed
          cases computed
          exact Nat.le_add_right _ _
        · exact Nat.le_of_eq (builderBalanceSum_processBuilderDepositRequest_new before credential
            found verdict computed)
  · rw [processBuilderDepositRequest_of_not_builder (Bool.eq_false_iff.mpr credential)] at computed
    cases computed
    exact Nat.le_add_right _ _

/-- A list of builder deposits raises the sum by at most their amounts. -/
private theorem builderBalanceSum_deposits_le {gloas : .glamsterdam ≤ fork} :
    ∀ {requests : List BuilderDepositRequest} {state after : BeaconState preset fork},
      requests.foldlM (processBuilderDepositRequest config checks · gloas ·) state = .ok after →
      builderBalanceSum after gloas ≤
        builderBalanceSum state gloas + (requests.map (·.amount.toNat)).sum
  | [], _, _, computed => by
    cases computed
    exact Nat.le_refl _
  | request :: rest, state, after, computed => by
    rw [List.foldlM_cons] at computed
    obtain ⟨next, nextOk, restOk⟩ := bind_ok_iff.mp computed
    have first := builderBalanceSum_deposit_le nextOk
    have later := builderBalanceSum_deposits_le restOk
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A builder exit request keeps the sum. -/
private theorem builderBalanceSum_exit {gloas : .glamsterdam ≤ fork} {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    builderBalanceSum after gloas = builderBalanceSum state gloas := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · rfl
  · exact builderBalanceSum_initiateBuilderExit_pq exited

/-- The parent payload of a block raises the sum by at most its builder deposits. -/
private theorem builderBalanceSum_parentPayload_le {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    builderBalanceSum after gloas ≤
      builderBalanceSum state gloas + blockBuilderDeposits body := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, consolidated, funded, exited, registered, _, settledOk, depositsOk,
      withdrawalsOk, consolidationsOk, buildersOk, exitsOk, registeredOk, -, rfl⟩
  · exact Nat.le_add_right _ _
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  have kept : builderBalanceSum consolidated gloas = builderBalanceSum state gloas :=
    builderBalanceSum_congr (frame.builders.trans (settleParentPayment_builders settledOk))
  have raised := builderBalanceSum_deposits_le buildersOk
  have exits : builderBalanceSum exited gloas = builderBalanceSum funded gloas :=
    foldlM_ok_rel (fun a b : BeaconState preset fork =>
      builderBalanceSum b gloas = builderBalanceSum a gloas) (fun _ => rfl)
      (fun one two => two.trans one) (fun _ _ _ ok => builderBalanceSum_exit ok) exitsOk
  have last : builderBalanceSum registered gloas = builderBalanceSum exited gloas :=
    builderBalanceSum_congr (builderFrame_parentPqRegistrations registeredOk).builders
  -- From Izar no builder deposit of the payload is applied.
  have applied : (((body.parentExecutionRequests gloas).appliedBuilderDeposits gloas).toList.map
      (·.amount.toNat)).sum ≤
      (((body.parentExecutionRequests gloas).builderDeposits gloas).data.toList.map
        (·.amount.toNat)).sum := by
    unfold ExecutionRequests.appliedBuilderDeposits
    split <;> simp
  change builderBalanceSum registered gloas ≤ _
  rw [blockBuilderDeposits, dite_eq_left gloas]
  omega

/-- One withdrawal does not raise the sum. -/
private theorem builderBalanceSum_applyWithdrawal_le {gloas : .glamsterdam ≤ fork}
    {withdrawal : Withdrawal} (computed : applyWithdrawal state withdrawal = .ok after) :
    builderBalanceSum after gloas ≤ builderBalanceSum state gloas := by
  obtain ⟨run, ⟨named, inside, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · have found := getBuilder_eq_ok_iff.mp (run.builderOk named)
    have same : (state.builders gloas).data[(convertValidatorIndexToBuilderIndex
        withdrawal.validatorIndex).toNat] = run.builder := by
      simpa [Array.getElem?_eq_getElem inside] using found
    have less : (saturatingSub run.builder.balance withdrawal.amount).toNat ≤
        ((state.builders gloas).data[(convertValidatorIndexToBuilderIndex
          withdrawal.validatorIndex).toNat]).balance.toNat := by
      rw [same, toNat_saturatingSub]
      exact Nat.sub_le _ _
    exact Nat.le_of_add_le_add_right
      ((builderBalanceSum_putBuilder inside).trans_le (Nat.add_le_add_left less _))
  · exact Nat.le_of_eq (builderBalanceSum_congr (builderFrame_decreaseBalance lowered).builders)

/-- The withdrawals of a block do not raise the sum. -/
private theorem builderBalanceSum_processWithdrawals_le {gloas : .glamsterdam ≤ fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    builderBalanceSum after gloas ≤ builderBalanceSum state gloas :=
  processWithdrawals_of (fun a b => builderBalanceSum b gloas ≤ builderBalanceSum a gloas)
    (Nat.le_refl _) (fun _ applied => applyExpectedWithdrawals_of_setters
      (fun a b => builderBalanceSum b gloas ≤ builderBalanceSum a gloas) (fun _ => Nat.le_refl _)
      (fun one two => two.trans one) (fun ok => builderBalanceSum_applyWithdrawal_le ok)
      (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
      (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _) applied)
    computed

/-- **A block raises the balances of the builders by at most its builder deposits.** -/
theorem builderBalanceSum_processBlock_le {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    builderBalanceSum after gloas ≤
      builderBalanceSum state gloas + blockBuilderDeposits block.body := by
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, _, parentOk, headedOk, withdrawnOk,
    biddedOk, votedFrame, operatedOk, syncedFrame, -⟩ :=
    processBlock_gloas_steps gloas computed
  have paid := builderBalanceSum_parentPayload_le parentOk
  have header : headed.builders = parented.builders := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    rfl
  have lowered := builderBalanceSum_processWithdrawals_le (gloas := gloas) withdrawnOk
  -- Every step after the withdrawals keeps the builders.
  have kept : after.builders = withdrawn.builders := by
    rw [syncedFrame.builders, processOperations_builders gloas operatedOk,
      votedFrame.builders, processExecutionPayloadBid_builders gloas biddedOk]
  rw [builderBalanceSum_congr kept]
  rw [builderBalanceSum_congr header] at lowered
  exact lowered.trans paid

/-! ## Slots and upgrades -/

/-- From Gloas, an upgrade keeps the balances of the builders. -/
private theorem builderBalanceSum_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (early : .glamsterdam ≤ pre.fork)
    (late : .glamsterdam ≤ post.val.fork) :
    builderBalanceSum post.val.state late = builderBalanceSum pre.state early := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  -- Heze follows Gloas, and its upgrade carries the builders.
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  -- Izar follows Heze, and its upgrade keeps the balance of each builder.
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    dsimp only
    obtain ⟨-, -, paid, -⟩ := upgradeToIzar1880_builderFields upgraded
    obtain ⟨_, -, builders, -, -⟩ := buildersAndPayments_ok paid
    simp only [builderBalanceSum, builders, Array.toList_map, List.map_map]
    rfl
  -- No upgrade starts at Izar's own tag or after the complete Izar state.
  case izar | pq =>
    simp only [upgradeNext] at computed
    cases computed
  all_goals
    dsimp only at early
    exact absurd early (by decide)

/-- From Gloas, slots keep the balances of the builders, with their upgrades. -/
theorem builderBalanceSum_advanceSlotsAcross :
    ∀ (count : Nat) {forked next : ForkedBeaconState preset} (early : .glamsterdam ≤ forked.fork)
      (late : .glamsterdam ≤ next.fork),
      advanceSlotsAcross config checks count forked = .ok next →
      builderBalanceSum next.state late = builderBalanceSum forked.state early
  | 0, forked, next, early, late, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  | count + 1, forked, next, early, late, computed => by
    obtain ⟨reached, reachedOk, rest⟩ := bind_ok_iff.mp computed
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp reachedOk
    obtain ⟨since, same⟩ := processUpgrades_induction
      (property := fun upgraded : ForkedBeaconState preset =>
        ∃ since : .glamsterdam ≤ upgraded.fork,
          builderBalanceSum upgraded.state since = builderBalanceSum advanced early)
      (fun {_ post} ⟨since, same⟩ stepOk => ⟨Nat.le_trans since (Nat.le_of_lt post.property),
        (builderBalanceSum_upgradeNext stepOk since _).trans same⟩)
      (forked := ⟨forked.fork, advanced⟩) ⟨early, rfl⟩ upgraded
    rw [builderBalanceSum_advanceSlotsAcross count since late rest, same]
    simp only [builderBalanceSum, advanceSlot_builders early advancedOk]

/-- **An accepted block raises the balances of the builders by at most its deposits.**

The slots before the block are included, from Gloas on. -/
theorem builderBalanceSum_stateTransitionAcross_le
    {forked : ForkedBeaconState preset} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} (early : .glamsterdam ≤ forked.fork) (late : .glamsterdam ≤ fork)
    (computed : stateTransitionAcross config checks engine forked signed validateResult =
      .ok after) :
    builderBalanceSum after late ≤
      builderBalanceSum forked.state early + blockBuilderDeposits signed.message.body := by
  obtain ⟨advanced, -, advancedOk, -, blockOk⟩ := stateTransitionAcross_advanced computed
  rw [← builderBalanceSum_advanceSlotsAcross _ early late advancedOk]
  exact builderBalanceSum_processBlock_le blockOk

end EthLib.Consensus
