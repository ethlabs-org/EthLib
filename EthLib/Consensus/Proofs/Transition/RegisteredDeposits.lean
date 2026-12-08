module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock

/-!
# Proofs: every validator key comes from a deposit that the chain took in

Take a run from a Phase 0 genesis built from deposits.

Each key of its registry is the key of a deposit of the run.

The deposit check accepts that deposit, with the signature that the deposit carries.

From PQ a deposit of an XMSS key adds a validator without that check, so its key is an XMSS key.

From Electra each queued deposit is such a deposit, or it is for a key of the registry.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The deposit data of a deposit request: its key, credentials, amount and signature. -/
def DepositRequest.depositData (request : DepositRequest) : DepositData :=
  ⟨request.pubkey, request.withdrawalCredentials, request.amount, request.signature⟩

/-- The deposit data of a pending deposit, without the slot at which it joined the queue. -/
def PendingDeposit.depositData (deposit : PendingDeposit) : DepositData :=
  ⟨deposit.pubkey, deposit.withdrawalCredentials, deposit.amount, deposit.signature⟩

/-- The deposits that a block body carries. -/
def BlockDeposit (body : BeaconBlockBody preset fork) (data : DepositData) : Prop :=
  -- Before Heze, a deposit of the deposit contract.
  (∃ (before : fork < .hegota), ∃ deposit ∈ (body.deposits before).data, deposit.data = data) ∨
  -- From Electra, before Gloas, a deposit request of the block.
  (∃ (electra : .pectra ≤ fork ∧ fork < .glamsterdam),
    ∃ request ∈ (body.executionRequests electra).deposits.data, request.depositData = data) ∨
  -- From Gloas, a deposit request of the payload of the parent block.
  (∃ (gloas : .glamsterdam ≤ fork),
    ∃ request ∈ (body.parentExecutionRequests gloas).deposits.data, request.depositData = data)

/-- The deposits that a step of a run takes in: those of its block, if it applies one. -/
def Step.Deposit : {x y : ForkedBeaconState preset} → Step config checks x y → DepositData → Prop
  | _, _, .slot _, _ => False
  | _, _, .block _ signed _ _, data => BlockDeposit signed.message.body data

/-- The deposits that a run takes in, through the blocks that it applies. -/
def Run.Deposit {first : ForkedBeaconState preset} :
    {last : ForkedBeaconState preset} → Run config checks first last → DepositData → Prop
  | _, .nil, _ => False
  | _, .snoc pre step, data => pre.Deposit data ∨ step.Deposit data

/-- A run that is two runs one after the other takes in the deposits of both. -/
theorem Run.deposit_append {first middle last : ForkedBeaconState preset}
    (pre : Run config checks first middle) (tail : Run config checks middle last)
    {data : DepositData} :
    (pre.append tail).Deposit data ↔ pre.Deposit data ∨ tail.Deposit data := by
  induction tail with
  | nil => simp [Run.append, Run.Deposit]
  | snoc tail step ih =>
    simp only [Run.append, Run.Deposit, ih, or_assoc]

/-- Each key of the registry is the key of a deposit among the inputs.

The deposit check accepts that deposit, or the state is at PQ and the key is an XMSS key.

Each queued deposit is one of them or is for a key of the registry. -/
structure DepositsWitnessed (config : Config) (checks : SignatureChecks)
    (inputs : DepositData → Prop) (state : BeaconState preset fork) : Prop where
  -- Each key of the registry is the key of a deposit among the inputs.
  --
  -- The deposit check accepts that deposit.
  --
  -- From PQ a deposit of an XMSS key needs no check, so its key may instead be an XMSS key.
  keys : ∀ key ∈ validatorKeys state, ∃ data, inputs data ∧ data.pubkey = key ∧
    (isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
      data.signature = .ok true ∨ (.pq ≤ fork ∧ PqDepositIdentity.isXmssPubkey key = true))
  -- From Electra each queued deposit is a deposit among the inputs, or for a key of the registry.
  queued : ∀ (electra : .pectra ≤ fork), ∀ deposit ∈ (state.pendingDeposits electra).data,
    inputs deposit.depositData ∨ deposit.pubkey ∈ validatorKeys state

/-- The property holds for any larger set of inputs. -/
theorem DepositsWitnessed.mono {inputs larger : DepositData → Prop}
    {state : BeaconState preset fork} (held : DepositsWitnessed config checks inputs state)
    (sub : ∀ data, inputs data → larger data) : DepositsWitnessed config checks larger state where
  keys key member :=
    let ⟨data, input, key, accepted⟩ := held.keys key member
    ⟨data, sub data input, key, accepted⟩
  queued electra deposit member := (held.queued electra deposit member).imp (sub _) id

/-! ## The relation that a step keeps -/

/-- The keys stay from one state to the next, and the witnesses of the first carry over. -/
private def Kept (config : Config) (checks : SignatureChecks) (inputs : DepositData → Prop)
    {f g : Fork} (state : BeaconState preset f) (after : BeaconState preset g) : Prop :=
  (∀ key ∈ validatorKeys state, key ∈ validatorKeys after) ∧
    (DepositsWitnessed config checks inputs state → DepositsWitnessed config checks inputs after)

variable {inputs : DepositData → Prop}

private theorem Kept.refl {f : Fork} (state : BeaconState preset f) :
    Kept config checks inputs state state :=
  ⟨fun _ member => member, id⟩

private theorem Kept.trans {f g h : Fork} {first : BeaconState preset f}
    {second : BeaconState preset g} {third : BeaconState preset h}
    (one : Kept config checks inputs first second) (two : Kept config checks inputs second third) :
    Kept config checks inputs first third :=
  ⟨fun key member => two.1 key (one.1 key member), fun held => two.2 (one.2 held)⟩

/-- A step that keeps the keys, and whose queue holds only old entries and keys of the registry.

The step does not move the fork back, so a key of a PQ state stays a key of a PQ state. -/
private theorem Kept.of_queue {f g : Fork} {state : BeaconState preset f}
    {after : BeaconState preset g} (forward : f ≤ g)
    (keys : validatorKeys after = validatorKeys state)
    (queue : ∀ (electra : .pectra ≤ g), ∀ deposit ∈ (after.pendingDeposits electra).data,
      (∃ early : .pectra ≤ f, deposit ∈ (state.pendingDeposits early).data) ∨
        deposit.pubkey ∈ validatorKeys after) :
    Kept config checks inputs state after := by
  refine ⟨fun key member => keys ▸ member, fun held => ⟨fun key member => ?_, ?_⟩⟩
  · obtain ⟨data, input, same, accepted⟩ := held.keys key (keys ▸ member)
    exact ⟨data, input, same, accepted.imp_right fun ⟨pq, xmss⟩ =>
      ⟨Nat.le_trans pq forward, xmss⟩⟩
  · intro electra deposit member
    rcases queue electra deposit member with ⟨early, old⟩ | registered
    · exact (held.queued early deposit old).imp_right fun inside => keys ▸ inside
    · exact .inr registered

/-- A step of one fork that keeps the keys and the queue. -/
private theorem Kept.of_same {state after : BeaconState preset fork}
    (keys : validatorKeys after = validatorKeys state)
    (queue : after.pendingDeposits = state.pendingDeposits) :
    Kept config checks inputs state after :=
  .of_queue (Nat.le_refl _) keys fun electra _ member => .inl ⟨electra, queue ▸ member⟩

/-- A step that keeps the registry and the queue. -/
private theorem Kept.of_validators {state after : BeaconState preset fork}
    (validators : after.validators = state.validators := by rfl)
    (queue : after.pendingDeposits = state.pendingDeposits := by rfl) :
    Kept config checks inputs state after :=
  .of_same (by unfold validatorKeys; rw [validators]) queue

/-- A step to a later fork that carries the registry, and the queue when both forks have one. -/
private theorem Kept.of_carried {f g : Fork} {state : BeaconState preset f}
    {after : BeaconState preset g} (forward : f ≤ g)
    (validators : after.validators.data = state.validators.data)
    (queue : ∀ electra : .pectra ≤ g, ∃ early : .pectra ≤ f,
      (after.pendingDeposits electra).data = (state.pendingDeposits early).data) :
    Kept config checks inputs state after :=
  .of_queue forward (by unfold validatorKeys; rw [validators]) fun electra deposit member =>
    let ⟨early, same⟩ := queue electra
    .inl ⟨early, same ▸ member⟩

/-- A step in a frame that keeps the size of the registry and the queue. -/
private theorem Kept.of_frame {state after : BeaconState preset fork}
    (kept : Frame state after ∧ LoadKept state after) : Kept config checks inputs state after :=
  .of_same (validatorKeys_eq_of_prefix_size kept.1.pubkeysPrefix kept.2.1) kept.2.2

/-- The steps of an epoch and of a block that keep the registry and the queue, in a frame. -/
private theorem keptLaws :
    EpochStepLaws (fun state after : BeaconState preset fork =>
      BlockFrame state after ∧ LoadKept state after) :=
  blockEpochFrameLaws.toEpochStepLaws.and loadKeptLaws

/-- A new validator with the key of a deposit among the inputs.

The deposit check accepts the deposit, or the state is at PQ and the key is an XMSS key. -/
private theorem Kept.addValidator {state after : BeaconState preset fork} {pubkey : BLSPubkey}
    {credentials : Bytes32} {amount : Gwei}
    (added : addValidatorToRegistry state pubkey credentials amount = .ok after)
    (witness : ∃ data, inputs data ∧ data.pubkey = pubkey ∧
      (isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true ∨ (.pq ≤ fork ∧ PqDepositIdentity.isXmssPubkey pubkey = true))) :
    Kept config checks inputs state after := by
  have keys : validatorKeys after = validatorKeys state ++ [pubkey] := by
    simp [validatorKeys, addValidatorToRegistry_validators_eq_push added, getValidatorFromDeposit]
  have queue := addValidatorToRegistry_pendingDeposits added
  refine ⟨fun key member => by rw [keys]; exact List.mem_append_left _ member,
    fun held => ⟨fun key member => ?_, fun electra deposit member => ?_⟩⟩
  · rw [keys, List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact held.keys key old
    · exact witness
  · rw [queue] at member
    rw [keys]
    exact (held.queued electra deposit member).imp_right (List.mem_append_left _)

/-- A step that keeps the keys and puts one deposit at the end of the queue.

The deposit is among the inputs, or it is for a key of the registry. -/
private theorem Kept.push {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (keys : validatorKeys after = validatorKeys state) (electra : .pectra ≤ fork)
    (pushed : (after.pendingDeposits electra).data =
      (state.pendingDeposits electra).data.push deposit)
    (source : inputs deposit.depositData ∨ deposit.pubkey ∈ validatorKeys state) :
    Kept config checks inputs state after := by
  refine ⟨fun key member => keys ▸ member, fun held => ⟨fun key member => ?_, ?_⟩⟩
  · exact held.keys key (keys ▸ member)
  · intro early queued member
    rw [pushed, Array.mem_push] at member
    rw [keys]
    rcases member with old | rfl
    · exact held.queued early queued old
    · exact source

/-! ## Deposits -/

/-- A pending deposit among the inputs, or for a key of the registry. -/
private theorem Kept.applyPendingDeposit {state after : BeaconState preset fork}
    {deposit : PendingDeposit}
    (computed : Consensus.applyPendingDeposit config checks state deposit = .ok after)
    (source : inputs deposit.depositData ∨ deposit.pubkey ∈ validatorKeys state) :
    Kept config checks inputs state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨⟨fresh, accepted⟩, added⟩
  · exact .refl _
  · exact .of_validators (increaseBalance_validators raised) (loadKeptLaws.increaseBalance raised).2
  · rcases source with input | registered
    · exact .addValidator added ⟨deposit.depositData, input, rfl, .inl accepted⟩
    · exact absurd registered fresh

/-- A deposit among the inputs. -/
private theorem Kept.applyDeposit {state after : BeaconState preset fork} {pubkey : BLSPubkey}
    {credentials : Bytes32} {amount : Gwei} {signature : BLSSignature}
    (computed : Consensus.applyDeposit config checks state pubkey credentials amount signature =
      .ok after)
    (source : inputs ⟨pubkey, credentials, amount, signature⟩) :
    Kept config checks inputs state after := by
  rcases applyDeposit_cases computed with rfl | ⟨electra, middle, pending, added, pushed, rfl⟩ |
    ⟨_, applied⟩
  · exact .refl _
  · have first : Kept config checks inputs state middle := by
      rcases added with rfl | ⟨accepted, added⟩
      · exact .refl _
      · exact .addValidator added ⟨_, source, rfl, .inl accepted⟩
    exact first.trans (.push rfl electra pushed (.inl source))
  · exact .applyPendingDeposit applied (.inl source)

/-- A deposit of a block, when its data is among the inputs. -/
private theorem Kept.processDeposit {before : fork < .hegota} {deposit : Deposit}
    {state after : BeaconState preset fork}
    (computed : Consensus.processDeposit config checks before state deposit = .ok after)
    (source : inputs deposit.data) : Kept config checks inputs state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  exact (Kept.of_validators (after := { state with eth1DepositIndex := fun _ => next })).trans
    (.applyDeposit applied source)

/-- A deposit request among the inputs. -/
private theorem Kept.processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    {state after : BeaconState preset fork}
    (computed : Consensus.processDepositRequest state electra request = .ok after)
    (source : inputs request.depositData) : Kept config checks inputs state after := by
  have keys : validatorKeys after = validatorKeys state := by
    unfold validatorKeys
    rw [(processDepositRequest_registry_balances computed).1]
  -- From PQ a request that its preregistration rejects leaves the state unchanged.
  rcases processDepositRequest_unchanged_or_push computed with rfl | pushed
  · exact .refl _
  · exact .push keys electra pushed (.inl source)

/-- The excess balance of a validator waits as a deposit for its key. -/
private theorem Kept.queueExcessActiveBalance {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {state after : BeaconState preset fork}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    Kept config checks inputs state after := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps computed
  -- The registry stays, so the keys stay.
  have keys : validatorKeys run.result = validatorKeys state := by
    unfold validatorKeys
    rw [run.result_writes]
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  -- With an excess, the deposit that the run appends carries the key of a registered validator.
  · apply Kept.push keys electra
    · rw [run.pendingDeposits_result, ite_eq_left above]
      exact appendWithinLimit_data (run.pendingOk above)
    · exact .inr (List.mem_map.mpr ⟨run.validator,
        Array.mem_toList_iff.mpr (mem_of_getValidator (run.validatorOk above)), rfl⟩)
  -- Without an excess the queue stays.
  · exact .of_same keys (funext fun _ => by rw [run.pendingDeposits_result, ite_eq_right above])

/-- A switch to compounding credentials keeps the keys and queues the excess for its key. -/
private theorem Kept.switchToCompoundingValidator {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {state after : BeaconState preset fork}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    Kept config checks inputs state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  have queue : run.switched.pendingDeposits = state.pendingDeposits := by
    obtain ⟨_, switched⟩ := setValidator_ok run.switchedOk
    rw [switched]
    rfl
  exact (Kept.of_same (validatorKeys_setValidator run.switchedOk run.validatorOk rfl) queue).trans
    (.queueExcessActiveBalance run.queuedOk)

/-- A consolidation request keeps the keys, and may queue an excess for a key of the registry. -/
private theorem Kept.processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} {state after : BeaconState preset fork}
    (computed : Consensus.processConsolidationRequest config state electra request = .ok after) :
    Kept config checks inputs state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, accepted, queued⟩
  · exact .refl _
  · exact .switchToCompoundingValidator switched
  · exact .of_frame ⟨(frame_queueConsolidation accepted.sourceAt queued).toFrame,
      loadKept_queueConsolidation queued⟩

/-- A withdrawal request keeps the registry keys and the queue. -/
private theorem Kept.processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest} {state after : BeaconState preset fork}
    (computed : Consensus.processWithdrawalRequest config state electra request = .ok after) :
    Kept config checks inputs state after :=
  .of_frame ⟨(frame_processWithdrawalRequest computed).toFrame,
    loadKept_processWithdrawalRequest computed⟩

/-- A fold whose each step keeps the relation, given that its item is in the list. -/
private theorem Kept.foldlM {α : Type}
    {step : BeaconState preset fork → α → Except TransitionError _}
    {items : List α} (each : ∀ s x t, x ∈ items → step s x = .ok t → Kept config checks inputs s t)
    {state after : BeaconState preset fork} (computed : items.foldlM step state = .ok after) :
    Kept config checks inputs state after :=
  foldlM_ok_invariant_of_mem (Kept config checks inputs state)
    (fun _ x _ member prior ok => prior.trans (each _ x _ member ok)) (.refl _) computed

/-- From Electra through Fulu, the requests of a block whose deposit requests are among the inputs.
-/
private theorem Kept.processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam} {state after : BeaconState preset fork}
    (computed : Consensus.processExecutionRequests config state body electra = .ok after)
    (sub : ∀ data, BlockDeposit body data → inputs data) :
    Kept config checks inputs state after := by
  simp only [Consensus.processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := computed
  exact (Kept.foldlM (fun _ request _ member ok => .processDepositRequest ok
      (sub _ (.inr (.inl ⟨electra, request, Array.mem_toList_iff.mp member, rfl⟩))))
      depositsOk).trans <|
    (Kept.foldlM (fun _ _ _ _ ok => .processWithdrawalRequest ok) withdrawalsOk).trans
      (Kept.foldlM (fun _ _ _ _ ok => .processConsolidationRequest ok) consolidationsOk)

/-- From PQ, a fast exit of a reserve validator keeps the keys and the queue. -/
private theorem Kept.initiateReserveExit {forkEpoch : Epoch} {index : ValidatorIndex}
    {exited : Bool} {state after : BeaconState preset fork}
    (computed : PqDeposits.initiateReserveExit forkEpoch state index = .ok (after, exited)) :
    Kept config checks inputs state after := by
  unfold PqDeposits.initiateReserveExit at computed
  rw [bind_ok_iff] at computed
  obtain ⟨v, found, computed⟩ := computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨_, -, _, set, rfl, -⟩ := computed
    have keys := validatorKeys_setValidator set found rfl
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact .of_same keys rfl
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, -⟩ := computed
    exact .refl _

/-- From PQ, an exit that a payload requests by an XMSS key keeps the keys and the queue. -/
private theorem Kept.processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest} {state after : BeaconState preset fork}
    (computed : Consensus.processVoluntaryExitRequest config state pq request = .ok after) :
    Kept config checks inputs state after := by
  unfold Consensus.processVoluntaryExitRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact .refl _)
    | (have kept := keptLaws.initiateValidatorExit (liftAccessor_ok.mp computed)
       exact .of_frame ⟨kept.1.toFrame, kept.2⟩)
    | (obtain rfl := Except.ok.inj computed
       exact Kept.initiateReserveExit (exited := _) (liftAccessor_ok.mp (by assumption)))

/-- From PQ, a preregistration that a payload requests writes only the preregistrations. -/
private theorem Kept.processValidatorPreregistrationRequest {pq : .pq ≤ fork}
    {request : ValidatorPreregistrationRequest} {state after : BeaconState preset fork}
    (computed : Consensus.processValidatorPreregistrationRequest state pq request = .ok after) :
    Kept config checks inputs state after := by
  unfold Consensus.processValidatorPreregistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact .of_validators)

/-- From Gloas, the payload of the parent block, whose deposit requests are among the inputs.

From PQ its preregistrations and exit requests keep the keys, as Heze's registrations do. -/
private theorem Kept.processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {state after : BeaconState preset fork}
    (computed : Consensus.processParentExecutionPayload config checks state gloas body = .ok after)
    (sub : ∀ data, BlockDeposit body data → inputs data) :
    Kept config checks inputs state after := by
  rcases processParentExecutionPayload_cases computed with rfl | applied
  · exact .refl _
  obtain ⟨settled, requested, _, settledOk, requestedOk, -, rfl⟩ :=
    applyParentExecutionPayload_writes applied
  have zero : Kept config checks inputs state settled := by
    rw [settleParentPayment_eq settledOk]
    exact .of_validators
  simp only [processParentRequests, bind_ok_iff, ← Array.foldlM_toList] at requestedOk
  obtain ⟨_, depositsOk, _, withdrawalsOk, _, consolidationsOk, _, buildersOk, exited, exitsOk,
    rest⟩ := requestedOk
  have one := Kept.foldlM (inputs := inputs) (config := config) (checks := checks)
    (fun _ request _ member ok => .processDepositRequest ok
      (sub _ (.inr (.inr ⟨gloas, request, Array.mem_toList_iff.mp member, rfl⟩)))) depositsOk
  have two := Kept.foldlM (inputs := inputs) (config := config) (checks := checks)
    (fun _ _ _ _ ok => .processWithdrawalRequest ok) withdrawalsOk
  have three := Kept.foldlM (inputs := inputs) (config := config) (checks := checks)
    (fun _ _ _ _ ok => .processConsolidationRequest ok) consolidationsOk
  have four := Kept.foldlM (inputs := inputs) (config := config) (checks := checks)
    (fun _ _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
      exact .of_validators) buildersOk
  have five := Kept.foldlM (inputs := inputs) (config := config) (checks := checks)
    (fun _ _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact .of_validators) exitsOk
  -- The last requests, then the marks of the payload, keep the keys and the queue.
  have six : Kept config checks inputs exited requested := by
    split at rest
    · simp only [bind_ok_iff] at rest
      obtain ⟨_, preregisteredOk, exitedOk⟩ := rest
      exact (Kept.foldlM (fun _ _ _ _ ok => .processValidatorPreregistrationRequest ok)
        (by simpa only [← Array.foldlM_toList] using preregisteredOk)).trans
        (Kept.foldlM (fun _ _ _ _ ok => .processVoluntaryExitRequest ok)
          (by simpa only [← Array.foldlM_toList] using exitedOk))
    · obtain ⟨_, _, rfl⟩ := processParentPqRegistrations_eq rest
      exact .of_validators
  exact zero.trans (one.trans (two.trans (three.trans (four.trans (five.trans
    (six.trans .of_validators))))))

/-! ## Blocks -/

/-- A block whose deposits are among the inputs. -/
private theorem Kept.processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {state after : BeaconState preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after)
    (sub : ∀ data, BlockDeposit block.body data → inputs data) :
    Kept config checks inputs state after := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  -- The steps before the operations: the parent payload from Gloas, then the header and the rest.
  have head : Kept config checks inputs state input :=
    started.step_of (Kept config checks inputs) Kept.refl Kept.trans
      (fun _ paid => .processParentExecutionPayload paid sub)
      (fun headed => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact .of_validators)
      (fun _ executed => .of_frame ⟨(frame_processBlockExecution executed).toFrame,
        loadKept_processBlockExecution executed⟩)
      (fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact .of_validators)
      (fun _ voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        rw [← rest]
        exact .of_validators)
  -- The operations keep the relation, apart from the deposits and the requests.
  have operations : Kept config checks inputs input last := by
    have proposer {s t : BeaconState preset fork} {slashing : ProposerSlashing fork}
        (ok : processProposerSlashing config checks s slashing = .ok t) :
        Frame s t ∧ LoadKept s t :=
      ⟨(frame_processProposerSlashing ok).toFrame, loadKept_processProposerSlashing ok⟩
    rcases processOperations_cut_of (fun s t => Frame s t ∧ LoadKept s t)
        (fun s => ⟨Frame.refl s, LoadKept.refl s⟩)
        (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩) proposer
        (fun ok => ⟨(frame_processAttesterSlashing ok).toFrame,
          loadKept_processAttesterSlashing ok⟩)
        (fun ok => ⟨frame_processAttestation ok, loadKept_processAttestation ok⟩)
        (fun ok => ⟨(frame_processVoluntaryExit ok).toFrame, loadKeptLaws.processVoluntaryExit ok⟩)
        (fun ok => ⟨(frame_processBlsToExecutionChange ok).toFrame,
          loadKeptLaws.processBlsToExecutionChange ok⟩) operated with
      ⟨_, same⟩ | ⟨_, attested, deposited, changed, before, depositedOk, changes, requestsOk⟩
    · exact .of_frame same
    have deposits : Kept config checks inputs attested deposited :=
      Kept.foldlM (fun _ deposit _ member ok => .processDeposit ok
        (sub _ (.inl ⟨_, deposit, Array.mem_toList_iff.mp member, rfl⟩))) depositedOk
    have requests : Kept config checks inputs changed last := by
      split at requestsOk
      · exact .processExecutionRequests requestsOk sub
      · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
        exact requestsOk ▸ .refl _
    exact (Kept.of_frame before).trans (deposits.trans ((Kept.of_frame changes).trans requests))
  -- From Altair the sync aggregate changes only balances.
  have sync : Kept config checks inputs last after := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact .of_validators
    · cases synced
      exact .refl _
  exact head.trans (operations.trans sync)

/-! ## Epochs -/

/-- A pending deposit keeps the queue. -/
private theorem applyPendingDeposit_pendingDeposits {state after : BeaconState preset fork}
    {deposit : PendingDeposit}
    (computed : Consensus.applyPendingDeposit config checks state deposit = .ok after) :
    after.pendingDeposits = state.pendingDeposits := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · rfl
  · exact (loadKeptLaws.increaseBalance raised).2
  · exact addValidatorToRegistry_pendingDeposits added

/-- From PQ, a pending deposit keeps the queue.

With its data among the inputs or its key in the registry, it also keeps the relation.

A deposit to a new key adds a validator only with a valid deposit signature or an XMSS key. -/
private theorem Kept.applyPendingDepositPq {pq : .pq ≤ fork}
    {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (computed : Consensus.applyPendingDepositPq config checks state pq deposit = .ok after) :
    after.pendingDeposits = state.pendingDeposits ∧
      (inputs deposit.depositData ∨ deposit.pubkey ∈ validatorKeys state →
        Kept config checks inputs state after) := by
  -- A step that the laws of the epoch steps cover keeps the keys and the queue.
  have ofLaws {s t : BeaconState preset fork} (kept : BlockFrame s t ∧ LoadKept s t) :
      t.pendingDeposits = s.pendingDeposits ∧ Kept config checks inputs s t :=
    ⟨kept.2.2, .of_frame ⟨kept.1.toFrame, kept.2⟩⟩
  have compose {s m t : BeaconState preset fork}
      (one : m.pendingDeposits = s.pendingDeposits ∧ Kept config checks inputs s m)
      (two : t.pendingDeposits = m.pendingDeposits ∧ Kept config checks inputs m t) :
      t.pendingDeposits = s.pendingDeposits ∧ Kept config checks inputs s t :=
    ⟨two.1.trans one.1, one.2.trans two.2⟩
  unfold Consensus.applyPendingDepositPq at computed
  dsimp only at computed
  split at computed
  · -- A known key: the balance rises, then a replacement may book its validator.
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, top⟩ := computed
    unfold PqDeposits.applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    obtain ⟨_, _, rest⟩ := bind_ok_iff.mp rest
    have raised := ofLaws (keptLaws.increaseBalance credit)
    dsimp only at rest
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replace, rfl⟩ := rest
      have booked :=
        compose raised (ofLaws (keptLaws.toEpochBaseLaws.pqReplace (pq := pq) replace).1)
      exact ⟨booked.1, fun _ => booked.2⟩
    · cases rest
      exact ⟨raised.1, fun _ => raised.2⟩
  · -- No validator has the key, so the source of the deposit is its data among the inputs.
    rename_i absent
    have fresh : deposit.pubkey ∉ validatorKeys state := by
      have none : state.validators.data.findIdx? (·.pubkey == deposit.pubkey) = none := by
        cases h : state.validators.data.findIdx? (·.pubkey == deposit.pubkey) <;> grind
      simp only [Array.findIdx?_eq_none_iff, beq_eq_false_iff_ne] at none
      simpa [validatorKeys, List.mem_map] using none
    obtain ⟨creates, created, rest⟩ := bind_ok_iff.mp computed
    cases creates
    · cases rest
      exact ⟨rfl, fun _ => .refl _⟩
    simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨index, -, added, add, v, found, branch⟩ := rest
    -- A new validator needs a valid deposit signature, unless its key is an XMSS key.
    have admitted : isValidDepositSignature config checks deposit.pubkey
        deposit.withdrawalCredentials deposit.amount deposit.signature = .ok true ∨
        (.pq ≤ fork ∧ PqDepositIdentity.isXmssPubkey deposit.pubkey = true) := by
      unfold PqDepositIdentity.createsValidator PqDepositIdentity.isXmssDeposit at created
      split at created
      · simp [pure, Except.pure] at created
      split at created
      · rename_i xmss
        exact .inr ⟨pq, xmss⟩
      · exact .inl created
    -- A new validator that takes no seat starts to exit at once, which keeps its key.
    have fastExit {t} (exit : (do
        let w ← liftAccessor (liftArith (Uint64.addChecked (getCurrentEpoch state)
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
        liftAccessor (added.setValidator index
          { v with exitEpoch := getCurrentEpoch state, withdrawableEpoch := w })) = .ok t) :
        t.pendingDeposits = added.pendingDeposits ∧ Kept config checks inputs added t := by
      simp only [bind_ok_iff, liftAccessor_ok] at exit
      obtain ⟨_, _, set⟩ := exit
      have keys := validatorKeys_setValidator set found rfl
      obtain ⟨_, rfl⟩ := setValidator_ok set
      exact ⟨rfl, .of_same keys rfl⟩
    -- After the new validator: a seat and the registration of its XMSS key, or a fast exit.
    have tail : after.pendingDeposits = added.pendingDeposits ∧
        Kept config checks inputs added after := by
      split at branch
      · simp only [bind_ok_iff, liftAccessor_ok] at branch
        obtain ⟨_, _, ⟨scheduled, won⟩, replace, finish⟩ := branch
        cases won
        · exact fastExit finish
        cases finish
        exact compose (ofLaws (keptLaws.toEpochBaseLaws.pqReplace (pq := pq) replace).1)
          ⟨rfl, .of_validators⟩
      · exact fastExit branch
    exact ⟨tail.1.trans (addValidatorToRegistry_pendingDeposits add), fun source =>
      (Kept.addValidator add ⟨deposit.depositData, source.resolve_right fresh, rfl,
        admitted⟩).trans tail.2⟩

/-- The pending deposits of an epoch apply deposits of the queue, and keep the others queued.

Each deposit applied keeps the queue, and keeps the relation when its source is known. -/
private theorem Kept.processPendingDeposits {electra : .pectra ≤ fork}
    {applyOne : BeaconState preset fork → PendingDeposit →
      Except TransitionError (BeaconState preset fork)}
    {state after : BeaconState preset fork}
    (each : ∀ {s t} {d : PendingDeposit}, applyOne s d = .ok t →
      t.pendingDeposits = s.pendingDeposits ∧
        (inputs d.depositData ∨ d.pubkey ∈ validatorKeys s → Kept config checks inputs s t))
    (grows : ∀ key ∈ validatorKeys state, key ∈ validatorKeys after)
    (computed : Consensus.processPendingDeposits config checks state electra applyOne = .ok after) :
    Kept config checks inputs state after := by
  refine ⟨grows, fun held => ?_⟩
  -- Along the applied deposits the queue stays, so each applied deposit is one of the queue.
  obtain ⟨mid, pending, carried, kept, inside, rfl⟩ := processPendingDeposits_of_mem
    (fun s t => s.pendingDeposits = state.pendingDeposits →
      t.pendingDeposits = state.pendingDeposits ∧
        (DepositsWitnessed config checks inputs s → DepositsWitnessed config checks inputs t))
    (fun _ same => ⟨same, id⟩)
    (fun one two same =>
      let ⟨middle, first⟩ := one same
      let ⟨last, second⟩ := two middle
      ⟨last, second ∘ first⟩)
    (fun member ok same => by
      obtain ⟨queue, step⟩ := each ok
      refine ⟨queue.trans same, fun witnessed => (step ?_).2 witnessed⟩
      exact witnessed.queued electra _ (by rw [same]; exact member))
    computed
  have next := ((kept rfl).2 held)
  -- The new queue holds deposits of the old queue only.
  refine ⟨next.keys, fun early deposit member => ?_⟩
  exact (held.queued electra deposit (inside deposit member)).imp_right (grows _)

/-- The pending deposits of an epoch keep the relation, with the applicator of their fork. -/
private theorem Kept.processPendingDepositsAtFork {electra : .pectra ≤ fork}
    {state after : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after) :
    Kept config checks inputs state after := by
  -- The keys grow, as in every frame of the epoch steps.
  have grows : ∀ key ∈ validatorKeys state, key ∈ validatorKeys after := fun _ member =>
    (mutatorEpochFrameLaws.toEpochFrameBaseLaws.processPendingDepositsAtFork
      computed).pubkeysPrefix.subset member
  unfold Consensus.processPendingDepositsAtFork at computed
  split at computed
  · exact .processPendingDeposits (fun ok => Kept.applyPendingDepositPq ok) grows computed
  · exact .processPendingDeposits
      (fun ok => ⟨applyPendingDeposit_pendingDeposits ok, Kept.applyPendingDeposit ok⟩)
      grows computed

/-- An epoch keeps the relation. -/
private theorem Kept.processEpoch {state after : BeaconState preset fork}
    (computed : Consensus.processEpoch config checks state = .ok after) :
    Kept config checks inputs state after := by
  refine (processEpoch_trace computed).transport (Kept config checks inputs) Kept.refl
    (fun one two => one.trans two) fun stage _ _ _ ok => ?_
  have edge := EpochStage.action_cases.mp ok
  cases stage
  case justification =>
    simp only [EpochStage.Edge] at edge
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · exact .refl _
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      exact .of_validators (by rw [← rest]) (by rw [← rest])
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact .processPendingDepositsAtFork edge
    · exact edge ▸ .refl _
  case payments =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact .of_validators
    · exact edge ▸ .refl _
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact edge ▸ .of_validators
    · have kept := keptLaws.processParticipationRecordUpdates edge
      exact .of_frame ⟨kept.1.toFrame, kept.2⟩
  all_goals
    have kept := keptLaws.epochEdge (by simp) ok
    exact .of_frame ⟨kept.1.toFrame, kept.2⟩

/-- A slot keeps the relation. -/
private theorem Kept.advanceSlot {state after : BeaconState preset fork}
    (computed : Consensus.advanceSlot config checks state = .ok after) :
    Kept config checks inputs state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have first : Kept config checks inputs state run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact .of_validators
  have second : Kept config checks inputs run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact .processEpoch epochedOk
    · rw [same]
      exact .refl _
  exact first.trans (second.trans .of_validators)

/-! ## Upgrades -/

/-- A validator not yet active waits as a deposit for its key. -/
private theorem Kept.queuePreActivation {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {state after : BeaconState preset fork}
    (computed : Consensus.queuePreActivation state electra index = .ok after) :
    Kept config checks inputs state after := by
  simp only [Consensus.queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨validator, found, _, -, _, appended, _, balanced, _, set, rfl⟩ := computed
  obtain ⟨_, rfl⟩ := setBalance_ok balanced
  have keys := validatorKeys_setValidator (old := validator) set found rfl
  exact .push keys electra (appendWithinLimit_data appended)
    (.inr (List.mem_map.mpr ⟨validator, Array.mem_toList_iff.mpr (mem_of_getValidator found),
      rfl⟩))

/-- A validator with compounding credentials waits with its excess as a deposit for its key. -/
private theorem Kept.queueCompoundingExcess {electra : .pectra ≤ fork} {index : Nat}
    {state after : BeaconState preset fork}
    (computed : Consensus.queueCompoundingExcess state electra index = .ok after) :
    Kept config checks inputs state after := by
  unfold Consensus.queueCompoundingExcess at computed
  split at computed
  · split at computed
    · exact .queueExcessActiveBalance (liftAccessor_ok.mp computed)
    · cases computed
      exact .refl _
  · cases computed
    exact .refl _

/-- The Electra upgrade queues deposits only for keys of the registry. -/
private theorem Kept.upgradeToElectra {pre : BeaconState preset .dencun}
    {post : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok post) :
    Kept config checks inputs pre post := by
  simp only [Consensus.upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  have one := Kept.foldlM (config := config) (checks := checks) (inputs := inputs)
    (fun _ _ _ _ ok => .queuePreActivation ok) queued
  have two := Kept.foldlM (config := config) (checks := checks) (inputs := inputs)
    (fun _ _ _ _ ok => .queueCompoundingExcess ok) compounded
  refine (Kept.trans ?_ one).trans two
  -- The carried state has the keys of the registry and an empty queue.
  exact .of_queue (by decide) rfl fun _ deposit member => absurd member
    (by simp [carryFields, show ¬Fork.pectra ≤ .dencun by decide])

/-- The Gloas onboarding of builders keeps the registry and adds nothing to the queue. -/
private theorem onboardBuildersFromPendingDeposits_kept
    {state after : BeaconState preset .glamsterdam}
    (computed : onboardBuildersFromPendingDeposits config checks state = .ok after) :
    after.validators = state.validators ∧
      ∀ deposit ∈ (after.pendingDeposits (by decide)).data,
        deposit ∈ (state.pendingDeposits (by decide)).data := by
  refine ⟨by
    obtain ⟨⟨_, _, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec computed
    rfl, fun deposit member => Array.mem_toList_iff.mp ?_⟩
  unfold onboardBuildersFromPendingDeposits at computed
  obtain ⟨⟨folded, kept⟩, foldedOk, rest⟩ := bind_ok_iff.mp computed
  cases rest
  rw [← Array.foldlM_toList] at foldedOk
  -- Each deposit that the fold keeps is one of the queue.
  refine foldlM_ok_invariant_of_mem
    (fun pair => ∀ d ∈ pair.2, d ∈ (state.pendingDeposits (by decide)).data.toList)
    (fun _ _ _ inside prior ok d member => by
      rcases onboardDeposit_cases ok with ⟨-, pushed⟩ | ⟨same, -⟩ | ⟨-, same, -⟩
      · rw [pushed] at member
        rcases Array.mem_push.mp member with old | rfl
        · exact prior d old
        · exact inside
      all_goals exact prior d (same ▸ member))
    (fun _ empty => absurd empty (by simp)) foldedOk deposit member

/-- Each upgrade keeps the relation. -/
private theorem Kept.upgradeNext {forked : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // forked.fork < post.fork}}
    (computed : upgradeNext config checks forked = .ok next) :
    Kept config checks inputs forked.state next.val.state := by
  have forward : forked.fork ≤ next.val.fork := Nat.le_of_lt next.property
  obtain ⟨fork, state⟩ := forked
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact .of_carried forward (upgradeToAltair_spec upgraded).1 fun electra =>
      absurd electra (by decide : ¬Fork.pectra ≤ .altair)
  · subst computed
    exact .of_carried forward rfl fun electra =>
      absurd electra (by decide : ¬Fork.pectra ≤ .bellatrix)
  · subst computed
    exact .of_carried forward rfl fun electra =>
      absurd electra (by decide : ¬Fork.pectra ≤ .shapella)
  · subst computed
    exact .of_carried forward rfl fun electra =>
      absurd electra (by decide : ¬Fork.pectra ≤ .dencun)
  · obtain ⟨_, upgraded, rfl⟩ := computed
    exact .upgradeToElectra upgraded
  · obtain ⟨_, upgraded, rfl⟩ := computed
    have validators := (upgradeToFulu_spec upgraded).1
    simp only [upgradeToFulu, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    exact .of_carried forward validators fun _ => ⟨(by decide : Fork.pectra ≤ .pectra), rfl⟩
  · obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToGloas, bind_ok_iff, liftAccessor_ok] at upgraded
    obtain ⟨_, -, _, -, onboarded⟩ := upgraded
    obtain ⟨validators, queue⟩ := onboardBuildersFromPendingDeposits_kept onboarded
    refine .of_queue forward (by unfold validatorKeys; rw [validators]; rfl)
      fun _ deposit member => ?_
    exact .inl ⟨(by decide : Fork.pectra ≤ .fusaka), queue deposit member⟩
  · obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    obtain ⟨validators, -, -, -, -, queue, -⟩ := upgradeHezeFields_lists (config := config) state
    exact .of_carried forward validators fun _ =>
      ⟨(by decide : Fork.pectra ≤ .glamsterdam), queue⟩
  · -- The PQ upgrade assigns epochs only, so it keeps the keys and carries the queue.
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨keys, queue⟩ := upgradeToPq_validatorKeys upgraded
    exact .of_queue forward keys fun _ deposit member =>
      .inl ⟨(by decide : Fork.pectra ≤ .hegota), queue ▸ member⟩

/-! ## Runs -/

/-- A step of a run whose deposits are among the inputs. -/
private theorem Kept.step {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (sub : ∀ data, step.Deposit data → inputs data) :
    Kept config checks inputs x.state y.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    exact (Kept.advanceSlot advancedOk).trans <| processUpgrades_induction
      (property := fun u => Kept config checks inputs advanced u.state)
      (fun held stepOk => held.trans (.upgradeNext stepOk)) (.refl _) upgraded
  | block _ signed _ computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    have blockOk := blockRun.processedOk
    exact .processBlock blockOk sub

/-- A run whose deposits are among the inputs. -/
private theorem Kept.run {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (sub : ∀ data, run.Deposit data → inputs data) :
    Kept config checks inputs x.state y.state := by
  induction run with
  | nil => exact .refl _
  | snoc pre step ih =>
    exact (ih fun data input => sub data (.inl input)).trans
      (.step step fun data input => sub data (.inr input))

/-- A deposit of the genesis, when its data is among the inputs. -/
private theorem Kept.genesisDeposit {before : fork < .hegota} {leaves : Array DepositData}
    {entry : Consensus.Deposit × Nat} {state after : BeaconState preset fork}
    (computed : Consensus.genesisDeposit config checks before leaves state entry = .ok after)
    (source : inputs entry.1.data) : Kept config checks inputs state after := by
  simp only [Consensus.genesisDeposit, bind_ok_iff] at computed
  obtain ⟨depositRoot, _, deposited⟩ := computed
  exact (Kept.of_validators
    (after := { state with eth1Data := fun _ => { state.eth1Data before with depositRoot } })).trans
    (.processDeposit deposited source)

/-- The activation of a validator at genesis keeps the keys and the queue. -/
private theorem Kept.activateAtGenesis {index : Nat} {state after : BeaconState preset fork}
    (computed : Consensus.activateAtGenesis state index = .ok after) :
    Kept config checks inputs state after := by
  have frame := frame_activateAtGenesis computed
  simp only [Consensus.activateAtGenesis, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, set⟩ := computed
  have keys := validatorKeys_eq_of_prefix_size frame.pubkeysPrefix (sameSizes_setValidatorAt set).1
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  exact .of_same keys rfl

/-- A genesis built from deposits has only keys of those deposits, which the deposit check accepts.
-/
private theorem depositsWitnessed_genesis {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    {deposits : Array Deposit} {phase0 : fork = .phase0} {genesis : BeaconState preset fork}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis) :
    DepositsWitnessed config checks (fun data => ∃ deposit ∈ deposits, deposit.data = data)
      genesis := by
  obtain ⟨genesisTime, bodyRoot, deposited, activated, root, depositedOk, activatedOk, rfl⟩ :=
    initializeBeaconStateFromEth1_ok initialized
  -- The empty state has no validator and, at Phase 0, no queue.
  have empty :
      DepositsWitnessed config checks (fun data => ∃ deposit ∈ deposits, deposit.data = data)
      (emptyGenesisState (preset := preset) config (lt_altair_of_phase0 phase0) genesisTime
        eth1BlockHash deposits.size.toUInt64 bodyRoot) :=
    ⟨by simp [validatorKeys, emptyGenesisState], fun electra => by
      subst phase0
      exact absurd electra (by decide)⟩
  have one := Kept.foldlM (config := config) (checks := checks)
    (inputs := fun data => ∃ deposit ∈ deposits, deposit.data = data)
    (fun _ entry _ member ok => .genesisDeposit ok
      ⟨entry.1, Array.mem_toList_iff.mp (List.fst_mem_of_mem_zipIdx member), rfl⟩) depositedOk
  have two := Kept.foldlM (config := config) (checks := checks)
    (inputs := fun data => ∃ deposit ∈ deposits, deposit.data = data)
    (fun _ _ _ _ ok => .activateAtGenesis ok) activatedOk
  exact (one.trans (two.trans .of_validators)).2 empty

/-- Each key of a run from a Phase 0 genesis of deposits is the key of a deposit the run took in.

The deposits are those of the genesis and those that the blocks of the run carry.

The deposit check accepts the deposit of each key, or from PQ the key may be an XMSS key.

From Electra each queued deposit is one of them, or it is for a key of the registry. -/
theorem Run.depositsWitnessed {g last : ForkedBeaconState preset} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Consensus.Deposit} {phase0 : g.fork = .phase0}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    (run : Run config checks g last) :
    DepositsWitnessed config checks
      (fun data => (∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) last.state :=
  (Kept.run run fun _ => .inr).2 ((depositsWitnessed_genesis initialized).mono fun _ => .inl)

/-- Before PQ, each key of a run from a genesis of deposits has a deposit that the check accepts.

The deposit is one of the genesis or one that a block of the run carries.

Only from PQ does a deposit of an XMSS key add a validator without the deposit check. -/
theorem Run.depositsWitnessed_of_before {g last : ForkedBeaconState preset}
    {eth1BlockHash : Hash32} {eth1Timestamp : UInt64} {deposits : Array Consensus.Deposit}
    {phase0 : g.fork = .phase0}
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok g.state)
    (run : Run config checks g last) (early : last.fork < .pq) :
    ∀ key ∈ validatorKeys last.state, ∃ data : DepositData,
      ((∃ deposit ∈ deposits, deposit.data = data) ∨ run.Deposit data) ∧ data.pubkey = key ∧
      isValidDepositSignature config checks data.pubkey data.withdrawalCredentials data.amount
        data.signature = .ok true := fun key member => by
  obtain ⟨data, input, same, accepted⟩ := (run.depositsWitnessed initialized).keys key member
  exact ⟨data, input, same, accepted.resolve_right fun ⟨pq, _⟩ => Nat.not_le_of_lt early pq⟩

end EthLib.Consensus
