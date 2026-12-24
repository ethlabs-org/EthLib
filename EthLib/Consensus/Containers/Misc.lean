module

public import EthLib.Base.Hash32
public import EthLib.Consensus.Constants
public import EthLib.Consensus.DepositPubkey
public import EthLib.Consensus.Preset
public import EthLib.Cryptography.Bls.Signatures
public import EthLib.Serialization.Ssz.Typed.Basic
public import EthLib.Serialization.Ssz.Typed.Collections
public import EthLib.Serialization.Ssz.Typed.Container
public import EthLib.Serialization.Ssz.Typed.Rooted
public import EthLib.Serialization.Ssz.Typed.Since

/-!
# `Consensus.Containers.Misc`

The small containers of the beacon chain, from Phase 0 on.

They name forks, checkpoints, validators, deposits and block headers.

Each one but a validator encodes as an SSZ container of its fields, in declaration order.

A validator takes the layout of its fork, which the ring's PQ beacon chain changes.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

/-- The current and previous versions of the fork of a state, and when the current one began. -/
structure ForkVersions where
  /-- The version before the current fork. -/
  previousVersion : Version
  /-- The version of the current fork. -/
  currentVersion : Version
  /-- The epoch at which the current fork began. -/
  epoch : Epoch
  deriving DecidableEq, Repr

instance : SszType ForkVersions :=
  .container ["previous_version", "current_version", "epoch"]
    (fun f => (f.previousVersion, f.currentVersion, f.epoch))
    (fun (previousVersion, currentVersion, epoch) => { previousVersion, currentVersion, epoch })

/-- The fork version of an epoch: the previous version before the fork, the current one after. -/
def ForkVersions.versionAt (versions : ForkVersions) (epoch : Epoch) : Version :=
  if epoch < versions.epoch then versions.previousVersion else versions.currentVersion

/-- A checkpoint: a block root at the start of an epoch, as Casper FFG votes for it. -/
structure Checkpoint where
  /-- The epoch of the checkpoint. -/
  epoch : Epoch
  /-- The root of the block at the checkpoint. -/
  root : Root
  deriving DecidableEq, Repr

instance : SszType Checkpoint :=
  .container ["epoch", "root"] (fun c => (c.epoch, c.root))
    (fun (epoch, root) => { epoch, root })

/-- PQ data of a validator registration: an XMSS public key, then a VRF root. -/
abbrev PQData := Vector UInt8 80

/-- A validator; the fork picks its layout, and the fields that layout omits are fixed. -/
structure Validator where
  /-- Before Izar: the BLS public key that signs for the validator.

  From Izar: the 48 bytes that requests name the validator by, 8 zero bytes then its XMSS key. -/
  pubkey : BLSPubkey
  /-- The commitment to the key or address that may withdraw the balance. -/
  withdrawalCredentials : Bytes32
  /-- The balance that counts for rewards and votes, a whole number of increments. -/
  effectiveBalance : Gwei
  /-- Whether the validator has been slashed. -/
  slashed : Bool
  /-- The epoch at which the validator joined the queue for activation. -/
  activationEligibilityEpoch : Epoch
  /-- The epoch at which the validator became active. -/
  activationEpoch : Epoch
  /-- The epoch at which the validator stops being active. -/
  exitEpoch : Epoch
  /-- The epoch from which the balance can be withdrawn. -/
  withdrawableEpoch : Epoch
  /-- From Izar: the XMSS public key that signs for the validator. -/
  xmssPubkey : XMSSPubkey
  /-- From Izar: the root of a Merkle tree with one leaf per slot, each committing to a secret. -/
  vrfRoot : VRFRoot
  /-- From Izar: `execution_address`, the address that receives withdrawals.

  The zero address marks a validator whose balance stays frozen. -/
  executionAddress : ExecutionAddress := Vector.replicate 20 0
  /-- From Izar: `max_effective_balance`, the cap on the effective balance, in Gwei. -/
  maxEffectiveBalance : Gwei := 0
  /-- From Izar: `version`, the first field of the record. Every rule that makes one sets 0. -/
  version : UInt8 := 0
  deriving DecidableEq, Repr

namespace Validator

/-- The zero XMSS key or VRF root, which the layout before Izar reads back. -/
def zeroKey : XMSSPubkey := Vector.replicate 40 0

/-- The zero execution address, which the layout before Izar reads back. -/
def zeroAddress : ExecutionAddress := Vector.replicate 20 0

/-- The zero credentials, which the layout from Izar reads back: it has no credentials. -/
def zeroCredentials : Bytes32 := Vector.replicate 32 0

/-- Before Izar: the eight fields of Phase 0, with the BLS key; the PQ fields read back as zero. -/
@[instance_reducible] def sszPhase0 : SszType Validator :=
  .container ["pubkey", "withdrawal_credentials", "effective_balance", "slashed",
      "activation_eligibility_epoch", "activation_epoch", "exit_epoch", "withdrawable_epoch"]
    (fun v => (v.pubkey, v.withdrawalCredentials, v.effectiveBalance, v.slashed,
      v.activationEligibilityEpoch, v.activationEpoch, v.exitEpoch, v.withdrawableEpoch))
    (fun (pubkey, withdrawalCredentials, effectiveBalance, slashed, activationEligibilityEpoch,
        activationEpoch, exitEpoch, withdrawableEpoch) =>
      { pubkey
        withdrawalCredentials
        effectiveBalance
        slashed
        activationEligibilityEpoch
        activationEpoch
        exitEpoch
        withdrawableEpoch
        xmssPubkey := zeroKey
        vrfRoot := zeroKey
        executionAddress := zeroAddress
        maxEffectiveBalance := 0
        version := 0 })

/-- From Izar: `ACTIVE_FIELDS = active_fields(width=11)`, eleven positions with no gap. -/
def activeFieldsIzar : List Bool := List.replicate 11 true

/-- From Izar: the progressive container of eleven fields, 150 bytes.

Source: izar/beacon-chain.md, `Validator`.

The fields start with the version, the XMSS key in place of the BLS key, and the VRF root.

The execution address and the largest effective balance follow.

Then come the six fields of Phase 0 after the credentials.

The layout has no credentials: they read back as zero.

The 48-byte key field reads back as the request form of the XMSS key. -/
@[instance_reducible] def sszPq : SszType Validator :=
  .progressiveContainer activeFieldsIzar
    ["version", "pubkey", "vrf_root", "execution_address", "max_effective_balance",
      "effective_balance", "slashed", "activation_eligibility_epoch", "activation_epoch",
      "exit_epoch", "withdrawable_epoch"]
    (fun v => (v.version, v.xmssPubkey, v.vrfRoot, v.executionAddress, v.maxEffectiveBalance,
      v.effectiveBalance, v.slashed, v.activationEligibilityEpoch, v.activationEpoch, v.exitEpoch,
      v.withdrawableEpoch))
    (fun (version, xmssPubkey, vrfRoot, executionAddress, maxEffectiveBalance, effectiveBalance,
        slashed, activationEligibilityEpoch, activationEpoch, exitEpoch, withdrawableEpoch) =>
      { pubkey := requestPubkey xmssPubkey, withdrawalCredentials := zeroCredentials,
        effectiveBalance, slashed, activationEligibilityEpoch, activationEpoch, exitEpoch,
        withdrawableEpoch, xmssPubkey, vrfRoot, executionAddress, maxEffectiveBalance, version })

/-- The layout of a validator in the registry: the PQ one from Izar, the Phase 0 one before. -/
@[instance_reducible] def sszAt (fork : Fork) : SszType Validator :=
  if .izar ≤ fork then sszPq else sszPhase0

/-- At each fork a validator has only fixed-size fields, so it mixes in no count. -/
instance {fork : Fork} : @SszType.CountsBounded Validator (sszAt fork) := by
  by_cases izar : .izar ≤ fork
  · rw [show sszAt fork = sszPq from ite_eq_left izar]
    exact @SszType.CountsBounded.mk Validator sszPq (by decide)
  · rw [show sszAt fork = sszPhase0 from ite_eq_right izar]
    exact @SszType.CountsBounded.mk Validator sszPhase0 (by decide)

/-- Outside the registry a validator has the layout of Phase 0. -/
instance : SszType Validator := sszPhase0

/-- A validator has only fixed-size fields, so it mixes in no count. -/
instance : SszType.CountsBounded Validator := ⟨by decide⟩

/-- The fields that the layout at a fork omits are the ones its decoding gives back.

From Izar the 48-byte key is the request form of the XMSS key, and the credentials are zero.

Before Izar, the XMSS key, the VRF root and the execution address are zero.

So are the largest effective balance and the version. -/
def KeysAt (fork : Fork) (validator : Validator) : Prop :=
  if .izar ≤ fork then
    validator.pubkey = requestPubkey validator.xmssPubkey ∧
      validator.withdrawalCredentials = zeroCredentials
  else validator.xmssPubkey = zeroKey ∧ validator.vrfRoot = zeroKey ∧
    validator.executionAddress = zeroAddress ∧ validator.maxEffectiveBalance = 0 ∧
    validator.version = 0

instance {fork : Fork} {validator : Validator} : Decidable (KeysAt fork validator) := by
  unfold KeysAt
  infer_instance

end Validator

/-- From PQ: `AttestingSetIndices`, at most `ATTESTING_SET_LIMIT` indices of validators.

They are the validators of the core or of the orbit of an attesting set.

WIP mirror of pq-fast/gloas-min-ring 0272625d3. -/
abbrev AttestingSetIndices (preset : Preset) :=
  LimitedProgressiveList ValidatorIndex preset.ATTESTING_SET_LIMIT.toNat

/-- From PQ: the attesting set of an epoch, as PQ `AttestingSet` defines it.

WIP mirror of pq-fast/gloas-min-ring 0272625d3.

It holds the validators of the core and of the orbit, each in the order of their indices.

It also holds the number of candidates the orbit was drawn from, which scales its rewards.
-/
structure AttestingSet (preset : Preset) where
  /-- The epoch of the set. -/
  epoch : Epoch
  /-- The validators of the core, in the order of their indices. -/
  core : AttestingSetIndices preset
  /-- The validators of the orbit, in the order of their indices. -/
  orbit : AttestingSetIndices preset
  /-- The number of candidates the orbit was drawn from. -/
  orbitCandidateCount : UInt64
  deriving DecidableEq

/-- `AttestingSet(epoch=epoch)`: the attesting set of an epoch with no validator. -/
def AttestingSet.empty {preset : Preset} (epoch : Epoch) : AttestingSet preset :=
  ⟨epoch, ⟨#[], Nat.zero_le _⟩, ⟨#[], Nat.zero_le _⟩, 0⟩

/-- The SSZ default: the empty attesting set of epoch 0. -/
instance {preset : Preset} : Inhabited (AttestingSet preset) := ⟨.empty 0⟩

instance {preset : Preset} : SszType (AttestingSet preset) :=
  .container ["epoch", "core", "orbit", "orbit_candidate_count"]
    (fun s => (s.epoch, s.core, s.orbit, s.orbitCandidateCount))
    (fun (epoch, core, orbit, orbitCandidateCount) => ⟨epoch, core, orbit, orbitCandidateCount⟩)

/-- What an attestation votes for: a head block, and a source and target checkpoint. -/
structure AttestationData where
  /-- The slot of the attestation. -/
  slot : Slot
  /-- The committee of the slot that attests.

  From Electra the field is zero, as [EIP-7549] specifies.

  [EIP-7549]: https://eips.ethereum.org/EIPS/eip-7549#consensus-layer -/
  index : CommitteeIndex
  /-- The root of the head block, the vote of the fork choice. -/
  beaconBlockRoot : Root
  /-- The source checkpoint of the Casper FFG vote. -/
  source : Checkpoint
  /-- The target checkpoint of the Casper FFG vote. -/
  target : Checkpoint
  deriving DecidableEq, Repr

instance : SszType AttestationData :=
  .container ["slot", "index", "beacon_block_root", "source", "target"]
    (fun a => (a.slot, a.index, a.beaconBlockRoot, a.source, a.target))
    (fun (slot, index, beaconBlockRoot, source, target) =>
      { slot, index, beaconBlockRoot, source, target })

/-- Before Altair: an attestation that a block included, kept until the epoch ends. -/
structure PendingAttestation (preset : Preset) where
  /-- One bit for each member of the committee, set when the member attested. -/
  aggregationBits : Bitlist preset.MAX_VALIDATORS_PER_COMMITTEE.toNat
  /-- What the committee attested to. -/
  data : AttestationData
  /-- The number of slots between the attestation and the block that included it. -/
  inclusionDelay : Slot
  /-- The proposer of the block that included it. -/
  proposerIndex : ValidatorIndex
  deriving DecidableEq

instance {preset : Preset} : SszType (PendingAttestation preset) :=
  .container ["aggregation_bits", "data", "inclusion_delay", "proposer_index"]
    (fun a => (a.aggregationBits, a.data, a.inclusionDelay, a.proposerIndex))
    (fun (aggregationBits, data, inclusionDelay, proposerIndex) =>
      { aggregationBits, data, inclusionDelay, proposerIndex })

/-- A vote on the state of the deposit contract of the execution layer. -/
structure Eth1Data where
  /-- The root of the deposit tree. -/
  depositRoot : Root
  /-- The number of deposits in the tree. -/
  depositCount : UInt64
  /-- The hash of the execution block that the vote reads. -/
  blockHash : Hash32
  deriving DecidableEq, Repr

instance : SszType Eth1Data :=
  .container ["deposit_root", "deposit_count", "block_hash"]
    (fun d => (d.depositRoot, d.depositCount, d.blockHash))
    (fun (depositRoot, depositCount, blockHash) => { depositRoot, depositCount, blockHash })

/-- The block roots and state roots of one span of slots, as the history keeps them. -/
structure HistoricalBatch (preset : Preset) where
  /-- The roots of the blocks, one for each slot of the span. -/
  blockRoots : RootedVector Root preset.SLOTS_PER_HISTORICAL_ROOT.toNat
  /-- The roots of the states, one for each slot of the span. -/
  stateRoots : RootedVector Root preset.SLOTS_PER_HISTORICAL_ROOT.toNat
  deriving DecidableEq, Repr

instance {preset : Preset} : SszType (HistoricalBatch preset) :=
  .container ["block_roots", "state_roots"] (fun b => (b.blockRoots, b.stateRoots))
    (fun (blockRoots, stateRoots) => { blockRoots, stateRoots })

/-- The part of a deposit that the depositor signs. -/
structure DepositMessage where
  /-- The public key of the validator. -/
  pubkey : BLSPubkey
  /-- The commitment to the key or address that may withdraw the balance. -/
  withdrawalCredentials : Bytes32
  /-- The amount deposited. -/
  amount : Gwei
  deriving DecidableEq, Repr

instance : SszType DepositMessage :=
  .container ["pubkey", "withdrawal_credentials", "amount"]
    (fun d => (d.pubkey, d.withdrawalCredentials, d.amount))
    (fun (pubkey, withdrawalCredentials, amount) => { pubkey, withdrawalCredentials, amount })

/-- A deposit as the deposit contract records it: the message and its signature. -/
structure DepositData where
  /-- The public key of the validator. -/
  pubkey : BLSPubkey
  /-- The commitment to the key or address that may withdraw the balance. -/
  withdrawalCredentials : Bytes32
  /-- The amount deposited. -/
  amount : Gwei
  /-- The signature of the deposit message, by the key of the validator. -/
  signature : BLSSignature
  deriving DecidableEq, Repr

instance : SszType DepositData :=
  .container ["pubkey", "withdrawal_credentials", "amount", "signature"]
    (fun d => (d.pubkey, d.withdrawalCredentials, d.amount, d.signature))
    (fun (pubkey, withdrawalCredentials, amount, signature) =>
      { pubkey, withdrawalCredentials, amount, signature })

/-- A beacon block with its body replaced by the root of the body. -/
structure BeaconBlockHeader where
  /-- The slot of the block. -/
  slot : Slot
  /-- The validator that proposed the block. -/
  proposerIndex : ValidatorIndex
  /-- The root of the parent block. -/
  parentRoot : Root
  /-- The root of the state after the block. -/
  stateRoot : Root
  /-- The root of the body of the block. -/
  bodyRoot : Root
  deriving DecidableEq, Repr

instance : SszType BeaconBlockHeader :=
  .container ["slot", "proposer_index", "parent_root", "state_root", "body_root"]
    (fun h => (h.slot, h.proposerIndex, h.parentRoot, h.stateRoot, h.bodyRoot))
    (fun (slot, proposerIndex, parentRoot, stateRoot, bodyRoot) =>
      { slot, proposerIndex, parentRoot, stateRoot, bodyRoot })

/-- PQ signatures contain 2,264 bytes, including the leaf index (pq-orbit e956b70f8). -/
def XMSS_SIGNATURE_SIZE : UInt64 := 2264

abbrev XMSSSignature := Vector UInt8 XMSS_SIGNATURE_SIZE.toNat

/-- A block header with the signature of its proposer.

The signature is BLS before Izar, and leanXMSS from Izar, as [EIP-8530][eip-8530] specifies.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#keys-and-signatures
-/
structure SignedBeaconBlockHeader (fork : Fork) where
  /-- The header. -/
  message : BeaconBlockHeader
  /-- Before Izar: the BLS signature of the header by its proposer. -/
  signature : Until .izar fork BLSSignature
  /-- From Izar: the leanXMSS signature of the header by its proposer. -/
  xmssSignature : Since .izar fork XMSSSignature
  deriving DecidableEq

instance {fork : Fork} : SszType (SignedBeaconBlockHeader fork) :=
  .container ["message", "signature"]
    (fun s => (s.message, s.signature, s.xmssSignature))
    (fun (message, signature, xmssSignature) => { message, signature, xmssSignature })

/-- A signed header of one fork, read at another fork on the same side of Izar.

The two forks have the same signature field, so the header keeps its signature. -/
def SignedBeaconBlockHeader.congr {a b : Fork} (signed : SignedBeaconBlockHeader a)
    (same : a < .izar ↔ b < .izar) : SignedBeaconBlockHeader b where
  message := signed.message
  signature := fun before => signed.signature (same.mpr before)
  xmssSignature := signed.xmssSignature.congr
    ⟨fun later => Nat.le_of_not_lt fun before => Nat.not_lt.mpr later (same.mpr before),
      fun later => Nat.le_of_not_lt fun before => Nat.not_lt.mpr later (same.mp before)⟩

/-- Reading a signed header at another fork keeps its header. -/
@[simp] theorem SignedBeaconBlockHeader.congr_message {a b : Fork}
    (signed : SignedBeaconBlockHeader a) (same : a < .izar ↔ b < .izar) :
    (signed.congr same).message = signed.message :=
  rfl

/-- Reading a signed header at another fork keeps its BLS signature. -/
@[simp] theorem SignedBeaconBlockHeader.congr_signature {a b : Fork}
    (signed : SignedBeaconBlockHeader a) (same : a < .izar ↔ b < .izar) (before : b < .izar) :
    (signed.congr same).signature before = signed.signature (same.mpr before) :=
  rfl

/-- The fields of an execution block that a proposer reads to vote on the deposit contract.

A client keeps the other fields of the block too, but they take no part in the vote. -/
structure Eth1Block where
  /-- The time of the block, in seconds since the Unix epoch. -/
  timestamp : UInt64
  /-- The root of the deposit tree after the block. -/
  depositRoot : Root
  /-- The number of deposits after the block. -/
  depositCount : UInt64
  deriving DecidableEq, Repr

instance : SszType Eth1Block :=
  .container ["timestamp", "deposit_root", "deposit_count"]
    (fun b => (b.timestamp, b.depositRoot, b.depositCount))
    (fun (timestamp, depositRoot, depositCount) => { timestamp, depositRoot, depositCount })

/-- From Capella: the roots of the block roots and the state roots of one span of slots. -/
structure HistoricalSummary where
  /-- The root of the block roots of the span. -/
  blockSummaryRoot : Root
  /-- The root of the state roots of the span. -/
  stateSummaryRoot : Root
  deriving DecidableEq, Repr

instance : SszType HistoricalSummary :=
  .container ["block_summary_root", "state_summary_root"]
    (fun s => (s.blockSummaryRoot, s.stateSummaryRoot))
    (fun (blockSummaryRoot, stateSummaryRoot) => { blockSummaryRoot, stateSummaryRoot })

end EthLib.Consensus
