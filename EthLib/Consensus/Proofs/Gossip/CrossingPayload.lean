module

public import EthLib.Consensus.Gossip.CrossingPayload
public import EthLib.Consensus.Proofs.Gossip.Crossing

/-!
# Proofs: Izar envelopes and columns while a node still holds Heze blocks

- On a view with no Heze block, each check gives what the check on an Izar store gives.
- The head of the node changes no verdict on an envelope or a column.
- No Izar envelope for a Heze block is accepted.
- A column for a Heze block gets one verdict on the topics of both forks.
- The limit of the first Izar payload comes from its last full Heze ancestor.
-/

@[expose] public section

namespace EthLib.Consensus.CrossingView

open Base Uint64 Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {view : CrossingView preset} {seen : Seen}

/-- On a view with no Heze block, the walk is the one on the Izar store. -/
theorem maxPayloadGasLimit_of_onlyIzar (only : view.OnlyIzar) (block : BeaconBlock preset .pq) :
    view.maxPayloadGasLimit block.slot block.parentRoot
        (block.body.signedExecutionPayloadBid (by decide)).message.parentBlockHash
        (block.body.signedExecutionPayloadBid (by decide)).message.gasLimit =
      view.izar.getMaxPayloadGasLimit (by decide) block := by
  have missing : ∀ root : Root, (view.heze.payloads (by decide))[root]? = none := by
    intro root
    have absent : ∀ map : Std.TreeMap Root (ExecutionPayloadEnvelope preset .hegota),
        map.contains root = false → map[root]? = none := by
      intro map absent
      cases found : map[root]? with
      | none => rfl
      | some =>
        have := Std.TreeMap.isSome_getElem?_eq_contains (t := map) (a := root)
        simp [found, absent] at this
    exact absent _ (only.payloads root)
  have loop : ∀ (count : Nat) (child : BeaconBlock preset .pq), child.slot.toNat ≤ count →
      view.maxPayloadGasLimit child.slot child.parentRoot
          (child.body.signedExecutionPayloadBid (by decide)).message.parentBlockHash
          (block.body.signedExecutionPayloadBid (by decide)).message.gasLimit =
        Store.getMaxPayloadGasLimit.walk view.izar (by decide) block child := by
    intro count
    induction count with
    | zero | succ =>
      intro child small
      rw [maxPayloadGasLimit, Store.getMaxPayloadGasLimit.walk]
      unfold header? bidBlockHash? bidParentHash? payloadGasLimit?
      cases known : view.izar.blocks[child.parentRoot]? with
      | none => simp [only.blocks, pure, Except.pure]
      | some parent =>
        by_cases full : (child.body.signedExecutionPayloadBid (by decide)).message.parentBlockHash =
            (parent.body.signedExecutionPayloadBid (by decide)).message.blockHash
        · cases (view.izar.payloads (by decide))[child.parentRoot]? with
          | none => simp (config := { decide := true }) [Store.parentPayloadStatus, full, missing,
              throw, throwThe, MonadExceptOf.throw]
          | some => simp (config := { decide := true }) [Store.parentPayloadStatus, full]
        · by_cases lower : parent.slot < child.slot
          · first
            | exact absurd (UInt64.lt_iff_toNat_lt.mp lower) (by omega)
            | rename_i more
              have below := more parent (by rw [UInt64.lt_iff_toNat_lt] at lower; omega)
              simp (config := { decide := true }) [Store.parentPayloadStatus, full, lower, below]
          · simp (config := { decide := true }) [Store.parentPayloadStatus, full, lower, throw,
              throwThe, MonadExceptOf.throw]
  exact loop block.slot.toNat block (Nat.le_refl _)

/-- **ENV: on an Izar store the crossing checks of an envelope are those of the Izar topic.** -/
theorem validateExecutionPayloadEnvelope_of_onlyIzar (only : view.OnlyIzar)
    {blockHashOf : BlockHashOf preset .pq} {signed : SignedExecutionPayloadEnvelope preset .pq} :
    view.validateExecutionPayloadEnvelope config checks blockHashOf seen signed =
      EthLib.Consensus.validateExecutionPayloadEnvelope config checks blockHashOf seen view.izar
        (by decide) signed := by
  have either : (view.izar.blocks.contains signed.message.beaconBlockRoot ||
      (view.header? signed.message.beaconBlockRoot).isNone) = true := by
    rw [header?_of_onlyIzar only, ← Std.TreeMap.isSome_getElem?_eq_contains]
    cases view.izar.blocks[signed.message.beaconBlockRoot]? <;> rfl
  unfold validateExecutionPayloadEnvelope EthLib.Consensus.validateExecutionPayloadEnvelope
  simp only [either, ↓reduceIte, maxPayloadGasLimit_of_onlyIzar only]

/-- **ENV: no Izar envelope for a Heze block is accepted.**

It holds by the definition, which assumes that no XMSS signature is valid under a Heze key. -/
theorem envelope_for_heze_block_not_accepted {blockHashOf : BlockHashOf preset .pq}
    {signed : SignedExecutionPayloadEnvelope preset .pq}
    (heze : (view.header? signed.message.beaconBlockRoot).isSome)
    (notIzar : view.izar.blocks.contains signed.message.beaconBlockRoot = false) :
    view.validateExecutionPayloadEnvelope config checks blockHashOf seen signed ≠
      .ok accept := by
  intro accepted
  unfold validateExecutionPayloadEnvelope at accepted
  have known : (view.header? signed.message.beaconBlockRoot).isNone = false := by
    cases found : view.header? signed.message.beaconBlockRoot <;> simp_all
  simp only [notIzar, known, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  cases accepted

/-- **ENV: the limit of a payload on a full Heze parent comes from the Heze payload.**

It is the highest gas limit that a payload can have after the one of the parent. -/
theorem maxPayloadGasLimit_of_full_parent {slot parentSlot : Slot} {parentRoot nextRoot : Root}
    {blockHash nextHash : Hash32} {bound gasLimit : UInt64}
    -- The parent is a known block, with its slot and its own parent.
    (parent : view.header? parentRoot = some (parentSlot, nextRoot))
    -- The bid of the parent has the block hash that the child names.
    (full : view.bidBlockHash? parentRoot = some blockHash)
    -- The bid of the parent has a parent block hash.
    (next : view.bidParentHash? parentRoot = some nextHash)
    -- The node holds the verified payload of the parent, with its gas limit.
    (held : view.payloadGasLimit? parentRoot = some gasLimit) :
    -- The limit is the highest gas limit after the one of that payload, or its arithmetic error.
    view.maxPayloadGasLimit slot parentRoot blockHash bound =
      (maxGasLimitAfter gasLimit).mapError .arith := by
  rw [maxPayloadGasLimit]
  simp [parent, full, next, held]

/-- **ENV, COL: the head of the node changes no verdict on a column.** -/
theorem validateDataColumnSidecar_head (head : Root) {setup : Cryptography.Kzg.TrustedSetup}
    {sidecar : DataColumnSidecar preset .pq} {currentTimeMs subnetId : UInt64} :
    ({ view with head } : CrossingView preset).validateDataColumnSidecar config setup seen sidecar
        currentTimeMs subnetId =
      view.validateDataColumnSidecar config setup seen sidecar currentTimeMs subnetId := rfl

/-- **COL: a column for a Heze block gets the verdict of the Heze topic on the Izar topic too.**

So the text accepts a valid column on the topic of either fork. -/
theorem validateDataColumnSidecar_of_heze_block {setup : Cryptography.Kzg.TrustedSetup}
    {sidecar : DataColumnSidecar preset .pq} {currentTimeMs subnetId : UInt64}
    (notIzar : view.izar.blocks.contains (sidecar.beaconBlockRoot (by decide)) = false) :
    view.validateDataColumnSidecar config setup seen sidecar currentTimeMs subnetId =
      validateGloasDataColumnSidecar config setup seen view.heze (by decide) sidecar.toHeze
        currentTimeMs subnetId := by
  unfold validateDataColumnSidecar
  simp [notIzar]

end EthLib.Consensus.CrossingView
