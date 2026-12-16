import PqRing.EnterCoreControl
import EthLib.Consensus.BeaconApi.Registries

/-!
# Control: the Beacon API names a PQ validator by its 40-byte key (pq-orbit-swarm task 498)

At a PQ state built on `EnterCoreControl.s0`, a validator's 40-byte XMSS key names it.

Its 48-byte request form names nothing, and the identities answer holds 40 bytes of key.

The same validator, read at Gloas, is named by its 48-byte key.

The validators and builders answers carry the 40-byte key from PQ and the 48-byte one before.

Each check fails at the base, where every name was the 48-byte key.
-/

namespace EthLib.Consensus.Ring.ApiRegistryKeyControl

open BeaconApi

/-- A validator whose 48-byte key is the request form of its 40-byte key `k`, as from PQ. -/
private def keyed (k : UInt8) : Validator :=
  { EnterCoreControl.validatorWith k 32000000000 with
    pubkey := requestPubkey (Vector.replicate 40 k), xmssPubkey := Vector.replicate 40 k }

/-- The PQ control state with two such validators. -/
private def state : BeaconState Preset.minimal .pq :=
  { EnterCoreControl.s0 with
    validators := .ofData #[keyed 7, keyed 8] (fun h => absurd h (by decide)) }

/-- The text of validator 1's 40-byte key names it; the text of its 48-byte form names none. -/
theorem pq_names_by_xmss_key :
    ((parseValidatorId .pq (printValidatorId (.pubkey (.xmss (keyed 8).xmssPubkey)))).toOption.bind
        (resolveValidatorId state)) = some 1 ∧
      ((parseValidatorId .pq (printValidatorId (.pubkey (.bls (keyed 8).pubkey)))).toOption.bind
        (resolveValidatorId state)) = none := by
  cbv
  exact ⟨rfl, trivial⟩

/-- The identities answer at PQ holds the 40-byte key: 8 + 40 + 8 bytes for one validator. -/
theorem pq_identity_holds_40_bytes :
    (identitiesSsz state [.index 0]).toOption.map (·.size) = some 56 := by
  cbv

/-- Before PQ the text of a 40-byte key is malformed (code 400); from PQ a 48-byte key is gone.

A 48-byte key parses at PQ and names nothing (code 404); a 40-byte key gives code 400 at Gloas.
-/
theorem widths_follow_the_fork :
    (parseValidatorId .glamsterdam
        (printValidatorId (.pubkey (.xmss (keyed 8).xmssPubkey)))).toOption = none ∧
      (parseValidatorId .pq (printValidatorId (.pubkey (.bls (keyed 8).pubkey)))).toOption =
        some (.pubkey (.bls (keyed 8).pubkey)) := by
  cbv

/-- A builder whose 48-byte key is the request form of its 40-byte key `k`, as from PQ. -/
private def builderKeyed (k : UInt8) : Builder :=
  ⟨requestPubkey (Vector.replicate 40 k), 3, Vector.replicate 20 0, 32000000000, 0, 0,
    Vector.replicate 40 k⟩

/-- The length of the `pubkey` text of the record under `field` in an answer's entry. -/
private def keyTextLength (entry : Except Err Lean.Json) (field : String) : Option Nat :=
  match entry with
  | .ok json => match (json.getObjValD field).getObjValD "pubkey" with
    | .str text => some text.length
    | _ => none
  | .error _ => none

/-- The validators and builders answers carry the 40-byte key from PQ, and the 48-byte one before.

A key's text is `0x` and two hex digits a byte: 82 characters for 40 bytes, 98 for 48 bytes. -/
theorem registry_json_key_widths :
    keyTextLength (ValidatorResponse.toJson .pq ⟨1, 32000000000, .activeOngoing, keyed 8⟩)
        "validator" = some 82 ∧
      keyTextLength (BuilderResponse.toJson .pq ⟨0, .active, builderKeyed 8⟩) "builder" =
        some 82 ∧
      keyTextLength
          (ValidatorResponse.toJson .glamsterdam ⟨1, 32000000000, .activeOngoing, keyed 8⟩)
          "validator" = some 98 ∧
      keyTextLength (BuilderResponse.toJson .glamsterdam ⟨0, .active, builderKeyed 8⟩)
          "builder" = some 98 := by
  cbv

/-- Before PQ the same record is named by its 48-byte key. -/
theorem gloas_names_by_bls_key : (keyed 8).apiKey .glamsterdam = .bls (keyed 8).pubkey := by
  cbv

end EthLib.Consensus.Ring.ApiRegistryKeyControl
