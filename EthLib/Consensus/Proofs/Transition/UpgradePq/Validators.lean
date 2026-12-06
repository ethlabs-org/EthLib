module

public import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Base.Proofs.Uint64
import Std.Data.TreeMap.Lemmas

/-!
# Validator registry at the PQ upgrade

The last eligible registration for an index supplies the keys of that validator.

[EIP-8530] describes the migration of validator keys.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

private theorem lookup_eq_last_eligible (rs : Array ValidatorPQRegistration)
    (eligible : ValidatorPQRegistration → Bool) (k : ValidatorIndex) :
    ((rs.filter eligible).foldl (fun (m : Std.TreeMap ValidatorIndex (Vector UInt8 64)) r =>
      m.insert r.validatorIndex r.pqData) {})[k]? =
    (rs.findRev? (fun r => r.validatorIndex.toNat == k.toNat && eligible r)).map (·.pqData) := by
  obtain ⟨rs⟩ := rs
  rw [← List.reverse_reverse rs]
  generalize rs.reverse = s
  induction s with
  | nil =>
    change ((#[] : Array ValidatorPQRegistration).filter eligible |>.foldl _ _)[k]? = _
    rw [Array.filter_empty, Array.foldl_empty, Std.TreeMap.getElem?_emptyc]
    simp
  | cons r s ih =>
    simp at ih
    cases keep : eligible r <;> by_cases key : r.validatorIndex = k <;>
      simp [keep, Std.TreeMap.getElem?_insert, UInt64.toNat_inj, key, ih]

private theorem lookup_registration (pre : BeaconState preset .hegota) (k : ValidatorIndex) :
    ((getValidatorPqRegistrations pre).foldl
      (fun (m : Std.TreeMap ValidatorIndex (Vector UInt8 64)) r =>
        m.insert r.validatorIndex r.pqData) {})[k]? =
    ((pre.validatorPqRegistrations (by decide)).data.findRev? fun r =>
      r.validatorIndex.toNat == k.toNat && !(pre.validators.data.any fun v =>
        (computeLegacyXmssPubkey v.pubkey.bytes).bytes == pqKey r.pqData)).map (·.pqData) := by
  unfold getValidatorPqRegistrations
  rw [lookup_eq_last_eligible]
  have eqKeys (r : ValidatorPQRegistration) :
      (pre.validators.data.map (computeLegacyXmssPubkey ·.pubkey.bytes)).contains ⟨pqKey r.pqData⟩ =
        pre.validators.data.any (fun v =>
          (computeLegacyXmssPubkey v.pubkey.bytes).bytes == pqKey r.pqData) := by
    rw [Array.contains_map]
    apply congrArg (pre.validators.data.any ·)
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      exact (congrArg XMSSPubkey.bytes h).symm
    · intro h
      exact congrArg XMSSPubkey.mk h.symm
  simp only [eqKeys]

/-- A successful PQ upgrade gives each validator the keys of its last eligible registration.

Without one, the validator takes legacy keys and exits by the current epoch of the pre-state.

For an unslashed validator without one, the current epoch plus the delay fits in 64 bits. -/
theorem upgradeToPq_validators (config : Config) (pre : BeaconState preset .hegota)
    (post : BeaconState preset .pq) (upgraded : upgradeToPq config pre = .ok post) :
    post.validators.data.size = pre.validators.data.size ∧
    ∀ i : Fin pre.validators.data.size,
      let old := pre.validators.data[i]
      let selected := (pre.validatorPqRegistrations (by decide)).data.findRev? fun r =>
        r.validatorIndex.toNat == i.val && !(pre.validators.data.any fun v =>
          (computeLegacyXmssPubkey v.pubkey.bytes).bytes == pqKey r.pqData)
      match selected with
      | some r =>
        let key : XMSSPubkey := ⟨pqKey r.pqData⟩
        post.validators.data[i.val]? = some { old with
          pubkey := requestPubkey key, xmssPubkey := key, vrfRoot := pqVrfRoot r.pqData }
      | none =>
        let epoch := getCurrentEpoch pre
        let delay := config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
        let key := computeLegacyXmssPubkey old.pubkey.bytes
        (old.slashed = false → epoch.toNat + delay.toNat < 2 ^ 64) ∧
        post.validators.data[i.val]? = some { old with
          pubkey := requestPubkey key, xmssPubkey := key,
          vrfRoot := computeLegacyVrfRoot old.pubkey.bytes,
          exitEpoch := min old.exitEpoch epoch,
          withdrawableEpoch := if old.slashed then old.withdrawableEpoch
            else min old.withdrawableEpoch (epoch + delay) } := by
  obtain ⟨vs, _, _, _, made, _, _, _, _⟩ := upgradeToPq_ok_iff.mp upgraded
  have limit := (computeValidators_ok made).choose_spec.1
  refine ⟨upgradeToPq_validators_size upgraded, fun i => ?_⟩
  have inside : i.val < 2 ^ 64 := lt_of_lt_of_le i.isLt limit
  have idNat : i.val.toUInt64.toNat = i.val := UInt64.toNat_ofNat_of_lt' inside
  obtain ⟨v, read, migrated⟩ := upgradeToPq_validator upgraded (Array.getElem?_eq_getElem i.isLt)
  unfold PqMigrated validatorPqData at migrated
  rw [lookup_registration, idNat] at migrated
  dsimp only
  split <;> rename_i selected <;> simp only [selected, Option.map_some, Option.map_none] at migrated
  · exact read.trans (congrArg some migrated)
  · exact ⟨fun h => migrated.1 (fun t => Bool.noConfusion (h.symm.trans t)),
      read.trans (congrArg some migrated.2)⟩

end EthLib.Consensus
