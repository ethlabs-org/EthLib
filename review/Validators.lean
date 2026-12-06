import EthLib.Consensus.Transition.UpgradePq

namespace EthLib.Consensus

-- Proposed type of upgradeToPq_validators. No declaration or proof yet.
variable {preset : Preset} (config : Config) (pre : BeaconState preset .hegota)
    (post : BeaconState preset .pq)

#check (upgradeToPq config pre = .ok post →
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
          else min old.withdrawableEpoch (epoch + delay) } : Prop)

end EthLib.Consensus
