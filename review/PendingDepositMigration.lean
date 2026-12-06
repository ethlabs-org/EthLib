import EthLib.Consensus.Transition.UpgradePq

namespace EthLib.Consensus

-- Proposed public theorem: upgradeToPq_pendingDeposits. Only its type is checked.
variable {preset : Preset} (config : Config) (pre : BeaconState preset .hegota)
    (post : BeaconState preset .pq)

#check (upgradeToPq config pre = .ok post →
  (pre.pendingDeposits (by decide)).data.mapM (m := Option) (fun deposit =>
    match pre.validators.data.findIdx? (fun v => v.pubkey == deposit.pubkey) with
    | none => some deposit
    | some i => do
      let validator ← post.validators.data[i]?
      return { deposit with pubkey :=
        ⟨Vector.replicate 16 (0 : UInt8) ++ validator.xmssPubkey.bytes⟩ }) =
    some (post.pendingDeposits (by decide)).data : Prop)

end EthLib.Consensus

namespace EthLib.Consensus

-- S1 and S2: proposed private proof steps, not part of the public interface.
variable {preset : Preset} (pre : BeaconState preset .hegota) (validators : Array Validator)

#check (∀ (config : Config), computeValidators config pre = .ok validators →
  pre.validators.data.size = validators.size : Prop)

#check (∀ (sameSize : pre.validators.data.size = validators.size),
  (computePendingDeposits pre validators).data =
    (pre.pendingDeposits (by decide)).data.map fun deposit =>
      match pre.validators.data.findFinIdx? (fun v => v.pubkey == deposit.pubkey) with
      | none => deposit
      | some i => { deposit with pubkey :=
          ⟨Vector.replicate 16 (0 : UInt8) ++ validators[i.cast sameSize].xmssPubkey.bytes⟩ } : Prop)

end EthLib.Consensus
