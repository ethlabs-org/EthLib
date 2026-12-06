import EthLib.Consensus.Transition.UpgradePq

namespace EthLib.Consensus

-- Proposed theorem types only. Neither claim is assumed or proved here.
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
