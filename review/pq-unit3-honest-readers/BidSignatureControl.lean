module

public import EthLib.Consensus.Proofs.HonestBuilder

/-!
# From PQ the check of a bid reads no BLS signature

Control for the premise `before : fork < .pq` of `verifyExecutionPayloadBidSignature_of_sign`.

The BLS signature of a bid is `Until .pq fork BLSSignature`, so the old forms do not elaborate.

From PQ the check reads only the leanXMSS signature: replacing the BLS signature of a bid leaves
the result of the check unchanged, for every set of checks.

So a hypothesis about the BLS signature cannot give `.ok true` from PQ.
-/

namespace EthLib.Consensus

open Base Cryptography.Bls

-- The old form of the self-built bid does not elaborate.
#check_failure (fun {preset : Preset} {fork : Fork}
    (signed : SignedExecutionPayloadBid preset fork) =>
  signed.signature = Signatures.G2_POINT_AT_INFINITY)

/-- From PQ the check of a bid does not read its BLS signature. -/
theorem bidSig_control {preset : Preset} {fork : Fork} {config : Config}
    {checks : SignatureChecks} {state : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) (pq : .pq ≤ fork)
    (signed : SignedExecutionPayloadBid preset fork)
    (other : Until .pq fork BLSSignature) :
    verifyExecutionPayloadBidSignature config checks state gloas
        { signed with signature := other } =
      verifyExecutionPayloadBidSignature config checks state gloas signed := by
  unfold verifyExecutionPayloadBidSignature
  simp only [dite_eq_left pq]

end EthLib.Consensus
