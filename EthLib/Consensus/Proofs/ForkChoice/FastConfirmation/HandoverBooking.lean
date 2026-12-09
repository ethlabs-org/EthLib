module

public import EthLib.Consensus.Accessors

/-!
# The effective balance at a position

The ring retires the seat handover that this module proved.

From fa80959a1 the core and the orbit replace the seat updates, so no handover books a seat balance.

What remains is the reader of an effective balance by position, which other proofs share.
-/

@[expose] public section

namespace EthLib.Consensus

variable {preset : Preset} {fork : Base.Fork}

/-- The effective balance of a position, or `0` past the registry. -/
def effectiveAtIndex (state : BeaconState preset fork) (index : ValidatorIndex) : Gwei :=
  (state.validators.data[index.toNat]?.map (·.effectiveBalance)).getD 0

end EthLib.Consensus
