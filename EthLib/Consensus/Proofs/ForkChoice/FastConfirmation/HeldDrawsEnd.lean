module

public import EthLib.Consensus.Proofs.Transition.Totality.CandidateDraws

/-!
# Proofs: the assumption that the PQ proposer and payload draws end

`PqDrawsEndOfCandidates` names the two draws that a candidate floor cannot make end.

`EpochDrawsEndOfCandidates.of_pq` gives the remainder of the draw premise from them, from PQ.
-/

-- From PQ, a proposer search and a payload timeliness search stop only at a counter of `2^64`.
--
-- A draw accepts a candidate when `MAX_EFFECTIVE_BALANCE_ELECTRA · r ≤ b · 65535`.
--
-- Here `b` is the candidate's effective balance and `r` is a 16-bit word of a hash.
--
-- So whether a search ends is a fact about the hash, which a count of candidates does not decide.
--
-- `ProposersDrawEnd` and `EpochDraws.proposersPq` and `ptcPq` assume it for the same reason.
--
-- Those ask more: they ask it with an empty list and without the bounds of the draw.

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **From PQ, the proposer and payload timeliness draws end once their lists are not empty.**

These are the PQ arms of `EpochDrawsEndOfCandidates`.

An assumption on the hash of the draws: no bound on the state makes a search end. -/
structure PqDrawsEndOfCandidates (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) : Prop where
  /-- From PQ, the proposer draws one past the seed lookahead end once they have a candidate. -/
  proposers : .pq ≤ fork → ∀ synced,
    EpochTrace.run (EpochStage.action config checks) (readyStages ++ [.syncCommittees]) state =
        .ok synced →
      (∀ validator ∈ synced.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap preset fork) →
      synced.validators.data.size ≤ 2 ^ 40 →
      ProposersDrawEndOfCandidates synced (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)
  /-- From PQ, the payload timeliness draws of that epoch end once their slot has a member.

  They read the state after the attesting-set update. -/
  ptc : .pq ≤ fork → ∀ updated,
    EpochTrace.run (EpochStage.action config checks)
        (readyStages ++ [.syncCommittees, .proposerLookahead, .attestingSetUpdate]) state =
      .ok updated →
      (∀ validator ∈ updated.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap preset fork) →
      updated.validators.data.size ≤ 2 ^ 40 →
      (ptcSize preset fork).toNat * updated.validators.data.size < 2 ^ 64 →
      PtcDrawsEndOfMembers updated (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)

/-- From PQ, the draws with lists that are not empty end when the proposer and payload draws do.

The arm before PQ and the key arm, which holds only before PQ, say nothing. -/
theorem EpochDrawsEndOfCandidates.of_pq (pq : .pq ≤ fork) {state : BeaconState preset fork}
    (draws : PqDrawsEndOfCandidates config checks state) :
    EpochDrawsEndOfCandidates config checks state where
  beforePq early := absurd pq (Nat.not_le_of_lt early)
  keys during := absurd pq (Nat.not_le_of_lt (Nat.lt_trans during.2 (by decide)))
  proposers := draws.proposers
  ptc := draws.ptc

/-- At each epoch end of a run of slots, the proposer and payload draws end once lists have entries.
-/
def PqDrawsEndAtEnds (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot reached.state = .ok cached → PqDrawsEndOfCandidates config checks cached

end EthLib.Consensus
