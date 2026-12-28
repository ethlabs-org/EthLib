module

public import EthLib.Consensus.Proofs.HonestAttestationList
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Slashings
-- The proofs use the private `Shaped` and `processAttestation_budgetStep`.
import all EthLib.Consensus.Proofs.HonestAttestationList
import EthLib.Consensus.Proofs.Transition.Committees

/-!
# Proofs: the valid attestations of a block from Gloas succeed

The conditions on an attestation are facts on its data, its bits and its signatures.

They read the state where the attestations of the block start.

An attestation writes only flags, one balance and the pending payments.

So the conditions on the later attestations stay true.

The proposer earns a reward for each attester, and the room covers every signature of the block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- An attestation of recent data, whose bits fit its committees and whose attesters signed. -/
structure ValidAttestation (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (electra : .pectra ≤ fork)
    (attestation : Attestation preset fork) : Prop where
  /-- The data are recent, and name the justified source. -/
  data : IncludableData state attestation.data
  /-- The committee bits name committees of the slot, and the bits number their members. -/
  committees : ∃ (count : UInt64) (committees : List (Array ValidatorIndex)),
    getCommitteeCountPerSlotChecked state attestation.data.target.epoch = .ok count ∧
    (∀ index ∈ getCommitteeIndices (attestation.committeeBits electra), index < count) ∧
    List.Forall₂ (fun index committee =>
        getBeaconCommittee state attestation.data.slot index = .ok committee)
      (getCommitteeIndices (attestation.committeeBits electra)) committees ∧
    -- One bit for each member of the committees, and a set bit in each committee.
    attestation.aggregationBits.bits.size = (committees.map (·.size)).sum ∧
    ∀ (k : Nat) (committee : Array ValidatorIndex), committees[k]? = some committee →
      ∃ j < committee.size,
        attestation.aggregationBits.bits[((committees.take k).map (·.size)).sum + j]? = some true
  /-- There is an attester, and the attesters signed the data, in order of index.

  Before Izar one aggregate signature covers them, and from PQ each has its own signature. -/
  signed : ∃ attesters, getAttestingIndices state attestation = .ok attesters ∧ attesters ≠ [] ∧
    (∀ before : fork < .izar, BlsAggregateSigned config checks state
      (attesters.filterMap fun index =>
        (state.validators.data[index.toNat]?).map (·.pubkey)).toArray
      DOMAIN_BEACON_ATTESTER (some attestation.data.target.epoch) attestation.data
      (attestation.signature.bls before)) ∧
    ∀ pq : .pq ≤ fork, (attestation.signature.xmss pq).data.size = attesters.length ∧
      ∀ (position : Nat) (index : ValidatorIndex) (signature : XMSSSignature),
        attesters[position]? = some index →
        (attestation.signature.xmss pq).data[position]? = some signature →
        XmssSigned config checks state
          (getValidatorXmssPubkey state (Nat.le_trans (by decide) pq) index)
          DOMAIN_BEACON_ATTESTER (some attestation.data.target.epoch) attestation.data signature

/-- The room for attestations in a state from Gloas, with `signers` attesters still to come.

Each attester earns the proposer at most a share of `B * max 1 scale`.

Here `B` is the ceiling of a base reward, and `scale` bounds the orbit scaling. -/
structure AttestationRoom (budget scoreBound scale signers : Nat)
    (state : BeaconState preset fork) : Prop where
  /-- The buffer of block roots reaches the previous epoch. -/
  roots : preset.RootsReachPreviousEpoch
  /-- It also reaches the slot before the first slot of that epoch. -/
  gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat
  /-- The slot has room for that buffer. -/
  slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64
  /-- An attestation comes after its slot. -/
  delay : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat
  /-- The increment is positive. -/
  increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0
  /-- Its product with the reward factor fits. -/
  scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64
  /-- From PQ the ceiling of a base reward times any count of candidates fits. -/
  wide : .pq ≤ fork → preset.baseRewardCeilingAt fork * 2 ^ 26 < 2 ^ 64
  /-- The balances are within the budget. -/
  holds : WithinBudget budget scoreBound state
  /-- From Izar each stored maximum is at most the largest one. -/
  storedBound : .izar ≤ fork → ∀ v ∈ state.validators.data,
    v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR
  /-- The members of the attesting sets are in the registry. -/
  inRange : AttestingSetsInRange state
  /-- The members are active. -/
  active : AttestingSetsActive state
  /-- The set of the current epoch is held. -/
  held : AttestingSetHeld state (getCurrentEpoch state)
  /-- So is that of the previous epoch. -/
  previousHeld : AttestingSetHeld state (getPreviousEpoch state)
  /-- From PQ the orbit scaling of the current set is at most `scale`. -/
  fitCurrent : ∀ pq : .pq ≤ fork, OrbitScaleFitAt state pq (getCurrentEpoch state) scale
  /-- So is that of the previous set. -/
  fitPrevious : ∀ pq : .pq ≤ fork, OrbitScaleFitAt state pq (getPreviousEpoch state) scale
  /-- Each validator has flags for both epochs. -/
  participation : ParticipationMatches state
  /-- From PQ the total of the base reward curve fits. -/
  pqRoom : .pq ≤ fork → BaseRewardRoom state
  /-- Each pending payment has room for the validators that may still weigh it. -/
  paid : PaymentRoom state
  /-- The proposer of the slot is a validator of the registry. -/
  proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
    index.toNat < state.validators.data.size
  /-- The budget leaves room for the rewards of the attesters still to come. -/
  rewards : budget + signers * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) / 448 +
    signers * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) < 2 ^ 64

/-! ## The checks of one attestation -/

/-- The committees of an attestation have the total size that its bits number. -/
private theorem attestationCommitteesSize_of_committees {data : AttestationData}
    {bits : Array Bool} {count : UInt64}
    -- The target epoch has `count` committees per slot.
    (countOk : getCommitteeCountPerSlotChecked state data.target.epoch = .ok count) :
    -- Take committee indices, their committees and an offset into the bits.
    ∀ {indices : List CommitteeIndex} {committees : List (Array ValidatorIndex)} (offset : Nat),
      -- Each index gives its committee at the slot of the data.
      List.Forall₂ (fun index committee =>
        getBeaconCommittee state data.slot index = .ok committee) indices committees →
      -- Each index is below the count.
      (∀ index ∈ indices, index < count) →
      -- The committees fit in the bits after the offset.
      offset + (committees.map (·.size)).sum ≤ bits.size →
      -- Each committee has a set bit among its own bits.
      (∀ (k : Nat) (committee : Array ValidatorIndex), committees[k]? = some committee →
        ∃ j < committee.size,
          bits[offset + ((committees.take k).map (·.size)).sum + j]? = some true) →
      -- The size computed from the offset is the offset plus the total size of the committees.
      attestationCommitteesSize state data bits indices offset =
        .ok (offset + (committees.map (·.size)).sum)
  | _, _, offset, .nil, _, _, _ => by simp [attestationCommitteesSize_nil]
  | _, _, offset, .cons (a := index) (b := committee) (l₁ := rest) (l₂ := others) read reads,
      below, fits, marked => by
    simp only [List.map_cons, List.sum_cons] at fits ⊢
    obtain ⟨seat, seatLt, set⟩ := marked 0 committee rfl
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at set
    -- The marked seat gives the committee an attester.
    obtain ⟨attesters, attestersOk, some⟩ : ∃ attesters,
        committeeAttesters bits offset committee = .ok attesters ∧ attesters ≠ [] := by
      refine ⟨_, committeeAttesters_eq_ok_iff.mpr ⟨fun _ => by omega, rfl⟩,
        List.ne_nil_of_mem (a := committee[seat]) (List.mem_filterMap.mpr
          ⟨(committee[seat], seat), ?_, ?_⟩)⟩
      · exact List.mem_zipIdx_iff_getElem?.mpr (by simp [seatLt])
      · simp [Array.getD_eq_getD_getElem?, set]
    have later := attestationCommitteesSize_of_committees countOk (bits := bits)
      (offset + committee.size) reads
      (fun other member => below other (List.mem_cons_of_mem _ member)) (by omega)
      fun k other found => by
        obtain ⟨j, jLt, bit⟩ := marked (k + 1) other (by simpa using found)
        refine ⟨j, jLt, ?_⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at bit
        rw [← bit]
        congr 1
        omega
    rw [attestationCommitteesSize_cons]
    simp [countOk, below index List.mem_cons_self, read, attestersOk, some, later, liftAccessor,
      ensure, Except.mapError, bind, Except.bind, Nat.add_assoc]

/-- A valid attestation passes the committee check. -/
theorem ValidAttestation.checkAttestationCommittees {electra : .pectra ≤ fork}
    (gloas : .glamsterdam ≤ fork) {attestation : Attestation preset fork}
    (valid : ValidAttestation config checks state electra attestation) :
    checkAttestationCommittees state attestation = .ok () := by
  obtain ⟨count, committees, countOk, below, reads, sized, marked⟩ := valid.committees
  have total := attestationCommitteesSize_of_committees countOk
    (bits := attestation.aggregationBits.bits) 0 reads below (by omega) (by simpa using marked)
  simp only [EthLib.Consensus.checkAttestationCommittees, electra, gloas, ↓reduceDIte,
    ↓reduceIte, valid.data.indexed.1, total, ensure, bind, Except.bind]
  simp [sized]

/-- The indexed form of a valid attestation passes the signature check. -/
theorem ValidAttestation.indexed {electra : .pectra ≤ fork} {attestation : Attestation preset fork}
    (valid : ValidAttestation config checks state electra attestation)
    (inRange : AttestingSetsInRange state) :
    ∃ indexed, getIndexedAttestation state attestation = .ok indexed ∧
      isValidIndexedAttestation config checks state indexed = .ok true := by
  obtain ⟨attesters, attestersOk, nonempty, aggregate, each⟩ := valid.signed
  have fits : attesters.length ≤ maxAttesters preset fork :=
    Nat.le_trans (length_getAttestingIndices_le attestersOk)
      attestation.aggregationBits.size_le_limit
  have registered : ∀ index ∈ attesters, index.toNat < state.validators.data.size :=
    fun _ member => lt_size_of_mem_getActiveValidatorIndices inRange
      (mem_getActiveValidatorIndices_of_getAttestingIndices attestersOk member)
  refine ⟨⟨.ofSszList ⟨attesters.toArray, by simpa using fits⟩, attestation.data,
      attestation.signature⟩,
    ?_, ValidIndexed.isValidIndexedAttestation ⟨by simpa using nonempty, ?_, ?_,
      fun before => by simpa using aggregate before, fun pq => by simpa using (each pq).1,
      fun pq position index signature atIndex atSignature => ?_⟩⟩
  · simp only [getIndexedAttestation, attestersOk, bind, Except.bind, indexedAttestationOf]
    rw [dite_eq_left fits]
    rfl
  · simpa using (sortedSet_eq_self (getAttestingIndices_sorted attestersOk)).symm
  · exact fun index member => registered index (by simpa using member)
  · have listed : attesters[position]? = some index := by simpa using atIndex
    have inside := registered index (List.mem_of_getElem? listed)
    refine ⟨_, getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem inside), ?_⟩
    have verifies := (each pq).2 position index signature listed atSignature
    simp only [getValidatorXmssPubkey, Array.getElem?_eq_getElem inside] at verifies
    exact verifies

/-- **A valid attestation succeeds**, in a state with room for its attesters. -/
theorem processAttestation_exists_ok_of_valid {budget scoreBound scale signers own : Nat}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {attestation : Attestation preset fork} (parentSlot : Slot)
    -- The state has room for `signers` attesters.
    (room : AttestationRoom budget scoreBound scale signers state)
    -- The room covers its attesters.
    (counted : own ≤ signers)
    -- The attestation has at most `own` attesters.
    (attesting : ∀ attesters, getAttestingIndices state attestation = .ok attesters →
      attesters.length ≤ own)
    -- The attestation is valid in the state.
    (valid : ValidAttestation config checks state electra attestation) :
    -- Processing the attestation succeeds.
    ∃ after, processAttestation config checks state parentSlot attestation = .ok after := by
  have early := valid.data.early
  have delay := room.delay
  have rewards := room.rewards
  -- Each attester earns at most the ceiling of a base reward, scaled in the orbit.
  have share : ∀ {attesters ceiling}, getAttestingIndices state attestation = .ok attesters →
      ceiling ≤ preset.baseRewardCeilingAt fork * max 1 scale →
        budget + attesters.length * (64 * ceiling) < 2 ^ 64 := by
    intro attesters ceiling attestersOk low
    have paid := Nat.mul_le_mul ((attesting attesters attestersOk).trans counted)
      (Nat.mul_le_mul_left 64 low)
    omega
  by_cases pq : .pq ≤ fork
  · -- The set of the target epoch meets the bound on the orbit scaling.
    have fit : OrbitScaleFitAt state pq attestation.data.target.epoch scale := by
      rcases valid.data.recent with same | same <;> rw [same]
      · exact room.fitPrevious pq
      · exact room.fitCurrent pq
    obtain ⟨after, ok, -⟩ := processAttestation_exists_ok_of_pq (config := config)
      (checks := checks) pq parentSlot room.roots (fun _ => room.gloasRoots)
      room.slotRoom room.increment room.scaled room.holds
      (room.storedBound (Nat.le_trans (by decide) pq)) room.participation
      room.inRange (room.pqRoom pq) (fun _ _ read _ _ => fit.product_lt read (room.wide pq))
      (fun attestingSet attesters read attestersOk =>
        share attestersOk (fit.ceiling_le read (preset.baseRewardCeilingAt fork)))
      valid.data.recent valid.data.slotEpoch (by omega) early
      (fun before => absurd pq (Nat.not_le_of_lt (Nat.lt_trans before (by decide))))
      (valid.checkAttestationCommittees gloas) valid.data.source
      (fun _ => valid.data.indexed.2) room.paid (valid.indexed room.inRange) room.proposer
    exact ⟨after, ok⟩
  -- Before PQ the reward of an attester is its base reward.
  have before := Nat.lt_of_not_le pq
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  have low : preset.baseRewardCeilingAt fork ≤ preset.baseRewardCeilingAt fork * max 1 scale :=
    Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨after, ok, -⟩ := processAttestation_exists_ok (config := config) (checks := checks)
    altair parentSlot room.roots (fun _ => room.gloasRoots) room.slotRoom room.holds room.inRange
    room.participation (preset.baseRewardCeilingAt fork)
    (fun total attesters totalOk attestersOk attester member => by
      have inside := lt_size_of_mem_getActiveValidatorIndices room.inRange
        (mem_getActiveValidatorIndices_of_getAttestingIndices attestersOk member)
      have summed := Nat.lt_of_le_of_lt room.holds.effectiveBalanceSum_le
        (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (share attestersOk low))
      obtain ⟨total', ok, least, -⟩ :=
        getTotalActiveBalance_exists_ok_of_lt before room.holds.within summed
      rw [getBaseRewardTotal_of_lt_pq before, ok, Except.ok.injEq] at totalOk
      subst totalOk
      rw [attesterRewardAt_of_lt_pq before]
      have one := Nat.le_mul_of_pos_left (64 * preset.baseRewardCeilingAt fork)
        (List.length_pos_of_mem member)
      have fits := share attestersOk low
      exact getBaseReward_exists_le altair room.holds room.storedBound room.increment room.scaled
        (by omega) least attester inside)
    (fun attesters attestersOk => share attestersOk low) room.pqRoom valid.data.recent
    valid.data.slotEpoch (by omega) early
    (fun older => absurd (Nat.lt_of_lt_of_le older (Nat.le_trans (by decide) gloas))
      (Nat.lt_irrefl _))
    (valid.checkAttestationCommittees gloas) valid.data.source (fun _ => valid.data.indexed.2)
    room.paid (valid.indexed room.inRange) room.proposer
  exact ⟨after, ok⟩

/-! ## The list of attestations -/

/-- An accepted attestation keeps the room, less its attesters.

It also changes only balances, flags and pending payments. -/
private theorem AttestationRoom.step {budget scoreBound scale signers own : Nat}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {attestation : Attestation preset fork} {parentSlot : Slot}
    -- The state has room for `signers` attesters.
    (room : AttestationRoom budget scoreBound scale signers state)
    -- The room covers the attesters of the attestation.
    (counted : own ≤ signers)
    -- The attestation has at most `own` attesters.
    (attesters : ∀ attesters, getAttestingIndices state attestation = .ok attesters →
      attesters.length ≤ own)
    -- Processing the attestation gives the state `after`.
    (ok : processAttestation config checks state parentSlot attestation = .ok after) :
    -- The state after has room for `signers - own`, with the budget raised by their rewards.
    AttestationRoom (budget + own * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) / 448)
      scoreBound scale (signers - own) after ∧
      -- The step changes only balances, flags and pending payments.
      Shaped state after := by
  have rewards := room.rewards
  have twoSlots := room.roots.twoSlots
  have reach := room.gloasRoots
  have fitsRoots := preset.SLOTS_PER_HISTORICAL_ROOT.toNat_lt
  generalize unit : 64 * (preset.baseRewardCeilingAt fork * max 1 scale) = share at rewards ⊢
  have whole := Nat.mul_le_mul_right share counted
  obtain ⟨-, holds, participation, -, shaped⟩ := processAttestation_budgetStep (budget := budget)
    (spent := 0) (weight := own) (scale := scale) (state := state)
    (Nat.le_trans (by decide) gloas) room.increment
    room.scaled rfl (by simpa using room.holds) room.storedBound room.inRange room.held
    room.active room.participation
    (fun pq => ⟨room.previousHeld pq, room.fitPrevious pq, room.fitCurrent pq, room.wide pq⟩)
    attesters (by rw [unit]; omega) ok
  have paid := processAttestation_paymentRoom (by omega) (by omega) ok room.paid room.inRange
  -- The two shares, each rounded down, are at most the share of their sum.
  have split : own * share / 448 + (signers - own) * share / 448 ≤ signers * share / 448 := by
    refine Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right ?_)
    rw [← Nat.add_mul, Nat.add_sub_cancel' counted]
  have rest := Nat.mul_le_mul_right share (Nat.sub_le signers own)
  refine ⟨?_, shaped⟩
  rw [unit, Nat.zero_add] at holds
  obtain ⟨_, _, _, _, rfl⟩ := shaped
  exact ⟨room.roots, room.gloasRoots, room.slotRoom, room.delay, room.increment, room.scaled,
    room.wide, holds, room.storedBound, room.inRange, room.active, room.held,
    room.previousHeld, room.fitCurrent, room.fitPrevious, participation, room.pqRoom, paid,
    room.proposer, by rw [unit]; omega⟩

/-- An attestation keeps its attesters when only balances, flags and pending payments change. -/
private theorem getAttestingIndices_of_shaped (shaped : Shaped state after)
    (attestation : Attestation preset fork) :
    getAttestingIndices after attestation = getAttestingIndices state attestation := by
  obtain ⟨_, _, _, _, rfl⟩ := shaped
  refine getAttestingIndices_eq_of_eq ?_ ?_ attestation fun _ => ?_ <;> rfl

/-- A valid attestation stays valid when only balances, flags and pending payments change. -/
private theorem ValidAttestation.of_shaped {electra : .pectra ≤ fork}
    {attestation : Attestation preset fork}
    (valid : ValidAttestation config checks state electra attestation)
    (shaped : Shaped state after) :
    ValidAttestation config checks after electra attestation := by
  obtain ⟨attesters, read, signed⟩ := valid.signed
  rw [← getAttestingIndices_of_shaped shaped attestation] at read
  obtain ⟨_, _, _, _, rfl⟩ := shaped
  exact ⟨⟨valid.data.afterPrevious, valid.data.beforeCurrent, valid.data.slotEpoch,
    valid.data.early, valid.data.indexed, valid.data.source⟩, valid.committees,
    attesters, read, signed⟩

/-- **The valid attestations of a block succeed**, in a state with room for their attesters.

They keep the budget, raised by at most the rewards of the proposer. -/
theorem foldlM_processAttestation_exists_ok_of_valid {budget scoreBound scale signers : Nat}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {attestations : List (Attestation preset fork)} (parentSlot : Slot)
    -- The state has room for `signers` attesters.
    (room : AttestationRoom budget scoreBound scale signers state)
    -- The room covers a bound on the attesters of each attestation.
    (own : Attestation preset fork → Nat) (counted : (attestations.map own).sum ≤ signers)
    -- Each attestation has at most its bound of attesters.
    (attesting : ∀ attestation ∈ attestations, ∀ attesters,
      getAttestingIndices state attestation = .ok attesters →
        attesters.length ≤ own attestation)
    -- Each attestation is valid in the state where the first one runs.
    (valid : ∀ attestation ∈ attestations,
      ValidAttestation config checks state electra attestation) :
    -- Processing the attestations in order succeeds, with the state `after`.
    ∃ after,
      attestations.foldlM (processAttestation config checks · parentSlot ·) state = .ok after ∧
      -- The rewards of the proposer add at most `spent` to the budget, within this bound.
      ∃ spent, spent ≤
          signers * (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) / 448 ∧
        -- The state after is within the budget raised by `spent`.
        WithinBudget (budget + spent) scoreBound after ∧
        -- Its lists of flags have one entry for each validator.
        ParticipationMatches after := by
  induction attestations generalizing state budget signers with
  | nil => exact ⟨state, rfl, 0, Nat.zero_le _, room.holds, room.participation⟩
  | cons first rest ih =>
    simp only [List.map_cons, List.sum_cons] at counted
    have firstValid := valid first List.mem_cons_self
    obtain ⟨middle, firstOk⟩ :=
      processAttestation_exists_ok_of_valid gloas parentSlot room (own := own first) (by omega)
        (attesting first List.mem_cons_self) firstValid
    obtain ⟨roomed, shaped⟩ :=
      room.step gloas (by omega) (attesting first List.mem_cons_self) firstOk
    obtain ⟨after, restOk, spent, spentLe, holds, participation⟩ := ih roomed (by omega)
      (fun attestation member attesters attestersOk =>
        attesting attestation (List.mem_cons_of_mem _ member) attesters (by
          rw [← getAttestingIndices_of_shaped shaped attestation]
          exact attestersOk))
      fun attestation member =>
        (valid attestation (List.mem_cons_of_mem _ member)).of_shaped shaped
    refine ⟨after, by simp only [List.foldlM_cons, firstOk, bind, Except.bind]; exact restOk,
      _, ?_, by rw [← Nat.add_assoc]; exact holds, participation⟩
    refine (Nat.add_le_add_left spentLe _).trans
      (Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right ?_))
    rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]

/-- A valid attestation stays valid after steps that keep what its conditions read.

The slashings of a block are such steps, and so are the steps before its operations. -/
theorem ValidAttestation.of_kept {electra : .pectra ≤ fork} {attestation : Attestation preset fork}
    -- The attestation is valid in the state before the steps.
    (valid : ValidAttestation config checks state electra attestation)
    -- The steps are a frame: they keep the slot and the checkpoints, among other fields.
    (frame : Frame state after)
    -- The members of the attesting sets are in the registry.
    (inRange : AttestingSetsInRange state)
    -- The steps keep the block roots.
    (blockRoots : after.blockRoots = state.blockRoots)
    -- They keep the active validators of the target epoch.
    (active : getActiveValidatorIndicesChecked after attestation.data.target.epoch =
      getActiveValidatorIndicesChecked state attestation.data.target.epoch)
    -- They keep the seed of its committees.
    (seed : getSeed after attestation.data.target.epoch DOMAIN_BEACON_ATTESTER =
      getSeed state attestation.data.target.epoch DOMAIN_BEACON_ATTESTER) :
    -- The attestation is valid in the state after the steps.
    ValidAttestation config checks after electra attestation := by
  have epoch : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, frame.slot]
  have previous : getPreviousEpoch after = getPreviousEpoch state := by
    simp only [getPreviousEpoch, epoch]
  have slotEpoch := valid.data.slotEpoch
  obtain ⟨count, committees, countOk, below, reads, sized, marked⟩ := valid.committees
  obtain ⟨attesters, attestersOk, nonempty, aggregate, each⟩ := valid.signed
  have registered : ∀ index ∈ attesters, index.toNat < state.validators.data.size :=
    fun _ member => lt_size_of_mem_getActiveValidatorIndices inRange
      (mem_getActiveValidatorIndices_of_getAttestingIndices attestersOk member)
  refine ⟨⟨by rw [previous]; exact valid.data.afterPrevious,
    by rw [epoch]; exact valid.data.beforeCurrent, slotEpoch,
    by rw [frame.slot]; exact valid.data.early, ⟨valid.data.indexed.1, fun same =>
      valid.data.indexed.2 (by rwa [isAttestationSameSlot_congr frame.slot blockRoots] at same)⟩,
    by rw [epoch, frame.currentJustified, frame.previousJustified]; exact valid.data.source⟩,
    ⟨count, committees, by simpa only [getCommitteeCountPerSlotChecked, active] using countOk,
      below, ?_, sized, marked⟩,
    attesters, ?_, nonempty, fun before => ?_, fun pq => ⟨(each pq).1,
      fun position index signature atIndex atSignature => ?_⟩⟩
  · have kept := CommitteesKept.of_seed active seed
    exact reads.imp fun index committee read => by rw [kept _ index slotEpoch.symm]; exact read
  · rw [slotEpoch] at active seed
    exact (getAttestingIndices_eq_of_seed active seed).trans attestersOk
  · rw [pubkeys_of_frame frame registered]
    exact (aggregate before).of_kept frame.slot frame.forkVersions frame.genesisValidatorsRoot
  · rw [getValidatorXmssPubkey_eq_of_keyFields_prefix frame.keyFieldsPrefix _
      (registered index (List.mem_of_getElem? atIndex))]
    exact ((each pq).2 position index signature atIndex atSignature).of_kept frame.slot
      frame.forkVersions frame.genesisValidatorsRoot

end EthLib.Consensus
