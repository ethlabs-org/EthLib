module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing
public import EthLib.Consensus.Proofs.HonestCoreQuorumRiseFall

/-!
# Proofs: a cap rise gains a key no more than its credits

This is pq-orbit-swarm task 500.

From Electra a cap only rises, and only by a switch to compounding, which queues the excess.

So a key whose cap rises gains over its cap at `x` at most its credits and its conversion excess.
-/

@[expose] public section

namespace EthLib.Consensus

open Base DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The cap at `x` of a key whose cap rises -/

/-- **From Electra, a cap that rises along a run starts at the activation balance.**

A cap is the activation balance or the compounding cap (`capAt_cases`).

It only rises along a run (`StakeFall.capAt_mono`): a compounding credential stays compounding. -/
theorem capAt_eq_min_of_rise {x u : ForkedBeaconState preset} (run : Run config checks x u)
    (caps : CapOrder preset) (electra : .pectra ≤ x.fork) {i : Nat}
    (inside : i < x.state.validators.data.size)
    (rose : StakeFall.capAt u i ≠ StakeFall.capAt x i) :
    StakeFall.capAt x i = preset.MIN_ACTIVATION_BALANCE.toNat := by
  have mono := StakeFall.capAt_mono run caps i
  have order := UInt64.le_iff_toNat_le.mp caps.compounding
  have insideU : i < u.state.validators.data.size :=
    Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps run.chainSteps)
  have electraU : .pectra ≤ u.fork := Nat.le_trans electra (fork_le_of_chainSteps run.chainSteps)
  rcases capAt_cases electra inside with atX | atX
  · exact atX
  · rcases capAt_cases electraU insideU with atU | atU <;> omega

/-- **From Electra, a cap at the compounding cap stays there along a run.**

So among keys present at `x` and at the compounding cap there, none has a cap that rises. -/
theorem capAt_eq_of_max {x u : ForkedBeaconState preset} (run : Run config checks x u)
    (caps : CapOrder preset) (electra : .pectra ≤ x.fork) {i : Nat}
    (inside : i < x.state.validators.data.size)
    (atMax : StakeFall.capAt x i = preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) :
    StakeFall.capAt u i = StakeFall.capAt x i := by
  by_contra rose
  have atMin := capAt_eq_min_of_rise run caps electra inside rose
  have mono := StakeFall.capAt_mono run caps i
  have order := UInt64.le_iff_toNat_le.mp caps.compounding
  have insideU : i < u.state.validators.data.size :=
    Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps run.chainSteps)
  have electraU : .pectra ≤ u.fork := Nat.le_trans electra (fork_le_of_chainSteps run.chainSteps)
  rcases capAt_cases electraU insideU with atU | atU <;> omega

/-! ## The effective balance of a key whose cap rises -/

/-- **From PQ, a position whose cap rises gains over its cap at `x` at most its credits.**

It adds the window term and its conversion excess, and no opening surplus at `x`.

The switch sets the balance to the activation balance, which is the cap at `x`, and queues the rest.

The rest is a deposit to the validator's own key in request form (`Run.validators_keysAt`).

When processed under the headline's `PubkeysDistinct` assumption, it credits the same position.

That is the `.deposits` pass, inside `credits`; this bound needs no such premise.

The tail enters the epoch of `u` at `Ru`, where the bands hold.

If the cap changed by `Ru`, task 457's `actualBalanceAt_le_of_converted` bounds the balance there.

Otherwise the cap at `Ru` is the cap at `x`, which bounds the effective balance. -/
theorem effectiveAt_le_of_capRise {g x u : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand) {i : Nat}
    (inside : i < x.state.validators.data.size)
    (rose : StakeFall.capAt u i ≠ StakeFall.capAt x i)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    effectiveAt u i ≤ StakeFall.capAt x i + StakeFall.credits i events +
      StakeFall.windowTerm preset + conversionExcess i tail := by
  have capX := capAt_eq_min_of_rise tail caps (Nat.le_trans (by decide) pq) inside rose
  have effX := StakeFall.effectiveAt_le_capAt genesis history caps i
  by_cases later : getCurrentEpoch x.state < getCurrentEpoch u.state
  swap
  · -- In one epoch the effective balance stays.
    have same : getCurrentEpoch u.state = getCurrentEpoch x.state :=
      UInt64.le_antisymm (UInt64.not_lt.mp later) (currentEpoch_le_of_chainSteps tail.chainSteps)
    have kept : effectiveAt u i = effectiveAt x i := tail.effectiveKept_of_same_epoch same i inside
    omega
  -- The tail enters the epoch of `u` at `Ru`, where the bands hold.
  obtain ⟨u', Ru, r1, okU, r2, split, entered, epochRu⟩ := tail.lastEpochEntry later
  have pqU' : .pq ≤ u'.fork := Nat.le_trans pq (fork_le_of_chainSteps r1.chainSteps)
  have atRu := StakeFall.hysteresis_of_pq_boundary okU pqU' bands entered
  have insideRu : i < Ru.state.validators.data.size :=
    Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps (r1.snoc (.slot okU)).chainSteps)
  have keptU : effectiveAt u i = effectiveAt Ru i :=
    r2.effectiveKept_of_same_epoch epochRu.symm i insideRu
  have capRu := StakeFall.effectiveAt_le_capAt genesis (history.append (r1.snoc (.slot okU)))
    caps i
  by_cases sameCap : StakeFall.capAt Ru i = StakeFall.capAt x i
  · omega
  -- The cap changed by `Ru`, so the balance there is within the activation balance and more.
  have coverRu : (getCurrentEpoch Ru.state).toNat ≤ high + 1 := by rw [epochRu]; exact cover
  obtain ⟨inner, innerOk, -⟩ := history.balanceEvents_bounded (r1.snoc (.slot okU)) genesis high
  have converted := actualBalanceAt_le_of_converted genesis history pq i (r1.snoc (.slot okU))
    coverRu innerOk sameCap
  have matched :=
    ((history.append (r1.snoc (.slot okU))).invariant genesis.invariant).balancesMatch
  have down := StakeFall.effectiveAt_le_of_hysteresis atRu matched i
  -- The first part's credits and excess are within the tail's.
  have credits := credits_middle_le genesis history .nil (r1.snoc (.slot okU)) r2
    (by rw [Run.nil_append, split]; exact replayed) innerOk i
  have excess := conversionExcess_append i (r1.snoc (.slot okU)) r2
  rw [split] at excess
  unfold StakeFall.windowTerm
  omega

/-! ## The rise charge by headroom at the cap at `x` -/

section RiseCapRise

open Cryptography.Bls

/-- The headroom form of position `i` read at its cap at `x`, for a tail from `x` to `u`.

A position present at `x` pays its headroom at `x` and its fall to its least price, as `riseCapAt`.

Only if its cap rises does it also pay its credits, a window term and its conversion excess.

A position absent at `x` pays its cap at `u` in full, as in `riseCapAt`. -/
noncomputable def headroomRiseAt {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (i : Nat) (events : List (BalanceEvent preset)) : Nat :=
  if i < x.state.validators.data.size then
    (StakeFall.capAt x i - effectiveAt x i) +
      (if StakeFall.capAt u i = StakeFall.capAt x i then 0
        else StakeFall.credits i events + StakeFall.windowTerm preset + conversionExcess i tail) +
      StakeFall.penalties i events + StakeFall.partials i events + StakeFall.windowTerm preset +
        openingDeficitAt x i
  else StakeFall.capAt u i

/-- The rise charge of position `i`: the smaller of `riseCapAt` and the headroom form at `x`. -/
noncomputable def riseCapRiseAt {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (i : Nat) (events : List (BalanceEvent preset)) : Nat :=
  min (riseCapAt x u i events) (headroomRiseAt tail i events)

/-- The rise charge by headroom at `x` is at most task 494's `riseCapAt`. -/
theorem riseCapRiseAt_le {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (i : Nat) (events : List (BalanceEvent preset)) :
    riseCapRiseAt tail i events ≤ riseCapAt x u i events :=
  Nat.min_le_left _ _

/-- **From PQ, a key held at `u` rises from its least held price by at most `riseCapRiseAt`.**

The `riseCapAt` part is `key_rise_cap`.

For the headroom form at `x`: a key absent at `x` is within its cap at `u`.

A key present at `x` whose cap stays is within its cap at `x`.

One whose cap rises is within `effectiveAt_le_of_capRise`.

Either way it fell from `x` to its least price by at most its charged fall (`key_fall_of_run`). -/
theorem key_rise_capRise {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (fits : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (unique : PubkeysDistinct x.state) {horizon : Epoch}
    (room : AnchorRegistryRoom preset x.state horizon)
    (inHorizon : getCurrentEpoch u.state ≤ horizon) {k : BLSPubkey} (held : k ∈ heldRefKeys u.state)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    effectiveWeight u.state k - (minWeight tail k).getD 0 ≤
      riseCapRiseAt tail (keyPosition u.state k) events := by
  have wide := key_rise_cap genesis history tail pq caps bands fits withdrawDelay twoSlots
    lookahead unique room inHorizon held cover replayed
  unfold riseCapRiseAt
  refine le_min wide ?_
  unfold headroomRiseAt
  set j := keyPosition u.state k
  -- The key sits at its position at `u`, with its effective balance there at most its cap.
  have uniqueU :=
    (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps (.of_izar_le (Nat.le_trans
      (by decide) pq))).2 unique
  obtain ⟨i', v', found', key'⟩ := present_of_held held
  obtain ⟨vk, readK, keyK⟩ := keyPosition_spec (s := u.state) (k := k)
    ⟨v', by simpa using Array.mem_of_getElem? found', key'⟩
  have atU := effectiveWeight_eq_effectiveAt_of_run
    (Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps)) (Run.nil : Run config checks u u)
    uniqueU readK
  rw [keyK] at atU
  have capU := StakeFall.effectiveAt_le_capAt genesis (history.append tail) caps j
  have etaU : effectiveAt (⟨u.fork, u.state⟩ : ForkedBeaconState preset) j = effectiveAt u j := rfl
  rw [etaU] at atU
  split
  swap
  · rw [atU]
    omega
  rename_i inside
  -- Its effective balance at `u` against its cap at `x`.
  have toCapX : effectiveAt u j ≤ StakeFall.capAt x j +
      (if StakeFall.capAt u j = StakeFall.capAt x j then 0
        else StakeFall.credits j events + StakeFall.windowTerm preset +
          conversionExcess j tail) := by
    split
    · rename_i same
      omega
    · rename_i rose
      have up := effectiveAt_le_of_capRise genesis history tail pq caps bands inside rose cover
        replayed
      omega
  obtain ⟨vx, foundX⟩ : ∃ vx, x.state.validators.data[j]? = some vx :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨kept, -⟩ := validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps (.of_izar_le
    (Nat.le_trans (by decide) pq))
  obtain ⟨vu, foundU, sameKey⟩ := validators_getElem?_of_validatorKeys_prefix kept foundX
  have keyX : vx.pubkey = k := by
    rw [foundU, Option.some.injEq] at readK
    rw [← sameKey, readK, keyK]
  obtain ⟨w, least⟩ := minWeight_isSome_of_held_end tail held
  have fall := key_fall_of_run genesis history tail pq caps bands fits withdrawDelay twoSlots
    lookahead unique room inHorizon foundX (keyX ▸ least) cover replayed
    (d := openingDeficitAt x j) (by unfold openingDeficitAt; omega)
  have atX := effectiveWeight_eq_effectiveAt_of_run pq (Run.nil : Run config checks x x) unique
    foundX
  rw [keyX] at fall atX
  rw [least, Option.getD_some, atU]
  rw [atX] at fall
  have eta : effectiveAt (⟨x.fork, x.state⟩ : ForkedBeaconState preset) j = effectiveAt x j := rfl
  rw [eta] at fall
  have capX := StakeFall.effectiveAt_le_capAt genesis history caps j
  omega

end RiseCapRise

/-! ## The cap-risers' charges over a set of keys -/

/-- From PQ, the conversion excesses of first-state positions, as numbers, take `blockCredits`.

This is task 457's `sum_conversionExcess_le` over positions given as numbers. -/
theorem sum_conversionExcess_le_nat {g x : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {P : Finset Nat} (inside : ∀ i ∈ P, i < x.state.validators.data.size) :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
      ∑ i ∈ P, conversionExcess i tail ≤ blockCredits config tail
  | _, .nil => by simp [conversionExcess]
  | y, .snoc (middle := m) pre step => by
    have earlier := sum_conversionExcess_le_nat genesis history pq lookahead inside pre
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨p, bound⟩ := cap_step_proposer genesis (history.append pre) step pqM lookahead
    -- The excess of the last step is within the step's block credit at `p`, and zero elsewhere.
    have stepSum : ∑ i ∈ P, (if StakeFall.capAt y i = StakeFall.capAt m i then 0
        else actualBalanceAt y i - preset.MIN_ACTIVATION_BALANCE.toNat) ≤
        stepBlockCredit config step := by
      calc _ ≤ ∑ i ∈ P, (if i = p.toNat then stepBlockCredit config step else 0) :=
            Finset.sum_le_sum fun i member => by
              split
              · exact Nat.zero_le _
              · rename_i changed
                have insideM := Nat.lt_of_lt_of_le (inside i member)
                  (registryGrows_of_chainSteps pre.chainSteps)
                have fits : i < 2 ^ 64 := Nat.lt_of_lt_of_le insideM
                  ((history.append pre).invariant genesis.invariant).registryIndexable
                have one := bound (UInt64.ofNat i) (by
                  rw [UInt64.toNat_ofNat_of_lt' fits]; exact insideM) (by
                  rw [UInt64.toNat_ofNat_of_lt' fits]; exact changed)
                rw [UInt64.toNat_ofNat_of_lt' fits] at one
                split
                · rename_i isP
                  subst isP
                  have same : UInt64.ofNat p.toNat = p := UInt64.ofNat_toNat
                  rw [same] at one
                  simp only [↓reduceIte] at one
                  omega
                · rename_i notP
                  have other : UInt64.ofNat i ≠ p := fun eq => notP (by
                    rw [← eq, UInt64.toNat_ofNat_of_lt' fits])
                  simp only [other, ↓reduceIte] at one
                  omega
        _ ≤ stepBlockCredit config step := by
            rw [Finset.sum_ite_eq']
            split <;> omega
    have split : ∑ i ∈ P, conversionExcess i (pre.snoc step) ≤
        ∑ i ∈ P, conversionExcess i pre +
          ∑ i ∈ P, (if StakeFall.capAt y i = StakeFall.capAt m i then 0
            else actualBalanceAt y i - preset.MIN_ACTIVATION_BALANCE.toNat) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [conversionExcess]
      omega
    show _ ≤ blockCredits config pre + stepBlockCredit config step
    omega

section ChargesCapRise

open Cryptography.Bls

/-- The headroom at `x` of the keys `K` held at `u`, each at its first position there.

A key present at `x` has its cap at `x` less its effective balance there.

A key absent at `x` has its cap at `u`. -/
noncomputable def headroomRiseOf (x u : ForkedBeaconState preset) (K : Finset BLSPubkey) : Nat :=
  ∑ k ∈ K, if keyPosition u.state k < x.state.validators.data.size then
    StakeFall.capAt x (keyPosition u.state k) - effectiveAt x (keyPosition u.state k)
  else StakeFall.capAt u (keyPosition u.state k)

/-- Whether the key `k`, present at `x`, has a cap at `u` other than its cap at `x`. -/
def capRose (x u : ForkedBeaconState preset) (k : BLSPubkey) : Prop :=
  keyPosition u.state k < x.state.validators.data.size ∧
    StakeFall.capAt u (keyPosition u.state k) ≠ StakeFall.capAt x (keyPosition u.state k)

instance (x u : ForkedBeaconState preset) (k : BLSPubkey) : Decidable (capRose x u k) := by
  unfold capRose
  infer_instance

/-- The charges of the keys `K` present at `x` whose cap rises: credits, a window term, excess. -/
noncomputable def capRiseChargesOf {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (K : Finset BLSPubkey) (events : List (BalanceEvent preset)) : Nat :=
  ∑ k ∈ K, if capRose x u k then
    StakeFall.credits (keyPosition u.state k) events + StakeFall.windowTerm preset +
      conversionExcess (keyPosition u.state k) tail
  else 0

/-- **From PQ, the keys whose cap rises pay their credits, a window term each, and `blockCredits`.**

Their conversion excesses together take task 457's `blockCredits` once, whatever their number. -/
theorem capRiseChargesOf_le {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (K : Finset BLSPubkey) (present : ∀ k ∈ K, ∃ v ∈ u.state.validators.data.toList, v.pubkey = k)
    (events : List (BalanceEvent preset)) :
    capRiseChargesOf tail K events ≤
      ∑ k ∈ K, (if capRose x u k then
        StakeFall.credits (keyPosition u.state k) events + StakeFall.windowTerm preset else 0) +
        blockCredits config tail := by
  classical
  -- The risers' excesses are those of distinct positions of `x`.
  set R := K.filter (capRose x u)
  have injective : Set.InjOn (keyPosition u.state) R := by
    intro k member k' member' same
    obtain ⟨v, read, key⟩ := keyPosition_spec (present k (Finset.mem_filter.mp member).1)
    obtain ⟨v', read', key'⟩ := keyPosition_spec (present k' (Finset.mem_filter.mp member').1)
    rw [same, read'] at read
    rw [← key, ← key', Option.some.inj read]
  have excess :
      ∑ k ∈ R, conversionExcess (keyPosition u.state k) tail ≤ blockCredits config tail := by
    rw [← Finset.sum_image (f := fun i => conversionExcess i tail) injective]
    exact sum_conversionExcess_le_nat genesis history pq lookahead (fun i member => by
      obtain ⟨k, inR, rfl⟩ := Finset.mem_image.mp member
      exact (Finset.mem_filter.mp inR).2.1) tail
  unfold capRiseChargesOf
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_add_distrib]
  exact Nat.add_le_add_left excess _

/-- **From Electra, no key at the compounding cap at `x` has a cap that rises.**

So the cap-risers' charges vanish at a state whose keys present at `x` all sit at that cap. -/
theorem capRiseChargesOf_eq_zero {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (caps : CapOrder preset) (electra : .pectra ≤ x.fork) (K : Finset BLSPubkey)
    (atMax : ∀ k ∈ K, keyPosition u.state k < x.state.validators.data.size →
      StakeFall.capAt x (keyPosition u.state k) = preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    (events : List (BalanceEvent preset)) :
    capRiseChargesOf tail K events = 0 := by
  unfold capRiseChargesOf
  refine Finset.sum_eq_zero fun k member => ?_
  split
  · rename_i risen
    exact absurd (capAt_eq_of_max tail caps electra risen.1 (atMax k member risen.1)) risen.2
  · rfl

/-- The rise charges of the keys `S` held at `u`, by headroom at `x`. -/
noncomputable def riseChargesCapRise {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (S : Finset BLSPubkey) (events : List (BalanceEvent preset)) : Nat :=
  ∑ k ∈ S, riseCapRiseAt tail (keyPosition u.state k) events

/-- The balance charges a tail observes, by headroom at `x`.

It is `balanceChargesCap` with `riseChargesCapRise` for the rises. -/
noncomputable def balanceChargesCapRise {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) : Nat :=
  2 * fallChargesAt x (tailEvents tail high) +
    riseChargesCapRise tail (recentRefKeys u.state) (tailEvents tail high) +
    2 * riseChargesCapRise tail (recentRefKeys u.state \ refKeys u.state) (tailEvents tail high)

/-- The balance charges by headroom at `x` are at most task 494's `balanceChargesCap`. -/
theorem balanceChargesCapRise_le {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (high : Nat) : balanceChargesCapRise tail high ≤ balanceChargesCap tail high := by
  unfold balanceChargesCapRise balanceChargesCap riseChargesCapRise riseChargesCap
  have one := Finset.sum_le_sum fun k (_ : k ∈ recentRefKeys u.state) =>
    riseCapRiseAt_le tail (keyPosition u.state k) (tailEvents tail high)
  have two := Finset.sum_le_sum fun k (_ : k ∈ recentRefKeys u.state \ refKeys u.state) =>
    riseCapRiseAt_le tail (keyPosition u.state k) (tailEvents tail high)
  omega

open DirectSafety.Apriori.Internal in
/-- **The headline by headroom at `x`, from PQ: task 494's headline with `riseCapRiseAt`.**

It reads each key present at `x` at its cap there.

It charges the keys whose cap rises `capRiseChargesOf` (`capRiseChargesOf_le`).

That charge is zero at a state whose keys sit at the compounding cap (`capRiseChargesOf_eq_zero`).

The rest is as in `Run.balanceChargesCap_le_priced`.

The tail runs from `x`, on a run from genesis, to `u` within the horizon `high + 1`.

It ends short of half a slashings vector after `x`, and the recovery rate is at least the bias.

At each state that splits it the base-reward total is at least `T`.

There a seat has at most `U` candidates.

The scores at `x` are at most `bound`.

Then twice the falls and three times the rises are at most:

- the penalties of `refKeys x` and of the recent keys at `u`, each at `Run.leakPenaltyPrice`;
- one slashing charge per newly slashed position, for each;
- the observed partials of those keys and their headroom at `x` (`headroomRiseOf`);
- the charges of those whose cap rises (`capRiseChargesOf`), and their opening deficit;
- the window term of each recent key.

The recent keys at `u` count once for the boundary keys too, which are among them. -/
theorem Run.balanceChargesCapRise_le_priced
    {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    {bound : Nat} (scored : ScoresAtMost bound x) {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    balanceChargesCapRise tail high ≤
      2 * (keysPenaltyPrice tail (refKeys x.state).card T U bound +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf x (refKeys x.state) events) +
        3 * (keysPenaltyPrice tail (recentRefKeys u.state).card T U bound +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf u (recentRefKeys u.state) events +
          (recentRefKeys u.state).card * StakeFall.windowTerm preset +
          headroomRiseOf x u (recentRefKeys u.state) +
          capRiseChargesOf tail (recentRefKeys u.state) events +
          deficitOf x u (recentRefKeys u.state)) := by
  classical
  have tailEv : tailEvents tail high = events := by
    simp [tailEvents, replayed, Except.toOption]
  -- The falls: the penalties of `refKeys x` at their positions there, and their partials.
  have presentX : ∀ k ∈ refKeys x.state, ∃ v ∈ x.state.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys (refKeys_subset_recentRefKeys _ member)
  have fallPen := Run.penalties_keys_le genesis history tail pq caps lookahead delay recovers short
    replayed (refKeys x.state) (Nat.le_refl _) presentX
    (fun k member => keyPosition_lt (presentX k member))
    (fun k member flagged => by
      obtain ⟨v, read, key⟩ := keyPosition_spec (presentX k member)
      simp only [slashedFlagAt, read, Option.map_some, Option.some.injEq] at flagged
      simp only [refKeys, Finset.mem_filter] at member
      exact member.2 ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? read), key, flagged⟩)
    scored positive floor uplift
  have fallEq : fallChargesAt x events =
      ∑ k ∈ refKeys x.state, StakeFall.penalties (keyPosition x.state k) events +
        partialsOf x (refKeys x.state) events := by
    simp only [fallChargesAt, partialsOf, Finset.sum_add_distrib]
  -- The rises: the boundary keys are among the recent keys.
  have boundary : riseChargesCapRise tail ((recentRefKeys u.state) \ refKeys u.state) events ≤
      riseChargesCapRise tail (recentRefKeys u.state) events :=
    Finset.sum_le_sum_of_subset Finset.sdiff_subset
  -- Each recent key pays at most its headroom form at `x`.
  have each : ∀ k ∈ (recentRefKeys u.state), riseCapRiseAt tail (keyPosition u.state k) events ≤
      (if keyPosition u.state k < x.state.validators.data.size then
          StakeFall.penalties (keyPosition u.state k) events else 0) +
        StakeFall.partials (keyPosition u.state k) events + StakeFall.windowTerm preset +
        (if keyPosition u.state k < x.state.validators.data.size then
            StakeFall.capAt x (keyPosition u.state k) - effectiveAt x (keyPosition u.state k)
          else StakeFall.capAt u (keyPosition u.state k)) +
        openingDeficitAt x (keyPosition u.state k) +
        (if capRose x u k then
          StakeFall.credits (keyPosition u.state k) events + StakeFall.windowTerm preset +
            conversionExcess (keyPosition u.state k) tail
        else 0) := by
    intro k _
    refine (Nat.min_le_right _ _).trans ?_
    unfold headroomRiseAt capRose
    by_cases here : keyPosition u.state k < x.state.validators.data.size
    · by_cases same : StakeFall.capAt u (keyPosition u.state k) =
          StakeFall.capAt x (keyPosition u.state k)
      · simp only [here, same, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
        omega
      · simp only [here, same, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
        omega
    · simp only [here, ↓reduceIte, false_and]
      omega
  have riseSum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib] at riseSum
  rw [← Finset.sum_filter] at riseSum
  have presentU : ∀ k ∈ (recentRefKeys u.state),
      ∃ v ∈ u.state.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys member
  have risePen := Run.penalties_keys_le genesis history tail pq caps lookahead delay recovers short
    replayed ((recentRefKeys u.state).filter
      (fun k => keyPosition u.state k < x.state.validators.data.size))
    ((Finset.card_filter_le _ _).trans (Nat.le_refl (recentRefKeys u.state).card))
    (fun k member => presentU k (Finset.mem_filter.mp member).1)
    (fun k member => (Finset.mem_filter.mp member).2)
    (fun k member flagged => by
      obtain ⟨inR, -⟩ := Finset.mem_filter.mp member
      obtain ⟨v, read, key⟩ := keyPosition_spec (presentU k inR)
      cases readX : x.state.validators.data[keyPosition u.state k]? with
      | none => simp [slashedFlagAt, readX] at flagged
      | some w =>
        simp only [slashedFlagAt, readX, Option.map_some, Option.some.injEq] at flagged
        obtain ⟨w', readU, marked⟩ := tail.slashedPersistence _ w readX flagged
        rw [read, Option.some.injEq] at readU
        subst readU
        simp only [recentRefKeys, Finset.mem_filter] at inR
        exact inR.2 ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? read), key, marked⟩)
    scored positive floor uplift
  have windowSum : ∑ k ∈ (recentRefKeys u.state), StakeFall.windowTerm preset =
      (recentRefKeys u.state).card * StakeFall.windowTerm preset := by
    rw [Finset.sum_const, smul_eq_mul]
  unfold balanceChargesCapRise
  rw [tailEv]
  unfold riseChargesCapRise at boundary ⊢
  simp only [partialsOf, headroomRiseOf, capRiseChargesOf, deficitOf] at fallEq riseSum ⊢
  omega

end ChargesCapRise

end EthLib.Consensus
