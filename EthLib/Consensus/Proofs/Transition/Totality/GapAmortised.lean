module

public import EthLib.Consensus.Proofs.Transition.Totality.ReserveCredits
public import EthLib.Consensus.Proofs.Transition.EpochUpdates

/-!
# Proofs: the rises of the unexited stake, amortised against the credits

The effective balance of a validator rises only at an update, and only when its balance is more
than the upward band `U` above it. A fall resets it to the balance rounded down to an increment,
so a fall can leave a gap of almost one increment `inc`, and a later credit of just over `U - inc`
then lifts the effective balance by one increment.

So the rises are not bounded by the credits alone. They are bounded by the gaps between balance
and effective balance at the start, plus `U / (U - inc)` times the credits: on mainnet `U` is
1.25 ETH and `inc` 1 ETH, a factor of 5.

The proof carries one potential per validator. With `g` the balance less the effective balance,
the potential is `min (U * (g - inc)) ((U - inc) * g)`.

- A credit of `x` raises it by at most `U * x`, and a debit never raises it.
- A rise `r` at an update has `g > U` and `r ≤ g`, and lowers it by at least `(U - inc) * r`.
- A fall leaves a gap below one increment, where the potential is zero.
- At the start it is at most `(U - inc) * g`.

Every quantity is scaled by `U - inc`, so the statements need no division.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-! ## The potential of one gap -/

/-- The potential of a gap `g` between balance and effective balance, scaled by `U - inc`:
`min (U * (g - inc)) ((U - inc) * g)`, with `U` the upward band and `inc` the increment. -/
def Preset.gapPotential (preset : Preset) (gap : Nat) : Nat :=
  min (preset.upwardBand * (gap - preset.EFFECTIVE_BALANCE_INCREMENT.toNat))
    ((preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * gap)

/-- The potential is at most the gap, scaled. -/
theorem gapPotential_le_scaled (gap : Nat) :
    preset.gapPotential gap ≤
      (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * gap :=
  Nat.min_le_right _ _

/-- A larger gap has a larger potential. -/
theorem gapPotential_mono {low high : Nat} (le : low ≤ high) :
    preset.gapPotential low ≤ preset.gapPotential high := by
  unfold Preset.gapPotential
  have first := Nat.mul_le_mul_left preset.upwardBand
    (Nat.sub_le_sub_right le preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
  have second := Nat.mul_le_mul_left
    (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) le
  omega

/-- A credit of `x` raises the potential by at most `U * x`. -/
theorem gapPotential_add_le (gap credit : Nat) :
    preset.gapPotential (gap + credit) ≤
      preset.gapPotential gap + preset.upwardBand * credit := by
  unfold Preset.gapPotential
  generalize preset.upwardBand = U
  generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat = inc
  have first : U * (gap + credit - inc) ≤ U * (gap - inc) + U * credit := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have second : (U - inc) * (gap + credit) ≤ (U - inc) * gap + U * credit := by
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
  omega

/-- A rise of `d ≤ g` from a gap `g` above the upward band lowers the potential by at least
`(U - inc) * d`. -/
theorem gapPotential_rise {U inc gap rise : Nat} (above : U < gap) (le : rise ≤ gap) :
    (U - inc) * rise + min (U * (gap - rise - inc)) ((U - inc) * (gap - rise)) ≤
      min (U * (gap - inc)) ((U - inc) * gap) := by
  have split : (U - inc) * rise + (U - inc) * (gap - rise) = (U - inc) * gap := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' le]
  by_cases low : gap - rise ≤ inc
  · -- The potential after the rise is zero.
    have zero : gap - rise - inc = 0 := by omega
    rw [zero, Nat.mul_zero, Nat.min_eq_left (Nat.zero_le _), Nat.add_zero]
    refine Nat.le_min.mpr ⟨?_, Nat.mul_le_mul_left _ le⟩
    -- `(U - inc) * gap ≤ U * (gap - inc)`, since `U ≤ gap`.
    have scaled : (U - inc) * gap ≤ U * (gap - inc) := by
      rcases Nat.lt_or_ge U inc with small | large
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt small), Nat.zero_mul]
        exact Nat.zero_le _
      · have key : U * inc ≤ gap * inc := Nat.mul_le_mul_right _ (Nat.le_of_lt above)
        have lhs : (U - inc) * gap = U * gap - inc * gap := Nat.sub_mul _ _ _
        have rhs : U * (gap - inc) = U * gap - U * inc := Nat.mul_sub _ _ _
        rw [lhs, rhs, Nat.mul_comm inc gap]
        omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ le) scaled
  · refine Nat.le_min.mpr ⟨?_, ?_⟩
    · have part : U * (gap - rise - inc) + U * rise = U * (gap - inc) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have smaller : (U - inc) * rise ≤ U * rise := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have := Nat.min_le_left (U * (gap - rise - inc)) ((U - inc) * (gap - rise))
      omega
    · have := Nat.min_le_right (U * (gap - rise - inc)) ((U - inc) * (gap - rise))
      omega

/-- One update of an effective balance at most its cap pays any rise from the potential.

`band` and `positive` hold on mainnet: the increment is 1 ETH and the upward band 1.25 ETH. -/
theorem gapPotential_updatedEffectiveBalance
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (band : preset.EFFECTIVE_BALANCE_INCREMENT.toNat < preset.upwardBand)
    {largest balance effective result : Gwei} (capped : effective ≤ largest)
    (computed : updatedEffectiveBalance preset largest balance effective = .ok result) :
    (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
        (result.toNat - effective.toNat) + preset.gapPotential (balance.toNat - result.toNat) ≤
      preset.gapPotential (balance.toNat - effective.toNat) := by
  have cap := UInt64.le_iff_toNat_le.mp capped
  rcases updatedEffectiveBalance_split computed with ⟨rfl, -⟩ | ⟨rfl, out⟩
  · simp
  have value : (min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT) largest).toNat =
      min (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
        largest.toNat := by
    rw [UInt64.min_def, ← toNat_rounded (preset := preset)]
    split
    · rename_i h
      rw [Nat.min_eq_left (UInt64.le_iff_toNat_le.mp h)]
    · rename_i h
      rw [Nat.min_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)))]
  rw [value]
  have remainder := Nat.mod_lt balance.toNat positive
  have remainderLe := Nat.mod_le balance.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  rcases out with below | above
  · -- A fall: the new value is the balance rounded down, and the gap is below one increment.
    have rounded : min (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
        largest.toNat =
        balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
      Nat.min_eq_left (by omega)
    rw [rounded, show balance.toNat - balance.toNat %
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat - effective.toNat = 0 by omega, Nat.mul_zero,
      Nat.zero_add]
    unfold Preset.gapPotential
    rw [show balance.toNat - (balance.toNat - balance.toNat %
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat) - preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0
      by omega, Nat.mul_zero, Nat.min_eq_left (Nat.zero_le _)]
    exact Nat.zero_le _
  · -- A rise: the new value is at least the old one and at most the balance.
    generalize hr : min (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      largest.toNat = r
    have rLe : r ≤ balance.toNat := by
      rw [← hr]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _)
    have rGe : effective.toNat ≤ r := by
      rw [← hr]
      exact Nat.le_min.mpr ⟨by omega, cap⟩
    have gapEq : balance.toNat - r = balance.toNat - effective.toNat - (r - effective.toNat) := by
      omega
    unfold Preset.gapPotential
    rw [gapEq]
    exact gapPotential_rise (by omega) (by omega)

/-! ## The sums over the unexited validators

Each sum runs over the positions of the registry, and counts a position only when its validator
exits after the epoch. -/

/-- The balance at a position, or zero past the end of the balances. -/
def balanceAtNat (state : BeaconState preset fork) (i : Nat) : Nat :=
  ((state.balances.data[i]?).map (·.toNat)).getD 0

/-- The effective balance at a position, or zero past the end of the registry. -/
def effectiveAtNat (state : BeaconState preset fork) (i : Nat) : Nat :=
  ((state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0

/-- Whether the validator at a position exits after an epoch; false past the end. -/
def unexitedAt (state : BeaconState preset fork) (epoch i : Nat) : Bool :=
  ((state.validators.data[i]?).map fun v => decide (epoch < v.exitEpoch.toNat)).getD false

/-- The gap of a position: its balance less its effective balance, at least zero. -/
def gapAt (state : BeaconState preset fork) (i : Nat) : Nat :=
  balanceAtNat state i - effectiveAtNat state i

/-- A sum over the positions of the registry of the unexited validators only. -/
def unexitedSum (state : BeaconState preset fork) (epoch : Nat) (f : Nat → Nat) : Nat :=
  ((List.range state.validators.data.size).map fun i =>
    if unexitedAt state epoch i then f i else 0).sum

/-- The start gaps: the gaps of the validators unexited at `epoch`. -/
def gapSum (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  unexitedSum state epoch (gapAt state)

/-- The potential of the validators unexited at `epoch`. -/
def gapPotentialSum (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  unexitedSum state epoch fun i => preset.gapPotential (gapAt state i)

/-- The credit from `s` to `t`: the rise of the balance of each validator unexited at `epoch` in
`t`. A position new in `t` counts its whole balance. -/
def credited (s t : BeaconState preset fork) (epoch : Nat) : Nat :=
  unexitedSum t epoch fun i => balanceAtNat t i - balanceAtNat s i

/-- A filtered sum is the sum over the positions of the list of the members that pass. -/
private theorem sum_filter_eq_range {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ l : List α, ((l.filter p).map f).sum =
      ((List.range l.length).map fun i => ((l[i]?).map fun a => if p a then f a else 0).getD 0).sum
  | [] => by simp
  | a :: rest => by
    have ih := sum_filter_eq_range p f rest
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.map_some, Option.getD_some]
    rw [← ih]
    by_cases pass : p a = true <;> simp [pass]

/-- The unexited stake is the sum of the effective balances of the unexited validators. -/
theorem unexitedStake_eq_unexitedSum (state : BeaconState preset fork) (epoch : Nat) :
    unexitedStake state epoch = unexitedSum state epoch (effectiveAtNat state) := by
  unfold unexitedStake unexitedSum
  rw [sum_filter_eq_range, Array.length_toList]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  unfold unexitedAt effectiveAtNat
  rw [Array.getElem?_toList]
  cases state.validators.data[i]? with
  | none => rfl
  | some v => by_cases h : epoch < v.exitEpoch.toNat <;> simp [h]

/-- Sums over one list compare term by term. -/
private theorem sum_map_le_sum_map {f g : Nat → Nat} :
    ∀ (l : List Nat), (∀ i ∈ l, f i ≤ g i) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | a :: rest, le => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le a (by simp))
      (sum_map_le_sum_map rest fun i mem => le i (by simp [mem]))

/-- A sum of a product by a constant. -/
private theorem sum_map_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ l : List Nat, (l.map fun i => c * f i).sum = c * (l.map f).sum
  | [] => by simp
  | a :: rest => by simp [List.sum_cons, sum_map_mul_left c f rest, Nat.mul_add]

/-- A sum of a sum. -/
private theorem sum_map_add (f g : Nat → Nat) :
    ∀ l : List Nat, (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | a :: rest => by simp [List.sum_cons, sum_map_add f g rest]; omega

/-- A sum over a longer range adds only terms that are zero past the shorter one. -/
private theorem sum_range_extend {f : Nat → Nat} {short long : Nat} (le : short ≤ long)
    (zero : ∀ i, short ≤ i → f i = 0) :
    ((List.range short).map f).sum = ((List.range long).map f).sum := by
  induction long with
  | zero => rw [Nat.le_zero.mp le]
  | succ n ih =>
    rcases Nat.lt_or_ge n short with lt | ge
    · rw [show short = n + 1 by omega]
    · rw [List.range_succ, List.map_append, List.sum_append, ← ih ge]
      simp [zero n ge]

/-- (A) At the start of a run, the potential is at most the start gaps, scaled by `U - inc`. -/
theorem gapPotentialSum_le (state : BeaconState preset fork) (epoch : Nat) :
    gapPotentialSum state epoch ≤
      (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * gapSum state epoch := by
  unfold gapPotentialSum gapSum unexitedSum
  rw [← sum_map_mul_left]
  refine sum_map_le_sum_map _ fun i _ => ?_
  split
  · exact gapPotential_le_scaled _
  · simp

/-! ## The update of the effective balances -/

/-- The cap that the update of one effective balance uses at a fork. -/
abbrev updateCap (preset : Preset) (fork : Base.Fork) (v : Validator) : Gwei :=
  if .pq ≤ fork then PqDeposits.effectiveBalanceCap preset v
  else withdrawalMaxEffectiveBalance preset fork v

/-- A validator with a new effective balance at most its old cap is within its new cap. -/
private theorem le_updateCap_with {v : Validator} {value : Gwei}
    (le : value ≤ updateCap preset fork v) :
    value ≤ updateCap preset fork { v with effectiveBalance := value } := by
  unfold updateCap at le ⊢
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceIte] at le ⊢
    unfold PqDeposits.effectiveBalanceCap at le ⊢
    cases frozen : (v.exitEpoch == FAR_FUTURE_EPOCH && (PqDeposits.replaced v ||
        (decide (v.activationEligibilityEpoch < FAR_FUTURE_EPOCH) &&
          v.activationEpoch == FAR_FUTURE_EPOCH)))
    · simp only [PqDeposits.replaced] at frozen
      simp only [PqDeposits.replaced, frozen, Bool.false_eq_true, ↓reduceIte] at le ⊢
      exact le
    · simp only [PqDeposits.replaced] at frozen
      simp only [PqDeposits.replaced, frozen, ↓reduceIte]
      exact UInt64.le_refl _
  · simp only [pq, ↓reduceIte] at le ⊢
    exact le

/-- The term of a position in the invariant of the update pass: the rise so far, scaled, and the
potential of the gap of the original balance over the current effective balance. -/
private def passTerm (s cur : BeaconState preset fork) (epoch i : Nat) : Nat :=
  if unexitedAt s epoch i then
    (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
        (effectiveAtNat cur i - effectiveAtNat s i) +
      preset.gapPotential (balanceAtNat s i - effectiveAtNat cur i)
  else 0

/-- The invariant of the update pass: it changes only effective balances, keeps them within
their caps, and the terms stay within the starting potential. -/
private def PassHolds (s cur : BeaconState preset fork) (epoch : Nat) : Prop :=
  cur.balances = s.balances ∧ cur.validators.data.size = s.validators.data.size ∧
    (∀ i, unexitedAt cur epoch i = unexitedAt s epoch i) ∧
    (∀ v ∈ cur.validators.data, v.effectiveBalance ≤ updateCap preset fork v) ∧
    ((List.range s.validators.data.size).map (passTerm s cur epoch)).sum ≤
      gapPotentialSum s epoch

/-- One update keeps the invariant of the pass. -/
private theorem passHolds_updateEffectiveBalance
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (band : preset.EFFECTIVE_BALANCE_INCREMENT.toNat < preset.upwardBand)
    {s cur next : BeaconState preset fork} {epoch index : Nat}
    (holds : PassHolds s cur epoch)
    (computed : updateEffectiveBalance cur index = .ok next) : PassHolds s next epoch := by
  obtain ⟨balances, sized, exits, capped, summed⟩ := holds
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, balance, read, effective, updated, set⟩ := computed
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have foundAt := getValidatorAt_eq_ok_iff.mp found
  have readAt := getBalanceAt_eq_ok_iff.mp read
  have oldCapped := capped validator (Array.mem_of_getElem? foundAt)
  have newCapped : effective ≤ updateCap preset fork validator :=
    updatedEffectiveBalance_le_largest oldCapped updated
  -- The registry after the update, position by position.
  have atNext : ∀ i, (cur.putValidator index inside
      { validator with effectiveBalance := effective }).validators.data[i]? =
      if index = i then some { validator with effectiveBalance := effective }
      else cur.validators.data[i]? := by
    intro i
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set]
  have effNext : ∀ i, effectiveAtNat (cur.putValidator index inside
      { validator with effectiveBalance := effective }) i =
      if index = i then effective.toNat else effectiveAtNat cur i := by
    intro i
    unfold effectiveAtNat
    rw [atNext i]
    split <;> simp
  have effCur : effectiveAtNat cur index = validator.effectiveBalance.toNat := by
    simp [effectiveAtNat, foundAt]
  refine ⟨balances, ?_, fun i => ?_, fun v member => ?_, Nat.le_trans ?_ summed⟩
  · simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] using sized
  · rw [← exits i]
    unfold unexitedAt
    rw [atNext i]
    split
    · subst i
      simp [foundAt]
    · rfl
  · simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
    rcases Array.mem_or_eq_of_mem_set member with old | rfl
    · exact capped v old
    · exact le_updateCap_with newCapped
  · refine sum_map_le_sum_map _ fun i _ => ?_
    unfold passTerm
    split
    · rw [effNext i]
      split
      · subst i
        have balanceEq : balanceAtNat s index = balance.toNat := by
          simp [balanceAtNat, ← balances, readAt]
        rw [balanceEq]
        have step := gapPotential_updatedEffectiveBalance positive band oldCapped updated
        rw [← effCur] at step
        have split : (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
            (effective.toNat - effectiveAtNat s index) ≤
            (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
              (effective.toNat - effectiveAtNat cur index) +
            (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
              (effectiveAtNat cur index - effectiveAtNat s index) := by
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left _ (by omega)
        omega
      · exact Nat.le_refl _
    · exact Nat.le_refl _

/-- (B) The update of the effective balances pays each rise of the unexited stake from the
potential, when each effective balance is within its cap.

`capped` holds on runs from genesis by `Run.effectiveBalance_capped`; the PQ frozen cap is the
effective balance itself. -/
theorem amortised_processEffectiveBalanceUpdates
    (positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (band : preset.EFFECTIVE_BALANCE_INCREMENT.toNat < preset.upwardBand)
    {s t : BeaconState preset fork} (ok : processEffectiveBalanceUpdates s = .ok t)
    (capped : ∀ v ∈ s.validators.data, v.effectiveBalance ≤ updateCap preset fork v)
    (epoch : Nat) :
    (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
        (unexitedStake t epoch - unexitedStake s epoch) + gapPotentialSum t epoch ≤
      gapPotentialSum s epoch := by
  have start : PassHolds s s epoch := by
    refine ⟨rfl, rfl, fun _ => rfl, capped, Nat.le_of_eq ?_⟩
    unfold gapPotentialSum unexitedSum gapAt
    congr 1
    refine List.map_congr_left fun i _ => ?_
    unfold passTerm
    split <;> simp
  obtain ⟨balances, sized, exits, -, summed⟩ := processEffectiveBalanceUpdates_induction
    (fun cur => PassHolds s cur epoch)
    (fun _ _ _ holds step => passHolds_updateEffectiveBalance positive band holds step) start ok
  -- The terms split into the rises and the potential after the pass.
  have terms : ((List.range s.validators.data.size).map (passTerm s t epoch)).sum =
      (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
          unexitedSum s epoch (fun i => effectiveAtNat t i - effectiveAtNat s i) +
        gapPotentialSum t epoch := by
    unfold gapPotentialSum unexitedSum
    rw [sized, ← sum_map_mul_left, ← sum_map_add]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    unfold passTerm gapAt
    rw [exits i]
    have same : balanceAtNat t i = balanceAtNat s i := by simp [balanceAtNat, balances]
    simp only [same]
    split <;> simp
  -- The rise of the unexited stake is at most the sum of the rises.
  have rise : unexitedStake t epoch ≤ unexitedStake s epoch +
      unexitedSum s epoch (fun i => effectiveAtNat t i - effectiveAtNat s i) := by
    rw [unexitedStake_eq_unexitedSum, unexitedStake_eq_unexitedSum]
    unfold unexitedSum
    rw [sized, ← sum_map_add]
    refine sum_map_le_sum_map _ fun i _ => ?_
    rw [exits i]
    dsimp only
    split <;> omega
  have scaled := Nat.mul_le_mul_left
    (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (show unexitedStake t epoch - unexitedStake s epoch ≤
      unexitedSum s epoch (fun i => effectiveAtNat t i - effectiveAtNat s i) by omega)
  omega

/-! ## Stretches without an update of the effective balances -/

/-- A sum over the unexited validators of a state, over any range that covers its registry. -/
private theorem unexitedSum_eq_range (state : BeaconState preset fork) (epoch : Nat)
    (f : Nat → Nat) {long : Nat} (le : state.validators.data.size ≤ long) :
    unexitedSum state epoch f = ((List.range long).map fun i =>
      if unexitedAt state epoch i then f i else 0).sum := by
  unfold unexitedSum
  refine sum_range_extend le fun i past => ?_
  have none : state.validators.data[i]? = none := Array.getElem?_eq_none past
  simp [unexitedAt, none]

/-- (C) A stretch that keeps the effective balance at each existing position, adds positions only
with an effective balance at most their balance, and lets no position re-enter the unexited set,
raises the potential by at most `U` per Gwei credited. -/
theorem amortised_of_effectiveKept {s t : BeaconState preset fork} (epoch : Nat)
    (sized : s.balances.data.size = s.validators.data.size)
    (grows : s.validators.data.size ≤ t.validators.data.size)
    (kept : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      ∃ w, t.validators.data[i]? = some w ∧ w.effectiveBalance = v.effectiveBalance ∧
        (epoch < w.exitEpoch.toNat → epoch < v.exitEpoch.toNat))
    (entrants : ∀ (i : Nat) (w : Validator), s.validators.data.size ≤ i →
      t.validators.data[i]? = some w → w.effectiveBalance.toNat ≤ balanceAtNat t i) :
    (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
        (unexitedStake t epoch - unexitedStake s epoch) + gapPotentialSum t epoch ≤
      gapPotentialSum s epoch + preset.upwardBand * credited s t epoch := by
  generalize hk : preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat = k
  -- The terms of the four sums, over the registry of `t`.
  let A := fun i => if unexitedAt t epoch i then effectiveAtNat t i else 0
  let B := fun i => if unexitedAt s epoch i then effectiveAtNat s i else 0
  let P := fun i => if unexitedAt t epoch i then preset.gapPotential (gapAt t i) else 0
  let Q := fun i => if unexitedAt s epoch i then preset.gapPotential (gapAt s i) else 0
  let C := fun i => if unexitedAt t epoch i then balanceAtNat t i - balanceAtNat s i else 0
  have term : ∀ i, k * (A i - B i) + P i ≤ Q i + preset.upwardBand * C i := by
    intro i
    simp only [A, B, P, Q, C]
    rcases Nat.lt_or_ge i s.validators.data.size with old | new
    · -- An existing position keeps its effective balance and does not re-enter.
      obtain ⟨v, found⟩ : ∃ v, s.validators.data[i]? = some v :=
        ⟨_, Array.getElem?_eq_getElem old⟩
      obtain ⟨w, read, same, back⟩ := kept i v found
      have effEq : effectiveAtNat t i = effectiveAtNat s i := by
        simp [effectiveAtNat, read, found, same]
      by_cases inT : unexitedAt t epoch i = true
      · have inS : unexitedAt s epoch i = true := by
          simp only [unexitedAt, read, found, Option.map_some, Option.getD_some,
            decide_eq_true_eq] at inT ⊢
          exact back inT
        simp only [inT, inS, ↓reduceIte, gapAt, effEq, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
        exact Nat.le_trans (gapPotential_mono (by omega))
          (gapPotential_add_le (balanceAtNat s i - effectiveAtNat s i)
            (balanceAtNat t i - balanceAtNat s i))
      · simp only [inT, Bool.false_eq_true, ↓reduceIte, Nat.zero_sub, Nat.mul_zero,
          Nat.add_zero]
        exact Nat.zero_le _
    · -- A new position: its effective balance is at most its balance, which is all credit.
      have noneS : s.validators.data[i]? = none := Array.getElem?_eq_none new
      have noBalance : balanceAtNat s i = 0 := by
        simp [balanceAtNat, Array.getElem?_eq_none (show s.balances.data.size ≤ i by omega)]
      have outS : unexitedAt s epoch i = false := by simp [unexitedAt, noneS]
      simp only [outS, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.zero_add, noBalance]
      by_cases inT : unexitedAt t epoch i = true
      · obtain ⟨w, read⟩ : ∃ w, t.validators.data[i]? = some w := by
          cases h : t.validators.data[i]? with
          | none => simp [unexitedAt, h] at inT
          | some w => exact ⟨w, rfl⟩
        have funded : effectiveAtNat t i ≤ balanceAtNat t i := by
          simpa [effectiveAtNat, read] using entrants i w new read
        simp only [inT, ↓reduceIte, gapAt]
        have bound := gapPotential_le_scaled (preset := preset)
          (balanceAtNat t i - effectiveAtNat t i)
        rw [hk] at bound
        have whole : k * effectiveAtNat t i + k * (balanceAtNat t i - effectiveAtNat t i) =
            k * balanceAtNat t i := by
          rw [← Nat.mul_add]
          congr 1
          omega
        have smaller : k * balanceAtNat t i ≤ preset.upwardBand * balanceAtNat t i :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · simp only [inT, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero,
          Nat.le_refl]
  -- Sum the terms over the registry of `t`.
  have summed := sum_map_le_sum_map (List.range t.validators.data.size) fun i _ => term i
  rw [sum_map_add, sum_map_add, sum_map_mul_left, sum_map_mul_left] at summed
  have rise : (List.map A (List.range t.validators.data.size)).sum ≤
      (List.map B (List.range t.validators.data.size)).sum +
        (List.map (fun i => A i - B i) (List.range t.validators.data.size)).sum := by
    rw [← sum_map_add]
    exact sum_map_le_sum_map _ fun i _ => by omega
  have stakeT : unexitedStake t epoch = (List.map A (List.range t.validators.data.size)).sum := by
    rw [unexitedStake_eq_unexitedSum]
    rfl
  have stakeS : unexitedStake s epoch = (List.map B (List.range t.validators.data.size)).sum := by
    rw [unexitedStake_eq_unexitedSum, unexitedSum_eq_range _ _ _ grows]
  have potentialT : gapPotentialSum t epoch =
      (List.map P (List.range t.validators.data.size)).sum := rfl
  have potentialS : gapPotentialSum s epoch =
      (List.map Q (List.range t.validators.data.size)).sum := by
    unfold gapPotentialSum
    rw [unexitedSum_eq_range _ _ _ grows]
  have creditT : credited s t epoch = (List.map C (List.range t.validators.data.size)).sum := rfl
  have scaled := Nat.mul_le_mul_left k
    (show unexitedStake t epoch - unexitedStake s epoch ≤
      (List.map (fun i => A i - B i) (List.range t.validators.data.size)).sum by omega)
  rw [creditT, potentialT, potentialS]
  omega

/-- A sum over the unexited validators falls as the epoch grows. -/
theorem unexitedSum_anti (state : BeaconState preset fork) (f : Nat → Nat) {early late : Nat}
    (le : early ≤ late) : unexitedSum state late f ≤ unexitedSum state early f := by
  unfold unexitedSum
  refine sum_map_le_sum_map _ fun i _ => ?_
  unfold unexitedAt
  cases state.validators.data[i]? with
  | none => simp
  | some v =>
    by_cases later : late < v.exitEpoch.toNat
    · simp [later, show early < v.exitEpoch.toNat by omega]
    · simp [later]

/-- The potential falls as the epoch grows, so a read at a later epoch carries over. -/
theorem gapPotentialSum_anti (state : BeaconState preset fork) {early late : Nat}
    (le : early ≤ late) : gapPotentialSum state late ≤ gapPotentialSum state early :=
  unexitedSum_anti state _ le

/-! ## Composition and the factor -/

/-- Two stretches compose: the rises and the credits add, and the potential between them cancels.
-/
theorem amortised_trans {k U lifted lifted' credit credit' start middle finish : Nat}
    (first : k * lifted + middle ≤ start + U * credit)
    (second : k * lifted' + finish ≤ middle + U * credit') :
    k * (lifted + lifted') + finish ≤ start + U * (credit + credit') := by
  rw [Nat.mul_add, Nat.mul_add]
  omega

/-- A run closes against its start: with the potential at its start bounded by (A), the rises are
at most the start gaps plus `U / (U - inc)` times the credits. -/
theorem amortised_close (state : BeaconState preset fork) (epoch : Nat)
    {lifted credit finish : Nat}
    (run : (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * lifted + finish ≤
      gapPotentialSum state epoch + preset.upwardBand * credit) :
    (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * lifted ≤
      (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * gapSum state epoch +
        preset.upwardBand * credit := by
  have start := gapPotentialSum_le state epoch
  omega

/-- When the hysteresis quotient divides the increment, the factor `U / (U - inc)` is
`liftFactorNum / liftFactorDen`, that is `HYSTERESIS_UPWARD_MULTIPLIER /
(HYSTERESIS_UPWARD_MULTIPLIER - HYSTERESIS_QUOTIENT)`: the bound holds with those in place of
`U` and `U - inc`. -/
theorem liftFactor_of_scaled
    (divides : (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
      preset.HYSTERESIS_QUOTIENT.toNat = preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (band : preset.EFFECTIVE_BALANCE_INCREMENT.toNat < preset.upwardBand)
    {lifted gaps credit : Nat}
    (scaled : (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * lifted ≤
      (preset.upwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat) * gaps +
        preset.upwardBand * credit) :
    preset.liftFactorDen * lifted ≤
      preset.liftFactorDen * gaps + preset.liftFactorNum * credit := by
  unfold Preset.upwardBand at band scaled
  unfold Preset.liftFactorDen Preset.liftFactorNum
  rw [← divides] at band scaled
  generalize (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat = h
    at band scaled
  generalize preset.HYSTERESIS_UPWARD_MULTIPLIER.toNat = up at band scaled ⊢
  generalize preset.HYSTERESIS_QUOTIENT.toNat = q at band scaled ⊢
  have positive : 0 < h := by
    rcases Nat.eq_zero_or_pos h with zero | positive
    · simp [zero] at band
    · exact positive
  rw [← Nat.mul_sub] at scaled
  refine Nat.le_of_mul_le_mul_left ?_ positive
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact scaled

/-- On mainnet the quotient divides the increment and the increment is below the upward band. -/
theorem mainnet_amortised_premises :
    (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT / Preset.mainnet.HYSTERESIS_QUOTIENT).toNat *
        Preset.mainnet.HYSTERESIS_QUOTIENT.toNat =
      Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
    0 < Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
    Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat < Preset.mainnet.upwardBand := by
  decide

end EthLib.Consensus
