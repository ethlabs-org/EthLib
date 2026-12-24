module

public import EthLib.Consensus.Proofs.Transition.IzarValidators
public import EthLib.Consensus.Proofs.Transition.RegistrationPause

/-!
# The registration stop at the Izar registry rewrite

The histories give the post-state of each Heze slot, including missed slots.

Equality at the common finalized block comes from the shared prefix.

Later exits, balances and finalized epochs may differ.

The stop is a run assumption until the registration fork is specified.
-/

@[expose] public section

namespace EthLib.Consensus.RegistrationPause

open Base Uint64

variable {preset : Preset}

def records (pre : BeaconState preset .hegota) :=
  ((pre.validatorPqRegistrations (by decide)).data.toList,
   (pre.builderPqRegistrations (by decide)).data.toList)

def noWrites (history : Nat → BeaconState preset .hegota) (izar : Nat) : Prop :=
  ∀ s, stopSlot izar preset.SLOTS_PER_EPOCH.toNat ≤ s → s < izar * preset.SLOTS_PER_EPOCH.toNat →
    records (history s) = records (history (s - 1))

private theorem applied_eq {a b : Slot} {rs : List ValidatorPQRegistration}
    (dated : ∀ r ∈ rs, r.slot ≤ a ∧ r.slot ≤ b) (i : Nat) (start : Option ValidatorPQRegistration) :
    lastAppliedRegistration a rs start i = lastAppliedRegistration b rs start i := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih =>
    have h := dated r (by simp)
    have same : isAppliedRegistration a r = isAppliedRegistration b r := by
      simp [isAppliedRegistration, h.1, h.2]
    unfold lastAppliedRegistration at ih ⊢
    rw [List.foldl_cons, List.foldl_cons, same]
    exact ih (fun x hx => dated x (List.mem_cons_of_mem _ hx)) _

/-- A common finalized block after the stop fixes the XMSS key of every common validator.

The two records need only agree on their original BLS public key. -/
theorem upgrade_keys_eq {izar root : Nat} {left right : Nat → BeaconState preset .hegota}
    (ha : noWrites left izar) (hb : noWrites right izar)
    (lo : stopSlot izar preset.SLOTS_PER_EPOCH.toNat ≤ root)
    (hi : root < izar * preset.SLOTS_PER_EPOCH.toNat)
    (shared : left root = right root)
    (dated : ∀ r ∈ (records (left root)).1, r.slot.toNat ≤ root)
    {a b : BeaconState preset .hegota}
    (endA : left (izar * preset.SLOTS_PER_EPOCH.toNat - 1) = a)
    (endB : right (izar * preset.SLOTS_PER_EPOCH.toNat - 1) = b)
    (finalA : ∀ s, computeStartSlotAtEpoch preset a.finalizedCheckpoint.epoch = .ok s →
      root ≤ s.toNat)
    (finalB : ∀ s, computeStartSlotAtEpoch preset b.finalizedCheckpoint.epoch = .ok s →
      root ≤ s.toNat)
    {key : Vector UInt8 48 → XMSSPubkey} {vrf : Vector UInt8 48 → VRFRoot}
    {threshold : Validator → ValidatorPQRegistration → Gwei} {pa pb : Array IzarValidator}
    (okA : upgradeValidatorsToIzar key vrf threshold a = .ok pa)
    (okB : upgradeValidatorsToIzar key vrf threshold b = .ok pb)
    {i : Nat} {x y : Validator} (xa : a.validators.data[i]? = some x)
    (yb : b.validators.data[i]? = some y) (bls : x.pubkey = y.pubkey) :
    pa[i]?.map IzarValidator.pubkey = pb[i]?.map IzarValidator.pubkey := by
  have ra := after_eq_of_stopped (after := fun s => records (left s)) ha lo hi
  have rb := after_eq_of_stopped (after := fun s => records (right s)) hb lo hi
  rw [endA] at ra
  rw [endB, ← shared] at rb
  obtain ⟨sa, saOk, getA⟩ := upgradeValidatorsToIzar_getElem? okA
  obtain ⟨sb, sbOk, getB⟩ := upgradeValidatorsToIzar_getElem? okB
  have held : lastAppliedRegistration sa (records a).1 none i =
      lastAppliedRegistration sb (records b).1 none i := by
    rw [ra, rb]
    exact applied_eq (fun r hr =>
      ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_trans (dated r hr) (finalA sa saOk)),
       UInt64.le_iff_toNat_le.mpr (Nat.le_trans (dated r hr) (finalB sb sbOk))⟩) i none
  dsimp only [records] at held
  rw [getA i, getB i, xa, yb, held]
  cases lastAppliedRegistration sb (b.validatorPqRegistrations (by decide)).data.toList none i with
  | none => simp [upgradedIzarValidator, izarValidatorOfLegacy, bls]
  | some => rfl

end EthLib.Consensus.RegistrationPause
