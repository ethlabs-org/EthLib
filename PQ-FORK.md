# Minimal PQ fork

The validator selection at the fork follows [2de2179fd](https://github.com/ethlabs-org/consensus-specs/tree/2de2179fd22d56d18ed8d7c6bc4cd2abdef66c14/specs/_features/pq).
The mainnet and minimal parameters match [9b5bf5750](https://github.com/ethlabs-org/consensus-specs/tree/9b5bf5750816cf64f62f4810deeefbf4e21a5369).
That revision is the target for the PQ state transition; the parameter maps alone do not enable the fork.
The [parent-bid clarification](https://github.com/ethlabs-org/consensus-specs/commit/adc4e06fe3e8179efabee2b7418ed08439f9a54e) changes no executable rule.

A full pre-PQ parent uses the Heze request root, including its two registration lists but no voluntary exit list.
This assumes Heze starts before PQ and at least one Heze block replaces the cached Gloas bid before PQ.
Without that block a PQ child can treat the Gloas parent as empty but cannot apply its full payload.
Heze itself still checks a pre-Heze parent against the five Gloas request lists.

## Signed accountable safety

`accountable_safety_signed` and `accountable_safety_signed_third` keep their stake bounds,
collision alternatives and fork domains. Write `L = shared.append left` and `R = shared.append right`.
Their signature premises change as follows:

```text
Old: checks.AggregateSoundOn (· ∈ aggregateCalls L ∪ aggregateCalls R) signed
     checks.VerifySoundOn (· ∈ verifyCalls L ∪ verifyCalls R) signed
New: checks.AggregateSoundOn (· ∈ aggregateCalls L ∪ aggregateCalls R) signed
     XmssVoteSoundOn checks (xmssVoteCalls L ∪ xmssVoteCalls R) signed
     checks.VerifySoundOn (· ∈ verifyCalls L ∪ verifyCalls R) signed
```

`aggregateCalls` now records only pre-PQ aggregate checks. The new premise covers every signer
position at an accepted PQ vote site, even when the lookup returns the zero key. If the check accepts
that position's signature bytes, its registry identity must exist and must have signed that root.
This is an assumption on actual calls, not a proof of registration or of XMSS unforgeability.
`AttestationCheck.signedIn` needs this premise on one run; `signedConflict_of_accountable` and
`accountableKeys_subset_signedConflictKeys` need it on both. When both runs end before PQ,
`accountable_safety_signed_of_beforePq` gives the old BLS interface: `xmssVoteSoundOn_before`
discharges the XMSS premise from the empty call sets. Unsigned accountable safety and
header verification do not change.

A caller discharging `XmssVoteSoundOn` from registered keys must show that each registered XMSS key
belongs to at most one validator index in each checked state. This is not lifetime uniqueness:
re-registering an index frees its old key. Uniqueness among registrations does not distinguish an
index registered with the all-zero key from an unregistered index: `getValidatorXmssPubkey` returns
the same bytes for both. If either call succeeds, the caller must establish that the identity at
that call's own index signed its root. Neither zero-key rejection nor BLS proof of possession
follows from registration.

`verifyCalls` includes accepted slashed-header checks after PQ as well as before it. To discharge
the header signature premise from key origin, a caller needs origin evidence that authenticates
the key at the executed check, including keys admitted under PQ rules, or another proof of
signature soundness for that call. Restricting `verifyCalls` to pre-PQ sites would omit real checks.
