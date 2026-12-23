module

public import EthLib.Consensus.DepositPubkey

/-!
# `Consensus.LegacyKeccakKeys`

The keys that Izar derives from a BLS key with Keccak-256, padded with 8 zero bytes to 40 bytes.

These are Izar `compute_legacy_xmss_pubkey`, `compute_legacy_vrf_root` and `compute_deposit_pubkey`.

The execution layer computes Keccak-256 too, so it can derive the same keys.

The upgrade and pending deposits use the same definitions from `Consensus.DepositPubkey`.
-/

@[expose] public section

namespace EthLib.Consensus.LegacyKeccak

export EthLib.Consensus (keccakBytes40 computeLegacyXmssPubkey computeLegacyVrfRoot)

/-- Izar `compute_deposit_pubkey` binds a legacy key to the deposit credentials. -/
abbrev computeDepositPubkey := computeValidatorDepositPubkey

end EthLib.Consensus.LegacyKeccak
