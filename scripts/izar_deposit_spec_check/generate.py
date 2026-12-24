"""Write the Izar deposit-path fixtures of pq-orbit-swarm task 586 with the executable spec.

Run it inside a consensus-specs checkout at 1880af939139059909460d27ee8df15dc38fcb4a, after
`make build` has compiled the Izar pyspec. The test framework at that pin names no Izar fork,
so `make test reftests=true fork=izar` cannot write these cases; this script writes the same
layout as the generators: `<out>/minimal/izar/<runner>/<handler>/pyspec_tests/<case>/`.

Every expected value below comes from reading specs/izar/beacon-chain.md at the pin, never from
EthLib. The script asserts each one against the spec's own result, so a wrong reading fails here.

    uv run python <path>/generate.py --out <dir>
"""

import argparse
from pathlib import Path

import snappy
from eth_consensus_specs.izar import minimal as spec

ETH = 10**9
FAR = spec.FAR_FUTURE_EPOCH
# The fixtures run at epoch 10, after genesis, with epoch 0 finalized.
EPOCH = 10
# A compressed BLS public key: the first byte has its top bit set, so it is a legacy key.
BLS_KEY = bytes([0xA0]) + bytes(range(1, 48))


def xmss_key(n: int) -> bytes:
    """A 40-byte XMSS public key that differs per `n`."""
    return bytes([n]) * 40


def request_form(key: bytes) -> bytes:
    """`Bytes48(XMSS_DEPOSIT_PREFIX + key)`, the form in which a deposit names an XMSS key."""
    return bytes(spec.XMSS_DEPOSIT_PREFIX) + key


def credentials(prefix: int, threshold_le: bytes, address: bytes) -> bytes:
    """Withdrawal credentials: prefix, bytes 1..2 (sweep threshold increments), 9 zeros, address."""
    return bytes([prefix]) + threshold_le + bytes(9) + address


def pre_state() -> "spec.BeaconState":
    """Four active 32 ETH validators with XMSS keys 1..4 and nonzero execution addresses."""
    state = spec.BeaconState()
    state.slot = spec.compute_start_slot_at_epoch(EPOCH)
    for i in range(4):
        state.validators.append(
            spec.Validator(
                version=0,
                pubkey=xmss_key(i + 1),
                vrf_root=bytes(40),
                execution_address=bytes([0x50 + i]) * 20,
                max_effective_balance=2048 * ETH,
                effective_balance=32 * ETH,
                slashed=False,
                activation_eligibility_epoch=0,
                activation_epoch=0,
                exit_epoch=FAR,
                withdrawable_epoch=FAR,
            )
        )
        state.balances.append(32 * ETH)
        state.previous_epoch_participation.append(0)
        state.current_epoch_participation.append(0)
        state.inactivity_scores.append(0)
    # From Izar the active validators are read from the attesting sets.
    spec.initialize_attesting_sets(state)
    return state


def pending(pubkey: bytes, creds: bytes, amount: int, signature: bytes = bytes(96)):
    """A pending deposit at slot 0, which the finalized epoch 0 covers."""
    return spec.PendingDeposit(
        pubkey=pubkey, withdrawal_credentials=creds, amount=amount, signature=signature, slot=0
    )


def write(out: Path, runner: str, handler: str, case: str, parts: dict, data: str) -> None:
    folder = out / "minimal" / "izar" / runner / handler / "pyspec_tests" / case
    folder.mkdir(parents=True, exist_ok=True)
    for name, value in parts.items():
        (folder / f"{name}.ssz_snappy").write_bytes(snappy.compress(spec.ssz_serialize(value)))
    (folder / "data.yaml").write_text(data)


def deposit_request_cases(out: Path) -> None:
    """`process_deposit_request` (beacon-chain.md:3603-3616)."""
    # A deposit that names an XMSS key with all-zero credentials is queued (:3605-3616).
    state = pre_state()
    request = spec.DepositRequest(
        pubkey=request_form(xmss_key(9)), withdrawal_credentials=bytes(32), amount=32 * ETH,
        signature=bytes(96), index=0,
    )
    pre = state.copy()
    spec.process_deposit_request(state, request)
    assert len(state.pending_deposits) == 1
    assert state.pending_deposits[0].withdrawal_credentials == bytes(32)
    write(out, "operations", "deposit_request", "zero_credentials_queued",
          {"pre": pre, "deposit_request": request, "post": state},
          "expect: queued at the current slot (beacon-chain.md:3608-3616)\n")
    # A deposit that names a BLS key is ignored, and its amount is not credited (:3605-3606).
    state = pre_state()
    request = spec.DepositRequest(
        pubkey=BLS_KEY, withdrawal_credentials=bytes(32), amount=32 * ETH,
        signature=bytes(96), index=1,
    )
    pre = state.copy()
    spec.process_deposit_request(state, request)
    assert state == pre
    write(out, "operations", "deposit_request", "legacy_key_ignored",
          {"pre": pre, "deposit_request": request, "post": state},
          "expect: state unchanged (beacon-chain.md:3605-3606)\n")


def pending_case(out: Path, case: str, deposit, check, data: str) -> None:
    """`process_pending_deposits` (:2589-2645) on one pending deposit, then `check(pre, post)`."""
    state = pre_state()
    state.pending_deposits.append(deposit)
    pre = state.copy()
    spec.process_pending_deposits(state)
    check(pre, state)
    write(out, "epoch_processing", "pending_deposits", case, {"pre": pre, "post": state}, data)


def pending_deposit_cases(out: Path) -> None:
    address = bytes([0x11]) * 20

    # Case 1a: all-zero credentials, new XMSS key. No validator (:2518-2519); churn is consumed
    # (:2633), the deposit leaves the queue (:2637, :2639), and its amount is credited nowhere.
    def no_validator(pre, post):
        assert len(post.validators) == len(pre.validators)
        assert list(post.balances) == list(pre.balances)
        assert len(post.pending_deposits) == 0
        assert post.deposit_balance_to_consume == 0

    pending_case(out, "zero_credentials_new_key_dropped",
                 pending(request_form(xmss_key(9)), bytes(32), 32 * ETH), no_validator,
                 "expect: no validator, no balance, queue empty (beacon-chain.md:2518-2519)\n")

    # Case 1b: all-zero credentials naming an existing XMSS key tops it up (:2537-2540).
    def topped_up(pre, post):
        assert len(post.validators) == len(pre.validators)
        assert post.balances[0] == 64 * ETH

    pending_case(out, "zero_credentials_existing_key_topped_up",
                 pending(request_form(xmss_key(1)), bytes(32), 32 * ETH), topped_up,
                 "expect: balance of validator 0 is 64 ETH (beacon-chain.md:2537-2540)\n")

    # Case 1c: all-zero credentials on a legacy BLS key, pending from before the upgrade.
    # The credential-bound key (:1555-1557) is new, so the 0x00 check drops it (:2518-2519).
    pending_case(out, "zero_credentials_legacy_key_dropped",
                 pending(BLS_KEY, bytes(32), 32 * ETH), no_validator,
                 "expect: no validator, no balance, queue empty (beacon-chain.md:2518-2519)\n")

    # Case 2a: 0x01 credentials. The address is bytes 12..31 (:3669); bytes 1..2 are zero, so the
    # threshold falls back to MAX_EFFECTIVE_BALANCE_IZAR (:3655-3658).
    signature = bytes([0x77]) * 96

    def new_validator(address, maximum, effective, exit_epoch, withdrawable, vrf):
        def check(pre, post):
            assert len(post.validators) == len(pre.validators) + 1
            v = post.validators[-1]
            assert bytes(v.execution_address) == address
            assert v.max_effective_balance == maximum
            assert v.effective_balance == effective
            assert v.exit_epoch == exit_epoch and v.withdrawable_epoch == withdrawable
            assert bytes(v.vrf_root) == vrf
            assert post.balances[-1] == 32 * ETH
        return check

    pending_case(out, "eth1_credentials_new_validator",
                 pending(request_form(xmss_key(9)), credentials(0x01, bytes(2), address), 32 * ETH,
                         signature),
                 new_validator(address, spec.MAX_EFFECTIVE_BALANCE_IZAR, 32 * ETH, FAR, FAR,
                               signature[:40]),
                 "expect: address 0x11..11, max 8192 ETH, effective 32 ETH, no exit "
                 "(beacon-chain.md:3655-3684, :2527)\n")

    # Case 2b: 0x02 credentials with bytes 1..2 = 0x00 0x08, little-endian 2,048 increments
    # (:1281-1286, :3654-3655), so the stored maximum is 2,048 ETH.
    pending_case(out, "compounding_credentials_new_validator",
                 pending(request_form(xmss_key(9)),
                         credentials(0x02, bytes([0x00, 0x08]), address), 32 * ETH, signature),
                 new_validator(address, 2048 * ETH, 32 * ETH, FAR, FAR, signature[:40]),
                 "expect: address 0x11..11, max 2048 ETH, effective 32 ETH, no exit\n")

    # Case 2c: 0x02 with bytes 1..2 = 0x00 0x40 (16,384 increments) falls back to the cap (:3659).
    pending_case(out, "compounding_credentials_threshold_above_cap",
                 pending(request_form(xmss_key(9)),
                         credentials(0x02, bytes([0x00, 0x40]), address), 32 * ETH, signature),
                 new_validator(address, spec.MAX_EFFECTIVE_BALANCE_IZAR, 32 * ETH, FAR, FAR,
                               signature[:40]),
                 "expect: max 8192 ETH (beacon-chain.md:3659-3660)\n")

    # Case 3a: legacy key, non-execution prefix 0x03, nonzero address. A validator is created,
    # since only 0x00 is refused (:2518), and exits at once (:2532-2536). It is refundable at
    # the withdrawable epoch (:1690-1692), to bytes 12..31 of the credentials (:2970).
    withdrawable = EPOCH + spec.config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY
    vrf = bytes(spec.compute_legacy_vrf_root(BLS_KEY))

    def refund(creds, eligible):
        base = new_validator(address if eligible else bytes(20), spec.MAX_EFFECTIVE_BALANCE_IZAR,
                             32 * ETH, EPOCH, withdrawable, vrf)

        def check(pre, post):
            base(pre, post)
            v = post.validators[-1]
            # The record holds the credential-bound key (:1555-1557), not the legacy one.
            assert bytes(v.pubkey) == bytes(spec.compute_deposit_pubkey(BLS_KEY, creds))
            assert spec.is_fully_withdrawable_validator(v, 32 * ETH, withdrawable) == eligible
            assert not spec.is_fully_withdrawable_validator(v, 32 * ETH, withdrawable - 1)
            assert not spec.is_partially_withdrawable_validator(v, 32 * ETH)
        return check

    creds = credentials(0x03, bytes(2), address)
    pending_case(out, "legacy_non_execution_prefix_refunded",
                 pending(BLS_KEY, creds, 32 * ETH), refund(creds, True),
                 f"expect: exit {EPOCH}, withdrawable {withdrawable}, fully withdrawable at "
                 f"{withdrawable} to 0x11..11 (beacon-chain.md:2532-2536, :1690-1692)\n"
                 f"refund_eligible: true\n")

    # Case 3b: legacy key, 0x01 prefix, zero address. The record is created and exits, but it is
    # never fully or partially withdrawable (:1690, :1724), so its balance is not refunded.
    creds = credentials(0x01, bytes(2), bytes(20))
    pending_case(out, "legacy_zero_address_not_refunded",
                 pending(BLS_KEY, creds, 32 * ETH), refund(creds, False),
                 f"expect: exit {EPOCH}, withdrawable {withdrawable}, never withdrawable "
                 f"(beacon-chain.md:1690-1692, :1724-1730)\nrefund_eligible: false\n")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    out = parser.parse_args().out
    deposit_request_cases(out)
    pending_deposit_cases(out)


if __name__ == "__main__":
    main()
