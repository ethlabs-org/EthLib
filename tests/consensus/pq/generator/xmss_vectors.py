"""Write the cases of `general/izar/xmss` with py-lean-pq 0.26.0."""

import sys
from importlib.metadata import version
from pathlib import Path

import py_lean_pq as leanpq

OUT = Path(sys.argv[1]) / "general" / "izar" / "xmss"
# The directory `crates/lean_xmss/tests/lean_xmss` of leanVM at `bindings-v0.26.0`.
LEANVM = Path(sys.argv[2])
KEY_SIZE, SIGNATURE_SIZE, NODE_SIZE = 40, 2264, 20
# The offset of the first path node, after the leaf index, the randomizer and 80 chain values.
PATH_OFFSET = 4 + 20 + 80 * 20

assert version("py-lean-pq") == "0.26.0"


def seed(number):
    return number.to_bytes(32, "big")


def verify(pubkey, message, signature):
    try:
        leanpq.xmss_verify(pubkey, message, signature)
    except (TypeError, ValueError, leanpq.LeanPqError):
        return False
    return True


def write(case, lines):
    path = OUT / case
    path.mkdir(parents=True)
    (path / "data.yaml").write_text("".join(f"{line}\n" for line in lines))


def write_verify(name, pubkey, message, signature, expected):
    # The library gives the verdict, and it must be the one that the case is for.
    output = verify(pubkey, message, signature)
    assert output == expected, name
    fields = {"pubkey": pubkey, "message": message, "signature": signature}
    inputs = [f"  {field}: '0x{value.hex()}'" for field, value in fields.items()]
    write(f"verify/{name}", ["input:", *inputs, f"output: {str(output).lower()}"])


def flip(data, offset, mask=1):
    return data[:offset] + bytes([data[offset] ^ mask]) + data[offset + 1 :]


def write_library_cases():
    key = leanpq.XmssSecretKey.from_seed_pruned(seed(1), 10)
    other = leanpq.XmssSecretKey.from_seed_pruned(seed(2), 10)
    pubkey, message = bytes(key.public_key), bytes(range(3, 43))
    signatures = {leaf: bytes(key.sign(message, leaf)) for leaf in (0, 1, 513, 1023)}
    for leaf, signature in signatures.items():
        write_verify(f"valid_leaf_{leaf}", pubkey, message, signature, True)
    # Leaf 513 is 0x0201, so both byte orders of the index name a leaf of the key.
    signature = signatures[513]
    assert signature[:4] == (513).to_bytes(4, "big")
    rejected = {
        "wrong_message": (pubkey, flip(message, 0), signature),
        "wrong_pubkey": (bytes(other.public_key), message, signature),
        "zero_pubkey": (bytes(KEY_SIZE), message, signature),
        "zero_pubkey_and_signature": (bytes(KEY_SIZE), message, bytes(SIGNATURE_SIZE)),
        "root_before_public_parameter": (pubkey[20:] + pubkey[:20], message, signature),
        "little_endian_leaf": (pubkey, message, signature[3::-1] + signature[4:]),
        "flipped_public_parameter": (flip(pubkey, 0), message, signature),
        "flipped_root": (flip(pubkey, 20), message, signature),
        "leaf_plus_one": (pubkey, message, (514).to_bytes(4, "big") + signature[4:]),
        "leaf_with_bit_16_set": (pubkey, message, flip(signature, 1)),
        "leaf_with_bit_31_set": (pubkey, message, flip(signature, 0, 0x80)),
        "flipped_randomizer": (pubkey, message, flip(signature, 4)),
        "flipped_first_chain_value": (pubkey, message, flip(signature, 24)),
        "flipped_last_chain_value": (pubkey, message, flip(signature, PATH_OFFSET - 1)),
        "flipped_lowest_path_node": (pubkey, message, flip(signature, PATH_OFFSET)),
        "flipped_highest_path_node": (pubkey, message, flip(signature, SIGNATURE_SIZE - 1)),
        "missing_byte": (pubkey, message, signature[:-1]),
        "trailing_byte": (pubkey, message, signature + b"\x00"),
    }
    for name, inputs in rejected.items():
        write_verify(f"invalid_{name}", *inputs, False)


def write_leanvm_cases():
    """The library's own known answers at high leaves, and those with a wrong digit sum."""
    names = {
        "python_key0_1": "valid_reference_leaf_677",
        "python_key1_2": "valid_reference_last_leaf",
        "python_key1_3": "valid_reference_high_leaf",
        "python_key2_4": "valid_reference_leaf_0x04030201",
        "python_second_randomizer": "valid_reference_second_randomizer",
        "python_sum_below": "invalid_reference_digit_sum_159",
        "python_sum_above": "invalid_reference_digit_sum_161",
    }
    for line in (LEANVM / "reference.hex").read_text().splitlines():
        fields = line.split(" ")
        if fields[0] in names:
            inputs = [bytes.fromhex(field) for field in fields[2:]]
            write_verify(names.pop(fields[0]), *inputs, fields[1] == "accept")
    assert not names


def write_sign(name, number_of_seed, b, message, leaf):
    key = leanpq.XmssSecretKey.from_seed_pruned(number_of_seed, b)
    first, last = key.leaf_indices
    try:
        signature = bytes(key.sign(message, leaf))
    except (OverflowError, ValueError, leanpq.LeanPqError):
        signature = None
    assert (signature is not None) == (first <= leaf <= last)
    lines = [
        f"privkey: '0x{number_of_seed.hex()}'",
        f"leaf_index: {leaf}",
        f"key_first_leaf: {first}",
        f"key_last_leaf: {last}",
        f"message: '0x{message.hex()}'",
    ]
    if signature is None:
        lines.append("raises: true")
    else:
        assert verify(bytes(key.public_key), message, signature)
        lines.append(f"signature: '0x{signature.hex()}'")
    write(f"sign/{name}", lines)
    return signature


def main():
    write_library_cases()
    write_leanvm_cases()
    message = bytes(range(3, 43))
    for name, number, b, leaf in [
        ("leaf_0", 1, 10, 0),
        ("leaf_513", 1, 10, 513),
        ("leaf_1023", 1, 10, 1023),
        ("other_key_leaf_513", 2, 10, 513),
        ("key_of_one_leaf", 1, 0, 0),
        ("leaf_above_key", 1, 10, 1024),
        ("leaf_index_2_pow_32", 1, 10, 2**32),
    ]:
        write_sign(name, seed(number), b, message, leaf)
    # The known answer of the leanXMSS specification: seed 80..9f, b = 2, leaf 3.
    known = [
        bytes.fromhex(line)
        for line in (LEANVM / "spec.hex").read_text().splitlines()
        if not line.startswith("#")
    ]
    signature = write_sign("specification_known_answer", bytes(range(0x80, 0xA0)), 2, known[3], 3)
    assert signature == known[4]


main()
