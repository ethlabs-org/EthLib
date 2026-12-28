"""Write the cases of the VRF tree with the Izar executable specification."""

# `compute_vrf_root` hashes a tree of 2**32 leaves, so nobody can run it as a test.
# These cases run `compute_vrf_proof` and `compute_vrf_root` with `compute_vrf_node` cut off.
# Below CUT_HEIGHT it is the specification's.
# From CUT_HEIGHT it returns a label with the height and the index that it was asked for.
# So a proof holds real nodes at the low heights, and above them the place of each node.

import sys
from pathlib import Path
from types import SimpleNamespace

from eth_consensus_specs.izar import minimal as izar

OUT = Path(sys.argv[1]) / "general" / "izar" / "vrf"
CUT_HEIGHT = 8
SEEDS = {"zero": bytes(32), "counting": bytes(range(32))}
TREE_SLOTS = 2 ** int(izar.VRF_TREE_DEPTH)
# The first and the last slot of a tree, and one past it.
# Between them are the last slot of a batch of 1,024 secrets and the first of the next batch.
SLOTS = {
    "first": 0,
    "last_of_batch": int(izar.VRF_SECRET_BATCH_SIZE) - 1,
    "first_of_batch": int(izar.VRF_SECRET_BATCH_SIZE),
    "last": TREE_SLOTS - 1,
    "past_tree": TREE_SLOTS,
}

specification_node = izar.compute_vrf_node


def label(height, index):
    """The 40 bytes that stand for a node above the cut."""
    return izar.Bytes40(
        int(height).to_bytes(8, "little") + int(index).to_bytes(8, "little") + bytes(24)
    )


def cut_node(vrf_seed, height, index):
    if height < CUT_HEIGHT:
        return specification_node(vrf_seed, height, index)
    return label(height, index)


def climb(slot, proof):
    """The root under which a proof is valid for a slot."""
    value = izar.compute_vrf_leaf(proof[0], izar.Uint64(slot))
    for height in range(izar.VRF_TREE_DEPTH):
        node = proof[height + 1]
        value = izar.shake256(node + value if slot // (2**height) % 2 else value + node)
    return value


def is_valid(root, slot, proof):
    state = SimpleNamespace(validators=[SimpleNamespace(vrf_root=root)])
    return izar.is_valid_vrf_proof(state, 0, izar.Slot(slot), proof)


def write(case, **data):
    path = OUT / case
    path.mkdir(parents=True)
    text = {
        key: f"'0x{bytes(value).hex()}'" if isinstance(value, bytes) else str(value).lower()
        for key, value in data.items()
    }
    (path / "data.yaml").write_text("".join(f"{key}: {value}\n" for key, value in text.items()))


def flat(proof):
    return b"".join(bytes(entry) for entry in proof)


for seed_name, seed in SEEDS.items():
    vrf_seed = izar.Bytes32(seed)
    proofs = {}
    for slot_name, slot in SLOTS.items():
        # The whole subtree below the cut, by the specification alone.
        subtree = specification_node(
            vrf_seed, izar.Uint64(CUT_HEIGHT), izar.Uint64(slot >> CUT_HEIGHT)
        )
        izar.compute_vrf_node = cut_node
        proof = izar.compute_vrf_proof(vrf_seed, izar.Slot(slot))
        root = izar.compute_vrf_root(vrf_seed)
        izar.compute_vrf_node = specification_node
        # The root of a seed is its node at the top height and index 0.
        assert bytes(root) == bytes(label(izar.VRF_TREE_DEPTH, 0))
        proofs[slot_name] = proof
        write(
            f"proof/{seed_name}_{slot_name}",
            vrf_seed=seed,
            slot=slot,
            cut_height=CUT_HEIGHT,
            proof=flat(proof),
            subtree=bytes(subtree),
            root=bytes(root),
        )
        assert is_valid(climb(slot, proof), slot, proof)
        write(
            f"verify/{seed_name}_{slot_name}",
            vrf_root=bytes(climb(slot, proof)),
            slot=slot,
            proof=flat(proof),
            valid=True,
        )
    # Slot 2**32 takes the path of slot 0, and only the index in the leaf tells them apart.
    first = proofs["first"]
    for name, root, slot, proof in (
        ("slot_past_tree", climb(0, first), TREE_SLOTS, first),
        ("proof_past_tree", climb(0, first), TREE_SLOTS, proofs["past_tree"]),
        ("next_slot", climb(0, first), 1, first),
    ):
        assert not is_valid(root, slot, proof)
        write(
            f"verify/invalid_{seed_name}_{name}",
            vrf_root=bytes(root),
            slot=slot,
            proof=flat(proof),
            valid=False,
        )
