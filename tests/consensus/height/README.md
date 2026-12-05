# Previous-height vectors

Each row contains the justified height, target height and result.
Zero is not a justified predecessor, even when the target is one.
The successor of the largest height raises an overflow rather than wrapping to zero.

Run `make build` in [the pinned source](https://github.com/ethlabs-org/consensus-specs/tree/77982fa70703c4b7d712ba92990bb3e4c9e8f656) to install the test dependencies and generate the Python spec.
Run the following with `uv run python` there to reproduce `previous.txt`.

```python
from eth_consensus_specs.eip8453 import minimal as spec
from ssz.exceptions import SSZValueError

state = spec.BeaconState()
maximum = 2**64 - 1
for justified, target in [
    (0, 1),
    (2, 3),
    (3, 2),
    (3, 3),
    (2, 4),
    (maximum - 1, maximum),
    (maximum, 0),
]:
    state.justified_checkpoint.height = spec.Height(justified)
    state.target_checkpoint.height = spec.Height(target)
    try:
        result = str(spec.is_previous_height_justified(state)).lower()
    except SSZValueError:
        result = "overflow"
    print(justified, target, result)
```
