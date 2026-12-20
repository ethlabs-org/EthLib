"""The `ethlib-t8n` command: run a block body on a state, as evmone's t8n 0.15.0 takes it."""

import argparse
import sys
from collections.abc import Sequence
from importlib.metadata import version
from pathlib import Path

from ethlib.errors import TransactionError
from ethlib.execution.transactions import t8n

__all__ = ["main"]


def main(argv: Sequence[str] | None = None) -> int:
    """Read the alloc, env and txs files, run the body, and write result.json and alloc.json."""
    parser = argparse.ArgumentParser(prog="ethlib-t8n", description=__doc__)
    parser.add_argument(
        "-v", "--version", action="version", version=f"ethlib-t8n {version('ethlib')}"
    )
    parser.add_argument("--state.fork", dest="fork", required=True, help="the fork, such as Prague")
    parser.add_argument("--state.chainid", dest="chain_id", type=int, default=1)
    # The fork sets the block reward, so only evmone's -1, the root of the state given, counts.
    parser.add_argument("--state.reward", dest="reward", help="-1: the state given, with no run")
    parser.add_argument("--input.alloc", dest="alloc", type=Path, required=True)
    parser.add_argument("--input.env", dest="env", type=Path, required=True)
    parser.add_argument("--input.txs", dest="txs", type=Path, required=True)
    parser.add_argument("--output.basedir", dest="basedir", type=Path, default=Path())
    parser.add_argument("--output.result", dest="result", default="result.json")
    parser.add_argument("--output.alloc", dest="alloc_out", default="alloc.json")
    parser.add_argument("--output.body", dest="body", help="the file for the RLP of the body")
    args = parser.parse_args(argv)
    try:
        texts = (args.alloc.read_text(), args.env.read_text(), args.txs.read_text())
        result, alloc, body = t8n(args.fork, args.chain_id, *texts, args.reward == "-1")
    except TransactionError as e:
        print(e, file=sys.stderr)
        return 1
    args.basedir.mkdir(parents=True, exist_ok=True)
    (args.basedir / args.result).write_text(result)
    (args.basedir / args.alloc_out).write_text(alloc)
    if args.body is not None:
        (args.basedir / args.body).write_text(body)
    return 0


if __name__ == "__main__":
    sys.exit(main())
