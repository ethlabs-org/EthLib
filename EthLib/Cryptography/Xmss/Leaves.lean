module

public import EthLib.Base.Uint64

/-!
# `Xmss.Leaves`

A counter of the leaves of a leanXMSS key, and the draw of the next leaf from it.

A leaf that signs two messages exposes the key at that leaf, so a signer uses each leaf once.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base Uint64

/-- A counter of the leaves of a leanXMSS key, above every leaf that the key signed at.

A signer keeps it across restarts, and moves it with the key. -/
structure XMSSLeafCounter where
  /-- The next leaf to sign at; every leaf below it may be used. -/
  nextLeafIndex : UInt64
  deriving DecidableEq, Repr

/-- The leaves of a leanXMSS key, one tree of height 32.

[leanXMSS][xmss] signs at a leaf index `i < 2^32`, with the one-time key `i`.

[xmss]: https://github.com/leanEthereum/leanVM/blob/7784c66c30b7dd8e06423058190a7cb4f73511ef/formal/Statement/LeanXmss.lean#L23-L24 -/
def XMSS_KEY_LEAVES : UInt64 := 2 ^ 32

/-- Why the next leaf of a leanXMSS key cannot be drawn. -/
inductive XmssLeafError where
  /-- The counter has passed every leaf of the key, so the signer must rotate its key. -/
  | keyExhausted
  deriving DecidableEq, Repr

/-- The next unused leaf of a leanXMSS key, and the counter moved past it.

It is one way to choose leaves: a signer must never sign two messages at one leaf.

The draw fails once the counter reaches `2^32`, past the last leaf of the key. -/
def getNextXmssLeafIndex (counter : XMSSLeafCounter) :
    Except XmssLeafError (UInt64 × XMSSLeafCounter) := do
  -- The counter `n` is a leaf of the key: `n < 2^32`.
  unless counter.nextLeafIndex < XMSS_KEY_LEAVES do throw .keyExhausted
  -- The leaf is `n`, and the counter moves to `n + 1`, at most `2^32`.
  return (counter.nextLeafIndex, { nextLeafIndex := counter.nextLeafIndex + 1 })

end EthLib.Cryptography.Xmss
