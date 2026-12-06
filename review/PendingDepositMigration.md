# Pending deposits at the PQ upgrade

The [proposed public theorem](PendingDepositMigration.lean) states what `post.pendingDeposits` contains when `upgradeToPq config pre = .ok post`. This is its only hypothesis. The [reference upgrade](https://github.com/ethereum/consensus-specs/blob/3105519e7b81a0c3c2be42ebbf439b4020b150ac/specs/_features/pq/fork.md#L354-L396) installs the migrated registry and passes it to [`compute_pending_deposits`](https://github.com/ethereum/consensus-specs/blob/3105519e7b81a0c3c2be42ebbf439b4020b150ac/specs/_features/pq/fork.md#L231-L253).

The reader searches the old registry alone, like Python’s `list.index`. A miss preserves the whole deposit. A hit reads `post.validators` at that index with a bounds check. It prepends 16 literal zero bytes to the 32-byte XMSS key, independently of `requestPubkey`. If the index is missing, the entire reader returns `none`; it cannot silently preserve the old key. The conclusion requires `some` of the exact post queue. This fixes queue length and order and preserves withdrawal credentials, amount, signature and slot.

**Proof ownership.** The proposed file is `EthLib/Consensus/Proofs/Transition/UpgradePq/PendingDeposits.lean`. Only `upgradeToPq_pendingDeposits` would be public. S1 (successful validator migration preserves length) and S2 (the deposit helper agrees with first-index lookup at equal lengths) would be private proof steps. [`computeValidators`](https://github.com/ethereum/EthLib/blob/26a41232f54f04c6fd271eb3085d4adc6fd48f81/EthLib/Consensus/Transition/UpgradePq.lean#L49-L83) uses `mapIdxM`: either branch returns an update of the validator at that position, or the computation fails. [`upgradeToPq`](https://github.com/ethereum/EthLib/blob/26a41232f54f04c6fd271eb3085d4adc6fd48f81/EthLib/Consensus/Transition/UpgradePq.lean#L220-L228) passes that very array to `upgradePqFields`, which installs it and the computed queue. The final window update changes neither field.

**Example.** Write `A`, `B`, `C` for 48 copies of `aa`, `bb`, `cc` respectively (hex bytes), and `X`, `Y`, `Z` for 32 copies of `11`, `22`, `33`. Take old keys `[A,B,A]` and new XMSS keys `[X,Y,Z]`. Let `P(k)` prepend 16 zero bytes. The table shows input and output in queue order. The last four columns apply unchanged to both sides; a credentials or signature byte stands for 32 or 96 copies respectively.

| In | Out | Credentials byte | Amount (Gwei) | Signature byte | Slot |
|---|---|---|---:|---|---:|
| B | P(Y) | 41 | 17 | 51 | 9 |
| C | C | 42 | 23 | 52 | 10 |
| A | P(X) | 43 | 31 | 53 | 12 |
| B | P(Y) | 44 | 37 | 54 | 15 |

Choosing the last `A` gives `P(Z)` instead of `P(X)`. Truncating the new array to `[X]` gives a different failure: EthLib’s zipped lookup leaves `B` unchanged, whereas Python finds old index 1 and cannot index the new array there. The success premise rules out truncation on the upgrade path. These are statement-review examples, not test results.
