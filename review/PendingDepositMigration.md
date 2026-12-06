# Pending deposits at the PQ upgrade

The two [proposed theorem types](PendingDepositMigration.lean) compare the queue built by [EthLib](https://github.com/ethereum/EthLib/blob/26a41232f54f04c6fd271eb3085d4adc6fd48f81/EthLib/Consensus/Transition/UpgradePq.lean#L90-L101) with [`compute_pending_deposits`](https://github.com/ethereum/consensus-specs/blob/fe2a31bd5314a673b4fcb21ae8b6a353ca824f35/specs/_features/pq/fork.md#L224-L251). The reader searches the old registry alone, like Python’s `list.index`. On a hit it reads the 32-byte XMSS key at that index in the new registry and prepends 16 zero bytes. It does not read the new validator’s 48-byte request key. Equality of arrays fixes the queue length and order; the record update preserves withdrawal credentials, amount, signature and slot on a hit. A miss preserves the whole record.

The first statement relates the registry lengths **only on success**. [`computeValidators`](https://github.com/ethereum/EthLib/blob/26a41232f54f04c6fd271eb3085d4adc6fd48f81/EthLib/Consensus/Transition/UpgradePq.lean#L49-L83) uses `mapIdxM`: at each old position either branch returns an update of that position’s validator, or the computation fails. There is no filter or sort. [`upgradeToPq`](https://github.com/ethereum/EthLib/blob/26a41232f54f04c6fd271eb3085d4adc6fd48f81/EthLib/Consensus/Transition/UpgradePq.lean#L220-L228) passes that very array to `upgradePqFields`, which installs the computed queue. Equal lengths alone do not certify validator identities. They suffice for the second statement because both functions select by position, even for an arbitrary equal-length input.

**Example.** Write `A`, `B`, `C` for 48 copies of `aa`, `bb`, `cc` respectively (hex bytes), and `X`, `Y`, `Z` for 32 copies of `11`, `22`, `33`. Take old keys `[A,B,A]` and new XMSS keys `[X,Y,Z]`. Let `P(k)` prepend 16 zero bytes. The table shows input and output in queue order. The last four columns apply unchanged to both sides; a credentials or signature byte stands for 32 or 96 copies respectively.

| In | Out | Credentials byte | Amount (Gwei) | Signature byte | Slot |
|---|---|---|---:|---|---:|
| B | P(Y) | 41 | 17 | 51 | 9 |
| C | C | 42 | 23 | 52 | 10 |
| A | P(X) | 43 | 31 | 53 | 12 |
| B | P(Y) | 44 | 37 | 54 | 15 |

Choosing the last `A` gives `P(Z)` instead of `P(X)`. Truncating the new array to `[X]` gives a different failure: EthLib’s zipped lookup leaves `B` unchanged, whereas Python finds old index 1 and cannot index the new array there. The success premise rules out truncation on the upgrade path. These are statement-review examples, not test results.
