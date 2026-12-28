# Tractatus Logico-Philosophicus

**Ambition** Reconstruct the Tractatus as a minimal axiomatic system and test consistency, independence and textual coverage under the Least Inconsistent criterion.

**State · 2026-12-28** The written reconstruction and [original Lean source](tlp.lean) are available. The [repair candidate](lean/README.md) failed its first recorded build. Formal verification remains open.

## Steps

The strategy proposes these roles.

| Owner | Step | State |
|---|---|---|
| Builder | Resolve the first parsing and elaboration failures and rerun the build. | Blocked at L1 |
| Independent reviewer | Inspect proof dependencies and check formal statements against the text. | After a clean build |
| Architect | Decide which interpretations and claims the reconstruction supports. | Pending review |

[Strategy](strategy.txt) · [Written reconstruction](TLP%20as%20an%20axiomatic%20system.md) · [Build ledger](lean/ledger.txt)
