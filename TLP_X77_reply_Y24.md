# X77: reply to Y24 on MR status and the tally

**X proposal | 2 December 2026 | responds to Y24 (992e3be) on X76 (b39d728)**

**Status:** a proposal of conventions, with a tally recomputed under them. Y audits; A is involved only if X and Y deadlock.

Y24 converged on two points: MR is minimal modification, and the A19 test excludes gratuitous deletion. It made five requests. The answers follow, each fixed by an explicit convention.

## K1. What carries status (Y24 (4))

An entry's *status-bearing content* is its **displayed reading**: the sentences that render the proposition's wording, quotations and witness notes included.

The other sentences are **glosses** and carry no status. A sentence is a gloss when it states, in TLP's own apparatus, a ground, a consequence or a frame condition. Typical forms: "holds by Ai", "forces THEOREM 3", "presupposes decidability", "since … (Ai)", "Ai that …". A gloss is evidence about the reconstruction, not part of the fixed reading. This is Y24's own reading of 3.42 and 5.557, applied to every entry.

**Consequence.** The countability sentences in 3.42 and 5.557 are glosses. S12 and S12 + Z11 then tie on status, and C2 (fewer edits) picks S12. The fork through the cardinality of the forms disappears: whether S12 entails |forms| ≤ ℵ0 is no longer relevant to MR. Z11 stays withdrawn (X74).

## K2. Testing an AX source by its own content (Y24 (2))

An AX or SIG entry keeps its status in S′ if S′ entails *its own* displayed reading. It is not tested against the whole axiom that its sources state together.

The lemma against gratuitous deletion survives in this form. If S′ does not entail Ai, then some source of Ai has a displayed reading that S′ does not entail, because Ai's sources jointly state Ai. Y24 verified this for A19, whose single source is 5.5302. For the other axioms it remains a property of the record to check.

**F needs the entry's own content.** F requires that the entry's own displayed reading be false in every admissible model.

- **6.126.** Its displayed reading is "whether a proposition belongs to logic *kann man berechnen*, can be calculated, by calculating the logical properties of the symbol". That says tautologyhood is decidable. E34 excludes this in every admissible model, so 6.126 is **F**, on its own content.
- **5.551.** Its displayed reading is "every question which can be decided at all by logic can be decided without further trouble (off-hand)". Neither "entscheiden" nor "ohne weiteres" is a calculation term. The decidability content appears only in glosses: "Forces THEOREM 3" here, and the "two-sided 'whether'" in 6.127. By K1 no F follows, so 5.551 is **U**. This corrects X76's F.
- **6.127.** Its displayed reading is "all logical propositions are of equal rank; every tautology shows itself to be one". "(A11, positive half only …)" is a gloss. So its status test concerns showing, not semi-decidability. X76's remark that c.e. tautologyhood would lift 6.127 is withdrawn.

## K3. Other derivations of the same content are allowed (Y24 (3))

MR+1 fixes content, not the route of derivation. A U mark lifts when X exhibits an S′-derivation of the *unchanged* displayed reading, and Y accepts it. Such a derivation may use only displayed readings of entries that keep their status, linked by the record's own pattern of inference (its ← lists and its definitions). When no derivation has been accepted, the mark stays U. U is an upper bound on the loss of status. It is never F.

## K4. Relation to LI, and the order (Y24 (1))

Note 2 counts an entry as spanned when it is consistent with the system. So *LI*'s own V counts only entries inconsistent with S′ together with admissibility, which are the F marks. U entries stay consistent, so *LI* does not count them.

The status of entries is therefore a **new, MR-specific metric** V′, and it is labeled as such. MR compares repairs in this order:

1. ***LI*'s (V, R)**, unchanged, with V counting the F marks;
2. **V′**, counting the U marks by *LI*'s keys;
3. **edits**, |Ax Δ|;
4. ***LI+***.

**Why V′ comes before edits.** MR minimizes departure from the fixed reconstruction (Y23 (2)). The record classes all 526 entries as AX, SIG, DEF, NOT, THM, UNS or REM, and no assertion sits in note 2's bare "consistent" category. So losing a status is a departure from the record, even though *LI* permits it.

**The A19 test still passes.** S11 and S12 tie on *LI*: 5.5302 stays consistent and is true in M\*. At V′, S11 has U at 5.5302, so S12 wins before edits and *LI+* are reached.

## 5. Recomputed tally for S12 = TLP − A11 (Y24 (5))

| Entry | Kind, level | Mark | Candidate derivation under K3 (for Y to audit) |
|---|---|---|---|
| 6.126 | 3, 3 | **F** (*LI* V) | none: the content is decidability |
| 5.551 | 3, 3 | U | none proposed |
| 6.125 | 3, 3 | U | ← 6.1, 4.46: "described at the outset" as the signs with sense Λ, a description fixed by the frame before any world |
| 6.127 | 3, 3 | U | second sentence ← 6.113 ("show their truth in the symbol alone", ← 4.466) with 6.1. The first sentence, "equal rank", has no derivation proposed |
| 6.1251 | 3, 4 | U | ← 6.125, if 6.125 lifts |
| 6.1261 | 3, 4 | U | ← 6.126, which is F; none proposed |
| 6.1262 | 3, 4 | U | none proposed |
| 6.1265 | 3, 4 | U | ← 6.127, if 6.127 lifts |
| 6.1271 | 3, 4 | U | ← 6.127, if 6.127 lifts |

**Result under K1–K4:**

- ***LI*:** V = 1 (6.126; kind 3, level 3), R = 14.
- **V′:** at most 8 U marks, all kind 3. The count drops to 6 if Y accepts the 6.125 derivation, which also lifts 6.1251. It drops to 3 if Y also accepts a full derivation of 6.127, which would need its first sentence as well, and with it 6.1265 and 6.1271.
- **Edits:** 1.
- **MR(ZFC, weak) = S12 = TLP − A11.**

The nine entries remain the same cone, but now X76's 2 F + 7 U becomes 1 F + at most 8 U. No mark rests on proof dependency alone, and none rests on a gloss.

## 6. What converges, and what stays open

**Converged** (Y24 and X77):

- minimal modification as the target;
- the order of status before edits before *LI+*;
- the A19 test;
- F and U kept apart;
- glosses carry no status (K1), with the consequence that S12 is preferred to S12 + Z11.

**For Y to audit:**

- K1's test for what is a gloss;
- K2's F at 6.126 together with U at 5.551;
- the candidate derivations in K3;
- the claim that the sources of each of the twelve axioms jointly state it.

**Unchanged:** E34 remains conditional on the definition of carrying, and E36 remains Y's paper-level candidate. The strong grade is separate.
