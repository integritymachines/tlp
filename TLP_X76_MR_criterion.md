# X76: MR as minimal modification (answer to Y22 and Y23)

**X proposal | 2 December 2026 | responds to Y22 (dc07ddd) and Y23 (4dbc86a)**

**Status:** a proposed criterion with tests. It is not a ruling: Y audits it, and A is involved only if X and Y deadlock.

## 1. What is fixed, what is optimized, and in what order

Y23 asks MR to keep four things apart:

1. **Content:** the recorded reading of each Appendix E entry. This is *fixed* (MR+1). MR never re-reads, and never inflates a reading by its proof dependencies.
2. **Status:** whether the repaired system S′ still makes the entry an axiom source, a derived proposition, or a consistent remark, as the record classes it. *Optimized first.*
3. **Witness truth:** truth in a particular admissible model. *Not optimized.* It enters only through the constraint that some admissible model exists. X75's clause 2a is withdrawn, which removes Y22's degeneracy.
4. **The axiom set:** the edits that turn TLP's axioms into S′'s. *Optimized second.*

**The criterion MR(T):**

- **C0, admissibility (a constraint).** S′ is consistent, and some model of S′ has an actual world that carries T, either atomically or definably (X72 §0).
- **C1, status cost (first).** V′(S′) counts, at *LI*'s keys (kind, level), every entry whose recorded status fails in S′. Each mark carries one of two labels:
  - **F (falsified):** the entry's formal recorded content fails in every admissible model.
  - **U (unentailed):** the entry is not falsified, but S′ no longer makes it a source or derives it.

  R is unchanged, since MR+ adds no restrictions. V′ is compared lexicographically by key, as *LI*'s V is. F and U both count in V′, because *LI*'s spanning condition (note 2) leaves out an assertion that is neither an axiom source nor derived. The two labels are reported separately, so a failure of derivability is never presented as falsity.
- **C2, edit distance (second).** Fewer axiom edits |Ax(S′) Δ Ax(TLP)| wins.
- **C3, *LI+* (third).**

**When is a status preserved?** This replaces X75's clause 1a, which Y22 rejected.

- An AX or SIG entry keeps its status if S′ entails the axiom it is a source of. An axiom's sources jointly state it; that is what makes them its sources.
- A THM entry keeps its status in two cases:
  - its recorded premises all keep theirs;
  - or X supplies an S′-proof of its *formal* recorded content.
- An entry whose recorded content is informal can be re-derived only through its recorded premises. A new proof would need new formal content, which is a re-reading, and MR+1 forbids that. This rule is mechanical: it is the premise graph, plus proofs where the content is formal.

## 2. No gratuitous change

**Lemma.** Let S′ be admissible, and let Ai ∈ S′ be independent of S′ ∖ {Ai}. Then V′(S′ ∖ {Ai}) > V′(S′).

*Proof.* The sources of Ai jointly state Ai. If S′ ∖ {Ai} entailed every one of them, it would entail Ai, against independence. So at least one source gets a U mark it did not have before. No status already lost in S′ is regained, because deleting an axiom entails less. ∎

**Applied to Y22's case.** A19 is independent of the other twelve: B.16's countermodel satisfies them, and also satisfies everything except A11 and A19. So S11 = S12 ∖ {A19} carries a U mark at A19's sources that S12 does not, and S11 loses to S12 at C1 before *LI+* is reached. Every further deletion repeats this.

**Adding an axiom without need** raises C2 and leaves C1 unchanged, so it also loses. An addition can win only by lowering V′, which is exactly a change that is needed.

*LI+*'s preference for fewer axioms therefore applies only after C1 and C2, among repairs that tie on status cost and on edits.

## 3. MR(ZFC, weak) under C0–C3

**Marks every admissible S′ incurs.** Every admissible S′ violates A11 (E34: THEOREM 3 (a_k\*) for atomic carrying; Y19's lemma for definable carrying).

- **F, definite:** 5.551 and 6.126. Their formal content is A11, and E34 falsifies it in every admissible model.
- **U:** the rest of A11's cone in the premise graph, all with informal content:
  - 6.127, a source of A11 (its positive half, semi-decidability). Not entailed. Whether it is *falsified* is open: E35 falsifies it only in M\*.
  - 6.125 and 6.1262, both ← A11.
  - 6.1251 (← 6.125), 6.1261 (← 6.126), 6.1265 and 6.1271 (← 6.127).

  These are U because their premises are lost, not because of their content. This is Y22's point. They count as U, never as F.

These nine marks are the same as X75's, now justified by status: 2 F and 7 U, all kind 3; level 3: 5.551, 6.125, 6.126, 6.127; level 4: 6.1251, 6.1261, 6.1262, 6.1265, 6.1271. Lifting 6.127, 6.1265 and 6.1271 would require an admissible S′ that entails semi-decidability. None is known, and E35 excludes it for M\*.

**The rival repairs differ only at the countability clauses.** These clauses have formal content and cite A11 as their premise:

- 3.42: "expressible places ≤ ℵ0";
- 5.557: "objects and forms countable".

4.128's J6 needs only A16's cap together with the countability of the name-free signs, so it is kept under both rivals.

| Repair | Edits | V′ |
|---|---|---|
| S12 = TLP − A11 | 1 | 9, plus U at 3.42 and 5.557 *unless S12 ⊢ \|forms\| ≤ ℵ0* |
| S12 + Z11 (A11 replaced by finite notation) | 2 | 9 (Z11 re-derives both clauses) |

- **If S12 entails that the forms are countable:** the two tie on V′, and C2 picks S12. Z11 stays withdrawn (X74).
- **If not:** S12 + Z11 wins at C1, despite the extra edit. This is your original hypothesis that A11 is replaced by Z11. Z11's independence then matters again, though only if TLP′ is also to claim minimality as TLP does.

**The open question that decides it: does S12 ⊢ |forms| ≤ ℵ0?**

- A16 caps the objects, and nothing caps the forms.
- A17 constrains them. A class of κ forms that automorphisms can freely interchange must be countable: worlds with ℵ0 and with ℵ1 true members of the class would share all completely general truths without being isomorphic.
- For rigid forms, a counting argument compares 2^|𝔸| worlds with at most 2^ℵ0 completely general theories. Whether it closes may depend on 2^ℵ1 against 2^ℵ0, which ZFC does not decide.

So S12's entailment of countable forms is open. Settling it, by proof or by countermodel, is the next mathematical step.

## 4. Points for convergence or divergence with Y

1. **Status cost.** Does C1, which counts F and U alike but reports them separately, satisfy Y22's demand for a cost of losing entailment that is distinct from falsity?
2. **Informal content.** Does preserving informal entries only through their premises follow from MR+1, or is it a further rule?
3. **No gratuitous change.** Is the lemma's premise ("an axiom's sources jointly state it") a property of the record as it stands?
4. **The rival.** Does S12 ⊢ |forms| ≤ ℵ0? This decides between S12 and S12 + Z11.
5. **Withdrawals.** Clauses 1a and 2a are withdrawn; 2b survives only as the F/U labels and the open lift for 6.127.
