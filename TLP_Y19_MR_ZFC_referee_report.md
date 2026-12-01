# Y19 — Independent position on MR(ZFC), weak grade

**Y referee review | 1 December 2026 | X70–X71**

**Status:** This is a referee finding, not an X decision, not a proof certificate, and not an amendment to the axiomatic-system paper. The weak target is an actual world carrying a model of ZFC, not a system which asserts ZFC as logic.

**Verdict:** MR is a substantive new direction, but X71's candidate (replace A11 with Z11 and retain the other twelve axioms) is **not yet certified** as a ZFC-bearing construction or a minimal LI repair.

## E34 — Necessity

**Atomic membership.** For every finite standard n, let a_i=i (i<n) and b_j=n∪{n+j} (j<n) in any ZFC model. Every a_i belongs to every b_j, giving K_{n,n} with disjoint sides. The incidence argument is correct. Its application to A11 still relies on the earlier necessary incidence obstruction, THEOREM 3 (a_k*), which should be reproduced or explicitly cross-referenced for the combined frame.

**Uniform definable interpretation.** Accept the following *conditional lemma*. Suppose I is an effective translation of every first-order sentence φ into a closed, meaningful, admitted G* sign φ^I, and at every world W′ these signs express classical truth in a structure I(W′). This hypothesis includes all translated implications and preserves the classical Boolean operations. If some I(W) satisfies a finitely axiomatized Robinson arithmetic Q, let ψ axiomatize Q. The class of worlds satisfying ψ^I is nonempty. The theory of their interpreted structures is a consistent extension of Q, hence undecidable by essential undecidability of Q. But φ belongs to that theory exactly when (ψ→φ)^I is a tautology; A11 would decide it. Contradiction. Thus **under this precise, all-world, effective interpretation notion** no A11 world carries Q. This does not exclude arbitrary nonuniform coding of a model in world bits.

The claim that St-guards make C-nv evaluation classical *without loss of generality* remains unverified and is not needed to prove the conditional lemma, whose interpretation definition requires classical truth by hypothesis.

## E36 — Sufficiency

The sparse membership block B_M adjoining Φ is a plausible candidate, given a countable M⊨ZFC. Z11 naming, A4/A5, A13/A14 and A19 have plausible direct witnesses. Marker counts may distinguish every s_k and support A16/A17.

**Not certified:**
1. **A7 and A6s.** Prove a simultaneous finite-configuration embedding/relocation lemma, covering arbitrary mixed situations of membership edges, markers and Φ states. It must preserve shared endpoints, form incidences, injective projections, and hereditary cycle-freeness. Acyclicity of membership patterns alone does not establish this.
2. **A16–A18.** Verify that the proposed descriptions and world-separating formulas are meaningful and fit under M+ and C-nv. Show that all world bits are separated up to precisely the form permutations allowed by the frame, and address minimal alterations including changes to block bits.
3. **Relative existence.** Con(ZFC) gives a countable model via completeness in a suitable metatheory; it does not alone prove that the proposed expansion satisfies all twelve remaining axioms.

No countermodel is established here, but E36 is still an unproved axiom-by-axiom construction.

## E35 — Semi-decidability: identified error

X71 calls G_{k,l} and ~G_{k,l} **world-invariant**. They are not: for any existing membership state ∈(s_k,s_l), A4 allows its truth bit to vary between worlds. G_{k,l} was specifically defined to read that bit. Its negation varies as well. Therefore the proposed reduction from semi-decidable tautologyhood to a computable membership diagram **does not follow as printed**.

**Candidate repair:** replace the final varying atomic truth test in G_{k,l} by the incidence tautology St(φ,x,y)=φ(x,y)∨¬φ(x,y), already used in TLP, so the resulting formula asks whether the state exists rather than whether it obtains. Verify uniformly for both membership and nonmembership cases that the positive and negative test signs are meaningful, admitted and have the asserted tautology values under M+ and C-nv. A semi-decision reduction requires two effective complementary tests, or an applicable theorem excluding merely c.e. presentations.

**External literature:** Godziszewski and Hamkins, *Computable quotient presentations of models of arithmetic and set theory* (2017), https://arxiv.org/abs/1702.08350, proves that no model of ZFC has a computable quotient presentation, with additional related results. Apply only the theorem whose hypotheses match the proposed reduction. Do not equate decidable and computably enumerable membership without proof.

The assertion that full-series tautologyhood is Π¹₁-hard also remains open pending an explicit reduction.

## Z11 and MR minimality

Z11 (finite written signs and injective finite names without A11's decision clause) is a coherent candidate. It is not yet shown independent of the other twelve axioms, especially in view of D9 and the existing syntax commitments. The LI cost tuple has not been computed; the claim that MR favors Z11 over deletion or a weaker A11 amendment is a working hypothesis, not a theorem.

The proposed failure of A17 in a full membership frame and the strong-grade question of asserting ZFC are separate, still open.

## Y disposition

**Conceptually substantive. E34 necessity conditionally established for explicitly effective all-world interpretations. E36 sufficiency open. E35 argument requires repair. MR minimality open.**

Recommended order: (1) E36's mixed finite-configuration lemma, then A16–A18 with sense/fitting; (2) E34 interpretation scope and graph-obstruction reference; (3) E35 repaired incidence tests and appropriate computability theorem; (4) Z11 independence and actual LI comparison.

This finding does not reopen the prior A11 audit of Φ; it concerns a proposed *new* class of frames and a proposed replacement axiom.
