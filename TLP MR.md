# TLP MR: minimal repair toward ZFC

**Working draft of the MR track: its current state only, rewritten in place.**
History and the X–Y exchange are in TLP Ledger 2. This file consolidates the drafts of X72–X77 (X78, 2 December 2026).

**Status.** These are X's claims, under audit by Y (Y19–Y24); they are not certified. The paper is unchanged until a milestone.

**Scope.** MR asks which changes to TLP are needed for TLP to encompass a target theory T, here ZFC. "Weak" means that some model of the repaired system has an actual world that carries a ZFC model, while the system itself asserts nothing about ZFC. The strong grade, in which the system asserts ZFC, is separate and not yet begun.

**Weak grade.** MR(ZFC, weak) = TLP − A11, with twelve axioms.

- *LI*: V = 1 (6.126, conditional on E34) and R = 14.
- V′ = 8 exactly under the frozen K3 (§5.1).
- One edit.
- The tie with Z11 is exact (§5.1).
- The global optimum reduces to a single question, Q⁺ (§6). E36 is a paper-level proof that Y has not certified.

**Strong grade (§7: complete X proofs, for Y's sign-off).** MR(ZFC, strong) = TLP − A11 + Z on a full membership block. The cost is the weak grade's plus one edit: *LI* V = 1, R = 14, V′ = 8 (§5.1), 2 edits. Con(S″) implies Con(ZFC).

## 0. What "carry" means

A world χ *carries* an {∈}-structure 𝔐 in one of two ways.

- **(A) Atomically.** There is a form F of arity m, a slot pair (i, j), and an equality pattern or fixed parameters on the remaining slots, such that the pairs whose F-state is true at χ form a copy of 𝔐's membership relation.
- **(D) Definably.** This is Y19's notion. There is an effective map φ ↦ φ^I from first-order sentences to closed, meaningful, admitted G\* signs. At every world χ′, the true φ^I are the theory of a classical structure I(χ′), and I(χ) ≡ 𝔐.

Codings that are not uniform are excluded, for example a ZFC model's membership diagram written into Φ's S and T. Admitting them would give MR cost zero for every target. Admissibility (C0, §4.3) uses exactly (A) or (D).

## 1. E34: necessity

**(A).** THEOREM 3 (a_k\*) is X27 (rev. 35), restated under M+ in X31 (rev. 38) and under X41's token rule. Take the union, over all m-place forms, of their projections to the slot pair (i, j) under a fixed equality pattern of the other slots. If that union contains K_{n,n} with disjoint sides for infinitely many n, A11 fails.

In any model of ZF, the sets a_i = i (i < n) all belong to every b_j = n ∪ {n+j} (j < n); the two sides are disjoint. A true atomic fact is a state, so carrying 𝔐 atomically puts all of 𝔐's membership pairs into the frame's projection. Hence A11 fails.

This also covers the combined frame of §3: there the form is E, the slots are (1, 2), and the pattern is slot 3 = slot 2.

**(D).** Y19's conditional lemma: under A11, no world carries a model of Q definably. ZFC defines (ω, +, ×) by fixed formulas, so carrying ZFC definably would mean carrying Q definably, which the lemma excludes.

So every admissible S′ must drop A11's decision clause.

## 2. E35: no residual decision clause

The test sentence is the incidence sentence HE_{k,l} of §3.3, not the truth bit of E(s_k, s_l, s_l), which varies from world to world under A4. HE_{k,l} is world-invariant, because U3 and St3 test frame incidence only.

- HE_{k,l} is a tautology iff s_k ∈^M s_l, and ~HE_{k,l} is a tautology iff s_k ∉^M s_l.
- Both signs fit (§3.4) and are series-free, so they are admitted.
- The map (k, l) ↦ HE_{k,l} is computable.

Suppose series-free tautologyhood were c.e. Then D = {(k, l) : s_k ∈^M s_l} and its complement would both be c.e., so D would be computable. (ℕ, D) would then be a computable presentation of M, which is a computable quotient presentation by the identity relation.

Godziszewski and Hamkins (2017, arXiv:1702.08350) prove that no model of ZFC, or of much weaker set theories, has a computable quotient presentation by any equivalence relation. The identity relation is one such relation, so the hypotheses match.

The same argument applies if tautologyhood were co-c.e. So in this model series-free tautologyhood is neither c.e. nor co-c.e., and TLP′ can carry no residual decision clause of either kind.

## 3. E36: a model of TLP − A11 carrying ZFC

### 3.1 The ternary block

All block forms are 3-place. Φ's formulas use binary forms only, so the block is invisible to them. Two refereed countermodels already do this: B.12 (D.1 counts binary forms only) and B.11 (objects with no binary state are idle). No relativization is needed.

- **M:** a countable model of ZFC, with its domain enumerated bijectively as s_1, s_2, ….
- **Objects:** the s_k (k ≥ 1) and one hub g′.
- **Forms, all 3-place:**
  - E, with states E(s_k, s_l, s_l) exactly when s_k ∈^M s_l. A slot map need not be injective (S4), and A14 needs only two distinct objects.
  - Markers K_{k,j} for 1 ≤ j ≤ k+2, each with one state K_{k,j}(g′, s_k, s_k).
- **Structure:** F = Φ ⊔ B and Λ = {0,1}^𝔸. χ\* is all true on B. On Φ's part it is chosen by D.3 on the subspace with every B-bit true, as in B.10. Medium, pictures and notation are as for Φ. The new names are s_k, g′, E and K_{k,j}.
- **Carrying (A):** at χ\*, the true E-states (slots (1, 2), with slot 3 = slot 2) are exactly M's membership pairs, so the block carries a copy of M, and M ⊨ ZFC.

### 3.2 Blindness

- **Fitting.** Binary atoms need binary states, and those all lie in Φ. So binary-only signs keep exactly their Φ placements.
- **Block objects are idle for Φ's formulas** (B.11). They carry no binary state, so any instance that puts one where a binary atom becomes fully named is excluded (C-nv).
  - D.1's U_i and D.4's descriptions of h, h′, a and b each require a binary edge at x (B.11). So they stay true of exactly their Φ objects, and their doubled uniqueness sentences keep D.4's placements.
  - D.2's families select Unit_i(w, p), which is false at an idle w. So their readings are unchanged.
- **Conversely**, the block formulas of §3.3 use 3-place letters only. Φ objects carry no ternary state, so they are idle for those formulas.

### 3.3 Block formulas

    St3(P,u,v,w)   := P(u,v,w) v ~P(u,v,w)
    M3_k(x)        := (Eu)(EP_1)…(EP_k) AND_j St3(P_j,u,x,x)
    U3_k(x)        := M3_k(x) . ~M3_(k+1)(x)
    Dg(u)          := (EP)(Ex)St3(P,u,x,x) . ~(EQ)(Ew)St3(Q,w,u,u)
    GE_(k,l)       := (Ex)(Ey)(EP)(U3_(k+2)(x) . U3_(l+2)(y) . St3(P,x,y,y) . P(x,y,y))
    HE_(k,l)       := GE_(k,l) without its final conjunct P(x,y,y)
    MT_(k,r)       := (Ex)(U3_(k+2)(x) . (Eu)(EP_1)…(EP_r) AND_j (St3(P_j,u,x,x) . P_j(u,x,x)))
    MF_(k,r)       := MT_(k,r) with ~P_j(u,x,x) in place of P_j(u,x,x)

The readings are worked out from the frame. N+ makes bound values distinct from free ones.

- **M3 and U3.**
  - With u = g′, the forms with a state (u, s_k, s_k) are the k+2 markers.
  - With u a member y of s_k, only E has such a state.
  - u = s_k is excluded by N+.

  So M3_j(s_k) holds iff j ≤ k+2, and U3_(k+2) is true of s_k alone. g′ is never in slot 2, and Φ objects are idle.
- **Dg.** g′ is in slot 1 and never in slot 2. Every set is in slot 2: it holds the states of its own markers. So Dg is true of g′ alone.
- **GE and HE.** The only form with a state (set, set, set) is E, because a marker's slot 1 is g′. So GE_(k,l) reads the bit of E(s_k, s_l, s_l), and HE_(k,l) reads whether that state exists.
- **MT and MF for r ≥ 2.** At most one form runs from a member y into s_k, so r ≥ 2 forces u = g′. Then MT_(k,r) and MF_(k,r) say that at least r of s_k's markers are true, or false.
  - s_k has n = k+2 ≥ 3 markers, with t true and f false, t + f = n.
  - t ≤ 1 and f ≤ 1 cannot both hold. Whichever of t, f is at least 2 is fixed exactly by the thresholds r ≥ 2, and the other is n minus it.

### 3.4 Fitting

Placements follow M+. Tokens need not equal referents (C.4).

- **U3_(k+2)(x):** x at s_m with m ≥ k+1, u at g′, and the P_j at K_{m,1}, …, K_{m,k+2}. The negated sibling M3_(k+3) binds its own u and P's: K_{m,1}, …, K_{m,k+3} exist because m+2 ≥ k+3.
- **Dg(u):** u at a set s that is a member of some set (slot 1 of an E-state) and also in slots 2 and 3 of its own markers. The doubled 5.5321 sentence puts its two copies at two distinct such sets.
- **GE, HE:** P at E; x at s_m and y at s_n with s_m ∈^M s_n, m ≥ k+1 and n ≥ l+1. Such a pair exists, since all but finitely many x have both x and {x} of large index. The U3 blocks are placed as above. N+: the inner u of U3(x) avoids only x, and g′ ≠ s_m.
- **MT, MF:** x at s_m with m ≥ max(k, r)+1, u at g′, and P_j at K_{m,j}.
- **Doubled sentences for U3_(k+2):** two distinct sets of large index.

### 3.4a Named-instance fitting

Y20 asked for this audit. Tokens are independent of referents (C.4). Naming a letter therefore puts the name's token where §3.4 placed that letter, and M+ then requires two things:

- names are injective;
- each inner binder's token avoids every same-sort name token.

| Family, as its letters are named in turn | Placement |
|---|---|
| U3_(k+2)(x), x named | The name's token is at s_m with m ≥ k+1. u is at g′, which differs from the name's token. The P_j are at K_{m,j}. The negated sibling binds its own u and P's on K_{m,1}, …, K_{m,k+3}. |
| Dg(u), u named | The name's token is at a set s. P and x go on an E-state or a marker with s in slot 1. Q and w go on a state with s in slots 2 and 3. |
| GE and HE, with P, x, y named | P's name is at E; x at s_m and y at s_n, with s_m ∈^M s_n. The U3 blocks use the markers of s_m and s_n. The inner u is at g′, distinct from both set tokens. The inner P_j are at markers, distinct from E. |
| MT and MF, with x, u, P_j named | x is at s_m, u at g′, and P_j at K_{m,j}. |

**Exposed atoms.** C-nv admits exactly the values at which the fully named innermost atoms denote states:

- for GE and HE, (E, s_k, s_l) with s_k ∈^M s_l;
- for MT and MF, (K_{k,j}, g′, s_k).

Wherever a family is true at χ\*, these are the successful witnesses. An empty range makes the family false; that needs no witness, only the meaningful written sign.

### 3.5 Relocation lemma

**Lemma.** Let E₀ ⊆ 𝔸 be finite, let Z_B be a finite set of block sets, and let N ∈ ℕ. Then there are:

- a finite D ⊆ 𝔸;
- an injective map ρ from D's token objects to O;
- a bijection τ from D's token forms and slots onto E₀'s forms and slots.

These satisfy four conditions.

1. **Bijection.** The induced r: D → E₀ is a bijection. For each d ∈ D, r(d) has form τ(form d) and slot map ρ ∘ κ(d) ∘ τ⁻¹. Slot maps are preserved, including the repeated slots 2 and 3 of E-states and markers.
2. **Disjointness.** D ∩ E₀ = ∅.
3. **Arity and form type.** Arity is preserved, so Φ token states project to Φ states and block token states to block states. On the block, τ(E) = E, and τ maps one-state marker forms injectively to one-state marker forms. On Φ, τ is as in D.5.
4. **Fresh block sets.** Every block set occurring in D avoids Z_B and has enumeration index greater than N.

The fixed objects a, b, h, h′ and g′ are kept (ρ is the identity on them). The lemma claims no avoidance for them. For Φ leaves it claims only D.5's freshness.

*Proof.*

- **Φ part:** D.5. Fresh unit indices beyond the named targets give token forms disjoint from target forms, so the token and target states are disjoint.
- **Block part, choosing the copy.**
  - Let V be the set of block sets occurring in E₀, and P the digraph on V formed by E₀'s E-states. P is acyclic, because a directed cycle among finitely many sets of M contradicts Foundation in M.
  - Let μ(v) be the number of v's markers used in E₀, and let N′ = max(N, μ(v) : v ∈ V).
  - Choose an ordinal α of M above the M-ranks of s_1, …, s_N′, of every v ∈ V, and of every element of Z_B. Φ objects have no rank and play no part in this choice.
  - In a topological order v_1, …, v_n, put t_i = α + i and c(v_i) = {c(v_j) : (v_j, v_i) ∈ P} ∪ {t_i}.
- **Properties of the copy.**
  - c(v_j) ∈ c(v_i) for every edge.
  - c is injective. t_i ∈ c(v_j) only if i = j, because no c(v_l) is an ordinal: it contains t_l ≥ 1 but not 0.
  - Each c(v) has M-rank above α. So c(v) ∉ {s_1, …, s_N′} ∪ V ∪ Z_B, and its index m(v) is greater than N′.
- **Token states and maps.**
  - For each edge (u, v) of P, the token state is E(c(u), c(v), c(v)), with r(E(c(u), c(v), c(v))) = E(u, v, v).
  - For v = s_k, list its used markers K_{k,j_1}, …, K_{k,j_μ}. Take token states K_{m,i}(g′, c(v), c(v)) for i = 1, …, μ(v), where m = m(v). These exist because m+2 > μ(v). Put τ(K_{m,i}) = K_{k,j_i}.
  - Different v have different m and different k, so τ is injective on markers.
  - ρ(c(v)) = v and ρ(g′) = g′. g′ is not among the c(v), so ρ is injective on the block. Φ and block token objects lie in disjoint parts, so ρ is injective overall.
  - τ is onto E₀'s forms: E (if used), the used markers, and D.5's Φ forms.
- **Condition 2.** Every block token state contains some c(v) ∉ V, while every block target state has its set slots in V. So the block token and target states are disjoint; the Φ states are disjoint by D.5.

**Consequences.**

- **A7:** following D.5, the conjunction of the named literals on D represents exactly the situation.
- **Hereditary A6s:** for every nonempty D′ ⊆ D, r(D′) ⊆ E₀ is disjoint from D′, so r(D′) ≠ D′.
- **C.2's named-projection relocations:** apply the lemma with Z_B and N taken from the named targets. ∎

### 3.6 The other twelve axioms

- **A4, A5.** The world space is {0,1}^𝔸, and χ\* exists.
- **A6a, A8.** As for Φ.
- **A6s, A7.** By §3.5.
- **A13.** s_k occurs with g′, and g′ occurs with every set.
- **A14.** Every block state has at least two distinct objects.
- **A16.** U3_(k+2) singles out s_k, Dg singles out g′, and D.4 singles out the Φ objects (§3.2). The uniqueness sentences fit (§3.4).
- **A17.** Let W₁ and W₂ have the same completely general truths.
  - GE fixes every E-bit, and MT and MF fix every marker count (§3.3).
  - D.2 gives the isomorphism on Φ's part (§3.2).
  - Automorphisms preserve arity, so Aut(F) = Aut(Φ) × ∏_k Sym{K_{k,1}, …, K_{k,k+2}}. The s_k are fixed by U3, g′ by Dg, and E as the only form with a set in slot 1.
  - Equal invariants therefore give an isomorphism.
- **A18.** Flipping any block bit changes some GE or some marker count. Since χ\* is all true on B, the worlds isomorphic to χ\* are χ\* and χ† = (ab)·χ\*. D.3.3 applies.
- **A19.** At the all-false world, (ab) is an automorphism of the whole frame.
- **Notation.** The model's names are finite strings, as Φ's are. This is a property of the model, not an axiom (§5).
- **Derivations.** D20s: note 31's argument needs only finite token atoms, and C.1's finite arities supply them. Its premises become C.1, A7 and S3, in place of A11, A7 and S3. D1, D2, D3, D9, D10, D12, D15 and D21 hold as before. |O| ≤ ℵ0 follows from A16's cap, because the completely general signs are finite strings over a countable vocabulary.

**Metatheory.** ZFC + Con(ZFC) yields the countable M. The construction and its verification then run in ZFC with M as a parameter. TLP′ itself is consistent by Φ, in the ordinary metatheory.

### 3.7 A16–A18 end to end

**Instances.** Under C-nv a candidate d enters a binder's range when the binder's body has sense *in its own right*, with d and the body's other free letters named (C.2, own-instance rule). So every sense question that arises in evaluating a sign σ is about a sign B_z[ᾱ]: the body of some binder z of σ, with all its free letters replaced by names. These signs, together with σ itself, are the *instances* of σ.

**Lemma (instance fitting).** Let σ be one of the following, alone or conjoined with D.2's families and D.4's sentences:

- U3_n(x) (n ≥ 3) or Dg(u);
- the doubled 5.5321 sentence of U3_n or of Dg;
- GE_(k,l), HE_(k,l), ~HE_(k,l);
- MT_(k,r) or MF_(k,r) (r ≥ 2).

Then every instance of σ fits, whatever names its free letters carry.

*Proof.* Each letter of σ has a role, fixed by the atoms in which it occurs:

- **set role:** x and y of U3, GE, HE, MT and MF; u of Dg, and the x of Dg's first conjunct;
- **hub role:** u of M3, MT and MF; w of Dg's second conjunct;
- **E-role:** P of GE and HE, and of Dg's first conjunct;
- **marker role:** the P_j of M3, MT and MF; Q of Dg's second conjunct.

The placement π_σ puts each letter by its role:

- set-role letters at pairwise distinct sets of index above the largest count in σ, chosen so that the required memberships hold (in GE and HE, x's token ∈^M y's; in Dg, u's token ∈^M the token of Dg's x);
- hub-role letters at g′;
- E-role letters at E;
- marker-role letters at pairwise distinct markers of the set token they attach to;
- D.2 and D.4 letters at their tokens in the D.1 table.

For an instance B_z[ᾱ], each name takes the π_σ-token of the letter it replaces, and every other letter keeps its π_σ-token. M+ then holds:

1. **Incidence.** Every atom's tokens form a state by construction, and naming leaves the tokens unchanged.
2. **Names are injective.** π_σ is injective except on hub-role letters, which all sit at g′. An instance contains at most one hub-role name, because hub-role letters never occur free in one another's bodies, and the body of a hub binder contains no hub binder. Each family has at most one E-role letter. The Φ part is injective by D.1 and D.4.
3. **Binder avoidance.**
   - Set-role binders sit at sets distinct from every other set token.
   - Hub-role binders sit at g′. No set token is g′, and an inner hub binder never shares an instance with a hub-role name.
   - Marker-role binders sit at distinct markers, which differ from E.
   - In Dg's doubled sentence, each inner x binder is moved to a superset distinct from both name tokens; infinitely many are available.
   - Block tokens and Φ tokens lie in different parts of the frame, so binders on one side never collide with names on the other.
4. **Siblings.** Siblings share a token only among the hub-role binders at g′, and none of these occurs free in another's body. ∎

**Sense and ranges.** An instance has sense when it fits (the lemma) and its exposed atoms denote states. Fitting and the exposed-atom condition are separate requirements, as Y21 notes.

- An atom is exposed only once all its letters are named, which happens only at the innermost instances.
- At every binder that is not innermost, the range is therefore exactly the candidates N+ admits.
- At the innermost binders, the range is exactly the candidates whose fully named atoms are states.

This gives §3.3's readings at every world. No family needs a successful witness for its sense; an empty range makes an existential false.

**A16.** At χ\*:

- U3_(k+2) is true of s_k alone, and Dg of g′ alone. Both are world-invariant.
- D.4's descriptions are true of exactly their Φ objects (§3.2).
- The uniqueness sentences have sense, since they fit by the lemma (doubled case). They are true: the witness gives existence, and N+ makes the two values distinct, so a second satisfier would have to exist, and none does.

**A17.** Let W₁ and W₂ agree on all completely general truths.

- **Block.** For each pair with s_k ∈^M s_l, GE_(k,l) equates the bit of E(s_k, s_l, s_l). For each k, MT and MF (r ≥ 2) equate t_k and f_k, where t_k + f_k = k+2 ≥ 3. Choose π_k ∈ Sym{K_{k,1}, …, K_{k,k+2}} carrying W₁'s true markers of s_k onto W₂'s.
- **Φ.** D.2's families keep their readings (§3.2). They give g_Φ ∈ Aut(Φ) with g_Φ·(W₁ restricted to Φ) = W₂ restricted to Φ.
- **The isomorphism.** g = g_Φ × ∏_k π_k is a frame automorphism. Arity is preserved, and each π_k preserves slot maps, since K_{k,j} has the single state (g′, s_k, s_k). Then g·W₁ = W₂. ∎

These are all the automorphisms there are: U3 fixes the sets, Dg fixes g′, E is the only form with a set in slot 1, and D.2 settles the Φ part.

**A18.** χ\* is all true on B. By A17, the worlds that share χ\*'s completely general truths are the g·χ\* with g ∈ Aut(F). The block factors of g permute markers, which leaves the all-true block valuation unchanged, and the Φ factor gives χ\* or χ† = (ab)·χ\*.

Let χ be a minimal alteration that changes p.

- If Δ(χ) meets B, then either some E-bit flips, which changes a GE, or some marker turns false, which lowers some t_k. Either way χ's completely general truths differ from χ\*'s.
- Otherwise Δ(χ) lies within Φ's states. There D.3.3 applies verbatim on the subspace with every B-bit true, where D.3 chose χ\* (B.10's procedure). ∎

## 4. The MR criterion

### 4.1 What is fixed and what is optimized

Four things are kept apart:

1. **Content.** The recorded reading of each Appendix E entry is fixed. MR never re-reads (MR+1, the user's decision).
2. **Status.** Each entry's recorded class (AX, SIG, DEF, NOT, THM, UNS or REM) is preserved where the repaired system allows.
3. **Witness truth.** Truth in a particular admissible model enters only through admissibility (C0).
4. **The axiom set.** The edits from TLP's axioms to S′'s.

### 4.2 Conventions

- **K1, status-bearing content.** An entry's displayed reading carries its status: the sentences that render the proposition's wording, quotations and witness notes included. Glosses carry no status. A gloss states a ground, consequence or frame condition in TLP's own apparatus, typically "holds by Ai", "forces THEOREM 3", "presupposes …", "since … (Ai)" or "Ai that …". A *joint* attribution shared among several entries (6.127: "the two-sided 'whether' comes from 5.551 and 6.126") is also a gloss.
- **K1′, individual assignments.** An entry's own parenthetical assignment of an axiom part to its reading is not a gloss: "(Ai)" or "(Ai, positive half only)" fixes that reading's formal content (MR+1). So 6.126 is fixed as A11 and 6.127 as A11's positive half (tautologies can be listed). 5.551 carries the class tag A11 but no individual assignment, so its content is its displayed sentence. The class tag, shared by all of an axiom's sources, records status, not individual content.
- **K2, sources tested by their own content.** An AX or SIG entry keeps its status if S′ entails its own displayed reading. F (falsified) requires that the entry's own displayed reading be false in every admissible model.
- **K3, alternative derivations.** A THM entry keeps its status if its recorded premises keep theirs, or if X exhibits an S′-derivation of its unchanged displayed reading and Y accepts it. Such a derivation may use only entries that keep their status, linked by the record's own inference pattern (its ← lists and definitions). A mark with no accepted derivation stays U (unentailed): an upper bound, never F.
- **K4, relation to *LI*.** Note 2 lets an entry count as spanned when it is consistent with the system, so *LI*'s own V counts only F. Status (V′, counting U) is a new metric, specific to MR. It ranks above edits because the record leaves no assertion merely consistent.

### 4.3 The order

- **C0 (constraint).** S′ is consistent, and some model of S′ carries T, atomically or definably (§0).
- **C1.** *LI*'s (V, R), unchanged, with V counting F.
- **C2.** V′, counting U by *LI*'s keys (kind, level).
- **C3.** Edits: |Ax(S′) Δ Ax(TLP)|.
- **C4.** *LI+*.

### 4.4 No gratuitous change

**Lemma (weak monotonicity).** If S″ ⊆ S′, then V′(S″) ≥ V′(S′), mark by mark.

*Proof.* A smaller system entails less, so no status lost in S′ is regained in S″. ∎

**No gratuitous deletion.** Deleting an axiom never lowers V′. If V′ rises, the deletion loses at C2. If V′ ties, C3 prefers the repair that keeps the axiom. Either way an unneeded deletion is not chosen.

**Strict increase is not general.** Y25 gives the counterexample. 5.5262 is the single source of A18 and also a source of A17, and its mark counts once per entry. So in TLP − {A11, A17}, deleting A18 adds no new mark. C3 settles that case.

**A19.** S12 ∖ {A19} does gain a mark, at 5.5302 (Y24), so it loses already at C2.

**Unneeded additions** raise C3. They can win only by lowering V′.

## 5. MR(ZFC, weak): the tally

The repair compared is S12 = TLP − A11. The model used is M\* = Φ ⊔ B (§3). E34 shows that every admissible repair has to drop A11's decision clause.

| Entry | Kind, level | Mark | Candidate derivation (K3; for Y) |
|---|---|---|---|
| 6.126 | 3, 3 | **F** (*LI* V): "kann man berechnen" | none: the content is decidability |
| 5.551 | 3, 3 | U: "entscheiden … ohne weiteres" | none proposed |
| 6.125 | 3, 3 | U | none claimed: the non-effective description ← 6.1, 4.46 needs a bridge to "at the outset" (Y25) |
| 6.127 | 3, 3 | U (definite: M\* ⊨ S12 without c.e. tautologyhood); F open | K1′: content is the positive half. It lifts only if S′ entails c.e. tautologyhood |
| 6.1251 | 3, 4 | U | ← 6.125 |
| 6.1261 | 3, 4 | U | ← 6.126, which is F; none proposed |
| 6.1262 | 3, 4 | U | none proposed |
| 6.1265 | 3, 4 | U | ← 6.127 |
| 6.1271 | 3, 4 | U | ← 6.127 |

**Result:**

- **C1:** V = 1, R = 14.
- **C2:** V′ = 8, all kind 3: exact under the frozen K3, as follows.

### 5.1 Exactness under K3, and the Z11 tie

K3 (frozen in Y26) lets a THM entry keep its status if its recorded premises keep theirs, or by a derivation "linked by the record's own inference pattern (its ← lists and definitions)". So the only route to recovering a THM entry runs through its recorded ← premises. K2 lets an AX entry keep its status if S′ entails its own displayed reading. An informal displayed reading counts as entailed by a formal system only as the source of one of its axioms. Re-formalizing it as a new axiom would be a re-reading, which MR+1 excludes.

Under these rules the status of every entry is a property of the premise graph and of the formal contents. Nothing here is an upper bound.

- **6.127.** Its formal content (K1′) is the positive half of A11, c.e. tautologyhood. M\* ⊨ S12 and falsifies it (E35).
- **6.1265 and 6.1271.** Their only recorded premise is 6.127.
- **5.551.** An AX source whose displayed reading is informal. It is entailed only as the source of an axiom, and S12 has none with source 5.551.
- **6.125 and 6.1262.** Their only recorded premise is A11.
- **6.1251** depends on 6.125, and **6.1261** on 6.126, which is F.

So all eight are U, exactly.

**The Z11 tie is exact.** Under K2 and K3, Z11 could restore an entry in one of two ways:

- (i) by entailing an AX source's own displayed reading. No source of a deleted axiom has finite naming as its reading.
- (ii) by restoring a recorded premise.
  - The premises in the cone are A11, 6.125, 6.126 and 6.127. M\* ⊨ S12 + Z11 falsifies the formal contents of 6.126 and 6.127, and A11 and 6.125 are not entailed.
  - Outside the cone, A11 is cited only for countability, at 3.42, 4.128 and 5.557. Their status-bearing content is already kept in S12: 3.42 ← A4, 4.128's J6 by the countable sign language, and 5.557 ← 5.55.

So V′(S12) = V′(S12 + Z11) = 8, and C3 picks S12.
- **C3:** 1 edit.

**The Z11 rival: a tie on status, then C3.**

- **Monotonicity.** S12 ⊆ S12 + Z11, so S12 + Z11 loses no status that S12 keeps.
- **No status gained.** An entry gains status in S12 + Z11 only if its status-bearing content uses what Z11 adds: injective finite naming, and with it countable forms. In the inventory, the only displayed readings or restricted readings that mention names, countability or notation are these:
  - 3.42 and 5.557: glosses (K1, accepted in Y25);
  - 4.128 (J6): "ℵ0 is singled out … as the bound on what completely general signs can fix or name". Completely general signs are name-free, and C.1 makes them countable, so S12 entails this without Z11;
  - 5.526: |O| ≤ ℵ0, from A16;
  - 6.122 and 6.1223: adequate notation, ← 6.121 and 4.1211, with no A11.
- **The nine marks.** M\* satisfies S12 + Z11, since its names are finite. Any reading false in M\* is therefore entailed by neither system, and that includes 6.127's positive half. The informal entries have no derivation in either.

So V′ ties, and C3 picks S12.

**Inventory.** The candidate scan of Appendix E covers every entry whose reading mentions A11, D20s, decidability, computation, recognition, inspection, countability or notation, together with all entries that depend on them. It finds 59 entries in all; nine are in the table above and the other 50 carry no mark. The full inventory of 59:

2.02331, 2.224, 3.05, 3.326, 3.33, 3.333, 3.42, 4.026, 4.1211, 4.1272, 4.128, 4.2211, 5.13, 5.1311, 5.132, 5.251, 5.252, 5.441, 5.453, 5.47, 5.47321, 5.526, 5.53, 5.5301, 5.5303, 5.533, 5.534, 5.55, 5.551, 5.553, 5.554, 5.5541, 5.556, 5.557, 5.5571, 5.61, 6.113, 6.122, 6.1223, 6.123, 6.124, 6.125, 6.1251, 6.126, 6.1261, 6.1262, 6.1265, 6.127, 6.1271, 6.13, 6.2331, 6.341, 6.342, 6.343, 6.3432, 6.35, 6.36, 6.3611, 6.362.

## 6. Open: the global optimum reduces to one question

**Lemma.** S12 is globally MR-optimal iff the following holds.

> **Q⁺.** In every model that carries ZFC (§0), tautologyhood is not c.e.: A11's positive half (A11⁺) fails.

*Proof.*

- **What every admissible S′ incurs.**
  - C1: V ≥ 1, because E34 makes 6.126 F.
  - C2: 5.551, 6.125, 6.1251, 6.1261 and 6.1262 are U, as in §5.1. Their recorded premises are A11, which E34 excludes, or 6.126, which is F, or depend on these.
  - 6.127, 6.1265 and 6.1271 are U unless S′ entails A11⁺.
  - C3: at least one edit.
- **If Q⁺ holds,** then no admissible S′ entails A11⁺: its model that carries ZFC falsifies it. Every admissible S′ therefore has V′ ≥ 8, and S12 attains V = 1, V′ = 8 with one edit.
- **If Q⁺ fails,** some model carrying ZFC satisfies A11⁺. Then S12 + A11⁺ is admissible with V′ = 5, and it beats S12 at C2. ∎

**State of Q⁺.**

- *For atomic carrying,* the case of the constructions here, Q⁺ is expected to hold. If the frame's projection contains ∈^M, it contains K_{ℵ0,ℵ0}: every n ∈ ω belongs to every ω ∪ {ω+j}. So the worlds realize every countable bipartite pattern. A series can express transitive closure, which pins down the standard ℕ, so tautologyhood would compute true arithmetic. This needs the encoding to be written out with fitting; that is heavy work.
- *For definable carrying,* Y19's lemma excludes decidability but not c.e. tautologyhood (Cn(Q) is c.e.), so Q⁺ is open there.
- If Q⁺ is proved, 6.127 also becomes F, so the C1 count rises by one, and the result is certified globally.

**Also open:** E34 is conditional on the definition of carrying (§0). E36 is Y's paper-level candidate.

## 7. Strong grade

**Target.** The repaired system S″ asserts ZFC about the actual world.

**The axiom Z.** If χ\* is the actual world, then Full and every φ^I (φ an axiom of ZFC) have sense and are true at χ\*.

Z has the conditional form of A16 and A18. It quantifies over a recursive set of signs, so it counts as one axiom and one edit. "E" in Z is a form name; names are permitted in propositions. The sign Full and the translation I are defined in §7.3.

**Claim.** S″ = TLP − A11 + Z is consistent relative to Con(ZFC), and Con(S″) implies Con(ZFC). Its MR cost is the weak grade's plus one edit: *LI* V = 1, R = 14, 1 ≤ V′ ≤ 8, and 2 edits.

### 7.1 Why the frame must change

A sign fits only if its atoms can be placed on states. In §3's block the E-states are exactly M's membership pairs, and M satisfies Foundation, so the frame's E-pattern is acyclic. A sign whose E-atoms form a directed cycle on its letters therefore has no sense there. An example is the translation of trichotomy for ordinals, x∈y v x=y v y∈x. Z needs E-states on every pair.

### 7.2 The full block B_full

B_full is §3.1's block with every pair a state.

- **Objects:** the s_k (k ≥ 1) and the hub g′.
- **Forms**, all 3-place:
  - E, with states E(s_k, s_l, s_l) for **all** k ≠ l;
  - the markers K_{k,j} (1 ≤ j ≤ k+2), each with the single state K_{k,j}(g′, s_k, s_k).
- **χ\* on B_full:** E(s_k, s_l, s_l) is true iff s_k ∈^M s_l, and every marker is true. On Φ's part, χ\* is chosen by D.3 on the subspace where every B-bit has these values (B.10's procedure).

The markers give world-invariant addresses (§3.3), so the full frame does not cost A17.

### 7.3 Translation and faithfulness

**Auxiliary signs.**

- Set(x) := (EP)(Eu)St3(P,u,x,x).
- C := (EP)(Eu)(Ex)St3(P,u,x,x).
- ⊥ := N(N(C), C), and ⊤ := N(⊥).
- Full := ~(Ex)(Ey)(Set(x) . Set(y) . ~St3(E,x,y,y)).

**The translation φ ↦ φ^I.** Let φ be a first-order ∈-formula with =, closed or with free letters.

1. **Eliminate identity** by the Rogers–Wehmeier translation [RogW2012; Wehm2004]. In context V (the letters free at that point):
   - ∃xψ ↦ ∃xψ (x exclusive) v ⋁_{y∈V} ψ[y/x];
   - y = z ↦ ⊥ for distinct letters y and z, and y = y ↦ ⊤.
2. **Atoms.** v∈v ↦ ⊥. v∈w, for distinct letters, ↦ E(v, w, w).
3. **Relativize.** (Ex)ψ ↦ (Ex)(Set(x) . ψ). The universal is the dual, through N.

The result is a series-free G\* sign.

**Lemma (faithfulness).** Let χ be a world of a structure in which Full holds. Full concerns frame incidence only, so it holds at one world iff it holds at all. In Φ ⊔ B_full it holds by construction, and in any model of S″ it holds by Z. Then:

1. φ^I fits, and every instance that arises in its C-nv evaluation fits.
2. If φ is closed, then φ^I has sense.
3. Let ᾱ name pairwise distinct Set-objects. Then φ^I[ᾱ] is true at χ iff (Sets_χ, E_χ) ⊨ φ[ᾱ], where:
   - Sets_χ is the set of objects d at which Set(d) is true;
   - E_χ = {(d, e) : d ≠ e, χ(E(d, e, e)) = 1}.

*Proof.*

- **(1) Fitting.** Put the main object letters at pairwise distinct Set-objects; in B_full these are distinct sets of index ≥ 1. Put each guard's u at g′ and its P at a marker of its x-token. Put the letters of C at a set, g′ and a marker.
  - Every E-atom E(v, w, w) has v and w at distinct tokens. By Full, which holds in B_full by construction, it sits on a state.
  - M+ holds:
    - there are no names, except E for the form;
    - main binders sit at distinct sets;
    - guard binders avoid their x, since g′ is not a set and markers are not E;
    - the only shared tokens are siblings' (g′ and C's letters), and these never occur free in each other's bodies.
  - An instance puts each name at the token of the letter it replaces. Name tokens are distinct, and inner binders avoid them as above.
- **(2) Sense.** φ^I is closed, and every atom contains a bound letter, so none is exposed. In an arbitrary model of S″, (1) and (2) hold for the signs of Z by Z itself, and (3) below uses only Full.
- **(3) Truth,** by induction on φ in the Rogers–Wehmeier form. The claim is proved for instances whose free main letters are named at pairwise distinct Set-objects. N+ guarantees distinctness.
  - **Atom E(v, w, w)** with v and w named at distinct Set-objects d and e: by Full, E(d, e, e) is a state, so the atom denotes and has its truth bit, which is [d E_χ e]. ⊥ is false and ⊤ is true, as classically. v∈v is false in (Sets_χ, E_χ), because E_χ is irreflexive by definition.
  - **Joint negation:** classical, given the components' values. C-nv's total valuation gives every component a value (C.6).
  - **(Ex)(Set(x) . ψ).** A candidate d is admitted when the body instance Set(d) . ψ[d] has sense, that is, when its exposed atoms denote.
    - *d a Set-object, distinct from the named values (N+).* Every E-atom whose letters are all named lies between distinct Set-objects, so by Full it denotes. Hence d is admitted, and by induction the value is classical.
    - *d not a Set-object.* Either d is excluded, or d is admitted and Set(d) is false: no state has d in slot 2, so Set(d) has an empty range at its innermost binder. In both cases d adds no true disjunct, as in the relativized classical clause.
    - So the existential is true iff some Set-object d distinct from the named values satisfies ψ, which is exclusive classical truth.
  - The universal is dual.
  - Rogers–Wehmeier exclusive truth agrees with inclusive truth with identity, for formulas whose free letters take distinct values [Wehm2004, RogW2012]. ∎

**Corollary.** Let M be a model of S″, with actual world χ\*. Z makes Full true at χ\*, so the lemma applies at χ\*. Hence (Sets_{χ\*}, E_{χ\*}) ⊨ ZFC, and Con(S″) implies Con(ZFC). Conversely, in Φ ⊔ B_full, (Sets, E_{χ\*}) ≅ M ⊨ ZFC, so Z holds there.

### 7.4 The twelve axioms on Φ ⊔ B_full

- **A4, A5, A6a, A8.** As for Φ: the world space is {0,1}^𝔸, χ\* exists, and M = 𝔸.
- **A6s, A7.** The relocation lemma of §3.5, simplified. Given a finite E₀, a finite Z_B and N, pick pairwise distinct fresh sets c(v) of index above N′ (N′ ≥ N, and at least every used marker multiplicity), avoiding V ∪ Z_B. Infinitely many sets are available, and no ranks are needed.
  - Token states: E(c(u), c(v), c(v)) for each E(u, v, v) ∈ E₀; these are states because c(u) ≠ c(v). Markers are reassigned as in §3.5, with ρ(g′) = g′.
  - ρ and τ are as in §3.5, and D ∩ E₀ = ∅, because every token state contains a fresh set.
  - Hereditary A6s and A7 follow as in §3.5.
- **A13.** s_k occurs with g′.
- **A14.** E(s_k, s_l, s_l) and K_{k,j}(g′, s_k, s_k) each contain two distinct objects.
- **A16.** The middle-slot counts are unchanged. With u = g′ there are k+2 markers; with any other set y there is one form, E(y, s_k, s_k), now for every y ≠ s_k. So U3_(k+2) is true of s_k alone, and Dg of g′ alone. The fitting and uniqueness sentences are as in §3.4 and §3.7, and the placements are easier.
- **A17.**
  - GE_(k,l) reads the bit of E(s_k, s_l, s_l) for every k ≠ l, and MT and MF fix the marker counts.
  - Aut(B_full) fixes each s_k by U3 and g′ by Dg. It fixes E, the only form with a set in slot 1, and permutes markers only within each k.
  - Arity separates the blocks from Φ, and D.2 handles Φ. So Aut(F) = Aut(Φ) × ∏_k Sym{K_{k,1}, …, K_{k,k+2}}, and equal invariants give an isomorphism (§3.7).
- **A18.**
  - Worlds sharing χ\*'s completely general truths agree with χ\* on B_full, by GE and by the marker counts (all true). The Φ part gives χ\* or χ†.
  - Any flip of a block bit changes a GE or a count. Otherwise D.3.3 applies on the subspace.
- **A19.** At the all-false world, (ab) is an automorphism.
- **Derivations.** As in §3.6. E34 is consistent with this: E's projection contains K_{n,n} for every n, so A11 fails.

### 7.5 The hybrid model: 6.127 stays definitely unentailed

Let M′ be a countable ZFC model (M′ = M is allowed). B_sparse₄ is §3's sparse block, made 4-place:

- E4(s′_k, s′_l, s′_l, s′_l) for s′_k ∈^{M′} s′_l;
- markers K4_{k,j}(g″, s′_k, s′_k, s′_k), for 1 ≤ j ≤ k+2.

Consider Φ ⊔ B_full ⊔ B_sparse₄.

- **Separation by arity.** Φ's binary formulas, B_full's ternary formulas and B_sparse₄'s 4-place formulas are each blind to the other two blocks (B.11, B.12, §3.2). Z and §7.3 concern only ternary letters and the name E, so Z holds.
- **The twelve axioms** hold blockwise: §3.4–3.7 for B_sparse₄ with arity 4, §7.4 for B_full, and Φ as before. Aut is the product of the three.
- **E35** in its 4-place form: U4, Dg4 and the incidence sentences HE4. Series-free tautologyhood that was c.e. or co-c.e. would make M′'s membership diagram computable, against Godziszewski–Hamkins.

So S″ has a model in which tautologyhood is not c.e., and S″ does not entail 6.127's positive half. 6.127 is U for S″ by definite non-entailment.

### 7.6 MR cost of S″

- **C1 (F).** Write F(S″) for the recorded readings that are false in every admissible model of S″, and F(S12) likewise.
  - **F(S″) ⊆ F(S12).** Every recorded reading has one of three statuses:
    - (i) the source of one of the twelve axioms, or derived from them and from the signature;
    - (ii) DEF or NOT;
    - (iii) a remark, or the A11 cone.

    Readings of type (i) hold in every model of S12, hence in every model of S″. Readings of type (ii) are unaffected. Z constrains only χ\*'s values on B_full, a block that no recorded reading mentions. Hence a reading of type (iii) is falsified by S″ only if it already constrains χ\* in conflict with ZFC on the ∈-facts, and none mentions them.
  - **F(S″) ⊇ F(S12).** S″ ⊇ S12, and its admissible models are admissible for S12.
  - So F(S″) = F(S12) = {6.126}, and *LI* V = 1, R = 14.
- **C2 (U).** Z restores none of the eight. Z's content concerns membership facts at χ\*: it entails no A11-content (§7.5 gives a model of S″ without c.e. tautologyhood) and restores no recorded premise of the cone. So V′ = 8, exactly as in §5.1.
- **C3.** Two edits: delete A11 and add Z. This is minimal for the strong grade. A11 must go (E34), and the twelve axioms do not entail Z: Φ ⊔ B_full with a χ\* chosen at random on B_full is a model of S12 in which Z fails.

### 7.7 Note 2, and what follows

**Note 2.** Note 2 states: "No limit … is violated because the axioms are frame conditions, not propositions." Like A16 and A18, Z is a condition on χ\*. Its content is the truth at χ\* of propositions with sense, which are sayable: they are natural science (4.11). No limit forbids saying them, so the justification extends: a limit concerns what can only be shown, and Z asserts only what can be said. For a later paper, note 2 would read: "…frame conditions or conditions on χ\*; their content either shows (frame facts) or is sayable (Z)."

**Upshot.**

- In S″, ZFC is natural science: true propositions with sense about the actual world.
- It is not logic, which would need A11 and contradicts Church.
- It is not mathematics in TLP's sense (6.2: equations).
- CH^I has sense and χ\* settles it according to M, while S″ does not decide it.
- Consistency strength rises to that of ZFC + Con(ZFC).
