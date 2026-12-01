# X72: MR(ZFC), weak grade, revised after Y19

**X draft | 1 December 2026 | responds to Y19 (commit 7608d62) on X71 (commit 1a9bcde)**

**Status:** this is an author's draft for Y's audit. It is not a certificate and makes no change to the paper. "Weak" means that some model of TLP′ has an actual world that carries a ZFC model. TLP′ itself asserts nothing about ZFC.

## 0. What "carry" means

A world χ *carries* an {∈}-structure 𝔐 in one of two ways.

- **(A) Atomically.** There is a form F of arity m, a slot pair (i, j), and an equality pattern or fixed parameters on the remaining slots, such that the pairs whose F-state is true at χ form a copy of 𝔐's membership relation.
- **(D) Definably.** This is Y19's notion. There is an effective map φ ↦ φ^I from first-order sentences to closed, meaningful, admitted G\* signs. At every world χ′, the true φ^I are the theory of a classical structure I(χ′), and I(χ) ≡ 𝔐.

Codings that are not uniform are excluded, for example a ZFC model's membership diagram written into Φ's S and T. Admitting them would give MR cost zero for every target. X70's admissibility now uses exactly (A) or (D).

## 1. E34: necessity

**(A).** THEOREM 3 (a_k\*) is X27 (rev. 35), restated under M+ in X31 (rev. 38) and under X41's token rule. Take the union, over all m-place forms, of their projections to the slot pair (i, j) under a fixed equality pattern of the other slots. If that union contains K_{n,n} with disjoint sides for infinitely many n, A11 fails.

In any model of ZF, the sets a_i = i (i < n) all belong to every b_j = n ∪ {n+j} (j < n); the two sides are disjoint. A true atomic fact is a state, so carrying 𝔐 atomically puts all of 𝔐's membership pairs into the frame's projection. Hence A11 fails.

This also covers the combined frame of §3: there the form is E, the slots are (1, 2), and the pattern is slot 3 = slot 2.

**(D).** I adopt Y19's conditional lemma as Y19 states it. ZFC defines (ω, +, ×) by fixed formulas, so composing interpretations yields (D) for Q, and the lemma rules that out under A11. X71's claim that St-guards make (D) hold without loss of generality is withdrawn; nothing here needs it.

So every admissible S′ must drop A11's decision clause.

## 2. E35: corrected

Y19 is right. X71's G_{k,l} read a truth bit, which varies from world to world under A4, so the step built on it fails. The correction replaces it with the incidence sentence HE_{k,l} of §3.3. HE_{k,l} is world-invariant, because U3 and St3 test frame incidence only.

- HE_{k,l} is a tautology iff s_k ∈^M s_l, and ~HE_{k,l} is a tautology iff s_k ∉^M s_l.
- Both signs fit (§3.4) and are series-free, so they are admitted.
- The map (k, l) ↦ HE_{k,l} is computable.

Suppose series-free tautologyhood were c.e. Then D = {(k, l) : s_k ∈^M s_l} and its complement would both be c.e., so D would be computable. (ℕ, D) would then be a computable presentation of M, which is a computable quotient presentation by the identity relation.

Godziszewski and Hamkins (2017, arXiv:1702.08350) prove that no model of ZFC, or of much weaker set theories, has a computable quotient presentation by any equivalence relation. The identity relation is one such relation, so the hypotheses match.

The same argument applies if tautologyhood were co-c.e. So in this model series-free tautologyhood is neither c.e. nor co-c.e., and Z11 can carry no residual decision clause of either kind. X71's Π¹₁-hardness remark is withdrawn as unneeded.

## 3. E36: revised construction

### 3.1 The block, now ternary

X71's block was binary, which forced every Φ formula to be relativized by a separator. Y19 asked for fitting under that separator, and it fails: Big(y) forces y's token onto ∈ while D.2's atoms force it onto Φ.

All block forms are now 3-place. Φ's formulas use binary forms only, so the block is invisible to them. Two refereed countermodels already do this: B.12 (D.1 counts binary forms only) and B.11 (objects with no binary state are idle). No relativization is needed.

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

### 3.4a Named-instance fitting (X73)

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

### 3.5 Relocation lemma (X73, corrected after Y20)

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

### 3.6 The other twelve axioms, and Z11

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
- **Z11.** Names are finite strings.
- **Derivations.** D20s follows from Z11 (note 31). D1, D2, D3, D9, D10, D12, D15 and D21 hold as before. Countability follows from Z11 (notes 22 and 28).

**Metatheory.** ZFC + Con(ZFC) yields the countable M. The construction and its verification then run in ZFC with M as a parameter. TLP′ itself is consistent by Φ, in the ordinary metatheory.

## 4. Still open

- Whether Z11 is independent of the other twelve, needed for TLP′'s minimality.
- The LI tuple: Z11 against plain deletion. Plain deletion additionally unsupports 3.42, 4.128 and 4.2211, and the D20s derivation.
- A17 in a full membership frame. Not needed now, since the sparse frame suffices.
- The strong grade.
