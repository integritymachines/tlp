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

The same argument applies if tautologyhood were co-c.e. So in this model series-free tautologyhood is neither c.e. nor co-c.e., and TLP′ can carry no residual decision clause of either kind. X71's Π¹₁-hardness remark is withdrawn as unneeded.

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

### 3.7 A16–A18 end to end (X74)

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

## 5. MR cost under MR+ (X75; replaces X74's §5)

### 5.1 MR+ (the user's decision, 2 December 2026, at the level of criteria)

1. **The record is fixed.** MR never re-reads a proposition. Every recorded reading of Appendix E is kept, and is re-derived by proof where its old derivation used the changed axiom.
2. **A falsified reading counts as a violation.** A recorded reading that fails in every admissible model costs one violation (V) at its kind and level. MR never converts a violation into a restriction.

To compute with these clauses, X75 adds three operational clauses. They are put to Y and to the user.

- **1a. Content follows the derivation.** A recorded reading asserts what its recorded derivation establishes. If the derivation cites the changed axiom, the reading's content includes that axiom's contribution. If it does not, the reading cannot assert that contribution: a derivation without A11 cannot establish effectiveness. This settles ambiguous tag wording ("computed", "on inspection") without any ruling.
- **2a. One model.** Costs are evaluated in one admissible model M\*, chosen to minimize marks. A recorded reading true in M\* is kept at no cost: as THM if TLP′ re-derives it, otherwise as consistent with TLP′, which the spanning claim (note 2) permits. A reading false in M\* costs a violation.
- **2b. Definite or provisional.** A violation is *definite* if the reading fails in every admissible model, and *provisional* if it fails in M\* but its status in other admissible models is open. A better M\*, if one exists, removes the provisional ones.

### 5.2 Computation (M\* = Φ ⊔ B of §3; repair TLP′₀ = TLP − A11)

**Candidates.** 59 concordance entries were scanned mechanically. An entry is a candidate if its reading mentions A11, D20s, decidability, computation, recognition, inspection, countability or notation, or if it depends (←, closed under dependents) on such an entry. The list of candidates is in TLP_X75_candidates.txt; it is reproducible from Appendix E.

**No cost (50).** These entries fall into five groups:

- *Derived without A11, so by 1a they assert no effectiveness, and they hold:* 4.1211 and 6.113 ("computed from sign + ρ" means determined; ← 4.4, 4.0311 and ← 4.466); 6.122 and 6.1223 ("on inspection"); 5.13, 5.1311 and 5.132; 2.224, 3.05, 3.326, 3.33 (non-effective by record), 3.333, 4.026, 5.5541 and 6.2331.
- *A11 cited only for countability, which holds in M\*:*
  - the ℵ0 clause of 3.42;
  - J6 at 4.128, whose R mark is unchanged;
  - the countability clause of 5.557.

  Under TLP′₀ these clauses are kept as consistent rather than derived. Z11 would make them derivable, but under MR+ it changes no mark, so the tie with deletion stands and *LI+* picks TLP′₀ (X74).
- *Restriction reasons citing A11 alongside another sufficient reason:* 5.53 (strong exclusion also breaks 5.54), so its R mark is unchanged.
- *D20s and its locus:* 4.2211 stands, and D20s is re-derived from C.1, A7 and S3.
- *All remaining candidates:* their recorded readings hold in M\* by the axioms that remain, or they were caught only by keyword ("mechanics" at 6.341–6.362) or by depending on unaffected entries. These are 2.02331, 4.1272, 5.251, 5.252, 5.441, 5.453, 5.47, 5.47321, 5.526, 5.5301, 5.5303, 5.533, 5.534, 5.55, 5.553, 5.554, 5.556, 5.5571, 5.61, 6.123, 6.124, 6.13, 6.341, 6.342, 6.343, 6.3432, 6.35, 6.36, 6.3611 and 6.362.

**Definite violations (6).** Each reading includes A11's decision content, by its AX tag or its derivation (1a). E34 excludes that content in every admissible model.

| Entry | Kind, level | Reading's A11 content |
|---|---|---|
| 5.551 | 3, 3 | AX A11: tautologyhood is decidable |
| 6.125 | 3, 3 | ← A11: an effective description given in advance |
| 6.126 | 3, 3 | AX A11, V2: "berechnen" |
| 6.1251 | 3, 4 | ← 6.125 |
| 6.1261 | 3, 4 | ← 6.126 |
| 6.1262 | 3, 4 | ← A11: "presupposes decidability" |

**Provisional violations (3).** Each reading includes A11's positive half, that tautologies can be listed. It fails in M\*, where series-free tautologyhood is not c.e. (E35). Whether some other admissible model has c.e. tautologyhood is open; the obstacle is that A16's descriptions need not be enumerable computably.

| Entry | Kind, level | Reading's content |
|---|---|---|
| 6.127 | 3, 3 | AX A11, positive half |
| 6.1265 | 3, 4 | ← 6.127 |
| 6.1271 | 3, 4 | ← 6.127 |

### 5.3 Result

MR(ZFC, weak) = TLP − A11, with twelve axioms. Its minimality follows from Appendix B (X74).

The cost against TLP is V = 0 at kinds 1 and 2. At kind 3 (assertions):

- level 3: 3 definite and 1 provisional;
- level 4: 3 definite and 2 provisional.

R is unchanged at 14. All nine marks lie in the 6.12x cone of A11's sources, and no other proposition is touched. The marks follow from the fixed record, from the proofs (E34 and E35), and from the choice of M\*; no reading was adjudicated.

## 6. Still open

- Clauses 1a, 2a and 2b of MR+ (§5.1), for Y's audit and the user's acceptance.
- Whether some admissible model has c.e. tautologyhood: this would lift the three provisional violations.
- A17 in a full membership frame. Not needed: the sparse frame suffices.
- The strong grade.
