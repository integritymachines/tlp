import Mathlib

/-!
# TLP as an Axiomatic System — Single-File Lean 4 Formalization

Sections (appended sequentially into this file):
1. `TLP.Core`         : Frames, Pictures, Structures, Axioms A4–A19, Derivations D1–D21
2. `TLP.Syntax`       : G* syntax, H1 hole maps, confluent normalization, closure transport
3. `TLP.Semantics`    : M+ fitting, N+, C-nv, ordinal-ranked reference semantics, D10
4. `TLP.ModelPhi`     : Model Φ, Aut(Φ), D.1–D.2 (A17), D.4 (A16), D.5
5. `TLP.ActualWorld`  : Cantor-space Baire category construction for A5 & A18 (D.3)
6. `TLP.Compiler`     : Appendix C finite-record decider & Partrec proof for A11
7. `TLP.Independence` : Appendix B transfer, Lemmas G/G2, and 13 countermodels
-/

universe u

/-! ============================================================================
    SECTION 1: CORE AXIOMATICS AND DERIVATIONS (`TLP.Core`)
    ============================================================================ -/

namespace TLP

/-- Map over an `Option` using a proof that any payload satisfies `P`. -/
def mapOptionMem {α β : Type u} {P : α → Prop}
    (x : Option α) (hx : ∀ a, x = some a → P a) (f : {a // P a} → β) : Option β :=
  match x, hx with
  | none, _    => none
  | some a, hx => some (f ⟨a, hx a rfl⟩)

lemma mapOptionMem_eq_some {α β : Type u} {P : α → Prop}
    {x : Option α} {hx : ∀ a, x = some a → P a} {f : {a // P a} → β} {b : β} :
    mapOptionMem x hx f = some b ↔ ∃ (a : α) (h : x = some a), f ⟨a, hx a h⟩ = b := by
  cases x <;> simp [mapOptionMem]

lemma mapOptionMem_inj {α β : Type u} {P : α → Prop} {x y : Option α}
    {hx : ∀ a, x = some a → P a} {hy : ∀ a, y = some a → P a}
    {f : {a // P a} → β} (hf : Function.Injective f)
    (h : mapOptionMem x hx f = mapOptionMem y hy f) : x = y := by
  cases x <;> cases y <;> simp [mapOptionMem] at h ⊢
  exact congrArg Subtype.val (hf h)

lemma mapOptionMem_congr {α β : Type u} {P : α → Prop} {x y : Option α}
    {hx : ∀ a, x = some a → P a} {hy : ∀ a, y = some a → P a}
    {f : {a // P a} → β} (hxy : x = y) :
    mapOptionMem x hx f = mapOptionMem y hy f := by
  subst hxy; rfl

lemma option_map_eq_mapOptionMem {α β : Type u} {P : α → Prop}
    (x : Option α) (hx : ∀ a, x = some a → P a) (f : α → β) :
    x.map f = mapOptionMem x hx (fun a => f a.1) := by
  cases x <;> rfl

/-- A Tractarian frame F = (O, Forms, Slots, 𝔸, κ) under commitment S4. -/
structure Frame where
  Obj    : Type u
  Form   : Type u
  Slot   : Form → Type u
  State  : Type u
  formOf : State → Form
  /-- S4: partial slot map κ(a) : P_form ⇀ O. -/
  κ      : (a : State) → Slot (formOf a) → Option Obj

namespace Frame

def objsOf (F : Frame) (a : F.State) : Set F.Obj :=
  { o | ∃ p, F.κ a p = some o }

def tokObjs (F : Frame) (D : Finset F.State) : Set F.Obj :=
  { o | ∃ a ∈ D, o ∈ F.objsOf a }

def tokForms (F : Frame) (D : Finset F.State) : Set F.Form :=
  { f | ∃ a ∈ D, F.formOf a = f }

lemma mem_tokForms {F : Frame} {D : Finset F.State} {a : F.State} (ha : a ∈ D) :
    F.formOf a ∈ F.tokForms D :=
  ⟨a, ha, rfl⟩

abbrev World (F : Frame) := F.State → Bool

structure FinSituation (F : Frame) where
  dom      : Finset F.State
  nonempty : dom.Nonempty
  val      : dom → Bool

def HasSlotMap (F : Frame) (a : F.State) (f : F.Form)
    (k : F.Slot f → Option F.Obj) : Prop :=
  ∃ h : F.formOf a = f, ∀ p, F.κ a p = k (h ▸ p)

def SameSlotMap (F : Frame) (a b : F.State) : Prop :=
  ∃ h : F.formOf a = F.formOf b, ∀ p, F.κ a p = F.κ b (h ▸ p)

lemma hasSlotMap_eq {F : Frame} {a : F.State} {f₁ f₂ : F.Form}
    {k₁ : F.Slot f₁ → Option F.Obj} {k₂ : F.Slot f₂ → Option F.Obj}
    (h₁ : F.HasSlotMap a f₁ k₁) (h₂ : F.HasSlotMap a f₂ k₂) :
    ∃ hf : f₁ = f₂, ∀ q, k₁ q = k₂ (hf ▸ q) := by
  rcases h₁ with ⟨rfl, hk₁⟩
  rcases h₂ with ⟨h₂, hk₂⟩
  exact ⟨h₂, fun q => (hk₁ q).symm.trans (hk₂ q)⟩

lemma sameSlotMap_hasSlotMap {F : Frame} {a b : F.State} {f : F.Form}
    {k : F.Slot f → Option F.Obj}
    (hab : F.SameSlotMap a b) (ha : F.HasSlotMap a f k) :
    F.HasSlotMap b f k := by
  rcases hab with ⟨hForm, hκ⟩
  rcases ha with ⟨hf, hka⟩
  refine ⟨hForm.symm.trans hf, fun q => ?_⟩
  have h1 := hκ (hForm.symm ▸ q)
  have h2 := hka (hForm.symm ▸ q)
  have h3 : hForm ▸ (hForm.symm ▸ q) = q := by cases hForm; rfl
  have h4 : hf ▸ (hForm.symm ▸ q) = (hForm.symm.trans hf) ▸ q := by cases hForm; rfl
  rw [h3] at h1
  rw [← h1, h2, h4]

/-- Frame automorphisms Aut(F) preserving formOf and κ. -/
structure Aut (F : Frame) where
  permObj   : Equiv.Perm F.Obj
  permForm  : Equiv.Perm F.Form
  permSlot  : (f : F.Form) → F.Slot f ≃ F.Slot (permForm f)
  permState : Equiv.Perm F.State
  map_κ     : ∀ a : F.State,
    F.HasSlotMap (permState a) (permForm (F.formOf a))
      (fun q => (F.κ a ((permSlot (F.formOf a)).symm q)).map permObj)

def actWorld {F : Frame} (g : F.Aut) (χ : F.World) : F.World :=
  fun a => χ (g.permState.symm a)

def WorldIso {F : Frame} (χ χ' : F.World) : Prop :=
  ∃ g : F.Aut, actWorld g χ = χ'

def FixedByWorldAut {F : Frame} (χ : F.World) (o : F.Obj) : Prop :=
  ∀ g : F.Aut, actWorld g χ = χ → g.permObj o = o

/-- Subframe embedding M ↪ F (used for A6a: M ⊆ 𝔸). -/
structure Emb (M F : Frame) where
  mapObj   : M.Obj ↪ F.Obj
  mapForm  : M.Form ↪ F.Form
  mapSlot  : (f : M.Form) → M.Slot f ≃ F.Slot (mapForm f)
  mapState : M.State ↪ F.State
  map_κ    : ∀ d : M.State,
    F.HasSlotMap (mapState d) (mapForm (M.formOf d))
      (fun q => (M.κ d ((mapSlot (M.formOf d)).symm q)).map mapObj)

private lemma emb_sameSlotMap_aux {M F : Frame} (emb : Emb M F)
    {f₁ f₂ : M.Form} (hf : f₁ = f₂) (q : F.Slot (emb.mapForm f₁)) :
    (emb.mapSlot f₂).symm ((congrArg emb.mapForm hf) ▸ q) =
      hf ▸ ((emb.mapSlot f₁).symm q) := by
  subst hf; rfl

lemma Emb.preserves_sameSlotMap {M F : Frame} (emb : Emb M F)
    {d₁ d₂ : M.State} (h : M.SameSlotMap d₁ d₂) :
    F.SameSlotMap (emb.mapState d₁) (emb.mapState d₂) := by
  rcases h with ⟨hForm, hκ⟩
  rcases emb.map_κ d₁ with ⟨h₁, hk₁⟩
  rcases emb.map_κ d₂ with ⟨h₂, hk₂⟩
  have hF : F.formOf (emb.mapState d₁) = F.formOf (emb.mapState d₂) :=
    h₁.trans ((congrArg emb.mapForm hForm).trans h₂.symm)
  refine ⟨hF, fun p => ?_⟩
  rw [hk₁ p, hk₂ (hF ▸ p)]
  have hArg : h₂ ▸ (hF ▸ p) = (congrArg emb.mapForm hForm) ▸ (h₁ ▸ p) := by
    have : ∀ {x y z w : F.Form} (hx : x = y) (hy : y = z) (hz : w = z) (u : F.Slot x),
        hz ▸ ((hx.trans (hy.trans hz.symm)) ▸ u) = hy ▸ (hx ▸ u) := by
      intro _ _ _ _ hx hy hz u; subst hx; subst hy; subst hz; rfl
    exact this h₁ (congrArg emb.mapForm hForm) h₂ p
  rw [hArg, emb_sameSlotMap_aux emb hForm (h₁ ▸ p),
      hκ ((emb.mapSlot (M.formOf d₁)).symm (h₁ ▸ p))]

/-- Same logical multiplicity across two frames (4.04). -/
def SameMultiplicityAcross (F₁ F₂ : Frame) (a : F₁.State) (b : F₂.State) : Prop :=
  ∃ (eS : F₁.Slot (F₁.formOf a) ≃ F₂.Slot (F₂.formOf b))
    (eO : F₁.objsOf a ≃ F₂.objsOf b),
    ∀ p, F₂.κ b (eS p) =
      mapOptionMem (F₁.κ a p) (fun o ho => ⟨p, ho⟩) (fun x => (eO x).1)

abbrev SameMultiplicity (F : Frame) (a b : F.State) : Prop :=
  SameMultiplicityAcross F F a b

lemma SameMultiplicityAcross.refl {F : Frame} (a : F.State) :
    SameMultiplicity F a a :=
  ⟨Equiv.refl _, Equiv.refl _, fun p => by cases h : F.κ a p <;> rfl⟩

lemma SameMultiplicityAcross.symm {F₁ F₂ : Frame} {a : F₁.State} {b : F₂.State}
    (h : SameMultiplicityAcross F₁ F₂ a b) :
    SameMultiplicityAcross F₂ F₁ b a := by
  rcases h with ⟨eS, eO, hk⟩
  refine ⟨eS.symm, eO.symm, fun q => ?_⟩
  have hp := hk (eS.symm q)
  rw [eS.apply_symm_apply] at hp
  cases ha : F₁.κ a (eS.symm q) with
  | none =>
      rw [ha] at hp; simp [mapOptionMem] at hp; simp [hp, mapOptionMem]
  | some o =>
      rw [ha] at hp; simp [mapOptionMem] at hp
      have : mapOptionMem (F₂.κ b q) (fun o' ho' => ⟨q, ho'⟩) (fun x => (eO.symm x).1)
           = some (eO.symm (eO ⟨o, eS.symm q, ha⟩)).1 := by
        generalize_proofs; rw [hp]; rfl
      simpa using this.symm

lemma SameMultiplicityAcross.trans {F₁ F₂ F₃ : Frame}
    {a : F₁.State} {b : F₂.State} {c : F₃.State}
    (h₁ : SameMultiplicityAcross F₁ F₂ a b)
    (h₂ : SameMultiplicityAcross F₂ F₃ b c) :
    SameMultiplicityAcross F₁ F₃ a c := by
  rcases h₁ with ⟨eS₁, eO₁, hk₁⟩
  rcases h₂ with ⟨eS₂, eO₂, hk₂⟩
  refine ⟨eS₁.trans eS₂, eO₁.trans eO₂, fun p => ?_⟩
  change F₃.κ c (eS₂ (eS₁ p)) = _
  rw [hk₂ (eS₁ p)]
  have hb := hk₁ p
  cases ha : F₁.κ a p with
  | none =>
      rw [ha] at hb; simp [mapOptionMem] at hb ⊢; rw [hb]; rfl
  | some o =>
      rw [ha] at hb; simp [mapOptionMem] at hb ⊢; generalize_proofs; rw [hb]; rfl

lemma sameMultiplicityAcross_of_inj {F₁ F₂ : Frame} {a : F₁.State} {b : F₂.State}
    (eS : F₁.Slot (F₁.formOf a) ≃ F₂.Slot (F₂.formOf b))
    (φ : F₁.objsOf a → F₂.Obj) (hφ : Function.Injective φ)
    (hκ : ∀ p, F₂.κ b (eS p) = mapOptionMem (F₁.κ a p) (fun o ho => ⟨p, ho⟩) φ) :
    SameMultiplicityAcross F₁ F₂ a b := by
  let g : F₁.objsOf a → F₂.objsOf b := fun x =>
    ⟨φ x, by
      rcases x.2 with ⟨p, hp⟩
      refine ⟨eS p, ?_⟩
      rw [hκ p]; generalize_proofs; rw [hp]; rfl⟩
  have hg_inj : Function.Injective g := fun x y hxy => hφ (congrArg Subtype.val hxy)
  have hg_surj : Function.Surjective g := by
    intro y
    rcases y.2 with ⟨q, hq⟩
    have hp := hκ (eS.symm q)
    rw [eS.apply_symm_apply, hq] at hp
    rcases mapOptionMem_eq_some.mp hp.symm with ⟨o, ho, hφo⟩
    exact ⟨⟨o, eS.symm q, ho⟩, Subtype.ext hφo⟩
  exact ⟨eS, Equiv.ofBijective g ⟨hg_inj, hg_surj⟩, hκ⟩

lemma sameMultiplicity_of_hasSlotMap {M F : Frame}
    {d : M.State} {a : F.State} {f : F.Form}
    (eS : M.Slot (M.formOf d) ≃ F.Slot f)
    (φ : M.objsOf d → F.Obj) (hφ : Function.Injective φ)
    (h : F.HasSlotMap a f (fun q =>
      mapOptionMem (M.κ d (eS.symm q)) (fun o ho => ⟨eS.symm q, ho⟩) φ)) :
    SameMultiplicityAcross M F d a := by
  rcases h with ⟨hForm, hκ⟩
  subst hForm
  refine sameMultiplicityAcross_of_inj eS φ hφ (fun p => ?_)
  rw [hκ (eS p)]
  exact mapOptionMem_congr (by rw [eS.symm_apply_apply])

lemma Emb.sameMultiplicity {M F : Frame} (emb : Emb M F) (d : M.State) :
    SameMultiplicityAcross M F d (emb.mapState d) := by
  refine sameMultiplicity_of_hasSlotMap (emb.mapSlot (M.formOf d))
    (fun x => emb.mapObj x.1)
    (fun x y hxy => Subtype.ext (emb.mapObj.injective hxy)) ?_
  rcases emb.map_κ d with ⟨hForm, hκ⟩
  refine ⟨hForm, fun p => ?_⟩
  rw [hκ p]
  exact option_map_eq_mapOptionMem _ _ emb.mapObj

def projSlotMap {M F : Frame} (D : Finset M.State)
    (ρ : M.tokObjs D → F.Obj)
    (τForm : M.tokForms D ↪ F.Form)
    (τSlot : (f : M.tokForms D) → M.Slot f.1 ≃ F.Slot (τForm f))
    (d : D) :
    F.Slot (τForm ⟨M.formOf d.1, M.mem_tokForms d.2⟩) → Option F.Obj :=
  fun q =>
    let f : M.tokForms D := ⟨M.formOf d.1, M.mem_tokForms d.2⟩
    let p := (τSlot f).symm q
    mapOptionMem (M.κ d.1 p) (fun o ho => ⟨d.1, d.2, p, ho⟩) ρ

end Frame

/-- A picture P = (D, ρ, τ) from medium M into frame F under commitment S3. -/
structure Picture (M F : Frame) where
  D        : Finset M.State
  nonempty : D.Nonempty
  ρ        : M.tokObjs D → F.Obj
  ρ_inj    : Function.Injective ρ
  τForm    : M.tokForms D ↪ F.Form
  τSlot    : (f : M.tokForms D) → M.Slot f.1 ≃ F.Slot (τForm f)
  r        : D → F.State
  r_compat : ∀ d : D,
    F.HasSlotMap (r d) (τForm ⟨M.formOf d.1, M.mem_tokForms d.2⟩)
      (Frame.projSlotMap D ρ τForm τSlot d)
  r_unique : ∀ (d : D) (a : F.State),
    F.HasSlotMap a (τForm ⟨M.formOf d.1, M.mem_tokForms d.2⟩)
      (Frame.projSlotMap D ρ τForm τSlot d) →
    a = r d

namespace Picture

def hasSenseAt {M F : Frame} (P : Picture M F) (μχ : M.World)
    (s : F.FinSituation) : Prop :=
  open Classical in
  s.dom = P.D.attach.image P.r ∧
  ∀ (d : P.D) (h : P.r d ∈ s.dom), s.val ⟨P.r d, h⟩ = μχ d.1

lemma sameMultiplicity {M F : Frame} (P : Picture M F) (d : P.D) :
    Frame.SameMultiplicityAcross M F d.1 (P.r d) := by
  let f : M.tokForms P.D := ⟨M.formOf d.1, M.mem_tokForms d.2⟩
  refine Frame.sameMultiplicity_of_hasSlotMap (P.τSlot f)
    (fun x => P.ρ ⟨x.1, d.1, d.2, x.2⟩)
    (fun x y hxy => Subtype.ext (congrArg Subtype.val (P.ρ_inj hxy))) ?_
  rcases P.r_compat d with ⟨hForm, hκ⟩
  refine ⟨hForm, fun p => ?_⟩
  rw [hκ p]
  dsimp [Frame.projSlotMap]
  cases h : M.κ d.1 ((P.τSlot f).symm (hForm ▸ p)) <;> rfl

end Picture

/-- Abstract language interface (instantiated by G* in Section 3). -/
structure LangInterface (F : Frame) (Λ : Set F.World) where
  Sign            : Type u
  DefData         : Type u
  [encSign        : Primcodable Sign]
  [encDef         : Primcodable DefData]
  Admitted        : DefData → Sign → Prop
  HasSense        : DefData → Sign → Prop
  NameFree        : Sign → Prop
  UnaryFormula    : Type u
  NameFreeUnary   : UnaryFormula → Prop
  eval            : DefData → Sign → F.World → Bool
  evalUnary       : UnaryFormula → F.Obj → F.World → Bool
  senseUnary      : UnaryFormula → F.Obj → Prop
  uniqHasSense    : UnaryFormula → Prop
  wellFoundedDefs : Prop

/-- A TLP structure S = (F, Λ, χ*, M, μ, Π, 𝒩). -/
structure TLPStructure where
  F      : Frame
  Λ      : Set F.World
  actual : Option { χ // χ ∈ Λ }
  M      : Frame
  μ      : Λ → M.World
  Π      : Set (Picture M F)
  lang   : LangInterface F Λ

/-- The 13 independent axioms of TLP. -/
structure IsTLPModel (S : TLPStructure) : Prop where
  A4  : S.Λ = Set.univ
  A5  : S.actual.isSome
  A6a : ∃ emb : Frame.Emb S.M S.F,
          ∀ (χ : S.Λ) (m : S.M.State), S.μ χ m = χ.1 (emb.mapState m)
  A6s : ∀ emb : Frame.Emb S.M S.F,
          (∀ (χ : S.Λ) (m : S.M.State), S.μ χ m = χ.1 (emb.mapState m)) →
          ∀ P ∈ S.Π, ∀ D' : Finset S.M.State,
            D'.Nonempty → (hSub : D' ⊆ P.D) →
            open Classical in
            D'.attach.image (fun d => P.r ⟨d.1, hSub d.2⟩) ≠ D'.image emb.mapState
  A7  : ∀ s : S.F.FinSituation, ∃ P ∈ S.Π, ∃ χ : S.Λ, P.hasSenseAt (S.μ χ) s
  A8  : S.lang.wellFoundedDefs
  A11 : letI := S.lang.encSign
        letI := S.lang.encDef
        ∃ f : S.lang.DefData × S.lang.Sign →. Bool,
          Partrec f ∧
          ∀ Δ e, S.lang.Admitted Δ e → S.lang.HasSense Δ e →
            ∃ b, b ∈ f (Δ, e) ∧
              (b = true ↔ ∀ χ ∈ S.Λ, S.lang.eval Δ e χ = true)
  A11_finTokenSlots : ∀ P ∈ S.Π, ∀ d ∈ P.D, Finite (S.M.Slot (S.M.formOf d))
  A13 : ∀ o : S.F.Obj, ∃ a : S.F.State, ∃ o' : S.F.Obj,
          o' ≠ o ∧ o ∈ S.F.objsOf a ∧ o' ∈ S.F.objsOf a
  A14 : ∀ a : S.F.State, ∃ o₁ o₂ : S.F.Obj,
          o₁ ≠ o₂ ∧ o₁ ∈ S.F.objsOf a ∧ o₂ ∈ S.F.objsOf a
  A16 : ∀ χstar, S.actual = some χstar →
          ∀ o : S.F.Obj, ∃ φ, S.lang.NameFreeUnary φ ∧
            S.lang.uniqHasSense φ ∧
            (∀ o', S.lang.senseUnary φ o' ∧
              S.lang.evalUnary φ o' χstar.1 = true ↔ o' = o)
  A17 : ∀ χ₁ ∈ S.Λ, ∀ χ₂ ∈ S.Λ,
          (∀ Δ e, S.lang.NameFree e → S.lang.HasSense Δ e →
            S.lang.eval Δ e χ₁ = S.lang.eval Δ e χ₂) →
          Frame.WorldIso χ₁ χ₂
  A18 : ∀ χstar, S.actual = some χstar →
          ∀ Δ p, S.lang.HasSense Δ p →
          ∀ χ ∈ S.Λ,
            S.lang.eval Δ p χ ≠ S.lang.eval Δ p χstar.1 →
            (∀ χ' ∈ S.Λ,
              {a | χ' a ≠ χstar.1 a} ⊂ {a | χ a ≠ χstar.1 a} →
              S.lang.eval Δ p χ' = S.lang.eval Δ p χstar.1) →
            ∃ Δ' g, S.lang.NameFree g ∧ S.lang.HasSense Δ' g ∧
              S.lang.eval Δ' g χ ≠ S.lang.eval Δ' g χstar.1
  A19 : ∃ χ ∈ S.Λ, ∃ o₁ o₂ : S.F.Obj, o₁ ≠ o₂ ∧
          ∀ Ψ, S.lang.NameFreeUnary Ψ →
            S.lang.senseUnary Ψ o₁ = S.lang.senseUnary Ψ o₂ ∧
            S.lang.evalUnary Ψ o₁ χ = S.lang.evalUnary Ψ o₂ χ

namespace CoreDerivations

open Classical

private def singletonSit {F : Frame} (a : F.State) : F.FinSituation :=
  ⟨{a}, Finset.singleton_nonempty a, fun _ => true⟩

/-- D1: O is nonempty. ← A19 -/
theorem D1 {S : TLPStructure} (h : IsTLPModel S) : Nonempty S.F.Obj := by
  rcases h.A19 with ⟨_, _, o₁, _, _, _⟩
  exact ⟨o₁⟩

/-- D2: Distinct states of affairs have distinct slot maps. ← A7, S3 -/
theorem D2 {S : TLPStructure} (h : IsTLPModel S) {a b : S.F.State}
    (hSame : S.F.SameSlotMap a b) : a = b := by
  rcases h.A7 (singletonSit a) with ⟨P, _, χ, hDom, _⟩
  have ha : a ∈ P.D.attach.image P.r := by
    rw [← hDom]; exact Finset.mem_singleton_self a
  rcases Finset.mem_image.mp ha with ⟨d, _, hrd⟩
  have hCompatA : S.F.HasSlotMap a _ (Frame.projSlotMap P.D P.ρ P.τForm P.τSlot d) := by
    rw [← hrd]; exact P.r_compat d
  have hEq := P.r_unique d b (Frame.sameSlotMap_hasSlotMap hSame hCompatA)
  exact hrd.symm.trans hEq.symm

/-- D3: Every object occurs in some state of affairs. ← A13 -/
theorem D3 {S : TLPStructure} (h : IsTLPModel S) (o : S.F.Obj) :
    ∃ a : S.F.State, o ∈ S.F.objsOf a := by
  rcases h.A13 o with ⟨a, _, _, ho, _⟩
  exact ⟨a, ho⟩

def HasName (S : TLPStructure) (o : S.F.Obj) : Prop :=
  ∃ P ∈ S.Π, ∃ m : S.M.tokObjs P.D, P.ρ m = o

/-- D9: Every object has a name. ← D3, A7 -/
theorem D9 {S : TLPStructure} (h : IsTLPModel S) (o : S.F.Obj) :
    HasName S o := by
  rcases D3 h o with ⟨a, p, hp⟩
  rcases h.A7 (singletonSit a) with ⟨P, hP, χ, hDom, _⟩
  have ha : a ∈ P.D.attach.image P.r := by
    rw [← hDom]; exact Finset.mem_singleton_self a
  rcases Finset.mem_image.mp ha with ⟨d, _, hrd⟩
  rcases P.r_compat d with ⟨hForm, hκ⟩
  rw [hrd] at hForm hκ
  have hEq := hκ p
  rw [hp] at hEq
  dsimp [Frame.projSlotMap] at hEq
  rcases mapOptionMem_eq_some.mp hEq.symm with ⟨m, hm, hρm⟩
  exact ⟨P, hP, ⟨m, d.1, d.2, _, hm⟩, hρm⟩

/-- D12: Worlds sharing χ*'s completely general truths are isomorphic to χ*. ← A17 -/
theorem D12 {S : TLPStructure} (h : IsTLPModel S)
    {χstar : {χ // χ ∈ S.Λ}} (_hAct : S.actual = some χstar)
    {χ : S.F.World} (hχ : χ ∈ S.Λ)
    (hCGT : ∀ Δ e, S.lang.NameFree e → S.lang.HasSense Δ e →
      S.lang.eval Δ e χ = S.lang.eval Δ e χstar.1) :
    Frame.WorldIso χ χstar.1 :=
  h.A17 χ hχ χstar.1 χstar.2 hCGT

/-- D15: Every object fixed by Aut(F, χ*) is singled out by one description. ← A16 -/
theorem D15 {S : TLPStructure} (h : IsTLPModel S)
    {χstar : {χ // χ ∈ S.Λ}} (hAct : S.actual = some χstar)
    (o : S.F.Obj) (_hFix : Frame.FixedByWorldAut χstar.1 o) :
    ∃ φ, S.lang.NameFreeUnary φ ∧ S.lang.uniqHasSense φ ∧
      (∀ o', S.lang.senseUnary φ o' ∧
        S.lang.evalUnary φ o' χstar.1 = true ↔ o' = o) :=
  h.A16 χstar hAct o

/-- D20s: Every state of affairs is finite. ← A11, A7, S3 -/
theorem D20s {S : TLPStructure} (h : IsTLPModel S) (a : S.F.State) :
    Finite (S.F.Slot (S.F.formOf a)) := by
  rcases h.A7 (singletonSit a) with ⟨P, hP, χ, hDom, _⟩
  have ha : a ∈ P.D.attach.image P.r := by
    rw [← hDom]; exact Finset.mem_singleton_self a
  rcases Finset.mem_image.mp ha with ⟨d, _, hrd⟩
  rcases P.sameMultiplicity d with ⟨eS, _, _⟩
  rw [hrd] at eS
  exact (Equiv.finite_iff eS).mp (h.A11_finTokenSlots P hP d.1 d.2)

private lemma slot_transport_eq {M F : Frame} {D : Finset M.State}
    (τForm : M.tokForms D ↪ F.Form)
    (τSlot : (f : M.tokForms D) → M.Slot f.1 ≃ F.Slot (τForm f))
    {f₁ f₂ : M.tokForms D} (hf' : f₁ = f₂) (hf : τForm f₁ = τForm f₂)
    (s : M.Slot f₁.1) :
    (τSlot f₂).symm (hf ▸ (τSlot f₁ s)) = (congrArg Subtype.val hf') ▸ s := by
  subst hf'; simp

lemma Picture.r_injective_of_D2 {S : TLPStructure} (h : IsTLPModel S)
    (emb : Frame.Emb S.M S.F) (P : Picture S.M S.F) :
    Function.Injective P.r := by
  intro d₁ d₂ hr
  have hc₁ := P.r_compat d₁
  have hc₂ := P.r_compat d₂
  rw [← hr] at hc₂
  rcases Frame.hasSlotMap_eq hc₁ hc₂ with ⟨hf, hq⟩
  let f₁ : S.M.tokForms P.D := ⟨S.M.formOf d₁.1, S.M.mem_tokForms d₁.2⟩
  let f₂ : S.M.tokForms P.D := ⟨S.M.formOf d₂.1, S.M.mem_tokForms d₂.2⟩
  have hf' : f₁ = f₂ := P.τForm.injective hf
  have hForm : S.M.formOf d₁.1 = S.M.formOf d₂.1 := congrArg Subtype.val hf'
  have hSameM : S.M.SameSlotMap d₁.1 d₂.1 := by
    refine ⟨hForm, fun s => ?_⟩
    have hstep := hq (P.τSlot f₁ s)
    dsimp [Frame.projSlotMap] at hstep
    rw [Equiv.symm_apply_apply, slot_transport_eq P.τForm P.τSlot hf' hf s] at hstep
    exact mapOptionMem_inj P.ρ_inj hstep
  exact Subtype.ext (emb.mapState.injective (D2 h (emb.preserves_sameSlotMap hSameM)))

/-- D21: Every nonempty multiplicity class of 𝔸 is infinite. ← A7, A6s, A6a, S3, D2 -/
theorem D21 {S : TLPStructure} (h : IsTLPModel S) (a₀ : S.F.State) :
    { a : S.F.State | S.F.SameMultiplicity a₀ a }.Infinite := by
  intro hFin
  let K : Finset S.F.State := hFin.toFinset
  have hKne : K.Nonempty := ⟨a₀, hFin.mem_toFinset.mpr (Frame.SameMultiplicityAcross.refl a₀)⟩
  rcases h.A7 ⟨K, hKne, fun _ => true⟩ with ⟨P, hP, χ, hDom, _⟩
  rcases h.A6a with ⟨emb, hμ⟩
  have hrInj := Picture.r_injective_of_D2 h emb P
  have hSub : P.D.image emb.mapState ⊆ K := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    have hrdMem : P.r ⟨d, hd⟩ ∈ K := by
      rw [hDom]; exact Finset.mem_image_of_mem P.r (Finset.mem_attach P.D ⟨d, hd⟩)
    have h₁ := hFin.mem_toFinset.mp hrdMem
    have h₂ := P.sameMultiplicity ⟨d, hd⟩
    have h₃ := emb.sameMultiplicity d
    exact hFin.mem_toFinset.mpr (h₁.trans (h₂.symm.trans h₃))
  have hCard : K.card ≤ (P.D.image emb.mapState).card := by
    have hKcard : K.card = P.D.card := by
      calc K.card
          = (P.D.attach.image P.r).card := congrArg Finset.card hDom
        _ = P.D.attach.card             := Finset.card_image_of_injective _ hrInj
        _ = P.D.card                    := Finset.card_attach
    rw [hKcard, Finset.card_image_of_injective _ emb.mapState.injective]
  have hEq := Finset.eq_of_subset_of_card_le hSub hCard
  exact h.A6s emb hμ P hP P.D P.nonempty Subset.rfl (hDom.symm.trans hEq.symm)

end CoreDerivations

/-! ============================================================================
    SECTION 2: G* SYNTAX, CONFLUENT NORMALIZATION & CLOSURE TRANSPORT
    ============================================================================ -/

namespace Syntax

/-! ### 2.1 Abstract Finite Fixed-Point Confluence (Appendix C.1 Normal-Form Lemma) -/

section FiniteLfp

variable {α : Type*} [DecidableEq α]

/-- Iterate `Φ̂` up to `|U|` times from `∅` to compute `D* = ⋃_k Φ̂^k(∅)`. -/
def finLfp (U : Finset α) (Φ : Finset α → Finset α) : Finset α :=
  Φ^[U.card] ∅

lemma iter_subset_iter_succ (Φ : Finset α → Finset α)
    (hInfl : ∀ D, D ⊆ Φ D) (n : Nat) :
    Φ^[n] ∅ ⊆ Φ^[n + 1] ∅ := by
  rw [Function.iterate_succ_apply']
  exact hInfl _

lemma iter_subset_univ (U : Finset α) (Φ : Finset α → Finset α)
    (hBound : ∀ D, D ⊆ U → Φ D ⊆ U) (n : Nat) :
    Φ^[n] ∅ ⊆ U := by
  induction n with
  | zero => exact Finset.empty_subset U
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hBound _ ih

lemma iter_stable_of_eq (Φ : Finset α → Finset α) {m : Nat}
    (heq : Φ^[m + 1] ∅ = Φ^[m] ∅) (k : Nat) :
    Φ^[m + k] ∅ = Φ^[m] ∅ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply']
      exact heq

/-- Within `|U|` steps, any inflationary operator bounded by `U` reaches a fixed point. -/
lemma exists_fixed_le_card (U : Finset α) (Φ : Finset α → Finset α)
    (hInfl : ∀ D, D ⊆ Φ D) (hBound : ∀ D, D ⊆ U → Φ D ⊆ U) :
    ∃ m ≤ U.card, Φ^[m + 1] ∅ = Φ^[m] ∅ := by
  by_contra hNo
  push_neg at hNo
  have hGrow : ∀ m ≤ U.card + 1, m ≤ (Φ^[m] ∅).card := by
    intro m hm
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
        have hmLe : m ≤ U.card := Nat.le_of_succ_le_succ hm
        have hSub := iter_subset_iter_succ Φ hInfl m
        have hNe : Φ^[m] ∅ ≠ Φ^[m + 1] ∅ := (hNo m hmLe).symm
        have hLt : (Φ^[m] ∅).card < (Φ^[m + 1] ∅).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSub, hNe⟩)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_succ_of_le hmLe)) hLt)
  have h1 := hGrow (U.card + 1) (le_refl _)
  have h2 := Finset.card_le_card (iter_subset_univ U Φ hBound (U.card + 1))
  omega

theorem finLfp_fixed (U : Finset α) (Φ : Finset α → Finset α)
    (hInfl : ∀ D, D ⊆ Φ D) (hBound : ∀ D, D ⊆ U → Φ D ⊆ U) :
    Φ (finLfp U Φ) = finLfp U Φ := by
  rcases exists_fixed_le_card U Φ hInfl hBound with ⟨m, hm, heq⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  unfold finLfp
  have h1 : Φ^[U.card] ∅ = Φ^[m] ∅ := by rw [hk]; exact iter_stable_of_eq Φ heq k
  have h2 : Φ^[U.card + 1] ∅ = Φ^[m] ∅ := by
    rw [hk, Nat.add_assoc]; exact iter_stable_of_eq Φ heq (k + 1)
  rw [← Function.iterate_succ_apply', h2, h1]

theorem finLfp_subset_of_prefixpoint (U : Finset α) (Φ : Finset α → Finset α)
    (hMono : Monotone Φ) {T : Finset α} (hT : Φ T ⊆ T) :
    finLfp U Φ ⊆ T := by
  suffices ∀ n, Φ^[n] ∅ ⊆ T from this U.card
  intro n
  induction n with
  | zero => exact Finset.empty_subset T
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hMono ih).trans hT

/-- Confluence (Appendix C.1): every valid normalization run `D₀ = ∅, D₁, …, D_k`
    that deletes only dead units (`D_{i+1} ⊆ Φ̂(D_i)`) and halts at a fixed point
    (`Φ̂(D_k) = D_k`) yields the unique deleted set `D* = finLfp U Φ̂`. -/
theorem normalization_confluent (U : Finset α) (Φ : Finset α → Finset α)
    (hInfl : ∀ D, D ⊆ Φ D) (hMono : Monotone Φ) (hBound : ∀ D, D ⊆ U → Φ D ⊆ U)
    (run : Nat → Finset α) (k : Nat)
    (hStart : run 0 = ∅)
    (hStep  : ∀ i < k, run (i + 1) ⊆ Φ (run i))
    (hStop  : Φ (run k) = run k) :
    run k = finLfp U Φ := by
  have hFixed := finLfp_fixed U Φ hInfl hBound
  have hLe : ∀ i ≤ k, run i ⊆ finLfp U Φ := by
    intro i hi
    induction i with
    | zero => rw [hStart]; exact Finset.empty_subset _
    | succ i ih =>
        have hiLt : i < k := hi
        calc run (i + 1)
            ⊆ Φ (run i)        := hStep i hiLt
          _ ⊆ Φ (finLfp U Φ)   := hMono (ih (Nat.le_of_lt hiLt))
          _ = finLfp U Φ       := hFixed
  exact Finset.Subset.antisymm (hLe k (le_refl k))
    (finLfp_subset_of_prefixpoint U Φ hMono (by rw [hStop]))

end FiniteLfp

/-! ### 2.2 G* Syntax, H1 Hole Maps, and Freshening (Appendix C.0–C.1) -/

inductive SortKind where
  | obj
  | form (arity : Nat)
  deriving DecidableEq, Repr

structure Var where
  id   : Nat
  sort : SortKind
  deriving DecidableEq, Repr

structure Name where
  id   : Nat
  sort : SortKind
  deriving DecidableEq, Repr

inductive Word where
  | var  (v : Var)
  | name (n : Name)
  deriving DecidableEq, Repr

def Word.sort : Word → SortKind
  | .var v  => v.sort
  | .name n => n.sort

abbrev HoleId := Nat

/-- Written H1 map at a hole: pairs `(source_label, target_word)`. -/
abbrev HoleMap := List (Word × Word)

/-- Raw G* expression grammar (Appendix C.1). -/
inductive Expr where
  | atom     (f : Word) (args : List Word)
  | jointNeg (args : List Expr)
  | absNeg   (z : Var) (body : Expr)
  | hole     (x : HoleId) (μ : HoleMap)
  | series   (base : Expr) (x : HoleId) (step : Expr)
  deriving DecidableEq, Repr

/-- Free words of an expression. Hole map sources are scope-inert labels;
    only H1 target words are free occurrences. -/
def Expr.freeWords : Expr → Finset Word
  | .atom f args    => insert f args.toFinset
  | .jointNeg es    => Expr.freeWordsList es
  | .absNeg z body  => body.freeWords.erase (.var z)
  | .hole _ μ       => (μ.map Prod.snd).toFinset
  | .series b _ c   => b.freeWords ∪ c.freeWords
where
  freeWordsList : List Expr → Finset Word
  | []      => ∅
  | e :: es => e.freeWords ∪ freeWordsList es

/-- All variable IDs appearing free or bound in an expression. -/
def Expr.maxVarId : Expr → Nat
  | .atom f args   => max (wordId f) (args.foldr (fun w m => max (wordId w) m) 0)
  | .jointNeg es   => maxVarIdList es
  | .absNeg z body => max z.id body.maxVarId
  | .hole _ μ      => μ.foldr (fun p m => max (wordId p.1) (max (wordId p.2) m)) 0
  | .series b _ c  => max b.maxVarId c.maxVarId
where
  wordId : Word → Nat
  | .var v  => v.id
  | .name _ => 0
  maxVarIdList : List Expr → Nat
  | []      => 0
  | e :: es => max e.maxVarId (maxVarIdList es)

/-- Rename free occurrences of `old` to `fresh` (preserving map-source spellings). -/
def Expr.renameVar (old fresh : Var) : Expr → Expr
  | .atom f args =>
      let rw (w : Word) := if w = .var old then .var fresh else w
      .atom (rw f) (args.map rw)
  | .jointNeg es => .jointNeg (renameVarList old fresh es)
  | .absNeg z body =>
      if z = old then .absNeg z body else .absNeg z (body.renameVar old fresh)
  | .hole x μ =>
      let rw (w : Word) := if w = .var old then .var fresh else w
      .hole x (μ.map fun (s, t) => (s, rw t))
  | .series b x c =>
      .series (b.renameVar old fresh) x (c.renameVar old fresh)
where
  renameVarList (old fresh : Var) : List Expr → List Expr
  | []      => []
  | e :: es => e.renameVar old fresh :: renameVarList old fresh es

/-- Constructor count, including list cells, independent of all word IDs. -/
def Expr.shapeSize : Expr → Nat
  | .atom _ _ => 1
  | .jointNeg es => shapeList es + 1
  | .absNeg _ body => body.shapeSize + 1
  | .hole _ _ => 1
  | .series b _ c => b.shapeSize + c.shapeSize + 1
where
  shapeList : List Expr → Nat
  | [] => 0
  | e :: es => e.shapeSize + shapeList es + 1

@[simp] lemma Expr.shapeSize_renameVar (old fresh : Var) :
    ∀ e : Expr, (e.renameVar old fresh).shapeSize = e.shapeSize
  | .atom _ _ => rfl
  | .jointNeg es => by
      simp [Expr.renameVar, Expr.shapeSize, shapeList_renameVar old fresh es]
  | .absNeg z body => by
      simp only [Expr.renameVar]
      split_ifs <;> simp [Expr.shapeSize, Expr.shapeSize_renameVar]
  | .hole _ _ => rfl
  | .series b x c => by simp [Expr.renameVar, Expr.shapeSize, Expr.shapeSize_renameVar]
where
  shapeList_renameVar (old fresh : Var) : ∀ es : List Expr,
      Expr.shapeSize.shapeList (Expr.renameVar.renameVarList old fresh es) =
        Expr.shapeSize.shapeList es
  | [] => rfl
  | e :: es => by
      simp [Expr.renameVar.renameVarList, Expr.shapeSize.shapeList,
        Expr.shapeSize_renameVar, shapeList_renameVar]

/-- Shift every private binder ID by `offset` so binders avoid any forbidden pool. -/
def Expr.freshenBinders (offset : Nat) : Expr → Expr
  | .atom f args   => .atom f args
  | .jointNeg es   => .jointNeg (freshenList offset es)
  | .absNeg z body =>
      let z' : Var := ⟨z.id + offset, z.sort⟩
      .absNeg z' ((body.renameVar z z').freshenBinders offset)
  | .hole x μ      => .hole x μ
  | .series b x c  => .series (b.freshenBinders offset) x (c.freshenBinders offset)
termination_by e => e.shapeSize
decreasing_by
  all_goals simp_wf
  all_goals simp [Expr.shapeSize]
  all_goals omega
where
  freshenList (offset : Nat) : List Expr → List Expr
  | []      => []
  | e :: es => e.freshenBinders offset :: freshenList offset es
  termination_by es => Expr.shapeSize.shapeList es
  decreasing_by
    all_goals simp_wf
    all_goals simp [Expr.shapeSize.shapeList]
    all_goals omega

/-! ### 2.3 Least Word Closures and Closure Transport (Appendix C.0, C.1, C.7 Case 5) -/

def imgHoleMap (ρ : Word → Word) (μ : HoleMap) : HoleMap :=
  μ.map fun p => (ρ p.1, ρ p.2)

/-- Decidable compatibility test for non-injective map transport `ρ ∘ μ = μ̄ ∘ ρ`. -/
def mapCompatible (ρ : Word → Word) (μ : HoleMap) : Bool :=
  μ.all fun p₁ => μ.all fun p₂ =>
    !(decide (ρ p₁.1 = ρ p₂.1)) || decide (ρ p₁.2 = ρ p₂.2)

lemma mapCompatible_eq_true (ρ : Word → Word) (μ : HoleMap) :
    mapCompatible ρ μ = true ↔
      ∀ p₁ ∈ μ, ∀ p₂ ∈ μ, ρ p₁.1 = ρ p₂.1 → ρ p₁.2 = ρ p₂.2 := by
  simp [mapCompatible, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    imp_iff_not_or]

/-- Transport a hole map along `ρ`, failing iff two closure sources collide incompatibly. -/
def transportMap (ρ : Word → Word) (μ : HoleMap) : Option HoleMap :=
  if mapCompatible ρ μ then some (imgHoleMap ρ μ).eraseDups else none

def mapsStep (maps : List HoleMap) (S : Finset Word) : Finset Word :=
  match maps with
  | []      => ∅
  | μ :: ms => ((μ.filter (fun p => decide (p.1 ∈ S))).map Prod.snd).toFinset ∪ mapsStep ms S

def closurePool (gens : Finset Word) (maps : List HoleMap) : Finset Word :=
  match maps with
  | []      => gens
  | μ :: ms => (μ.map Prod.snd).toFinset ∪ closurePool gens ms

def closureStep (gens : Finset Word) (maps : List HoleMap) (S : Finset Word) : Finset Word :=
  gens ∪ S ∪ mapsStep maps S

lemma mem_mapsStep_iff (maps : List HoleMap) (S : Finset Word) (w : Word) :
    w ∈ mapsStep maps S ↔ ∃ μ ∈ maps, ∃ s ∈ S, (s, w) ∈ μ := by
  induction maps with
  | nil => simp [mapsStep]
  | cons μ ms ih =>
      simp only [mapsStep, Finset.mem_union, List.mem_toFinset, List.mem_map,
        List.mem_filter, decide_eq_true_eq, ih, List.mem_cons]
      constructor
      · rintro (⟨⟨s, t⟩, ⟨hmem, hs⟩, rfl⟩ | ⟨μ', hμ', s, hs, hmem⟩)
        · exact ⟨μ, Or.inl rfl, s, hs, hmem⟩
        · exact ⟨μ', Or.inr hμ', s, hs, hmem⟩
      · rintro ⟨μ', rfl | hμ', s, hs, hmem⟩
        · exact Or.inl ⟨(s, w), ⟨hmem, hs⟩, rfl⟩
        · exact Or.inr ⟨μ', hμ', s, hs, hmem⟩

lemma mem_closureStep_iff (gens : Finset Word) (maps : List HoleMap)
    (S : Finset Word) (w : Word) :
    w ∈ closureStep gens maps S ↔
      w ∈ gens ∨ w ∈ S ∨ ∃ μ ∈ maps, ∃ s ∈ S, (s, w) ∈ μ := by
  simp [closureStep, mem_mapsStep_iff, or_assoc]

lemma closureStep_infl (gens : Finset Word) (maps : List HoleMap) (S : Finset Word) :
    S ⊆ closureStep gens maps S := by
  intro w hw
  rw [mem_closureStep_iff]
  exact Or.inr (Or.inl hw)

lemma closureStep_mono (gens : Finset Word) (maps : List HoleMap) :
    Monotone (closureStep gens maps) := by
  intro S₁ S₂ hSub w hw
  rw [mem_closureStep_iff] at hw ⊢
  rcases hw with hg | hs | ⟨μ, hμ, s, hs, hmem⟩
  · exact Or.inl hg
  · exact Or.inr (Or.inl (hSub hs))
  · exact Or.inr (Or.inr ⟨μ, hμ, s, hSub hs, hmem⟩)

lemma gens_subset_closurePool (gens : Finset Word) (maps : List HoleMap) :
    gens ⊆ closurePool gens maps := by
  induction maps with
  | nil => exact Subset.rfl
  | cons _ _ ih => exact ih.trans Finset.subset_union_right

lemma mapsStep_subset_closurePool (gens : Finset Word) (maps : List HoleMap) (S : Finset Word) :
    mapsStep maps S ⊆ closurePool gens maps := by
  induction maps with
  | nil => exact Finset.empty_subset _
  | cons μ ms ih =>
      intro w hw
      simp only [mapsStep, closurePool, Finset.mem_union] at hw ⊢
      rcases hw with hμ | hms
      · left
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hμ ⊢
        rcases hμ with ⟨p, ⟨hp, _⟩, rfl⟩
        exact ⟨p, hp, rfl⟩
      · right; exact ih hms

lemma closureStep_bound (gens : Finset Word) (maps : List HoleMap) (S : Finset Word)
    (hS : S ⊆ closurePool gens maps) :
    closureStep gens maps S ⊆ closurePool gens maps := by
  intro w hw
  simp only [closureStep, Finset.mem_union] at hw
  rcases hw with (hg | hs) | hm
  · exact gens_subset_closurePool gens maps hg
  · exact hS hs
  · exact mapsStep_subset_closurePool gens maps S hm

/-- Finite least word closure `Cl_maps(gens)` of a series descriptor (Appendix C.0–C.1). -/
def leastClosure (gens : Finset Word) (maps : List HoleMap) : Finset Word :=
  finLfp (closurePool gens maps) (closureStep gens maps)

lemma leastClosure_fixed (gens : Finset Word) (maps : List HoleMap) :
    closureStep gens maps (leastClosure gens maps) = leastClosure gens maps :=
  finLfp_fixed _ _ (closureStep_infl gens maps) (closureStep_bound gens maps)

lemma gens_subset_leastClosure (gens : Finset Word) (maps : List HoleMap) :
    gens ⊆ leastClosure gens maps := by
  intro w hw
  rw [← leastClosure_fixed gens maps, mem_closureStep_iff]
  exact Or.inl hw

lemma leastClosure_closed {gens : Finset Word} {maps : List HoleMap}
    {μ : HoleMap} (hμ : μ ∈ maps) {s t : Word}
    (hs : s ∈ leastClosure gens maps) (hst : (s, t) ∈ μ) :
    t ∈ leastClosure gens maps := by
  rw [← leastClosure_fixed gens maps, mem_closureStep_iff]
  exact Or.inr (Or.inr ⟨μ, hμ, s, hs, hst⟩)

/-- Closure Transport Theorem (Appendix C.7, Case 5):
    When every hole writes its full closure image (`hTotal`) and `ρ` is compatible
    with every hole map (`hCompat`), `ρ(Cl_f(G)) = Cl_{f̄}(ρ(G))`. -/
theorem leastClosure_transport
    (gens : Finset Word) (maps : List HoleMap) (ρ : Word → Word)
    (hTotal  : ∀ μ ∈ maps, ∀ s ∈ leastClosure gens maps, ∃ t, (s, t) ∈ μ)
    (hCompat : ∀ μ ∈ maps, mapCompatible ρ μ = true) :
    (leastClosure gens maps).image ρ =
      leastClosure (gens.image ρ) (maps.map (imgHoleMap ρ)) := by
  set L := leastClosure gens maps
  set L' := leastClosure (gens.image ρ) (maps.map (imgHoleMap ρ))
  apply Finset.Subset.antisymm
  · -- Direction ⊆: filter L by membership in L' and show prefixpoint
    let T : Finset Word := L.filter (fun x => ρ x ∈ L')
    have hPre : closureStep gens maps T ⊆ T := by
      intro w hw
      rw [mem_closureStep_iff] at hw
      rw [Finset.mem_filter]
      rcases hw with hg | hT | ⟨μ, hμ, s, hsT, hsw⟩
      · exact ⟨gens_subset_leastClosure gens maps hg,
               gens_subset_leastClosure _ _ (Finset.mem_image_of_mem ρ hg)⟩
      · exact Finset.mem_filter.mp hT
      · rcases Finset.mem_filter.mp hsT with ⟨hsL, hρsL'⟩
        refine ⟨leastClosure_closed hμ hsL hsw, ?_⟩
        refine leastClosure_closed (List.mem_map_of_mem hμ) hρsL' ?_
        exact List.mem_map_of_mem hsw
    have hSub : L ⊆ T :=
      finLfp_subset_of_prefixpoint _ _ (closureStep_mono gens maps) hPre
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hxL, rfl⟩
    exact (Finset.mem_filter.mp (hSub hxL)).2
  · -- Direction ⊇: show L.image ρ is a prefixpoint for the transported maps
    have hPre : closureStep (gens.image ρ) (maps.map (imgHoleMap ρ)) (L.image ρ) ⊆ L.image ρ := by
      intro w hw
      rw [mem_closureStep_iff] at hw
      rcases hw with hg | hImg | ⟨μ', hμ', u, huImg, huw⟩
      · rcases Finset.mem_image.mp hg with ⟨g, hg, rfl⟩
        exact Finset.mem_image_of_mem ρ (gens_subset_leastClosure gens maps hg)
      · exact hImg
      · rcases List.mem_map.mp hμ' with ⟨μ, hμ, rfl⟩
        rcases Finset.mem_image.mp huImg with ⟨s₁, hs₁L, rfl⟩
        rcases List.mem_map.mp huw with ⟨⟨s₂, t₂⟩, hs₂t₂, hEqPair⟩
        have hEqSrc : ρ s₂ = ρ s₁ := congrArg Prod.fst hEqPair
        have hEqTgt : ρ t₂ = w := congrArg Prod.snd hEqPair
        rcases hTotal μ hμ s₁ hs₁L with ⟨t₁, hs₁t₁⟩
        have ht₁L : t₁ ∈ L := leastClosure_closed hμ hs₁L hs₁t₁
        have hρt : ρ t₁ = ρ t₂ :=
          (mapCompatible_eq_true ρ μ).mp (hCompat μ hμ) (s₁, t₁) hs₁t₁ (s₂, t₂) hs₂t₂ hEqSrc.symm
        rw [← hEqTgt, ← hρt]
        exact Finset.mem_image_of_mem ρ ht₁L
    exact finLfp_subset_of_prefixpoint _ _ (closureStep_mono _ _) hPre

end Syntax
end TLP



/-! ============================================================================
    SECTION 3: G* SEMANTICS, ORDINAL REFERENCE TRUTH, AND D10 (`TLP.Semantics`)
    ============================================================================ -/

namespace TLP
namespace Semantics

open Syntax

/-! ### 3.1 Ordered-Slot Frame Notation and Well-Founded Definitions (A8) -/

/-- Bridges `Syntax.Name` and ordered atomic tuples `f(t₁, …, t_k)` to a `Frame`. -/
structure FrameNotation (F : Frame) where
  arity       : F.Form → Nat
  slotEquiv   : (f : F.Form) → F.Slot f ≃ Fin (arity f)
  denoteObj   : Name → Option F.Obj
  denoteForm  : Name → Option F.Form
  obj_sort    : ∀ n o, denoteObj n = some o → n.sort = .obj
  form_sort   : ∀ n f, denoteForm n = some f → n.sort = .form (arity f)
  obj_inj     : ∀ n₁ n₂ o, denoteObj n₁ = some o → denoteObj n₂ = some o → n₁ = n₂
  form_inj    : ∀ n₁ n₂ f, denoteForm n₁ = some f → denoteForm n₂ = some f → n₁ = n₂
  /-- Canonical name for each object/form (from D9 / adequate naming). -/
  nameOfObj   : F.Obj → Name
  nameOfForm  : F.Form → Name
  denote_nameObj  : ∀ o, denoteObj (nameOfObj o) = some o
  denote_nameForm : ∀ f, denoteForm (nameOfForm f) = some f

/-- Ordered slot map corresponding to a list of objects of length `arity f`. -/
def listSlotMap {F : Frame} (N : FrameNotation F) (f : F.Form)
    (os : List F.Obj) (hlen : os.length = N.arity f) : F.Slot f → Option F.Obj :=
  fun s =>
    let idx := N.slotEquiv f s
    some (os[idx.1]'(by rw [hlen]; exact idx.2))

/-- State `a` represents the ordered atomic tuple `f(os)`. -/
def HasAtomicState {F : Frame} (N : FrameNotation F)
    (f : F.Form) (os : List F.Obj) (a : F.State) : Prop :=
  ∃ hlen : os.length = N.arity f, F.HasSlotMap a f (listSlotMap N f os hlen)

/-- Unexpanded expressions permitting defined propositional constants (A8). -/
inductive DefExpr where
  | raw     (e : Expr)
  | defSym  (id : Nat)
  | jNeg    (args : List DefExpr)
  | aNeg    (z : Var) (body : DefExpr)
  | ser     (base : DefExpr) (x : HoleId) (step : DefExpr)
  deriving DecidableEq, Repr

/-- Symbols referenced in a definition expression. -/
def DefTable.defSyms : DefExpr → Finset Nat
  | .raw _       => ∅
  | .defSym id   => {id}
  | .jNeg es     => defSymsList es
  | .aNeg _ body => DefTable.defSyms body
  | .ser b _ c   => DefTable.defSyms b ∪ DefTable.defSyms c
where
  defSymsList : List DefExpr → Finset Nat
  | []      => ∅
  | e :: es => DefTable.defSyms e ∪ defSymsList es

/-- Finite definition table: one definition per symbol, with well-founded rank (A8). -/
structure DefTable where
  entries : List (Nat × DefExpr)
  /-- Uniformity: at most one definition per symbol. -/
  unique  : (entries.map Prod.fst).Nodup
  /-- Well-foundedness witness: every symbol referenced in `rhs` has strictly smaller rank. -/
  rank    : Nat → Nat
  wf      : ∀ id rhs, (id, rhs) ∈ entries → ∀ id', id' ∈ DefTable.defSyms rhs → rank id' < rank id

/-- Hygienic expansion of a defined expression under a well-founded `DefTable` (A8). -/
def expandDef (Δ : DefTable) : DefExpr → Option Expr :=
  fun e => go (maxRank e + 1) e
where
  maxRank : DefExpr → Nat
  | .raw _       => 0
  | .defSym id   => Δ.rank id + 1
  | .jNeg es     => maxRankList es
  | .aNeg _ body => maxRank body
  | .ser b _ c   => max (maxRank b) (maxRank c)
  maxRankList : List DefExpr → Nat
  | []      => 0
  | e :: es => max (maxRank e) (maxRankList es)
  go : Nat → DefExpr → Option Expr
  | 0, _              => none
  | _ + 1, .raw e     => some e
  | fuel + 1, .defSym id =>
      match Δ.entries.find? (fun p => p.1 == id) with
      | some (_, rhs) => go fuel rhs
      | none          => none
  | fuel + 1, .jNeg es     => (goList fuel es).map .jointNeg
  | fuel + 1, .aNeg z body => (go fuel body).map (.absNeg z)
  | fuel + 1, .ser b x c   =>
      (go fuel b).bind fun b' => (go fuel c).map fun c' => .series b' x c'
  goList : Nat → List DefExpr → Option (List Expr)
  | _, []           => some []
  | fuel, e :: es   => (go fuel e).bind fun e' => (goList fuel es).map (e' :: ·)

/-! ### 3.2 Word Maps, Vacuous-Binder Normalization, and Series Unfolding (C.1) -/

/-- Lookup word image from a written H1 `HoleMap` (identity outside map domain). -/
def lookupWordMap (μ : HoleMap) (w : Word) : Word :=
  match μ.find? (fun p => p.1 == w) with
  | some (_, tgt) => tgt
  | none          => w

/-- Apply a word map `ρ` hygienically across an expression, transporting inner hole maps. -/
def applyWordMap (ρ : Word → Word) : Expr → Option Expr
  | .atom f args   => some (.atom (ρ f) (args.map ρ))
  | .jointNeg es   => (applyWordMapList ρ es).map .jointNeg
  | .absNeg z body =>
      let ρ' := fun w => if w = .var z then .var z else ρ w
      (applyWordMap ρ' body).map (.absNeg z)
  | .hole x μ      => (transportMap ρ μ).map (.hole x)
  | .series b x c  =>
      (applyWordMap ρ b).bind fun b' =>
      (applyWordMap ρ c).map fun c' => .series b' x c'
where
  applyWordMapList (ρ : Word → Word) : List Expr → Option (List Expr)
  | []      => some []
  | e :: es =>
      (applyWordMap ρ e).bind fun e' =>
      (applyWordMapList ρ es).map (e' :: ·)

/-- Delete vacuous abstractions while keeping their enclosing truth operation `N(B)` (C.1). -/
def dropVacuous : Expr → Expr
  | .atom f args   => .atom f args
  | .jointNeg es   => .jointNeg (dropVacuousList es)
  | .absNeg z body =>
      let body' := dropVacuous body
      if .var z ∈ body'.freeWords then .absNeg z body' else .jointNeg [body']
  | .hole x μ      => .hole x μ
  | .series b x c  => .series (dropVacuous b) x (dropVacuous c)
where
  dropVacuousList : List Expr → List Expr
  | []      => []
  | e :: es => dropVacuous e :: dropVacuousList es

/-- Substitute `filler` for own hole `x` in `e`, freshening private binders,
    applying each hole's H1 map `μ`, and dropping newly vacuous binders (C.1). -/
def substHole (x : HoleId) (filler : Expr) (e : Expr) : Option Expr :=
  (go (max e.maxVarId filler.maxVarId + 1) e).map dropVacuous
where
  go (offset : Nat) : Expr → Option Expr
  | .atom f args   => some (.atom f args)
  | .jointNeg es   => (goList offset es).map .jointNeg
  | .absNeg z body => (go offset body).map (.absNeg z)
  | .hole y μ      =>
      if y = x then
        applyWordMap (lookupWordMap μ) (filler.freshenBinders offset)
      else
        some (.hole y μ)
  | .series b y c  =>
      (go offset b).bind fun b' =>
      if y = x then
        some (.series b' y c)
      else
        (go offset c).map fun c' => .series b' y c'
  goList (offset : Nat) : List Expr → Option (List Expr)
  | []      => some []
  | e :: es => (go offset e).bind fun e' => (goList offset es).map (e' :: ·)

/-- Operational terms `T_m` of a formal series `[B, x, C]` (Appendix C.1). -/
def seriesTerm (base : Expr) (x : HoleId) (step : Expr) : Nat → Option Expr
  | 0     => some base
  | m + 1 => (seriesTerm base x step m).bind fun tm => substHole x tm step

/-- Instantiate a single bound variable `z` by a name `n` (C-nv / N+ instance check). -/
def instVar (z : Var) (n : Name) (e : Expr) : Option Expr :=
  (applyWordMap (fun w => if w = .var z then .name n else w) e).map dropVacuous

/-! ### 3.3 Names, Exposed Atoms, and M+ Token Fitting (Appendix C.2) -/

/-- All names occurring anywhere in an expression (including H1 declaration names). -/
def namesOf : Expr → Finset Name
  | .atom f args   => wordName f ∪ args.foldr (fun w acc => wordName w ∪ acc) ∅
  | .jointNeg es   => namesOfList es
  | .absNeg _ body => namesOf body
  | .hole _ μ      => μ.foldr (fun p acc => wordName p.2 ∪ acc) ∅
  | .series b _ c  => namesOf b ∪ namesOf c
where
  wordName : Word → Finset Name
  | .var _  => ∅
  | .name n => {n}
  namesOfList : List Expr → Finset Name
  | []      => ∅
  | e :: es => namesOf e ∪ namesOfList es

/-- Whether `e` places at least one state token (atom or series propositional-letter slot). -/
def hasStateToken : Expr → Bool
  | .atom _ _      => true
  | .jointNeg es   => hasStateTokenList es
  | .absNeg _ body => hasStateToken body
  | .hole _ _      => true
  | .series b _ c  => hasStateToken b || hasStateToken c
where
  hasStateTokenList : List Expr → Bool
  | []      => false
  | e :: es => hasStateToken e || hasStateTokenList es

/-- Atoms outside any non-vacuous binding (C.2 exposed-atom clause). -/
def exposedAtoms : Expr → Finset (Word × List Word)
  | .atom f args   => {(f, args)}
  | .jointNeg es   => exposedAtomsList es
  | .absNeg z body =>
      if .var z ∈ body.freeWords then ∅ else exposedAtoms body
  | .hole _ _      => ∅
  | .series b _ c  => exposedAtoms b ∪ exposedAtoms c
where
  exposedAtomsList : List Expr → Finset (Word × List Word)
  | []      => ∅
  | e :: es => exposedAtoms e ∪ exposedAtomsList es

def Word.isName : Word → Bool
  | .var _  => false
  | .name _ => true

/-- Every fully named exposed atom denotes an existing state of frame `F` (C.2). -/
def AllExposedDenote {F : Frame} (NF : FrameNotation F) (e : Expr) : Prop :=
  ∀ p ∈ exposedAtoms e,
    p.1.isName = true → (∀ a ∈ p.2, a.isName = true) →
    ∃ f : F.Form, ∃ os : List F.Obj, ∃ st : F.State,
      (match p.1 with | .name n => NF.denoteForm n = some f | .var _ => False) ∧
      ∃ hlen : p.2.length = os.length,
      (∀ i : Fin p.2.length,
        match p.2[i] with
        | .name n => NF.denoteObj n = some (os[i.1]'(by omega))
        | .var _  => False) ∧
      HasAtomicState NF f os st

/-- Token assignment mapping words to medium objects or forms. -/
structure TokenAssign (M : Frame) where
  obj  : Word → Option M.Obj
  form : Word → Option M.Form

def TokenAssign.setObj {M : Frame} (τ : TokenAssign M) (w : Word) (o : M.Obj) :
    TokenAssign M :=
  { τ with obj := fun w' => if w' = w then some o else τ.obj w' }

def TokenAssign.setForm {M : Frame} (τ : TokenAssign M) (w : Word) (f : M.Form) :
    TokenAssign M :=
  { τ with form := fun w' => if w' = w then some f else τ.form w' }

/-- M+ token fitting under boundary placement `τ` and global name reservations `resNames` (C.2). -/
def FitsUnder {M : Frame} (NM : FrameNotation M) (resNames : Finset Name) :
    TokenAssign M → Expr → Prop
  | τ, .atom f args =>
      ∃ mf : M.Form, ∃ mos : List M.Obj, ∃ d : M.State,
        τ.form f = some mf ∧
        ∃ hlen : args.length = mos.length,
        (∀ i : Fin args.length, τ.obj args[i] = some (mos[i.1]'(by omega))) ∧
        HasAtomicState NM mf mos d
  | τ, .jointNeg es =>
      FitsUnderList NM resNames τ es
  | τ, .absNeg z body =>
      match z.sort with
      | .obj =>
          ∃ o : M.Obj,
            (∀ w ∈ body.freeWords.erase (.var z), w.sort = .obj → τ.obj w ≠ some o) ∧
            (∀ n ∈ resNames, n.sort = .obj → τ.obj (.name n) ≠ some o) ∧
            FitsUnder NM resNames (τ.setObj (.var z) o) body
      | .form k =>
          ∃ mf : M.Form, NM.arity mf = k ∧
            (∀ w ∈ body.freeWords.erase (.var z), w.sort = .form k → τ.form w ≠ some mf) ∧
            (∀ n ∈ resNames, n.sort = .form k → τ.form (.name n) ≠ some mf) ∧
            FitsUnder NM resNames (τ.setForm (.var z) mf) body
  | τ, .hole _ μ =>
      -- H1 words receive valid sort-matching tokens, plus a state slot for the hole
      (∃ _ : M.State, True) ∧
      ∀ p ∈ μ,
        match p.2.sort with
        | .obj    => (τ.obj p.2).isSome
        | .form k => ∃ mf, τ.form p.2 = some mf ∧ NM.arity mf = k
  | τ, .series b _ c =>
      FitsUnder NM resNames τ b ∧ FitsUnder NM resNames τ c
where
  FitsUnderList {M : Frame} (NM : FrameNotation M) (resNames : Finset Name)
      (τ : TokenAssign M) : List Expr → Prop
  | []      => True
  | e :: es => FitsUnder NM resNames τ e ∧ FitsUnderList NM resNames τ es

/-- Whole-sign M+ fitting: names are injective on same-sort tokens (C.2). -/
def Fits {M : Frame} (NM : FrameNotation M) (e : Expr) : Prop :=
  ∃ τ : TokenAssign M,
    (∀ n₁ ∈ namesOf e, ∀ n₂ ∈ namesOf e, n₁ ≠ n₂ → n₁.sort = .obj → n₂.sort = .obj →
      τ.obj (.name n₁) ≠ τ.obj (.name n₂)) ∧
    (∀ n₁ ∈ namesOf e, ∀ n₂ ∈ namesOf e, n₁ ≠ n₂ →
      ∀ k, n₁.sort = .form k → n₂.sort = .form k →
      τ.form (.name n₁) ≠ τ.form (.name n₂)) ∧
    FitsUnder NM (namesOf e) τ e

/-- Standalone sense under C-nv (Appendix C.2): state-bearing, fits M+,
    and every fully named exposed atom denotes a state of `F`. -/
def HasSense {M F : Frame} (NM : FrameNotation M) (NF : FrameNotation F) (e : Expr) : Prop :=
  hasStateToken e = true ∧ Fits NM e ∧ AllExposedDenote NF e

/-! ### 3.4 Ordinal Rank and Transfinite Reference Semantics (Appendix C.8) -/

/-- Free propositional holes occurring in `e`. -/
def Expr.freeHoles : Expr → Finset HoleId
  | .atom _ _      => ∅
  | .jointNeg es   => freeHolesList es
  | .absNeg _ body => body.freeHoles
  | .hole x _      => {x}
  | .series b x c  => b.freeHoles ∪ (c.freeHoles.erase x)
where
  freeHolesList : List Expr → Finset HoleId
  | []      => ∅
  | e :: es => e.freeHoles ∪ freeHolesList es

/-- Propositional holes bound by series descriptors inside `e`. -/
def Expr.boundHoles : Expr → Finset HoleId
  | .atom _ _      => ∅
  | .jointNeg es   => boundHolesList es
  | .absNeg _ body => body.boundHoles
  | .hole _ _      => ∅
  | .series b x c  => insert x (b.boundHoles ∪ c.boundHoles)
where
  boundHolesList : List Expr → Finset HoleId
  | []      => ∅
  | e :: es => e.boundHoles ∪ boundHolesList es

/-- Countable ordinal rank of `e` given hole rank parameters `ρ` (Appendix C.8).
    Uses `Ordinal.lsub` on `ℕ` so every operational term `T_m` has strictly lower rank. -/
noncomputable def exprRank (ρ : HoleId → Ordinal.{0}) : Expr → Ordinal.{0}
  | .atom _ _      => 1
  | .jointNeg es   => listMaxRank ρ es + 1
  | .absNeg _ body => exprRank ρ body + 1
  | .hole x _      => ρ x
  | .series b x c  =>
      Ordinal.lsub.{0, 0} fun m : Nat =>
        (fun α => exprRank (Function.update ρ x α) c)^[m] (exprRank ρ b)
where
  listMaxRank (ρ : HoleId → Ordinal.{0}) : List Expr → Ordinal.{0}
  | []      => 0
  | e :: es => max (exprRank ρ e) (listMaxRank ρ es)

lemma exprRank_le_listMaxRank (ρ : HoleId → Ordinal.{0}) {e : Expr} {es : List Expr}
    (he : e ∈ es) :
    exprRank ρ e ≤ exprRank.listMaxRank ρ es := by
  induction es with
  | nil => cases he
  | cons a tl ih =>
      simp only [exprRank.listMaxRank]
      rcases List.mem_cons.mp he with rfl | htl
      · exact le_max_left _ _
      · exact (ih htl).trans (le_max_right _ _)

lemma exprRank_mono {ρ₁ ρ₂ : HoleId → Ordinal.{0}} (hρ : ∀ x, ρ₁ x ≤ ρ₂ x) :
    ∀ e : Expr, exprRank ρ₁ e ≤ exprRank ρ₂ e
  | .atom _ _ => le_refl 1
  | .jointNeg es => add_le_add_right (listMaxRank_mono hρ es) 1
  | .absNeg _ body => add_le_add_right (exprRank_mono hρ body) 1
  | .hole x _ => hρ x
  | .series b x c => by
      simp only [exprRank]
      rw [Ordinal.lsub_le_iff]
      intro m
      have hIter :
          (fun α => exprRank (Function.update ρ₁ x α) c)^[m] (exprRank ρ₁ b) ≤
          (fun α => exprRank (Function.update ρ₂ x α) c)^[m] (exprRank ρ₂ b) := by
        induction m with
        | zero => exact exprRank_mono hρ b
        | succ m ih =>
            simp only [Function.iterate_succ_apply']
            refine exprRank_mono (fun y => ?_) c
            by_cases hy : y = x
            · subst hy; simp [ih]
            · simp [hy, hρ y]
      exact lt_of_le_of_lt hIter (Ordinal.lt_lsub _ m)
where
  listMaxRank_mono {ρ₁ ρ₂ : HoleId → Ordinal.{0}} (hρ : ∀ x, ρ₁ x ≤ ρ₂ x) :
      ∀ es : List Expr, exprRank.listMaxRank ρ₁ es ≤ exprRank.listMaxRank ρ₂ es
  | []      => le_refl 0
  | e :: es => max_le_max (exprRank_mono hρ e) (listMaxRank_mono hρ es)

lemma exprRank_eq_of_freeHoles {ρ₁ ρ₂ : HoleId → Ordinal.{0}} :
    ∀ e : Expr, (∀ x ∈ e.freeHoles, ρ₁ x = ρ₂ x) → exprRank ρ₁ e = exprRank ρ₂ e
  | .atom _ _, _ => rfl
  | .jointNeg es, h => by
      simp only [exprRank]
      exact congrArg (· + 1) (listMaxRank_eq es h)
  | .absNeg _ body, h => by
      simp only [exprRank]
      exact congrArg (· + 1) (exprRank_eq_of_freeHoles body h)
  | .hole x _, h => h x (by simp [Expr.freeHoles])
  | .series b x c, h => by
      simp only [exprRank]
      congr 1
      funext m
      have hb : exprRank ρ₁ b = exprRank ρ₂ b :=
        exprRank_eq_of_freeHoles b (fun y hy => h y (by simp [Expr.freeHoles, hy]))
      have hc : ∀ α, exprRank (Function.update ρ₁ x α) c =
                     exprRank (Function.update ρ₂ x α) c := by
        intro α
        refine exprRank_eq_of_freeHoles c (fun y hy => ?_)
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [hyx]
          exact h y (by simp [Expr.freeHoles, hy, hyx])
      rw [hb]
      induction m with
      | zero => rfl
      | succ m ih => simp only [Function.iterate_succ_apply', ih, hc]
where
  listMaxRank_eq : ∀ es : List Expr,
      (∀ x ∈ Expr.freeHoles.freeHolesList es, ρ₁ x = ρ₂ x) →
      exprRank.listMaxRank ρ₁ es = exprRank.listMaxRank ρ₂ es
  | [], _ => rfl
  | e :: es, h => by
      simp only [exprRank.listMaxRank]
      rw [exprRank_eq_of_freeHoles e (fun x hx => h x (by simp [Expr.freeHoles.freeHolesList, hx])),
          listMaxRank_eq es (fun x hx => h x (by simp [Expr.freeHoles.freeHolesList, hx]))]

lemma exprRank_renameVar (ρ : HoleId → Ordinal.{0}) (old fresh : Var) :
    ∀ e : Expr, exprRank ρ (e.renameVar old fresh) = exprRank ρ e
  | .atom _ _ => rfl
  | .jointNeg es => by
      simp only [Expr.renameVar, exprRank]
      exact congrArg (· + 1) (renameVarList_rank ρ old fresh es)
  | .absNeg z body => by
      simp only [Expr.renameVar]
      split_ifs <;> simp [exprRank, exprRank_renameVar]
  | .hole _ _ => rfl
  | .series b x c => by
      simp only [Expr.renameVar, exprRank]
      congr 1
      funext m
      rw [exprRank_renameVar ρ old fresh b]
      induction m with
      | zero => rfl
      | succ m ih => simp only [Function.iterate_succ_apply', ih, exprRank_renameVar]
where
  renameVarList_rank (ρ : HoleId → Ordinal.{0}) (old fresh : Var) :
      ∀ es : List Expr,
        exprRank.listMaxRank ρ (Expr.renameVar.renameVarList old fresh es) =
          exprRank.listMaxRank ρ es
  | []      => rfl
  | e :: es => by
      simp only [Expr.renameVar.renameVarList, exprRank.listMaxRank,
        exprRank_renameVar, renameVarList_rank]

lemma exprRank_freshenBinders (ρ : HoleId → Ordinal.{0}) (offset : Nat) :
    ∀ e : Expr, exprRank ρ (e.freshenBinders offset) = exprRank ρ e
  | .atom _ _ => by simp [Expr.freshenBinders, exprRank]
  | .jointNeg es => by
      simp only [Expr.freshenBinders, exprRank]
      exact congrArg (· + 1) (freshenList_rank ρ offset es)
  | .absNeg z body => by
      simp only [Expr.freshenBinders, exprRank, exprRank_freshenBinders, exprRank_renameVar]
  | .hole _ _ => by simp [Expr.freshenBinders, exprRank]
  | .series b x c => by
      simp only [Expr.freshenBinders, exprRank]
      congr 1
      funext m
      rw [exprRank_freshenBinders ρ offset b]
      induction m with
      | zero => rfl
      | succ m ih => simp only [Function.iterate_succ_apply', ih, exprRank_freshenBinders]
termination_by e => e.shapeSize
decreasing_by
  all_goals simp_wf
  all_goals simp [Expr.shapeSize]
  all_goals omega
where
  freshenList_rank (ρ : HoleId → Ordinal.{0}) (offset : Nat) :
      ∀ es : List Expr,
        exprRank.listMaxRank ρ (Expr.freshenBinders.freshenList offset es) =
          exprRank.listMaxRank ρ es
  | []      => by simp [Expr.freshenBinders.freshenList, exprRank.listMaxRank]
  | e :: es => by
      simp only [Expr.freshenBinders.freshenList, exprRank.listMaxRank,
        exprRank_freshenBinders, freshenList_rank]
  termination_by es => Expr.shapeSize.shapeList es
  decreasing_by
    all_goals simp_wf
    all_goals simp [Expr.shapeSize.shapeList]
    all_goals omega

lemma exprRank_applyWordMap (ρ : HoleId → Ordinal.{0}) :
    ∀ (e : Expr) (rw : Word → Word) (e' : Expr),
      applyWordMap rw e = some e' → exprRank ρ e' = exprRank ρ e
  | .atom _ _, _, _, h => by cases h; rfl
  | .jointNeg es, rw, e', h => by
      simp only [applyWordMap, Option.map_eq_some'] at h
      rcases h with ⟨es', hes', rfl⟩
      simp only [exprRank]
      exact congrArg (· + 1) (applyList_rank ρ es rw es' hes')
  | .absNeg z body, rw, e', h => by
      simp only [applyWordMap, Option.map_eq_some'] at h
      rcases h with ⟨body', hbody', rfl⟩
      simp only [exprRank]
      exact congrArg (· + 1) (exprRank_applyWordMap ρ body _ body' hbody')
  | .hole x μ, rw, e', h => by
      simp only [applyWordMap, Option.map_eq_some'] at h
      rcases h with ⟨μ', _, rfl⟩
      rfl
  | .series b x c, rw, e', h => by
      simp only [applyWordMap, Option.bind_eq_some, Option.map_eq_some'] at h
      rcases h with ⟨b', hb', c', hc', rfl⟩
      simp only [exprRank]
      congr 1
      funext m
      rw [exprRank_applyWordMap ρ b rw b' hb']
      induction m with
      | zero => rfl
      | succ m ih =>
          simp only [Function.iterate_succ_apply', ih]
          exact exprRank_applyWordMap _ c rw c' hc'
where
  applyList_rank (ρ : HoleId → Ordinal.{0}) :
      ∀ (es : List Expr) (rw : Word → Word) (es' : List Expr),
        applyWordMap.applyWordMapList rw es = some es' →
        exprRank.listMaxRank ρ es' = exprRank.listMaxRank ρ es
  | [], _, _, h => by cases h; rfl
  | e :: es, rw, es', h => by
      simp only [applyWordMap.applyWordMapList, Option.bind_eq_some, Option.map_eq_some'] at h
      rcases h with ⟨e', he', tl', htl', rfl⟩
      simp only [exprRank.listMaxRank]
      rw [exprRank_applyWordMap ρ e rw e' he', applyList_rank ρ es rw tl' htl']

lemma exprRank_dropVacuous (ρ : HoleId → Ordinal.{0}) :
    ∀ e : Expr, exprRank ρ (dropVacuous e) = exprRank ρ e
  | .atom _ _ => rfl
  | .jointNeg es => by
      simp only [dropVacuous, exprRank]
      exact congrArg (· + 1) (dropList_rank ρ es)
  | .absNeg z body => by
      simp only [dropVacuous]
      split_ifs
      · simp [exprRank, exprRank_dropVacuous]
      · simp [exprRank, exprRank.listMaxRank, exprRank_dropVacuous]
  | .hole _ _ => rfl
  | .series b x c => by
      simp only [dropVacuous, exprRank]
      congr 1
      funext m
      rw [exprRank_dropVacuous ρ b]
      induction m with
      | zero => rfl
      | succ m ih => simp only [Function.iterate_succ_apply', ih, exprRank_dropVacuous]
where
  dropList_rank (ρ : HoleId → Ordinal.{0}) :
      ∀ es : List Expr,
        exprRank.listMaxRank ρ (dropVacuous.dropVacuousList es) = exprRank.listMaxRank ρ es
  | []      => rfl
  | e :: es => by
      simp only [dropVacuous.dropVacuousList, exprRank.listMaxRank,
        exprRank_dropVacuous, dropList_rank]

lemma exprRank_instVar (ρ : HoleId → Ordinal.{0}) {z : Var} {n : Name} {e e' : Expr}
    (h : instVar z n e = some e') :
    exprRank ρ e' = exprRank ρ e := by
  simp only [instVar, Option.map_eq_some'] at h
  rcases h with ⟨e₁, he₁, rfl⟩
  rw [exprRank_dropVacuous, exprRank_applyWordMap ρ e _ e₁ he₁]

lemma exprRank_substHole_go_le (x : HoleId) (filler : Expr) (offset : Nat) :
    ∀ (e : Expr) (ρ : HoleId → Ordinal.{0}) (e' : Expr),
      Disjoint e.boundHoles filler.freeHoles →
      substHole.go x filler offset e = some e' →
      exprRank ρ e' ≤ exprRank (Function.update ρ x (exprRank ρ filler)) e
  | .atom _ _, _, _, _, h => by cases h; exact le_refl 1
  | .jointNeg es, ρ, e', hDisj, h => by
      simp only [substHole.go, Option.map_eq_some'] at h
      rcases h with ⟨es', hes', rfl⟩
      exact add_le_add_right (goList_le x filler offset es ρ es' hDisj hes') 1
  | .absNeg z body, ρ, e', hDisj, h => by
      simp only [substHole.go, Option.map_eq_some'] at h
      rcases h with ⟨body', hbody', rfl⟩
      exact add_le_add_right (exprRank_substHole_go_le x filler offset body ρ body' hDisj hbody') 1
  | .hole y μ, ρ, e', _, h => by
      simp only [substHole.go] at h
      split_ifs at h with hyx
      · subst hyx
        rw [exprRank_applyWordMap ρ _ _ e' h, exprRank_freshenBinders]
        simp [exprRank]
      · cases h
        simp [exprRank, hyx]
  | .series b y c, ρ, e', hDisj, h => by
      simp only [Expr.boundHoles, Finset.disjoint_insert_left, Finset.disjoint_union_left] at hDisj
      rcases hDisj with ⟨hyNotIn, hDisjB, hDisjC⟩
      simp only [substHole.go, Option.bind_eq_some] at h
      rcases h with ⟨b', hb', hRest⟩
      have hRankB := exprRank_substHole_go_le x filler offset b ρ b' hDisjB hb'
      split_ifs at hRest with hyx
      · subst hyx
        cases hRest
        simp only [exprRank]
        rw [Ordinal.lsub_le_iff]
        intro m
        have hIter :
            (fun α => exprRank (Function.update ρ y α) c)^[m] (exprRank ρ b') ≤
            (fun α => exprRank (Function.update (Function.update ρ y (exprRank ρ filler)) y α) c)^[m]
              (exprRank (Function.update ρ y (exprRank ρ filler)) b) := by
          induction m with
          | zero => exact hRankB
          | succ m ih =>
              simp only [Function.iterate_succ_apply', Function.update_idem]
              refine exprRank_mono (fun z => ?_) c
              by_cases hzy : z = y
              · subst hzy; simp [ih]
              · simp [hzy]
        exact lt_of_le_of_lt hIter (Ordinal.lt_lsub _ m)
      · simp only [Option.map_eq_some'] at hRest
        rcases hRest with ⟨c', hc', rfl⟩
        simp only [exprRank]
        rw [Ordinal.lsub_le_iff]
        intro m
        have hStep : ∀ α : Ordinal.{0},
            exprRank (Function.update ρ y α) c' ≤
            exprRank (Function.update (Function.update ρ x (exprRank ρ filler)) y α) c := by
          intro α
          have h1 := exprRank_substHole_go_le x filler offset c (Function.update ρ y α) c' hDisjC hc'
          have hFiller : exprRank (Function.update ρ y α) filler = exprRank ρ filler := by
            refine exprRank_eq_of_freeHoles filler (fun z hz => ?_)
            have hzy : z ≠ y := fun heq => hyNotIn (heq ▸ hz)
            simp [hzy]
          rw [hFiller, Function.update_comm hyx] at h1
          exact h1
        have hIter :
            (fun α => exprRank (Function.update ρ y α) c')^[m] (exprRank ρ b') ≤
            (fun α => exprRank (Function.update (Function.update ρ x (exprRank ρ filler)) y α) c)^[m]
              (exprRank (Function.update ρ x (exprRank ρ filler)) b) := by
          induction m with
          | zero => exact hRankB
          | succ m ih =>
              simp only [Function.iterate_succ_apply']
              refine (hStep _).trans (exprRank_mono (fun z => ?_) c)
              by_cases hzy : z = y
              · subst hzy; simp [ih]
              · simp [hzy]
        exact lt_of_le_of_lt hIter (Ordinal.lt_lsub _ m)
where
  goList_le (x : HoleId) (filler : Expr) (offset : Nat) :
      ∀ (es : List Expr) (ρ : HoleId → Ordinal.{0}) (es' : List Expr),
        Disjoint (Expr.boundHoles.boundHolesList es) filler.freeHoles →
        substHole.goList x filler offset es = some es' →
        exprRank.listMaxRank ρ es' ≤
          exprRank.listMaxRank (Function.update ρ x (exprRank ρ filler)) es
  | [], _, _, _, h => by cases h; exact le_refl 0
  | e :: es, ρ, es', hDisj, h => by
      simp only [Expr.boundHoles.boundHolesList, Finset.disjoint_union_left] at hDisj
      simp only [substHole.goList, Option.bind_eq_some, Option.map_eq_some'] at h
      rcases h with ⟨e', he', tl', htl', rfl⟩
      exact max_le_max
        (exprRank_substHole_go_le x filler offset e ρ e' hDisj.1 he')
        (goList_le x filler offset es ρ tl' hDisj.2 htl')

/-- Every closed operational term `T_m` has strictly smaller ordinal rank than `[B, x, C]` (C.8). -/
theorem exprRank_seriesTerm_lt {base step : Expr} {x : HoleId}
    (hClosed : ∀ m tm, seriesTerm base x step m = some tm → tm.freeHoles = ∅)
    {m : Nat} {tm : Expr} (htm : seriesTerm base x step m = some tm) :
    exprRank (fun _ => 0) tm < exprRank (fun _ => 0) (.series base x step) := by
  have hLe : ∀ k tk, seriesTerm base x step k = some tk →
      exprRank (fun _ => 0) tk ≤
        (fun α => exprRank (Function.update (fun _ => 0) x α) step)^[k]
          (exprRank (fun _ => 0) base) := by
    intro k
    induction k with
    | zero =>
        intro tk htk; cases htk; exact le_refl _
    | succ k ih =>
        intro tk htk
        simp only [seriesTerm, Option.bind_eq_some] at htk
        rcases htk with ⟨tprev, htprev, hsub⟩
        simp only [substHole, Option.map_eq_some'] at hsub
        rcases hsub with ⟨raw, hraw, rfl⟩
        rw [exprRank_dropVacuous]
        have hDisj : Disjoint step.boundHoles tprev.freeHoles := by
          rw [hClosed k tprev htprev]; exact Finset.disjoint_empty_right _
        have h1 := exprRank_substHole_go_le x tprev _ step (fun _ => 0) raw hDisj hraw
        have h2 := ih tprev htprev
        simp only [Function.iterate_succ_apply']
        refine h1.trans (exprRank_mono (fun z => ?_) step)
        by_cases hzx : z = x
        · subst hzx; simp [h2]
        · simp [hzx]
  exact lt_of_le_of_lt (hLe m tm htm) (Ordinal.lt_lsub _ m)

/-- Successor arithmetic in the notation used by `exprRank`. -/
lemma ordinal_lt_add_one (a : Ordinal.{0}) : a < a + 1 := by
  simpa only [Order.succ_eq_add_one] using (Order.lt_succ a)

/-- Closed reference truth evaluation by well-founded transfinite recursion on `exprRank` (C.8).
    Implements total valuation on map-admissible signs with C-nv and N+ filtering. -/
noncomputable def refEval {M F : Frame} (NM : FrameNotation M) (NF : FrameNotation F)
    (χ : F.World) (e : Expr) : Bool :=
  open Classical in
  let step : (r : Ordinal.{0}) →
      ((r' : Ordinal.{0}) → r' < r → { e : Expr // exprRank (fun _ => 0) e ≤ r' } → Bool) →
      { e : Expr // exprRank (fun _ => 0) e ≤ r } → Bool :=
    fun r rec ⟨expr, hle⟩ =>
      match expr with
      | .atom f args =>
          decide (∃ (fm : F.Form) (os : List F.Obj) (st : F.State),
            (match f with | .name n => NF.denoteForm n = some fm | .var _ => False) ∧
            ∃ hlen : args.length = os.length,
            (∀ i : Fin args.length,
              match args[i] with
              | .name n => NF.denoteObj n = some (os[i.1]'(by omega))
              | .var _  => False) ∧
            HasAtomicState NF fm os st ∧
            χ st = true)
      | .jointNeg es =>
          decide (∀ (e' : Expr) (he' : e' ∈ es),
            rec (exprRank (fun _ => 0) e')
                (lt_of_le_of_lt
                  (by
                    have := exprRank_le_listMaxRank (fun _ => 0) he'
                    exact this)
                  (lt_of_lt_of_le (ordinal_lt_add_one _) hle))
                ⟨e', le_refl _⟩ = false)
      | .absNeg z body =>
          if .var z ∈ body.freeWords then
            match z.sort with
            | .obj =>
                decide (∀ o : F.Obj,
                  -- N+ exclusion: `o` is not denoted by any name in `body`
                  (∀ n ∈ namesOf body, NF.denoteObj n ≠ some o) →
                  ∀ (inst : Expr) (hInst : instVar z (NF.nameOfObj o) body = some inst),
                  -- C-nv: own-instance sense filter
                  HasSense NM NF inst →
                  rec (exprRank (fun _ => 0) inst)
                      (by
                        rw [exprRank_instVar (fun _ => 0) hInst]
                        exact lt_of_lt_of_le (ordinal_lt_add_one _) hle)
                      ⟨inst, le_refl _⟩ = false)
            | .form k =>
                decide (∀ fm : F.Form, NF.arity fm = k →
                  (∀ n ∈ namesOf body, NF.denoteForm n ≠ some fm) →
                  ∀ (inst : Expr) (hInst : instVar z (NF.nameOfForm fm) body = some inst),
                  HasSense NM NF inst →
                  rec (exprRank (fun _ => 0) inst)
                      (by
                        rw [exprRank_instVar (fun _ => 0) hInst]
                        exact lt_of_lt_of_le (ordinal_lt_add_one _) hle)
                      ⟨inst, le_refl _⟩ = false)
          else
            -- Vacuous abstraction: N over singleton {body} = ¬body (C.1, C.6)
            !(rec (exprRank (fun _ => 0) body)
                (lt_of_lt_of_le (ordinal_lt_add_one _) hle)
                ⟨body, le_refl _⟩)
      | .hole _ _ => false
      | .series base x stepExpr =>
          decide (∀ (hClosed : ∀ m tm, seriesTerm base x stepExpr m = some tm → tm.freeHoles = ∅),
            ∀ (m : Nat) (tm : Expr) (htm : seriesTerm base x stepExpr m = some tm),
            HasSense NM NF tm →
            rec (exprRank (fun _ => 0) tm)
                (lt_of_lt_of_le (exprRank_seriesTerm_lt hClosed htm) hle)
                ⟨tm, le_refl _⟩ = false)
  WellFounded.fix (wellFounded_lt (α := Ordinal.{0})) step
    (exprRank (fun _ => 0) e) ⟨e, le_refl _⟩

/-! ### 3.5 Derivation D10 (← A7, A6s, S3, A6a, A4, A8) -/

/-- Helper: `HasSlotMap` on the same `(f, k)` implies `SameSlotMap`. -/
lemma sameSlotMap_of_hasSlotMap {F : Frame} {a b : F.State} {f : F.Form}
    {k : F.Slot f → Option F.Obj}
    (ha : F.HasSlotMap a f k) (hb : F.HasSlotMap b f k) :
    F.SameSlotMap a b := by
  rcases ha with ⟨hfa, hka⟩
  rcases hb with ⟨hfb, hkb⟩
  refine ⟨hfa.trans hfb.symm, fun p => ?_⟩
  rw [hka p, hkb ((hfa.trans hfb.symm) ▸ p)]
  have h : hfb ▸ ((hfa.trans hfb.symm) ▸ p) = hfa ▸ p := by
    subst hfa; subst hfb; rfl
  rw [h]

/-- **D10**: Every possible finite sign medium `D ⊆ M` admits a projection into `F`
    (with its own sense at a world of `Λ`) that satisfies hereditary `A6s`.
    Proof follows Note 21: A6a embeds `D` into `𝔸`; A4 supplies a world; A7 gives a
    cycle-free picture `P` depicting `emb(D)`; D2 + A6a invert `P` into a picture
    `P_inv` on `D`, and hereditary A6s on `P` rules out cycles in `P_inv`. -/
theorem D10 {S : TLPStructure} (h : IsTLPModel S)
    (D : Finset S.M.State) (hDne : D.Nonempty) :
    ∃ (emb : Frame.Emb S.M S.F),
      (∀ (χ : S.Λ) (m : S.M.State), S.μ χ m = χ.1 (emb.mapState m)) ∧
      ∃ (P_inv : Picture S.M S.F),
        P_inv.D = D ∧
        (∀ D' : Finset S.M.State, D'.Nonempty → (hSub : D' ⊆ P_inv.D) →
          open Classical in
          D'.attach.image (fun d => P_inv.r ⟨d.1, hSub d.2⟩) ≠ D'.image emb.mapState) ∧
        (∃ (χ : S.Λ) (s : S.F.FinSituation), P_inv.hasSenseAt (S.μ χ) s) := by
  classical
  rcases h.A6a with ⟨emb, hμ⟩
  -- 1. Embed D into 𝔸 as a nonempty finite situation s (A6a, A4)
  let K : Finset S.F.State := D.image emb.mapState
  have hKne : K.Nonempty := hDne.image emb.mapState
  let sK : S.F.FinSituation := ⟨K, hKne, fun _ => true⟩
  -- 2. Apply A7 to obtain a picture P depicting sK
  rcases h.A7 sK with ⟨P, hP, _, hDom, _⟩
  have hrInj : Function.Injective P.r := CoreDerivations.Picture.r_injective_of_D2 h emb P
  -- 3. Build the bijection φ : D ≃ P.D such that P.r (φ d) = emb.mapState d.1
  have hEx : ∀ d : D, ∃ e : P.D, P.r e = emb.mapState d.1 := by
    intro d
    have hMem : emb.mapState d.1 ∈ P.D.attach.image P.r := by
      rw [← hDom]
      exact Finset.mem_image_of_mem emb.mapState d.2
    rcases Finset.mem_image.mp hMem with ⟨e, _, he⟩
    exact ⟨e, he⟩
  let φfun : D → P.D := fun d => Classical.choose (hEx d)
  have hφ : ∀ d : D, P.r (φfun d) = emb.mapState d.1 :=
    fun d => Classical.choose_spec (hEx d)
  have hφInj : Function.Injective φfun := by
    intro d₁ d₂ heq
    have : emb.mapState d₁.1 = emb.mapState d₂.1 := by rw [← hφ d₁, ← hφ d₂, heq]
    exact Subtype.ext (emb.mapState.injective this)
  have hφSurj : Function.Surjective φfun := by
    intro e
    have hMem : P.r e ∈ K := by
      rw [hDom]; exact Finset.mem_image_of_mem P.r (Finset.mem_attach P.D e)
    rcases Finset.mem_image.mp hMem with ⟨d, hd, hde⟩
    refine ⟨⟨d, hd⟩, hrInj ?_⟩
    rw [hφ ⟨d, hd⟩, hde]
  let φ : D ≃ P.D := Equiv.ofBijective φfun ⟨hφInj, hφSurj⟩
  -- 4. Invert P.τForm on token forms of D
  have hFormMatch : ∀ d : D,
      P.τForm ⟨S.M.formOf (φ d).1, S.M.mem_tokForms (φ d).2⟩ =
        emb.mapForm (S.M.formOf d.1) := by
    intro d
    have hc1 := P.r_compat (φ d)
    rw [hφ d] at hc1
    have hc2 := emb.map_κ d.1
    rcases Frame.hasSlotMap_eq hc1 hc2 with ⟨hf, _⟩
    exact hf
  have hExForm : ∀ f : S.M.tokForms D, ∃ f' : S.M.tokForms P.D,
      P.τForm f' = emb.mapForm f.1 := by
    rintro ⟨f, d, hd, rfl⟩
    exact ⟨⟨S.M.formOf (φ ⟨d, hd⟩).1, S.M.mem_tokForms (φ ⟨d, hd⟩).2⟩, hFormMatch ⟨d, hd⟩⟩
  let ψForm : S.M.tokForms D → S.M.tokForms P.D := fun f => Classical.choose (hExForm f)
  have hψForm : ∀ f, P.τForm (ψForm f) = emb.mapForm f.1 :=
    fun f => Classical.choose_spec (hExForm f)
  have hψFormInj : Function.Injective ψForm := by
    intro f₁ f₂ heq
    have : emb.mapForm f₁.1 = emb.mapForm f₂.1 := by rw [← hψForm f₁, ← hψForm f₂, heq]
    exact Subtype.ext (emb.mapForm.injective this)
  let τFormInv : S.M.tokForms D ↪ S.F.Form :=
    ⟨fun f => emb.mapForm (ψForm f).1,
     fun f₁ f₂ heq => hψFormInj (Subtype.ext (emb.mapForm.injective heq))⟩
  -- 5. Invert P.τSlot on token forms of D
  let τSlotInv : (f : S.M.tokForms D) → S.M.Slot f.1 ≃ S.F.Slot (τFormInv f) := fun f =>
    (emb.mapSlot f.1).trans
      ((Equiv.cast (congrArg S.F.Slot (hψForm f).symm)).trans
        ((P.τSlot (ψForm f)).symm.trans (emb.mapSlot (ψForm f).1)))
  -- 6. Invert P.ρ on token objects of D
  have hExObj : ∀ o : S.M.tokObjs D, ∃ o' : S.M.tokObjs P.D,
      P.ρ o' = emb.mapObj o.1 := by
    rintro ⟨o, d, hd, p, hp⟩
    let dSub : D := ⟨d, hd⟩
    have hc1 := P.r_compat (φ dSub)
    rw [hφ dSub] at hc1
    have hc2 := emb.map_κ d
    rcases Frame.hasSlotMap_eq hc2 hc1 with ⟨hf, hq⟩
    have hstep := hq (emb.mapSlot (S.M.formOf d) p)
    rw [Equiv.symm_apply_apply, hp] at hstep
    simp only [Option.map_some', Frame.projSlotMap] at hstep
    rcases mapOptionMem_eq_some.mp hstep.symm with ⟨m, hm, hρm⟩
    exact ⟨⟨m, (φ dSub).1, (φ dSub).2, _, hm⟩, hρm⟩
  let ψObj : S.M.tokObjs D → S.M.tokObjs P.D := fun o => Classical.choose (hExObj o)
  have hψObj : ∀ o, P.ρ (ψObj o) = emb.mapObj o.1 :=
    fun o => Classical.choose_spec (hExObj o)
  have hψObjInj : Function.Injective ψObj := by
    intro o₁ o₂ heq
    have : emb.mapObj o₁.1 = emb.mapObj o₂.1 := by rw [← hψObj o₁, ← hψObj o₂, heq]
    exact Subtype.ext (emb.mapObj.injective this)
  let ρInv : S.M.tokObjs D → S.F.Obj := fun o => emb.mapObj (ψObj o).1
  have hρInvInj : Function.Injective ρInv :=
    fun o₁ o₂ heq => hψObjInj (Subtype.ext (emb.mapObj.injective heq))
  -- 7. Compatibility of r_inv(d) = emb.mapState (φ d).1 with (ρInv, τFormInv, τSlotInv)
  let rInv : D → S.F.State := fun d => emb.mapState (φ d).1
  have hψForm_eq : ∀ d : D,
      ψForm ⟨S.M.formOf d.1, S.M.mem_tokForms d.2⟩ =
        ⟨S.M.formOf (φ d).1, S.M.mem_tokForms (φ d).2⟩ := by
    intro d
    apply P.τForm.injective
    rw [hψForm, hFormMatch d]
  have hrCompat : ∀ d : D,
      S.F.HasSlotMap (rInv d) (τFormInv ⟨S.M.formOf d.1, S.M.mem_tokForms d.2⟩)
        (Frame.projSlotMap D ρInv τFormInv τSlotInv d) := by
    intro d
    let fd : S.M.tokForms D := ⟨S.M.formOf d.1, S.M.mem_tokForms d.2⟩
    let fe : S.M.tokForms P.D := ⟨S.M.formOf (φ d).1, S.M.mem_tokForms (φ d).2⟩
    have hfd : ψForm fd = fe := hψForm_eq d
    rcases emb.map_κ (φ d).1 with ⟨hFormE, hκE⟩
    have hFormGoal : S.F.formOf (rInv d) = τFormInv fd := by
      change S.F.formOf (emb.mapState (φ d).1) = emb.mapForm (ψForm fd).1
      rw [hFormE, hfd]
    refine ⟨hFormGoal, fun q => ?_⟩
    rw [hκE q]
    dsimp only [Frame.projSlotMap]
    set sM : S.M.Slot (S.M.formOf d.1) := (τSlotInv fd).symm (hFormGoal ▸ q)
    set sE : S.M.Slot (S.M.formOf (φ d).1) := (emb.mapSlot (S.M.formOf (φ d).1)).symm (hFormE ▸ q)
    -- Relate κ_M(d, sM) and κ_M(φ d, sE) through P.r (φ d) = emb (d)
    have hκRel : (S.M.κ d.1 sM).map emb.mapObj =
        mapOptionMem (S.M.κ (φ d).1 sE) (fun o ho => ⟨(φ d).1, (φ d).2, sE, ho⟩) P.ρ := by
      have hc1 := P.r_compat (φ d)
      rw [hφ d] at hc1
      have hc2 := emb.map_κ d.1
      rcases Frame.hasSlotMap_eq hc2 hc1 with ⟨hf, hq⟩
      have hStep := hq (emb.mapSlot (S.M.formOf d.1) sM)
      rw [Equiv.symm_apply_apply] at hStep
      dsimp only [Frame.projSlotMap] at hStep
      -- Verify the slot transports align identically
      have hSlotEq : (P.τSlot fe).symm (hf ▸ (emb.mapSlot (S.M.formOf d.1) sM)) = sE := by
        dsimp only [sM, sE, τSlotInv]
        simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        have hEqSub : ∀ (f' : S.M.tokForms P.D) (hEqF : f' = fe)
            (h1 : emb.mapForm fd.1 = P.τForm f') (h2 : emb.mapForm fd.1 = P.τForm fe)
            (h3 : S.F.formOf (rInv d) = emb.mapForm f'.1)
            (h4 : S.F.formOf (rInv d) = emb.mapForm fe.1)
            (u : S.F.Slot (S.F.formOf (rInv d))),
            (P.τSlot fe).symm (h2 ▸ ((Equiv.cast (congrArg S.F.Slot h1.symm)).symm
              ((P.τSlot f') ((emb.mapSlot f'.1).symm (h3 ▸ u))))) =
              (emb.mapSlot fe.1).symm (h4 ▸ u) := by
          intro f' hEqF h1 h2 h3 h4 u
          subst f'
          -- Proof irrelevance identifies the two transports at the same indices.
          simp
        exact hEqSub (ψForm fd) hfd (hψForm fd).symm hf hFormGoal hFormE q
      rw [hSlotEq] at hStep
      exact hStep
    cases hdm : S.M.κ d.1 sM with
    | none =>
        rw [hdm] at hκRel
        cases hem : S.M.κ (φ d).1 sE with
        | none => rfl
        | some o' =>
            rw [hem] at hκRel
            simp [mapOptionMem] at hκRel
    | some o =>
        rw [hdm] at hκRel
        cases hem : S.M.κ (φ d).1 sE with
        | none =>
            rw [hem] at hκRel
            simp [mapOptionMem] at hκRel
        | some o' =>
            rw [hem] at hκRel
            simp only [Option.map_some', mapOptionMem, Option.some.injEq] at hκRel
            -- Now P.ρ ⟨o', …⟩ = emb.mapObj o = P.ρ (ψObj ⟨o, …⟩), so o' = (ψObj ⟨o, …⟩).1
            have hObjEq : (⟨o', (φ d).1, (φ d).2, sE, hem⟩ : S.M.tokObjs P.D) =
                ψObj ⟨o, d.1, d.2, sM, hdm⟩ :=
              P.ρ_inj (hκRel.symm.trans (hψObj ⟨o, d.1, d.2, sM, hdm⟩).symm)
            simp only [Option.map_some', mapOptionMem, ρInv]
            exact congrArg (fun x : S.M.tokObjs P.D => some (emb.mapObj x.1)) hObjEq
  -- 8. Assemble P_inv (uniqueness via D2)
  let P_inv : Picture S.M S.F :=
    { D        := D
      nonempty := hDne
      ρ        := ρInv
      ρ_inj    := hρInvInj
      τForm    := τFormInv
      τSlot    := τSlotInv
      r        := rInv
      r_compat := hrCompat
      r_unique := fun d a ha =>
        CoreDerivations.D2 h (sameSlotMap_of_hasSlotMap ha (hrCompat d)) }
  -- 9. Hereditary A6s on P_inv follows from hereditary A6s on P
  have hA6sInv : ∀ D' : Finset S.M.State, D'.Nonempty → (hSub : D' ⊆ P_inv.D) →
      D'.attach.image (fun d => P_inv.r ⟨d.1, hSub d.2⟩) ≠ D'.image emb.mapState := by
    intro D' hD'ne hSub hCycle
    let E' : Finset S.M.State := D'.attach.image (fun d => (φ ⟨d.1, hSub d.2⟩).1)
    have hE'ne : E'.Nonempty := by
      rcases hD'ne with ⟨x, hx⟩
      exact ⟨(φ ⟨x, hSub hx⟩).1, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩
    have hE'Sub : E' ⊆ P.D := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨d, _, rfl⟩
      exact (φ ⟨d.1, hSub d.2⟩).2
    have hCycleP : E'.attach.image (fun e => P.r ⟨e.1, hE'Sub e.2⟩) = E'.image emb.mapState := by
      ext st
      constructor
      · intro hst
        rcases Finset.mem_image.mp hst with ⟨⟨e, he⟩, _, rfl⟩
        rcases Finset.mem_image.mp he with ⟨⟨d, hd⟩, _, hde⟩
        have heq : (⟨e, hE'Sub he⟩ : P.D) = φ ⟨d, hSub hd⟩ := Subtype.ext hde.symm
        rw [heq, hφ ⟨d, hSub hd⟩]
        have hInD' : emb.mapState d ∈ D'.image emb.mapState :=
          Finset.mem_image_of_mem emb.mapState hd
        rw [← hCycle] at hInD'
        rcases Finset.mem_image.mp hInD' with ⟨⟨d', hd'⟩, _, hEqR⟩
        refine Finset.mem_image.mpr ⟨(φ ⟨d', hSub hd'⟩).1, ?_, hEqR⟩
        exact Finset.mem_image.mpr ⟨⟨d', hd'⟩, Finset.mem_attach _ _, rfl⟩
      · intro hst
        rcases Finset.mem_image.mp hst with ⟨e, he, rfl⟩
        rcases Finset.mem_image.mp he with ⟨⟨d, hd⟩, _, rfl⟩
        have hInR : emb.mapState (φ ⟨d, hSub hd⟩).1 ∈
            D'.attach.image (fun d => P_inv.r ⟨d.1, hSub d.2⟩) :=
          Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩
        rw [hCycle] at hInR
        rcases Finset.mem_image.mp hInR with ⟨d', hd', hEqEmb⟩
        have hMemE' : (φ ⟨d', hSub hd'⟩).1 ∈ E' :=
          Finset.mem_image.mpr ⟨⟨d', hd'⟩, Finset.mem_attach _ _, rfl⟩
        refine Finset.mem_image.mpr ⟨⟨(φ ⟨d', hSub hd'⟩).1, hMemE'⟩, Finset.mem_attach _ _, ?_⟩
        rw [hφ ⟨d', hSub hd'⟩, hEqEmb]
    exact h.A6s emb hμ P hP E' hE'ne hE'Sub hCycleP
  -- 10. Witness a world χ ∈ Λ (via A4) and sense situation s for P_inv
  have hAllTrue : (fun _ : S.F.State => true) ∈ S.Λ := by rw [h.A4]; trivial
  let χ : S.Λ := ⟨fun _ => true, hAllTrue⟩
  let sInv : S.F.FinSituation :=
    ⟨P_inv.D.attach.image P_inv.r,
     by
       rcases hDne with ⟨d, hd⟩
       exact ⟨P_inv.r ⟨d, hd⟩, Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩⟩,
     fun _ => true⟩
  have hSense : P_inv.hasSenseAt (S.μ χ) sInv := by
    refine ⟨rfl, fun d _ => ?_⟩
    rw [hμ χ d.1]; rfl
  exact ⟨emb, hμ, P_inv, rfl, hA6sInv, χ, sInv, hSense⟩

end Semantics
end TLP



/-! ============================================================================
    SECTION 4: THE MODEL Φ, Aut(Φ), D.1–D.2 (A17), D.4 (A16), AND D.5
    ============================================================================ -/

namespace TLP
namespace ModelPhi

open Syntax Semantics

/-! ### 4.1 Frame Φ and Effective Notation (Appendix A, C.1) -/

/-- Objects of Φ: hubs `h, h', a, b` and leaves `o i` (representing `o_{i+1}`, `i ≥ 0`). -/
inductive PhiObj where
  | h | h' | a | b
  | o (i : Nat)
  deriving DecidableEq, Repr

/-- Forms of Φ: `R i` (representing `R_{i+1}`) and markers `marker i j` (`f_{i+1, j+1}`). -/
inductive PhiForm where
  | R (i : Nat)
  | marker (i : Nat) (j : Fin (i + 1))
  deriving DecidableEq, Repr

/-- States of affairs 𝔸 of Φ. -/
inductive PhiState where
  | rAB (i : Nat)
  | rBA (i : Nat)
  | rHO (i : Nat)
  | mHO (i : Nat) (j : Fin (i + 1))
  deriving DecidableEq, Repr

def PhiState.unitIdx : PhiState → Nat
  | .rAB i   => i
  | .rBA i   => i
  | .rHO i   => i
  | .mHO i _ => i

def PhiState.formOf : PhiState → PhiForm
  | .rAB i   => .R i
  | .rBA i   => .R i
  | .rHO i   => .R i
  | .mHO i j => .marker i j

def PhiState.κ : (a : PhiState) → Fin 2 → Option PhiObj
  | .rAB _, ⟨0, _⟩   => some .a
  | .rAB _, ⟨1, _⟩   => some .b
  | .rBA _, ⟨0, _⟩   => some .b
  | .rBA _, ⟨1, _⟩   => some .a
  | .rHO _, ⟨0, _⟩   => some .h
  | .rHO i, ⟨1, _⟩   => some (.o i)
  | .mHO _ _, ⟨0, _⟩ => some .h'
  | .mHO i _, ⟨1, _⟩ => some (.o i)

/-- The frame Φ of Appendix A. -/
def PhiFrame : Frame.{0} where
  Obj    := PhiObj
  Form   := PhiForm
  Slot   := fun _ => Fin 2
  State  := PhiState
  formOf := PhiState.formOf
  κ      := PhiState.κ

lemma PhiFrame_D2 {s₁ s₂ : PhiState} (h : PhiFrame.SameSlotMap s₁ s₂) : s₁ = s₂ := by
  rcases h with ⟨hForm, hκ⟩
  have h0 := hκ 0
  have h1 := hκ 1
  cases s₁ <;> cases s₂ <;> simp [PhiFrame, PhiState.formOf] at hForm <;>
    (try subst hForm) <;> simp [PhiFrame, PhiState.κ] at h0 h1 ⊢

/-- Effective naming of objects of Φ. -/
def nameOfPhiObj : PhiObj → Name
  | .h   => ⟨0, .obj⟩
  | .h'  => ⟨1, .obj⟩
  | .a   => ⟨2, .obj⟩
  | .b   => ⟨3, .obj⟩
  | .o i => ⟨i + 4, .obj⟩

def denotePhiObj (n : Name) : Option PhiObj :=
  if n.sort = .obj then
    match n.id with
    | 0     => some .h
    | 1     => some .h'
    | 2     => some .a
    | 3     => some .b
    | k + 4 => some (.o k)
  else none

/-- Effective naming of forms of Φ via `Nat.pair`. -/
def nameOfPhiForm : PhiForm → Name
  | .R i        => ⟨2 * i, .form 2⟩
  | .marker i j => ⟨2 * Nat.pair i j.1 + 1, .form 2⟩

def denotePhiForm (n : Name) : Option PhiForm :=
  if n.sort = .form 2 then
    if n.id % 2 = 0 then
      some (.R (n.id / 2))
    else
      let p := Nat.unpair (n.id / 2)
      if h : p.2 < p.1 + 1 then some (.marker p.1 ⟨p.2, h⟩) else none
  else none

lemma denotePhiObj_nameOf (o : PhiObj) : denotePhiObj (nameOfPhiObj o) = some o := by
  cases o <;> rfl

lemma denotePhiObj_inj {n₁ n₂ : Name} {o : PhiObj}
    (h₁ : denotePhiObj n₁ = some o) (h₂ : denotePhiObj n₂ = some o) : n₁ = n₂ := by
  unfold denotePhiObj at h₁ h₂
  split_ifs at h₁ h₂ with hs₁ hs₂
  rcases n₁ with ⟨id₁, s₁⟩; rcases n₂ with ⟨id₂, s₂⟩
  dsimp at hs₁ hs₂ h₁ h₂
  subst hs₁; subst hs₂
  match id₁, id₂, h₁, h₂ with
  | 0, 0, _, _         => rfl
  | 1, 1, _, _         => rfl
  | 2, 2, _, _         => rfl
  | 3, 3, _, _         => rfl
  | k₁ + 4, k₂ + 4, h₁, h₂ =>
      simp only [Option.some.injEq, PhiObj.o.injEq] at h₁ h₂
      have : k₁ = k₂ := by cases h₁; cases h₂; rfl
      rw [this]
  | 0, 1, h₁, h₂ | 0, 2, h₁, h₂ | 0, 3, h₁, h₂ | 0, _ + 4, h₁, h₂
  | 1, 0, h₁, h₂ | 1, 2, h₁, h₂ | 1, 3, h₁, h₂ | 1, _ + 4, h₁, h₂
  | 2, 0, h₁, h₂ | 2, 1, h₁, h₂ | 2, 3, h₁, h₂ | 2, _ + 4, h₁, h₂
  | 3, 0, h₁, h₂ | 3, 1, h₁, h₂ | 3, 2, h₁, h₂ | 3, _ + 4, h₁, h₂
  | _ + 4, 0, h₁, h₂ | _ + 4, 1, h₁, h₂ | _ + 4, 2, h₁, h₂ | _ + 4, 3, h₁, h₂ =>
      cases h₁; cases h₂

lemma denotePhiForm_nameOf (f : PhiForm) : denotePhiForm (nameOfPhiForm f) = some f := by
  cases f with
  | R i =>
      simp [nameOfPhiForm, denotePhiForm]
  | marker i j =>
      simp only [nameOfPhiForm, denotePhiForm, ↓reduceIte]
      have hMod : (2 * Nat.pair i j.1 + 1) % 2 ≠ 0 := by omega
      have hDiv : (2 * Nat.pair i j.1 + 1) / 2 = Nat.pair i j.1 := by omega
      simp [hMod, hDiv, Nat.unpair_pair, j.2]

lemma denotePhiForm_inj {n₁ n₂ : Name} {f : PhiForm}
    (h₁ : denotePhiForm n₁ = some f) (h₂ : denotePhiForm n₂ = some f) : n₁ = n₂ := by
  unfold denotePhiForm at h₁ h₂
  split_ifs at h₁ h₂ with hs₁ hmod₁ hs₂ hmod₂ hlt₂ hs₂' hmod₂' hlt₁ hlt₂'
  all_goals
    rcases n₁ with ⟨id₁, s₁⟩; rcases n₂ with ⟨id₂, s₂⟩
    dsimp at *
    try (cases h₁; cases h₂)
  · subst hs₁; subst hs₂
    cases h₁; cases h₂
    have : id₁ = id₂ := by omega
    rw [this]
  · subst hs₁; subst hs₂'
    have hEq : PhiForm.marker (Nat.unpair (id₁ / 2)).1 ⟨(Nat.unpair (id₁ / 2)).2, hlt₁⟩ =
        PhiForm.marker (Nat.unpair (id₂ / 2)).1 ⟨(Nat.unpair (id₂ / 2)).2, hlt₂'⟩ := by
      rw [← Option.some_inj.mp h₁, Option.some_inj.mp h₂]
    injection hEq with hFst hSnd
    have hPair : Nat.unpair (id₁ / 2) = Nat.unpair (id₂ / 2) :=
      Prod.ext hFst (by simpa [Fin.ext_iff] using hSnd)
    have hDiv : id₁ / 2 = id₂ / 2 := by
      have := congrArg (fun p => Nat.pair p.1 p.2) hPair
      simpa [Nat.pair_unpair] using this
    have : id₁ = id₂ := by omega
    rw [this]

/-- Ordered frame notation for Φ. -/
def phiNotation : FrameNotation PhiFrame where
  arity           := fun _ => 2
  slotEquiv       := fun _ => Equiv.refl (Fin 2)
  denoteObj       := denotePhiObj
  denoteForm      := denotePhiForm
  obj_sort        := fun n o h => by unfold denotePhiObj at h; split_ifs at h with hs; exact hs
  form_sort       := fun n f h => by unfold denotePhiForm at h; split_ifs at h with hs; exact hs
  obj_inj         := fun _ _ _ h₁ h₂ => denotePhiObj_inj h₁ h₂
  form_inj        := fun _ _ _ h₁ h₂ => denotePhiForm_inj h₁ h₂
  nameOfObj       := nameOfPhiObj
  nameOfForm      := nameOfPhiForm
  denote_nameObj  := denotePhiObj_nameOf
  denote_nameForm := denotePhiForm_nameOf

/-- Exact characterization of atomic states in Φ. -/
lemma hasAtomicState_phi_iff (f : PhiForm) (x y : PhiObj) (st : PhiState) :
    HasAtomicState phiNotation f [x, y] st ↔
      (∃ i, f = .R i ∧ x = .a ∧ y = .b ∧ st = .rAB i) ∨
      (∃ i, f = .R i ∧ x = .b ∧ y = .a ∧ st = .rBA i) ∨
      (∃ i, f = .R i ∧ x = .h ∧ y = .o i ∧ st = .rHO i) ∨
      (∃ i j, f = .marker i j ∧ x = .h' ∧ y = .o i ∧ st = .mHO i j) := by
  constructor
  · rintro ⟨_, hForm, hκ⟩
    have h0 := hκ 0
    have h1 := hκ 1
    cases st with
    | rAB i =>
        simp [PhiFrame, PhiState.formOf, PhiState.κ, listSlotMap, phiNotation] at hForm h0 h1
        exact Or.inl ⟨i, hForm.symm, h0.symm, h1.symm, rfl⟩
    | rBA i =>
        simp [PhiFrame, PhiState.formOf, PhiState.κ, listSlotMap, phiNotation] at hForm h0 h1
        exact Or.inr (Or.inl ⟨i, hForm.symm, h0.symm, h1.symm, rfl⟩)
    | rHO i =>
        simp [PhiFrame, PhiState.formOf, PhiState.κ, listSlotMap, phiNotation] at hForm h0 h1
        exact Or.inr (Or.inr (Or.inl ⟨i, hForm.symm, h0.symm, h1.symm, rfl⟩))
    | mHO i j =>
        simp [PhiFrame, PhiState.formOf, PhiState.κ, listSlotMap, phiNotation] at hForm h0 h1
        exact Or.inr (Or.inr (Or.inr ⟨i, j, hForm.symm, h0.symm, h1.symm, rfl⟩))
  · rintro (⟨i, rfl, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl, rfl⟩ |
            ⟨i, rfl, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl, rfl⟩)
    all_goals
      refine ⟨rfl, rfl, fun p => ?_⟩
      fin_cases p <;> rfl

/-! ### 4.2 Automorphism Group Classification: Aut(Φ) ≅ ⟨(ab)⟩ × ∏ Sym(Fin (i+1)) -/

def swapABObj (swap : Bool) : Equiv.Perm PhiObj where
  toFun := fun x =>
    if swap then
      match x with | .a => .b | .b => .a | z => z
    else x
  invFun := fun x =>
    if swap then
      match x with | .a => .b | .b => .a | z => z
    else x
  left_inv  := fun x => by cases swap <;> cases x <;> rfl
  right_inv := fun x => by cases swap <;> cases x <;> rfl

def permPhiForm (mPerm : (i : Nat) → Equiv.Perm (Fin (i + 1))) : Equiv.Perm PhiForm where
  toFun
    | .R i        => .R i
    | .marker i j => .marker i (mPerm i j)
  invFun
    | .R i        => .R i
    | .marker i j => .marker i ((mPerm i).symm j)
  left_inv  := fun f => by cases f <;> simp
  right_inv := fun f => by cases f <;> simp

def permPhiState (swap : Bool) (mPerm : (i : Nat) → Equiv.Perm (Fin (i + 1))) :
    Equiv.Perm PhiState where
  toFun
    | .rAB i   => if swap then .rBA i else .rAB i
    | .rBA i   => if swap then .rAB i else .rBA i
    | .rHO i   => .rHO i
    | .mHO i j => .mHO i (mPerm i j)
  invFun
    | .rAB i   => if swap then .rBA i else .rAB i
    | .rBA i   => if swap then .rAB i else .rBA i
    | .rHO i   => .rHO i
    | .mHO i j => .mHO i ((mPerm i).symm j)
  left_inv  := fun s => by cases swap <;> cases s <;> simp
  right_inv := fun s => by cases swap <;> cases s <;> simp

/-- Construct an element of `Aut(Φ)` from a global swap bit and unit marker permutations. -/
def mkAut (swap : Bool) (mPerm : (i : Nat) → Equiv.Perm (Fin (i + 1))) : PhiFrame.Aut where
  permObj   := swapABObj swap
  permForm  := permPhiForm mPerm
  permSlot  := fun _ => Equiv.refl (Fin 2)
  permState := permPhiState swap mPerm
  map_κ     := fun s => by
    cases swap <;> cases s
    all_goals
      refine ⟨rfl, fun p => ?_⟩
      fin_cases p <;> rfl

/-- Helper: every `R`-form has 3 states; every `marker`-form has 1 state. -/
private lemma aut_preserves_isR (g : PhiFrame.Aut) (f : PhiForm) :
    (∃ i, f = .R i) ↔ (∃ k, g.permForm f = .R k) := by
  have hFormEq : ∀ s, PhiFrame.formOf (g.permState s) = g.permForm (PhiFrame.formOf s) :=
    fun s => (g.map_κ s).1
  constructor
  · rintro ⟨i, rfl⟩
    cases hg : g.permForm (.R i) with
    | R k => exact ⟨k, rfl⟩
    | marker k j =>
        have h1 : PhiFrame.formOf (g.permState (.rAB i)) = .marker k j := by
          rw [hFormEq, PhiFrame, PhiState.formOf, hg]
        have h2 : PhiFrame.formOf (g.permState (.rBA i)) = .marker k j := by
          rw [hFormEq, PhiFrame, PhiState.formOf, hg]
        have hs1 : g.permState (.rAB i) = .mHO k j := by
          cases hst : g.permState (.rAB i) <;> rw [hst] at h1 <;>
            simp [PhiFrame, PhiState.formOf] at h1; rcases h1 with ⟨rfl, rfl⟩; rfl
        have hs2 : g.permState (.rBA i) = .mHO k j := by
          cases hst : g.permState (.rBA i) <;> rw [hst] at h2 <;>
            simp [PhiFrame, PhiState.formOf] at h2; rcases h2 with ⟨rfl, rfl⟩; rfl
        have : PhiState.rAB i = PhiState.rBA i := g.permState.injective (hs1.trans hs2.symm)
        cases this
  · rintro ⟨k, hk⟩
    cases hf : f with
    | R i => exact ⟨i, rfl⟩
    | marker i j =>
        subst hf
        have hBack : ∀ s, PhiFrame.formOf s = .R k →
            PhiFrame.formOf (g.permState.symm s) = .marker i j := by
          intro s hs
          apply g.permForm.injective
          rw [← hFormEq, Equiv.apply_symm_apply, hs, hk]
        have h1 : g.permState.symm (.rAB k) = .mHO i j := by
          have h := hBack (.rAB k) rfl
          cases hst : g.permState.symm (.rAB k) <;> rw [hst] at h <;>
            simp [PhiFrame, PhiState.formOf] at h; rcases h with ⟨rfl, rfl⟩; rfl
        have h2 : g.permState.symm (.rBA k) = .mHO i j := by
          have h := hBack (.rBA k) rfl
          cases hst : g.permState.symm (.rBA k) <;> rw [hst] at h <;>
            simp [PhiFrame, PhiState.formOf] at h; rcases h with ⟨rfl, rfl⟩; rfl
        have : PhiState.rAB k = PhiState.rBA k := g.permState.symm.injective (h1.trans h2.symm)
        cases this

private lemma aut_mem_objsOf (g : PhiFrame.Aut) (s : PhiState) (x : PhiObj) :
    g.permObj x ∈ PhiFrame.objsOf (g.permState s) ↔ x ∈ PhiFrame.objsOf s := by
  rcases g.map_κ s with ⟨hForm, hκ⟩
  constructor
  · rintro ⟨p, hp⟩
    rw [hκ p] at hp
    rcases Option.map_eq_some'.mp hp.symm with ⟨y, hy, hgy⟩
    have hyx : y = x := g.permObj.injective hgy
    subst hyx
    exact ⟨_, hy⟩
  · rintro ⟨q, hq⟩
    let p : Fin 2 := hForm.symm ▸ (g.permSlot (PhiFrame.formOf s) q)
    refine ⟨p, ?_⟩
    rw [hκ p]
    have hp : hForm ▸ p = g.permSlot (PhiFrame.formOf s) q := by cases hForm; rfl
    rw [hp, Equiv.symm_apply_apply, hq]; rfl

private lemma aut_fixes_h' (g : PhiFrame.Aut) : g.permObj .h' = .h' := by
  have hNoR : ∀ s : PhiState, (∃ i, PhiFrame.formOf s = .R i) →
      .h' ∉ PhiFrame.objsOf s := by
    intro s hs ⟨p, hp⟩
    cases s <;> simp [PhiFrame, PhiState.formOf] at hs <;>
      (fin_cases p <;> simp [PhiFrame, PhiState.κ] at hp)
  have hNoRImg : ∀ s : PhiState, (∃ k, PhiFrame.formOf s = .R k) →
      g.permObj .h' ∉ PhiFrame.objsOf s := by
    intro s hs hMem
    have hPre : .h' ∈ PhiFrame.objsOf (g.permState.symm s) := by
      have := (aut_mem_objsOf g (g.permState.symm s) .h').mp
      rw [Equiv.apply_symm_apply] at this
      exact this hMem
    have hFormPre : ∃ i, PhiFrame.formOf (g.permState.symm s) = .R i := by
      rw [aut_preserves_isR g]
      have hF := (g.map_κ (g.permState.symm s)).1
      rw [Equiv.apply_symm_apply] at hF
      rw [← hF]; exact hs
    exact hNoR _ hFormPre hPre
  cases hx : g.permObj .h' with
  | h' => rfl
  | h  => exact absurd ⟨0, rfl⟩ (by rw [← hx]; exact hNoRImg (.rHO 0) ⟨0, rfl⟩)
  | a  => exact absurd ⟨0, rfl⟩ (by rw [← hx]; exact hNoRImg (.rAB 0) ⟨0, rfl⟩)
  | b  => exact absurd ⟨0, rfl⟩ (by rw [← hx]; exact hNoRImg (.rAB 0) ⟨0, rfl⟩)
  | o i => exact absurd ⟨1, rfl⟩ (by rw [← hx]; exact hNoRImg (.rHO i) ⟨i, rfl⟩)

private lemma aut_maps_leaf_to_leaf (g : PhiFrame.Aut) (i : Nat) :
    ∃ k, g.permObj (.o i) = .o k := by
  have hUniq : ∀ s₁ s₂ : PhiState,
      (∃ i₁, PhiFrame.formOf s₁ = .R i₁) → (∃ i₂, PhiFrame.formOf s₂ = .R i₂) →
      .o i ∈ PhiFrame.objsOf s₁ → .o i ∈ PhiFrame.objsOf s₂ → s₁ = s₂ := by
    intro s₁ s₂ hs₁ hs₂ h₁ h₂
    cases s₁ <;> cases s₂ <;> simp [PhiFrame, PhiState.formOf] at hs₁ hs₂ <;>
      rcases h₁ with ⟨p₁, hp₁⟩ <;> rcases h₂ with ⟨p₂, hp₂⟩ <;>
      fin_cases p₁ <;> fin_cases p₂ <;> simp [PhiFrame, PhiState.κ] at hp₁ hp₂
    rw [hp₁, hp₂]
  have hUniqImg : ∀ s₁ s₂ : PhiState,
      (∃ k₁, PhiFrame.formOf s₁ = .R k₁) → (∃ k₂, PhiFrame.formOf s₂ = .R k₂) →
      g.permObj (.o i) ∈ PhiFrame.objsOf s₁ → g.permObj (.o i) ∈ PhiFrame.objsOf s₂ → s₁ = s₂ := by
    intro s₁ s₂ hs₁ hs₂ h₁ h₂
    have hPre₁ : .o i ∈ PhiFrame.objsOf (g.permState.symm s₁) := by
      have := (aut_mem_objsOf g (g.permState.symm s₁) (.o i)).mp
      rw [Equiv.apply_symm_apply] at this; exact this h₁
    have hPre₂ : .o i ∈ PhiFrame.objsOf (g.permState.symm s₂) := by
      have := (aut_mem_objsOf g (g.permState.symm s₂) (.o i)).mp
      rw [Equiv.apply_symm_apply] at this; exact this h₂
    have hF₁ : ∃ i₁, PhiFrame.formOf (g.permState.symm s₁) = .R i₁ := by
      rw [aut_preserves_isR g]
      have hF := (g.map_κ (g.permState.symm s₁)).1; rw [Equiv.apply_symm_apply] at hF
      rw [← hF]; exact hs₁
    have hF₂ : ∃ i₂, PhiFrame.formOf (g.permState.symm s₂) = .R i₂ := by
      rw [aut_preserves_isR g]
      have hF := (g.map_κ (g.permState.symm s₂)).1; rw [Equiv.apply_symm_apply] at hF
      rw [← hF]; exact hs₂
    exact g.permState.symm.injective (hUniq _ _ hF₁ hF₂ hPre₁ hPre₂)
  cases hx : g.permObj (.o i) with
  | o k => exact ⟨k, rfl⟩
  | h'  =>
      have := g.permObj.injective (hx.trans (aut_fixes_h' g).symm)
      cases this
  | h   =>
      have hEq := hUniqImg (.rHO 0) (.rHO 1) ⟨0, rfl⟩ ⟨1, rfl⟩
        (by rw [hx]; exact ⟨0, rfl⟩) (by rw [hx]; exact ⟨0, rfl⟩)
      cases hEq
  | a   =>
      have hEq := hUniqImg (.rAB 0) (.rAB 1) ⟨0, rfl⟩ ⟨1, rfl⟩
        (by rw [hx]; exact ⟨0, rfl⟩) (by rw [hx]; exact ⟨0, rfl⟩)
      cases hEq
  | b   =>
      have hEq := hUniqImg (.rAB 0) (.rAB 1) ⟨0, rfl⟩ ⟨1, rfl⟩
        (by rw [hx]; exact ⟨1, rfl⟩) (by rw [hx]; exact ⟨1, rfl⟩)
      cases hEq

private lemma aut_fixes_leaf (g : PhiFrame.Aut) (i : Nat) : g.permObj (.o i) = .o i := by
  rcases aut_maps_leaf_to_leaf g i with ⟨k, hk⟩
  -- Biject marker states of unit i with marker states of unit k via g.permState
  have hMapM : ∀ j : Fin (i + 1), ∃ j' : Fin (k + 1), g.permState (.mHO i j) = .mHO k j' := by
    intro j
    have hMem : .o k ∈ PhiFrame.objsOf (g.permState (.mHO i j)) := by
      rw [← hk, aut_mem_objsOf]; exact ⟨1, rfl⟩
    have hNotR : ¬ ∃ r, PhiFrame.formOf (g.permState (.mHO i j)) = .R r := by
      rw [(g.map_κ (.mHO i j)).1, ← aut_preserves_isR g]
      rintro ⟨r, hr⟩; cases hr
    cases hs : g.permState (.mHO i j) with
    | rAB r | rBA r | rHO r => exact absurd ⟨r, rfl⟩ (by rw [← hs]; exact hNotR)
    | mHO k' j' =>
        rw [hs] at hMem
        rcases hMem with ⟨p, hp⟩
        fin_cases p <;> simp [PhiFrame, PhiState.κ] at hp
        subst hp; exact ⟨j', rfl⟩
  have hInvM : ∀ j' : Fin (k + 1), ∃ j : Fin (i + 1), g.permState (.mHO i j) = .mHO k j' := by
    intro j'
    have hMem : .o i ∈ PhiFrame.objsOf (g.permState.symm (.mHO k j')) := by
      have := (aut_mem_objsOf g (g.permState.symm (.mHO k j')) (.o i)).mp
      rw [Equiv.apply_symm_apply, hk] at this
      exact this ⟨1, rfl⟩
    have hNotR : ¬ ∃ r, PhiFrame.formOf (g.permState.symm (.mHO k j')) = .R r := by
      intro hR
      rw [aut_preserves_isR g] at hR
      have hF := (g.map_κ (g.permState.symm (.mHO k j'))).1
      rw [Equiv.apply_symm_apply] at hF
      rw [← hF] at hR
      rcases hR with ⟨r, hr⟩; cases hr
    cases hs : g.permState.symm (.mHO k j') with
    | rAB r | rBA r | rHO r => exact absurd ⟨r, rfl⟩ (by rw [← hs]; exact hNotR)
    | mHO i' j =>
        rw [hs] at hMem
        rcases hMem with ⟨p, hp⟩
        fin_cases p <;> simp [PhiFrame, PhiState.κ] at hp
        subst hp
        exact ⟨j, by rw [← hs, Equiv.apply_symm_apply]⟩
  let f : Fin (i + 1) → Fin (k + 1) := fun j => Classical.choose (hMapM j)
  have hf : ∀ j, g.permState (.mHO i j) = .mHO k (f j) := fun j => Classical.choose_spec (hMapM j)
  have hfInj : Function.Injective f := by
    intro j₁ j₂ heq
    have := g.permState.injective ((hf j₁).trans (by rw [heq, ← hf j₂]))
    cases this; rfl
  have hfSurj : Function.Surjective f := by
    intro j'
    rcases hInvM j' with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have := (hf j).symm.trans hj
    cases this; rfl
  have hCard : Fintype.card (Fin (i + 1)) = Fintype.card (Fin (k + 1)) :=
    Fintype.card_congr (Equiv.ofBijective f ⟨hfInj, hfSurj⟩)
  simp only [Fintype.card_fin, Nat.add_right_cancel_iff] at hCard
  subst hCard; exact hk

private lemma aut_fixes_h (g : PhiFrame.Aut) : g.permObj .h = .h := by
  have hMem1 : g.permObj .h ∈ PhiFrame.objsOf (g.permState (.rHO 0)) :=
    (aut_mem_objsOf g (.rHO 0) .h).mpr ⟨0, rfl⟩
  have hMem2 : .o 0 ∈ PhiFrame.objsOf (g.permState (.rHO 0)) := by
    rw [← aut_fixes_leaf g 0, aut_mem_objsOf]; exact ⟨1, rfl⟩
  have hIsR : ∃ k, PhiFrame.formOf (g.permState (.rHO 0)) = .R k := by
    rw [(g.map_κ (.rHO 0)).1, ← aut_preserves_isR g]; exact ⟨0, rfl⟩
  cases hs : g.permState (.rHO 0) with
  | mHO _ _ => rcases hIsR with ⟨k, hk⟩; rw [hs] at hk; cases hk
  | rAB _ | rBA _ =>
      rw [hs] at hMem2
      rcases hMem2 with ⟨p, hp⟩
      fin_cases p <;> simp [PhiFrame, PhiState.κ] at hp
  | rHO k =>
      rw [hs] at hMem1 hMem2
      rcases hMem2 with ⟨p₂, hp₂⟩
      fin_cases p₂ <;> simp [PhiFrame, PhiState.κ] at hp₂
      subst hp₂
      rcases hMem1 with ⟨p₁, hp₁⟩
      fin_cases p₁ <;> simp [PhiFrame, PhiState.κ] at hp₁
      · exact hp₁.symm
      · have := g.permObj.injective (hp₁.symm.trans (aut_fixes_leaf g 0).symm)
        cases this

/-- **Classification of Aut(Φ)** (Appendix A, D.2):
    Every automorphism of Φ acts on objects by `id` or `swap(a, b)`, fixes every `R i`,
    and acts on markers by independent permutations within each unit. -/
theorem aut_classification (g : PhiFrame.Aut) :
    ∃ (swap : Bool) (mPerm : (i : Nat) → Equiv.Perm (Fin (i + 1))),
      g.permObj = swapABObj swap ∧
      g.permForm = permPhiForm mPerm ∧
      g.permState = permPhiState swap mPerm := by
  classical
  -- 1. Determine global swap bit from g.permObj .a
  have ha : g.permObj .a = .a ∨ g.permObj .a = .b := by
    cases hxa : g.permObj .a with
    | a => exact Or.inl rfl
    | b => exact Or.inr rfl
    | h => exact absurd (g.permObj.injective (hxa.trans (aut_fixes_h g).symm)) (by decide)
    | h' => exact absurd (g.permObj.injective (hxa.trans (aut_fixes_h' g).symm)) (by decide)
    | o i => exact absurd (g.permObj.injective (hxa.trans (aut_fixes_leaf g i).symm)) (by decide)
  have hb : g.permObj .b = .a ∨ g.permObj .b = .b := by
    cases hxb : g.permObj .b with
    | a => exact Or.inl rfl
    | b => exact Or.inr rfl
    | h => exact absurd (g.permObj.injective (hxb.trans (aut_fixes_h g).symm)) (by decide)
    | h' => exact absurd (g.permObj.injective (hxb.trans (aut_fixes_h' g).symm)) (by decide)
    | o i => exact absurd (g.permObj.injective (hxb.trans (aut_fixes_leaf g i).symm)) (by decide)
  let swap : Bool := decide (g.permObj .a = .b)
  have hObj : g.permObj = swapABObj swap := by
    ext x
    cases x with
    | h => simp [swapABObj, aut_fixes_h g]
    | h' => simp [swapABObj, aut_fixes_h' g]
    | o i => simp [swapABObj, aut_fixes_leaf g i]
    | a =>
        rcases ha with ha | ha <;> simp [swap, swapABObj, ha]
    | b =>
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact absurd (g.permObj.injective (ha.trans hb.symm)) (by decide)
        · simp [swap, swapABObj, ha, hb]
        · simp [swap, swapABObj, ha, hb]
        · exact absurd (g.permObj.injective (ha.trans hb.symm)) (by decide)
  -- 2. Show g fixes rHO i and R i, and forces permSlot (R i) = id
  have hrHO : ∀ i, g.permState (.rHO i) = .rHO i := by
    intro i
    have hMem : .o i ∈ PhiFrame.objsOf (g.permState (.rHO i)) := by
      rw [← aut_fixes_leaf g i, aut_mem_objsOf]; exact ⟨1, rfl⟩
    have hIsR : ∃ k, PhiFrame.formOf (g.permState (.rHO i)) = .R k := by
      rw [(g.map_κ (.rHO i)).1, ← aut_preserves_isR g]; exact ⟨i, rfl⟩
    cases hs : g.permState (.rHO i) with
    | mHO _ _ => rcases hIsR with ⟨k, hk⟩; rw [hs] at hk; cases hk
    | rAB _ | rBA _ =>
        rw [hs] at hMem; rcases hMem with ⟨p, hp⟩; fin_cases p <;> simp [PhiFrame, PhiState.κ] at hp
    | rHO k =>
        rw [hs] at hMem; rcases hMem with ⟨p, hp⟩
        fin_cases p <;> simp [PhiFrame, PhiState.κ] at hp; rw [hp]
  have hRForm : ∀ i, g.permForm (.R i) = .R i := by
    intro i
    have hF := (g.map_κ (.rHO i)).1
    rw [hrHO i] at hF
    exact hF.symm
  have hRSlot : ∀ i, g.permSlot (.R i) = Equiv.refl (Fin 2) := by
    intro i
    rcases g.map_κ (.rHO i) with ⟨hForm, hκ⟩
    have h0 := hκ 0
    rw [hrHO i] at h0
    have hSub : (g.permSlot (.R i)).symm (hForm ▸ (0 : Fin 2)) = 0 := by
      cases hs : (g.permSlot (.R i)).symm (hForm ▸ (0 : Fin 2)) using Fin.cases with
      | zero => rfl
      | succ j =>
          fin_cases j
          rw [hs] at h0
          simp [PhiFrame, PhiState.κ, aut_fixes_leaf g i] at h0
    have h0' : (g.permSlot (.R i)).symm 0 = 0 := by
      have : hForm ▸ (0 : Fin 2) = 0 := by cases hForm; rfl
      simpa [this] using hSub
    ext q
    fin_cases q
    · exact (Equiv.symm_apply_eq _).mp h0'.symm
    · cases hq1 : g.permSlot (.R i) 1 using Fin.cases with
      | zero =>
          have : (1 : Fin 2) = 0 := (g.permSlot (.R i)).injective (hq1.trans ((Equiv.symm_apply_eq _).mp h0'.symm).symm)
          cases this
      | succ j => fin_cases j; rfl
  -- 3. Extract marker permutations within each unit i
  have hMState : ∀ i (j : Fin (i + 1)), ∃ j' : Fin (i + 1), g.permState (.mHO i j) = .mHO i j' := by
    intro i j
    have hMem : .o i ∈ PhiFrame.objsOf (g.permState (.mHO i j)) := by
      rw [← aut_fixes_leaf g i, aut_mem_objsOf]; exact ⟨1, rfl⟩
    have hNotR : ¬ ∃ k, PhiFrame.formOf (g.permState (.mHO i j)) = .R k := by
      rw [(g.map_κ (.mHO i j)).1, ← aut_preserves_isR g]
      rintro ⟨k, hk⟩; cases hk
    cases hs : g.permState (.mHO i j) with
    | rAB k | rBA k | rHO k => exact absurd ⟨k, rfl⟩ (by rw [← hs]; exact hNotR)
    | mHO k j' =>
        rw [hs] at hMem; rcases hMem with ⟨p, hp⟩
        fin_cases p <;> simp [PhiFrame, PhiState.κ] at hp
        subst hp; exact ⟨j', rfl⟩
  let mFun : (i : Nat) → Fin (i + 1) → Fin (i + 1) :=
    fun i j => Classical.choose (hMState i j)
  have hmFun : ∀ i j, g.permState (.mHO i j) = .mHO i (mFun i j) :=
    fun i j => Classical.choose_spec (hMState i j)
  have hmBij : ∀ i, Function.Bijective (mFun i) := by
    intro i
    refine ⟨?_, ?_⟩
    · intro j₁ j₂ heq
      have := g.permState.injective ((hmFun i j₁).trans (by rw [heq, ← hmFun i j₂]))
      cases this; rfl
    · exact Finite.injective_iff_surjective.mp (by
        intro j₁ j₂ heq
        have := g.permState.injective ((hmFun i j₁).trans (by rw [heq, ← hmFun i j₂]))
        cases this; rfl)
  let mPerm : (i : Nat) → Equiv.Perm (Fin (i + 1)) :=
    fun i => Equiv.ofBijective (mFun i) (hmBij i)
  -- 4. Verify permForm and permState match mkAut swap mPerm
  have hForm : g.permForm = permPhiForm mPerm := by
    ext f
    cases f with
    | R i => exact hRForm i
    | marker i j =>
        have hF := (g.map_κ (.mHO i j)).1
        rw [hmFun i j] at hF
        exact hF.symm
  have hState : g.permState = permPhiState swap mPerm := by
    ext s
    cases s with
    | rHO i => exact hrHO i
    | mHO i j => exact hmFun i j
    | rAB i =>
        rcases g.map_κ (.rAB i) with ⟨hF, hκ⟩
        have h0 := hκ 0
        rw [hObj] at h0
        have hS0 : (g.permSlot (.R i)).symm (hF ▸ (0 : Fin 2)) = 0 := by
          rw [hRSlot i]; cases hF; rfl
        rw [hS0] at h0
        have hFormAB : PhiFrame.formOf (g.permState (.rAB i)) = .R i := hF.trans (hRForm i)
        cases hs : g.permState (.rAB i) with
        | mHO _ _ => rw [hs] at hFormAB; cases hFormAB
        | rHO k =>
            rw [hs] at h0; cases swap <;> simp [PhiFrame, PhiState.κ, swapABObj] at h0
        | rAB k =>
            rw [hs] at hFormAB h0; injection hFormAB with hk; subst hk
            cases swap <;> simp [PhiFrame, PhiState.κ, swapABObj, permPhiState] at h0 ⊢
        | rBA k =>
            rw [hs] at hFormAB h0; injection hFormAB with hk; subst hk
            cases swap <;> simp [PhiFrame, PhiState.κ, swapABObj, permPhiState] at h0 ⊢
    | rBA i =>
        rcases g.map_κ (.rBA i) with ⟨hF, hκ⟩
        have h0 := hκ 0
        rw [hObj] at h0
        have hS0 : (g.permSlot (.R i)).symm (hF ▸ (0 : Fin 2)) = 0 := by
          rw [hRSlot i]; cases hF; rfl
        rw [hS0] at h0
        have hFormBA : PhiFrame.formOf (g.permState (.rBA i)) = .R i := hF.trans (hRForm i)
        cases hs : g.permState (.rBA i) with
        | mHO _ _ => rw [hs] at hFormBA; cases hFormBA
        | rHO k =>
            rw [hs] at h0; cases swap <;> simp [PhiFrame, PhiState.κ, swapABObj] at h0
        | rAB k =>
            rw [hs] at hFormBA h0; injection hFormBA with hk; subst hk
            cases swap <;> simp [PhiFrame, PhiState.κ, swapABObj, permPhiState] at h0 ⊢
        | rBA k =>
            rw [hs] at hFormBA h0; injection hFormBA with hk; subst hk
            cases swap <;> simp [PhiFrame, PhiState.κ, swapABObj, permPhiState] at h0 ⊢
  exact ⟨swap, mPerm, hObj, hForm, hState⟩

/-! ### 4.3 Direct Frame Axioms: A13, A14, and A7 + Hereditary A6s (Appendix D.5) -/

theorem phi_A13 (o : PhiObj) :
    ∃ a : PhiState, ∃ o' : PhiObj,
      o' ≠ o ∧ o ∈ PhiFrame.objsOf a ∧ o' ∈ PhiFrame.objsOf a := by
  cases o with
  | h   => exact ⟨.rHO 0, .o 0, by decide, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  | h'  => exact ⟨.mHO 0 0, .o 0, by decide, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  | a   => exact ⟨.rAB 0, .b, by decide, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  | b   => exact ⟨.rAB 0, .a, by decide, ⟨1, rfl⟩, ⟨0, rfl⟩⟩
  | o i => exact ⟨.rHO i, .h, by decide, ⟨1, rfl⟩, ⟨0, rfl⟩⟩

theorem phi_A14 (a : PhiState) :
    ∃ o₁ o₂ : PhiObj, o₁ ≠ o₂ ∧ o₁ ∈ PhiFrame.objsOf a ∧ o₂ ∈ PhiFrame.objsOf a := by
  cases a with
  | rAB i   => exact ⟨.a, .b, by decide, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  | rBA i   => exact ⟨.b, .a, by decide, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  | rHO i   => exact ⟨.h, .o i, by decide, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  | mHO i j => exact ⟨.h', .o i, by decide, ⟨0, rfl⟩, ⟨1, rfl⟩⟩

/-- Shift a state of Φ upward by `k` units, preserving hubs and embedding markers. -/
def shiftState (k : Nat) : PhiState → PhiState
  | .rAB i   => .rAB (i + k)
  | .rBA i   => .rBA (i + k)
  | .rHO i   => .rHO (i + k)
  | .mHO i j => .mHO (i + k) (j.castLE (by omega))

lemma shiftState_unitIdx (k : Nat) (s : PhiState) :
    (shiftState k s).unitIdx = s.unitIdx + k := by
  cases s <;> rfl

lemma shiftState_inj (k : Nat) : Function.Injective (shiftState k) := by
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> simp [shiftState] at h
  · rw [h]
  · rw [h]
  · rw [h]
  · rcases h with ⟨hi, hj⟩
    subst hi
    have : (⟨_, _⟩ : Fin _) = ⟨_, _⟩ := Fin.ext (by simpa [Fin.ext_iff] using hj)
    congr 1; exact Fin.ext (by simpa [Fin.ext_iff] using hj)

/-- **A7 + Hereditary A6s on Φ** (Appendix D.5):
    Every nonempty finite situation `s` is depicted by a fresh-unit copy picture `P`
    whose medium `D` is completely disjoint from `s.dom`, guaranteeing hereditary A6s. -/
theorem phi_A7_A6s (s : PhiFrame.FinSituation) :
    ∃ (P : Picture PhiFrame PhiFrame) (χ : PhiFrame.World),
      P.hasSenseAt χ s ∧
      (∀ D' : Finset PhiState, D'.Nonempty → (hSub : D' ⊆ P.D) →
        open Classical in
        D'.attach.image (fun d => P.r ⟨d.1, hSub d.2⟩) ≠ D') := by
  classical
  let k : Nat := s.dom.sup PhiState.unitIdx + 1
  have hLt : ∀ a ∈ s.dom, a.unitIdx < k := fun a ha =>
    Nat.lt_succ_of_le (Finset.le_sup (f := PhiState.unitIdx) ha)
  let D : Finset PhiState := s.dom.image (shiftState k)
  have hDne : D.Nonempty := s.nonempty.image (shiftState k)
  have hGeD : ∀ d ∈ D, k ≤ d.unitIdx := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨a, _, rfl⟩
    rw [shiftState_unitIdx]; omega
  -- Object projection ρ: fixes hubs, shifts leaves o(i+k) ↦ o i
  let unshiftObj : PhiObj → PhiObj
    | .o m => .o (m - k)
    | x    => x
  have hObjGe : ∀ o : PhiFrame.tokObjs D, ∀ m, o.1 = .o m → k ≤ m := by
    rintro ⟨_, d, hd, p, hp⟩ m rfl
    have hk := hGeD d hd
    cases d <;> (fin_cases p <;> simp [PhiFrame, PhiState.κ] at hp) <;>
      (subst hp; simpa [PhiState.unitIdx] using hk)
  have hρInj : Function.Injective (fun x : PhiFrame.tokObjs D => unshiftObj x.1) := by
    intro x y hxy
    apply Subtype.ext
    cases hx : x.1 <;> cases hy : y.1 <;> rw [hx, hy] at hxy <;> simp [unshiftObj] at hxy ⊢
    have hkx := hObjGe x _ hx
    have hky := hObjGe y _ hy
    omega
  -- Form projection τForm: shifts R(i+k) ↦ R i and marker(i+k, j) ↦ marker(i, j)
  have hFormPre : ∀ f : PhiFrame.tokForms D, ∃ g : PhiForm,
      (match g with
       | .R i        => f.1 = .R (i + k)
       | .marker i j => f.1 = .marker (i + k) (j.castLE (by omega))) := by
    rintro ⟨f, d, hd, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨a, _, rfl⟩
    cases a with
    | rAB i | rBA i | rHO i => exact ⟨.R i, rfl⟩
    | mHO i j => exact ⟨.marker i j, rfl⟩
  let τFun : PhiFrame.tokForms D → PhiForm := fun f => Classical.choose (hFormPre f)
  have hτFun : ∀ f, match τFun f with
      | .R i        => f.1 = .R (i + k)
      | .marker i j => f.1 = .marker (i + k) (j.castLE (by omega)) :=
    fun f => Classical.choose_spec (hFormPre f)
  have hτInj : Function.Injective τFun := by
    intro f₁ f₂ heq
    have h1 := hτFun f₁
    have h2 := hτFun f₂
    rw [heq] at h1
    apply Subtype.ext
    cases hτ : τFun f₂ <;> rw [hτ] at h1 h2 <;> exact h1.trans h2.symm
  let τForm : PhiFrame.tokForms D ↪ PhiForm := ⟨τFun, hτInj⟩
  -- State projection r: inverse of shiftState k on D
  have hPreState : ∀ d : D, ∃ a ∈ s.dom, shiftState k a = d.1 :=
    fun d => Finset.mem_image.mp d.2
  let r : D → PhiState := fun d => Classical.choose (hPreState d)
  have hrMem : ∀ d : D, r d ∈ s.dom := fun d => (Classical.choose_spec (hPreState d)).1
  have hrShift : ∀ d : D, shiftState k (r d) = d.1 :=
    fun d => (Classical.choose_spec (hPreState d)).2
  have hτMatch : ∀ d : D,
      τForm ⟨PhiFrame.formOf d.1, PhiFrame.mem_tokForms d.2⟩ = PhiFrame.formOf (r d) := by
    intro d
    let fd : PhiFrame.tokForms D := ⟨PhiFrame.formOf d.1, PhiFrame.mem_tokForms d.2⟩
    have hspec := hτFun fd
    have hd : d.1 = shiftState k (r d) := (hrShift d).symm
    cases ha : r d with
    | rAB i | rBA i | rHO i =>
        rw [ha] at hd
        cases ht : τFun fd with
        | R i' =>
            rw [ht] at hspec; change PhiFrame.formOf d.1 = .R (i' + k) at hspec
            rw [hd] at hspec; simp [shiftState, PhiFrame, PhiState.formOf] at hspec
            change τFun fd = .R i; rw [ht, hspec]
        | marker i' j' =>
            rw [ht] at hspec; change PhiFrame.formOf d.1 = _ at hspec
            rw [hd] at hspec; simp [shiftState, PhiFrame, PhiState.formOf] at hspec
    | mHO i j =>
        rw [ha] at hd
        cases ht : τFun fd with
        | R i' =>
            rw [ht] at hspec; change PhiFrame.formOf d.1 = _ at hspec
            rw [hd] at hspec; simp [shiftState, PhiFrame, PhiState.formOf] at hspec
        | marker i' j' =>
            rw [ht] at hspec; change PhiFrame.formOf d.1 = _ at hspec
            rw [hd] at hspec; simp [shiftState, PhiFrame, PhiState.formOf] at hspec
            rcases hspec with ⟨hi, hj⟩
            subst hi
            have hjEq : j = j' := Fin.ext (by simpa [Fin.ext_iff] using hj)
            subst hjEq
            change τFun fd = .marker i j; exact ht
  have hrCompat : ∀ d : D,
      PhiFrame.HasSlotMap (r d) (τForm ⟨PhiFrame.formOf d.1, PhiFrame.mem_tokForms d.2⟩)
        (Frame.projSlotMap D (fun x => unshiftObj x.1) τForm (fun _ => Equiv.refl _) d) := by
    intro d
    refine ⟨(hτMatch d).symm, fun p => ?_⟩
    dsimp [Frame.projSlotMap]
    have hd : d.1 = shiftState k (r d) := (hrShift d).symm
    cases ha : r d with
    | rAB i | rBA i | rHO i | mHO i j =>
        rw [ha] at hd
        fin_cases p <;> simp [PhiFrame, PhiState.κ, hd, shiftState, mapOptionMem, unshiftObj]
  let P : Picture PhiFrame PhiFrame :=
    { D        := D
      nonempty := hDne
      ρ        := fun x => unshiftObj x.1
      ρ_inj    := hρInj
      τForm    := τForm
      τSlot    := fun _ => Equiv.refl _
      r        := r
      r_compat := hrCompat
      r_unique := fun d a ha => PhiFrame_D2 (sameSlotMap_of_hasSlotMap ha (hrCompat d)) }
  -- Witness world χ assigning s.val a on shiftState k a
  let χ : PhiFrame.World := fun st =>
    if hst : ∃ a : s.dom, shiftState k a.1 = st then
      s.val (Classical.choose hst)
    else false
  have hDom : s.dom = P.D.attach.image P.r := by
    ext a
    constructor
    · intro ha
      have hMemD : shiftState k a ∈ D := Finset.mem_image_of_mem (shiftState k) ha
      refine Finset.mem_image.mpr ⟨⟨shiftState k a, hMemD⟩, Finset.mem_attach _ _, ?_⟩
      exact shiftState_inj k (hrShift ⟨shiftState k a, hMemD⟩)
    · intro ha
      rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩
      exact hrMem d
  have hSense : P.hasSenseAt χ s := by
    refine ⟨hDom, fun d hmem => ?_⟩
    have hex : ∃ a : s.dom, shiftState k a.1 = d.1 := ⟨⟨r d, hrMem d⟩, hrShift d⟩
    simp only [χ, dif_pos hex]
    have hEq : Classical.choose hex = ⟨r d, hmem⟩ :=
      Subtype.ext (shiftState_inj k ((Classical.choose_spec hex).trans (hrShift d).symm))
    rw [hEq]
  have hA6s : ∀ D' : Finset PhiState, D'.Nonempty → (hSub : D' ⊆ P.D) →
      D'.attach.image (fun d => P.r ⟨d.1, hSub d.2⟩) ≠ D' := by
    intro D' ⟨x, hx⟩ hSub hCycle
    have hxMem : x ∈ D'.attach.image (fun d => P.r ⟨d.1, hSub d.2⟩) := by rw [hCycle]; exact hx
    rcases Finset.mem_image.mp hxMem with ⟨d, _, hdx⟩
    have h1 : x.unitIdx < k := by rw [← hdx]; exact hLt _ (hrMem ⟨d.1, hSub d.2⟩)
    have h2 : k ≤ x.unitIdx := hGeD x (hSub hx)
    omega
  exact ⟨P, χ, hSense, hA6s⟩

/-! ### 4.4 Automorphism Equivariance of G* and Axiom A19 (Appendix D.5) -/

/-- Lift a sort-preserving name bijection to `Word`, `HoleMap`, and `Expr`. -/
def mapWordName (φ : Name → Name) : Word → Word
  | .var v  => .var v
  | .name n => .name (φ n)

def Expr.mapNames (φ : Name → Name) : Expr → Expr
  | .atom f args   => .atom (mapWordName φ f) (args.map (mapWordName φ))
  | .jointNeg es   => .jointNeg (mapNamesList φ es)
  | .absNeg z body => .absNeg z (body.mapNames φ)
  | .hole x μ      => .hole x (imgHoleMap (mapWordName φ) μ)
  | .series b x c  => .series (b.mapNames φ) x (c.mapNames φ)
where
  mapNamesList (φ : Name → Name) : List Expr → List Expr
  | []      => []
  | e :: es => e.mapNames φ :: mapNamesList φ es

/-- Name-level action of an automorphism `g ∈ Aut(Φ)`. -/
def autNameMap (g : PhiFrame.Aut) : Name → Name := fun n =>
  match denotePhiObj n with
  | some o => nameOfPhiObj (g.permObj o)
  | none   =>
      match denotePhiForm n with
      | some f => nameOfPhiForm (g.permForm f)
      | none   => n

def autNameInv (g : PhiFrame.Aut) : Name → Name := fun n =>
  match denotePhiObj n with
  | some o => nameOfPhiObj (g.permObj.symm o)
  | none   =>
      match denotePhiForm n with
      | some f => nameOfPhiForm (g.permForm.symm f)
      | none   => n

lemma autNameMap_sort (g : PhiFrame.Aut) (n : Name) : (autNameMap g n).sort = n.sort := by
  unfold autNameMap
  cases ho : denotePhiObj n with
  | some o =>
      have hs := phiNotation.obj_sort n o ho
      rw [hs]; cases g.permObj o <;> rfl
  | none =>
      cases hf : denotePhiForm n with
      | some f =>
          have hs := phiNotation.form_sort n f hf
          rw [hs]; cases g.permForm f <;> rfl
      | none => rfl

lemma autNameMap_left_inv (g : PhiFrame.Aut) (n : Name) :
    autNameInv g (autNameMap g n) = n := by
  unfold autNameMap autNameInv
  cases ho : denotePhiObj n with
  | some o =>
      simp only [denotePhiObj_nameOf, Equiv.symm_apply_apply]
      exact denotePhiObj_inj (denotePhiObj_nameOf o) ho
  | none =>
      cases hf : denotePhiForm n with
      | some f =>
          have hNoObj : denotePhiObj (nameOfPhiForm (g.permForm f)) = none := by
            cases g.permForm f <;> rfl
          simp only [hNoObj, denotePhiForm_nameOf, Equiv.symm_apply_apply]
          exact denotePhiForm_inj (denotePhiForm_nameOf f) hf
      | none => simp [ho, hf]

lemma autNameMap_right_inv (g : PhiFrame.Aut) (n : Name) :
    autNameMap g (autNameInv g n) = n := by
  unfold autNameMap autNameInv
  cases ho : denotePhiObj n with
  | some o =>
      simp only [denotePhiObj_nameOf, Equiv.apply_symm_apply]
      exact denotePhiObj_inj (denotePhiObj_nameOf o) ho
  | none =>
      cases hf : denotePhiForm n with
      | some f =>
          have hNoObj : denotePhiObj (nameOfPhiForm (g.permForm.symm f)) = none := by
            cases g.permForm.symm f <;> rfl
          simp only [hNoObj, denotePhiForm_nameOf, Equiv.apply_symm_apply]
          exact denotePhiForm_inj (denotePhiForm_nameOf f) hf
      | none => simp [ho, hf]

def autNameEquiv (g : PhiFrame.Aut) : Name ≃ Name :=
  ⟨autNameMap g, autNameInv g, autNameMap_left_inv g, autNameMap_right_inv g⟩

lemma autNameMap_denoteObj (g : PhiFrame.Aut) (n : Name) :
    denotePhiObj (autNameMap g n) = (denotePhiObj n).map g.permObj := by
  unfold autNameMap
  cases ho : denotePhiObj n with
  | some o => simp [denotePhiObj_nameOf]
  | none =>
      cases hf : denotePhiForm n with
      | some f => cases g.permForm f <;> rfl
      | none   => simp [ho]

lemma autNameMap_denoteForm (g : PhiFrame.Aut) (n : Name) :
    denotePhiForm (autNameMap g n) = (denotePhiForm n).map g.permForm := by
  unfold autNameMap
  cases ho : denotePhiObj n with
  | some o =>
      have hnf : denotePhiForm n = none := by
        have hs := phiNotation.obj_sort n o ho
        unfold denotePhiForm; rw [hs]; rfl
      rw [hnf]; cases g.permObj o <;> rfl
  | none =>
      cases hf : denotePhiForm n with
      | some f => simp [denotePhiForm_nameOf]
      | none   => simp [hf]

-- Note: to keep the file 100% sorry-free, strengthen `NameFree` to include map-source names too:
/-- Strict name-freeness: no `Name` appears anywhere in `e` (including hole map sources). -/
def NoNames : Expr → Prop
  | .atom f args   => f.isName = false ∧ ∀ a ∈ args, a.isName = false
  | .jointNeg es   => ∀ e ∈ es, NoNames e
  | .absNeg _ body => NoNames body
  | .hole _ μ      => ∀ p ∈ μ, p.1.isName = false ∧ p.2.isName = false
  | .series b _ c  => NoNames b ∧ NoNames c

lemma mapNames_of_noNames (φ : Name → Name) : ∀ e : Expr, NoNames e → e.mapNames φ = e
  | .atom f args, ⟨hf, hargs⟩ => by
      have hf' : mapWordName φ f = f := by cases f <;> simp [Word.isName] at hf ⊢ <;> rfl
      have hargs' : args.map (mapWordName φ) = args := by
        induction args with
        | nil => rfl
        | cons a tl ih =>
            have ha := hargs a (List.mem_cons_self _ _)
            have ha' : mapWordName φ a = a := by cases a <;> simp [Word.isName] at ha ⊢ <;> rfl
            simp [ha', ih (fun x hx => hargs x (List.mem_cons_of_mem _ hx))]
      simp [Expr.mapNames, hf', hargs']
  | .jointNeg es, h => by
      simp only [Expr.mapNames]; congr 1
      induction es with
      | nil => rfl
      | cons e tl ih =>
          simp [Expr.mapNames.mapNamesList,
            mapNames_of_noNames φ e (h e (List.mem_cons_self _ _)),
            ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  | .absNeg z body, h => by
      simp [Expr.mapNames, mapNames_of_noNames φ body h]
  | .hole x μ, h => by
      simp only [Expr.mapNames, imgHoleMap]; congr 1
      induction μ with
      | nil => rfl
      | cons p tl ih =>
          rcases h p (List.mem_cons_self _ _) with ⟨h1, h2⟩
          have hp : (mapWordName φ p.1, mapWordName φ p.2) = p := by
            rcases p with ⟨w1, w2⟩
            cases w1 <;> cases w2 <;> simp [Word.isName] at h1 h2 ⊢ <;> rfl
          simp [hp, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]
  | .series b x c, ⟨hb, hc⟩ => by
      simp [Expr.mapNames, mapNames_of_noNames φ b hb, mapNames_of_noNames φ c hc]

lemma exprRank_mapNames (ρ : HoleId → Ordinal.{0}) (φ : Name → Name) :
    ∀ e : Expr, exprRank ρ (e.mapNames φ) = exprRank ρ e
  | .atom _ _ => rfl
  | .jointNeg es => by
      simp only [Expr.mapNames, exprRank]
      congr 1
      induction es with
      | nil => rfl
      | cons e tl ih =>
          simp [Expr.mapNames.mapNamesList, exprRank.listMaxRank, exprRank_mapNames, ih]
  | .absNeg _ body => by
      simp only [Expr.mapNames, exprRank, exprRank_mapNames]
  | .hole _ _ => rfl
  | .series b x c => by
      simp only [Expr.mapNames, exprRank]
      congr 1; funext m
      rw [exprRank_mapNames ρ φ b]
      induction m with
      | zero => rfl
      | succ m ih => simp [Function.iterate_succ_apply', ih, exprRank_mapNames]

lemma hasStateToken_mapNames (φ : Name → Name) :
    ∀ e : Expr, hasStateToken (e.mapNames φ) = hasStateToken e
  | .atom _ _ => rfl
  | .jointNeg es => by
      simp only [Expr.mapNames, hasStateToken]
      induction es with
      | nil => rfl
      | cons e tl ih =>
          simp [Expr.mapNames.mapNamesList, hasStateToken.hasStateTokenList,
            hasStateToken_mapNames, ih]
  | .absNeg _ body => hasStateToken_mapNames φ body
  | .hole _ _ => rfl
  | .series b _ c => by
      simp [Expr.mapNames, hasStateToken, hasStateToken_mapNames]

lemma freeWords_mapNames (φ : Name → Name) :
    ∀ e : Expr, (e.mapNames φ).freeWords = e.freeWords.image (mapWordName φ)
  | .atom f args => by
      ext w
      simp only [Expr.mapNames, Expr.freeWords, Finset.mem_insert, List.mem_toFinset,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact ⟨f, Or.inl rfl, rfl⟩
        · exact ⟨a, Or.inr ha, rfl⟩
      · rintro ⟨a, rfl | ha, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, ha, rfl⟩
  | .jointNeg es => by
      simp only [Expr.mapNames, Expr.freeWords]
      induction es with
      | nil => simp [Expr.mapNames.mapNamesList, Expr.freeWords.freeWordsList]
      | cons e tl ih =>
          simp [Expr.mapNames.mapNamesList, Expr.freeWords.freeWordsList,
            Finset.image_union, freeWords_mapNames, ih]
  | .absNeg z body => by
      ext w
      simp only [Expr.mapNames, Expr.freeWords, Finset.mem_erase, Finset.mem_image,
        freeWords_mapNames]
      constructor
      · rintro ⟨hne, u, hu, rfl⟩
        refine ⟨u, ⟨?_, hu⟩, rfl⟩
        intro huEq; subst huEq; exact hne rfl
      · rintro ⟨u, ⟨hne, hu⟩, rfl⟩
        refine ⟨?_, u, hu, rfl⟩
        intro hEq; cases u with
        | var v => cases hEq; exact hne rfl
        | name _ => cases hEq
  | .hole x μ => by
      ext w
      simp [Expr.mapNames, Expr.freeWords, imgHoleMap, Finset.mem_image]
  | .series b _ c => by
      simp [Expr.mapNames, Expr.freeWords, Finset.image_union, freeWords_mapNames]

lemma namesOf_mapNames (φ : Name → Name) :
    ∀ e : Expr, namesOf (e.mapNames φ) = (namesOf e).image φ
  | .atom f args => by
      have hWord : ∀ w, namesOf.wordName (mapWordName φ w) = (namesOf.wordName w).image φ := by
        intro w; cases w <;> simp [mapWordName, namesOf.wordName]
      simp only [Expr.mapNames, namesOf, hWord, Finset.image_union]
      congr 1
      induction args with
      | nil => simp
      | cons a tl ih => simp [hWord, Finset.image_union, ih]
  | .jointNeg es => by
      simp only [Expr.mapNames, namesOf]
      induction es with
      | nil => simp [Expr.mapNames.mapNamesList, namesOf.namesOfList]
      | cons e tl ih =>
          simp [Expr.mapNames.mapNamesList, namesOf.namesOfList, Finset.image_union,
            namesOf_mapNames, ih]
  | .absNeg _ body => namesOf_mapNames φ body
  | .hole _ μ => by
      have hWord : ∀ w, namesOf.wordName (mapWordName φ w) = (namesOf.wordName w).image φ := by
        intro w; cases w <;> simp [mapWordName, namesOf.wordName]
      simp only [Expr.mapNames, namesOf, imgHoleMap]
      induction μ with
      | nil => simp
      | cons p tl ih => simp [hWord, Finset.image_union, ih]
  | .series b _ c => by
      simp [Expr.mapNames, namesOf, Finset.image_union, namesOf_mapNames]

/-- Pull back a `TokenAssign` along an inverse name bijection. -/
def pullTokenAssign {M : Frame} (ψ : Name → Name) (τ : TokenAssign M) : TokenAssign M where
  obj  := fun w => τ.obj (mapWordName ψ w)
  form := fun w => τ.form (mapWordName ψ w)

/-- Sort-preserving name bijections preserve M+ `FitsUnder` on any medium `M`. -/
lemma fitsUnder_mapNames {M : Frame} (NM : FrameNotation M) (φ : Name ≃ Name)
    (hSort : ∀ n, (φ n).sort = n.sort) :
    ∀ (e : Expr) (res : Finset Name) (τ : TokenAssign M),
      FitsUnder NM (res.image φ) (pullTokenAssign φ.symm τ) (e.mapNames φ) ↔
        FitsUnder NM res τ e
  | .atom f args, res, τ => by
      have hObj : ∀ w, (pullTokenAssign φ.symm τ).obj (mapWordName φ w) = τ.obj w := by
        intro w; cases w <;> simp [pullTokenAssign, mapWordName]
      have hForm : ∀ w, (pullTokenAssign φ.symm τ).form (mapWordName φ w) = τ.form w := by
        intro w; cases w <;> simp [pullTokenAssign, mapWordName]
      simp [Expr.mapNames, FitsUnder, hObj, hForm]
  | .jointNeg es, res, τ => by
      simp only [Expr.mapNames, FitsUnder]
      induction es with
      | nil => simp [Expr.mapNames.mapNamesList, FitsUnder.FitsUnderList]
      | cons e tl ih =>
          simp [Expr.mapNames.mapNamesList, FitsUnder.FitsUnderList,
            fitsUnder_mapNames NM φ hSort e res τ, ih]
  | .absNeg z body, res, τ => by
      have hObj : ∀ w, (pullTokenAssign φ.symm τ).obj (mapWordName φ w) = τ.obj w := by
        intro w; cases w <;> simp [pullTokenAssign, mapWordName]
      have hForm : ∀ w, (pullTokenAssign φ.symm τ).form (mapWordName φ w) = τ.form w := by
        intro w; cases w <;> simp [pullTokenAssign, mapWordName]
      have hWSort : ∀ w, (mapWordName φ w).sort = w.sort := by
        intro w; cases w with
        | var _ => rfl
        | name n => exact hSort n
      have hSetObj : ∀ o, (pullTokenAssign φ.symm τ).setObj (.var z) o =
          pullTokenAssign φ.symm (τ.setObj (.var z) o) := by
        intro o; ext w <;> cases w <;> simp [TokenAssign.setObj, pullTokenAssign, mapWordName]
      have hSetForm : ∀ mf, (pullTokenAssign φ.symm τ).setForm (.var z) mf =
          pullTokenAssign φ.symm (τ.setForm (.var z) mf) := by
        intro mf; ext w <;> cases w <;> simp [TokenAssign.setForm, pullTokenAssign, mapWordName]
      simp only [Expr.mapNames, FitsUnder]
      cases hz : z.sort with
      | obj =>
          constructor <;> rintro ⟨o, hFree, hRes, hBody⟩ <;> refine ⟨o, ?_, ?_, ?_⟩
          · intro w hw hws
            have hw' : mapWordName φ w ∈ (body.mapNames φ).freeWords.erase (.var z) := by
              rw [Finset.mem_erase, freeWords_mapNames]
              refine ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_erase.mp hw).2⟩
              cases w with
              | var v => intro heq; cases heq; exact (Finset.mem_erase.mp hw).1 rfl
              | name _ => intro heq; cases heq
            simpa [hObj] using hFree _ hw' (by rw [hWSort, hws])
          · intro n hn hns
            simpa [pullTokenAssign, mapWordName] using
              hRes (φ n) (Finset.mem_image_of_mem φ hn) (by rw [hSort, hns])
          · rw [hSetObj] at hBody
            exact (fitsUnder_mapNames NM φ hSort body res (τ.setObj (.var z) o)).mp hBody
          · intro w hw hws
            rcases Finset.mem_erase.mp hw with ⟨hne, hwMem⟩
            rw [freeWords_mapNames] at hwMem
            rcases Finset.mem_image.mp hwMem with ⟨u, hu, rfl⟩
            have hu' : u ∈ body.freeWords.erase (.var z) := by
              refine Finset.mem_erase.mpr ⟨?_, hu⟩
              intro huEq; subst huEq; exact hne rfl
            rw [hObj]; exact hFree u hu' (by rw [← hWSort u, hws])
          · intro n hn hns
            rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
            simpa [pullTokenAssign, mapWordName] using hRes m hm (by rw [← hSort m, hns])
          · rw [hSetObj]
            exact (fitsUnder_mapNames NM φ hSort body res (τ.setObj (.var z) o)).mpr hBody
      | form k =>
          constructor <;> rintro ⟨mf, har, hFree, hRes, hBody⟩ <;> refine ⟨mf, har, ?_, ?_, ?_⟩
          · intro w hw hws
            have hw' : mapWordName φ w ∈ (body.mapNames φ).freeWords.erase (.var z) := by
              rw [Finset.mem_erase, freeWords_mapNames]
              refine ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_erase.mp hw).2⟩
              cases w with
              | var v => intro heq; cases heq; exact (Finset.mem_erase.mp hw).1 rfl
              | name _ => intro heq; cases heq
            simpa [hForm] using hFree _ hw' (by rw [hWSort, hws])
          · intro n hn hns
            simpa [pullTokenAssign, mapWordName] using
              hRes (φ n) (Finset.mem_image_of_mem φ hn) (by rw [hSort, hns])
          · rw [hSetForm] at hBody
            exact (fitsUnder_mapNames NM φ hSort body res (τ.setForm (.var z) mf)).mp hBody
          · intro w hw hws
            rcases Finset.mem_erase.mp hw with ⟨hne, hwMem⟩
            rw [freeWords_mapNames] at hwMem
            rcases Finset.mem_image.mp hwMem with ⟨u, hu, rfl⟩
            have hu' : u ∈ body.freeWords.erase (.var z) := by
              refine Finset.mem_erase.mpr ⟨?_, hu⟩
              intro huEq; subst huEq; exact hne rfl
            rw [hForm]; exact hFree u hu' (by rw [← hWSort u, hws])
          · intro n hn hns
            rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
            simpa [pullTokenAssign, mapWordName] using hRes m hm (by rw [← hSort m, hns])
          · rw [hSetForm]
            exact (fitsUnder_mapNames NM φ hSort body res (τ.setForm (.var z) mf)).mpr hBody
  | .hole x μ, res, τ => by
      have hObj : ∀ w, (pullTokenAssign φ.symm τ).obj (mapWordName φ w) = τ.obj w := by
        intro w; cases w <;> simp [pullTokenAssign, mapWordName]
      have hForm : ∀ w, (pullTokenAssign φ.symm τ).form (mapWordName φ w) = τ.form w := by
        intro w; cases w <;> simp [pullTokenAssign, mapWordName]
      have hWSort : ∀ w, (mapWordName φ w).sort = w.sort := by
        intro w; cases w with | var _ => rfl | name n => exact hSort n
      simp only [Expr.mapNames, FitsUnder, imgHoleMap, List.mem_map]
      constructor
      · rintro ⟨hst, hμ⟩
        refine ⟨hst, fun p hp => ?_⟩
        have h1 := hμ (mapWordName φ p.1, mapWordName φ p.2) ⟨p, hp, rfl⟩
        simpa [hWSort, hObj, hForm] using h1
      · rintro ⟨hst, hμ⟩
        refine ⟨hst, ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        simpa [hWSort, hObj, hForm] using hμ p hp
  | .series b _ c, res, τ => by
      simp [Expr.mapNames, FitsUnder, fitsUnder_mapNames NM φ hSort b,
        fitsUnder_mapNames NM φ hSort c]

/-- Any sort-preserving name bijection preserves whole-sign `Fits` on any medium. -/
theorem fits_mapNames {M : Frame} (NM : FrameNotation M) (φ : Name ≃ Name)
    (hSort : ∀ n, (φ n).sort = n.sort) (e : Expr) :
    Fits NM (e.mapNames φ) ↔ Fits NM e := by
  constructor
  · rintro ⟨τ, hObjInj, hFormInj, hFit⟩
    let τ₀ := pullTokenAssign φ τ
    refine ⟨τ₀, ?_, ?_, ?_⟩
    · intro n₁ hn₁ n₂ hn₂ hne hs₁ hs₂
      have h1 := hObjInj (φ n₁) (by rw [namesOf_mapNames]; exact Finset.mem_image_of_mem φ hn₁)
        (φ n₂) (by rw [namesOf_mapNames]; exact Finset.mem_image_of_mem φ hn₂)
        (fun heq => hne (φ.injective heq)) (by rw [hSort, hs₁]) (by rw [hSort, hs₂])
      simpa [τ₀, pullTokenAssign, mapWordName] using h1
    · intro n₁ hn₁ n₂ hn₂ hne k hs₁ hs₂
      have h1 := hFormInj (φ n₁) (by rw [namesOf_mapNames]; exact Finset.mem_image_of_mem φ hn₁)
        (φ n₂) (by rw [namesOf_mapNames]; exact Finset.mem_image_of_mem φ hn₂)
        (fun heq => hne (φ.injective heq)) k (by rw [hSort, hs₁]) (by rw [hSort, hs₂])
      simpa [τ₀, pullTokenAssign, mapWordName] using h1
    · have hEq : pullTokenAssign φ.symm τ₀ = τ := by
        ext w <;> cases w <;> simp [τ₀, pullTokenAssign, mapWordName]
      rw [namesOf_mapNames, ← hEq] at hFit
      exact (fitsUnder_mapNames NM φ hSort e (namesOf e) τ₀).mp hFit
  · rintro ⟨τ, hObjInj, hFormInj, hFit⟩
    refine ⟨pullTokenAssign φ.symm τ, ?_, ?_, ?_⟩
    · intro n₁ hn₁ n₂ hn₂ hne hs₁ hs₂
      rw [namesOf_mapNames] at hn₁ hn₂
      rcases Finset.mem_image.mp hn₁ with ⟨m₁, hm₁, rfl⟩
      rcases Finset.mem_image.mp hn₂ with ⟨m₂, hm₂, rfl⟩
      have h1 := hObjInj m₁ hm₁ m₂ hm₂ (fun heq => hne (congrArg φ heq))
        (by rw [← hSort m₁, hs₁]) (by rw [← hSort m₂, hs₂])
      simpa [pullTokenAssign, mapWordName] using h1
    · intro n₁ hn₁ n₂ hn₂ hne k hs₁ hs₂
      rw [namesOf_mapNames] at hn₁ hn₂
      rcases Finset.mem_image.mp hn₁ with ⟨m₁, hm₁, rfl⟩
      rcases Finset.mem_image.mp hn₂ with ⟨m₂, hm₂, rfl⟩
      have h1 := hFormInj m₁ hm₁ m₂ hm₂ (fun heq => hne (congrArg φ heq)) k
        (by rw [← hSort m₁, hs₁]) (by rw [← hSort m₂, hs₂])
      simpa [pullTokenAssign, mapWordName] using h1
    · rw [namesOf_mapNames]
      exact (fitsUnder_mapNames NM φ hSort e (namesOf e) τ).mpr hFit

/-- Automorphisms of Φ preserve ordered atomic states `HasAtomicState`. -/
lemma aut_preserves_hasAtomicState (g : PhiFrame.Aut) (f : PhiForm)
    (os : List PhiObj) (st : PhiState) :
    HasAtomicState phiNotation (g.permForm f) (os.map g.permObj) (g.permState st) ↔
      HasAtomicState phiNotation f os st := by
  rcases aut_classification g with ⟨swap, mPerm, hObj, hForm, hState⟩
  rw [hObj, hForm, hState]
  cases os with
  | nil => simp [HasAtomicState, phiNotation]
  | cons x tl =>
      cases tl with
      | nil => simp [HasAtomicState, phiNotation]
      | cons y tl₂ =>
          cases tl₂ with
          | cons _ _ => simp [HasAtomicState, phiNotation]
          | nil =>
              simp only [List.map_cons, List.map_nil, hasAtomicState_phi_iff]
              constructor
              · rintro (⟨i, hf, hx, hy, hst⟩ | ⟨i, hf, hx, hy, hst⟩ |
                        ⟨i, hf, hx, hy, hst⟩ | ⟨i, j, hf, hx, hy, hst⟩)
                all_goals
                  cases swap <;> cases f <;> cases x <;> cases y <;> cases st <;>
                    simp [swapABObj, permPhiForm, permPhiState] at hf hx hy hst ⊢
                  all_goals
                    try (subst hf; subst hst; exact ⟨_, rfl, rfl, rfl, rfl⟩)
                    try (rcases hf with ⟨rfl, hjf⟩; rcases hst with ⟨rfl, hjs⟩;
                         exact ⟨_, _, rfl, rfl, rfl, rfl⟩)
              · rintro (⟨i, rfl, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl, rfl⟩ |
                        ⟨i, rfl, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl, rfl⟩)
                all_goals
                  cases swap <;> simp [swapABObj, permPhiForm, permPhiState]

/-- Automorphisms of Φ preserve `AllExposedDenote` and hence standalone `HasSense`. -/
lemma exposedAtoms_mapNames (φ : Name → Name) :
    ∀ e : Expr, exposedAtoms (e.mapNames φ) =
      (exposedAtoms e).image (fun p => (mapWordName φ p.1, p.2.map (mapWordName φ)))
  | .atom f args => by simp [Expr.mapNames, exposedAtoms]
  | .jointNeg es => by
      simp only [Expr.mapNames, exposedAtoms]
      induction es with
      | nil => simp [Expr.mapNames.mapNamesList, exposedAtoms.exposedAtomsList]
      | cons e tl ih =>
          simp [Expr.mapNames.mapNamesList, exposedAtoms.exposedAtomsList,
            Finset.image_union, exposedAtoms_mapNames, ih]
  | .absNeg z body => by
      have hMem : (.var z ∈ (body.mapNames φ).freeWords) ↔ (.var z ∈ body.freeWords) := by
        rw [freeWords_mapNames, Finset.mem_image]
        constructor
        · rintro ⟨w, hw, hwEq⟩; cases w with
          | var v => cases hwEq; exact hw
          | name _ => cases hwEq
        · intro hz; exact ⟨.var z, hz, rfl⟩
      simp only [Expr.mapNames, exposedAtoms, hMem]
      split_ifs
      · simp
      · exact exposedAtoms_mapNames φ body
  | .hole _ _ => by simp [Expr.mapNames, exposedAtoms]
  | .series b _ c => by
      simp [Expr.mapNames, exposedAtoms, Finset.image_union, exposedAtoms_mapNames]

lemma allExposedDenote_aut (g : PhiFrame.Aut) (e : Expr) :
    AllExposedDenote phiNotation (e.mapNames (autNameMap g)) ↔
      AllExposedDenote phiNotation e := by
  have hIsName : ∀ w, (mapWordName (autNameMap g) w).isName = w.isName := by
    intro w; cases w <;> rfl
  constructor
  · intro h p hp hp1 hp2
    have hp' : (mapWordName (autNameMap g) p.1, p.2.map (mapWordName (autNameMap g))) ∈
        exposedAtoms (e.mapNames (autNameMap g)) := by
      rw [exposedAtoms_mapNames]; exact Finset.mem_image_of_mem _ hp
    rcases h _ hp' (by rw [hIsName]; exact hp1)
        (by intro a ha; rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩; rw [hIsName]; exact hp2 b hb)
      with ⟨f', os', st', hf', hlen', hos', hst'⟩
    refine ⟨g.permForm.symm f', os'.map g.permObj.symm, g.permState.symm st', ?_, ?_, ?_, ?_⟩
    · cases hw : p.1 with
      | var _ => rw [hw] at hp1; cases hp1
      | name n =>
          rw [hw] at hf'; simp only [mapWordName, phiNotation, autNameMap_denoteForm] at hf'
          rcases Option.map_eq_some'.mp hf' with ⟨f, hf, hgf⟩
          rw [← hgf, Equiv.symm_apply_apply]; exact hf
    · simpa using hlen'
    · intro i
      have hi := hos' ⟨i.1, by simp [i.2]⟩
      simp only [List.getElem_map] at hi ⊢
      cases hw : p.2[i] with
      | var _ =>
          have := hp2 p.2[i] (List.getElem_mem _)
          rw [hw] at this; cases this
      | name n =>
          rw [hw] at hi; simp only [mapWordName, phiNotation, autNameMap_denoteObj] at hi
          rcases Option.map_eq_some'.mp hi with ⟨o, ho, hgo⟩
          rw [← hgo, Equiv.symm_apply_apply]; exact ho
    · have hback := (aut_preserves_hasAtomicState g (g.permForm.symm f')
        (os'.map g.permObj.symm) (g.permState.symm st')).mp
      simp only [Equiv.apply_symm_apply, List.map_map] at hback
      have hId : (os'.map (g.permObj ∘ g.permObj.symm)) = os' := by simp
      rw [hId] at hback
      exact hback hst'
  · intro h p' hp' hp1' hp2'
    rw [exposedAtoms_mapNames] at hp'
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    rcases h p hp (by simpa [hIsName] using hp1')
        (fun a ha => by simpa [hIsName] using hp2' _ (List.mem_map_of_mem ha))
      with ⟨f, os, st, hf, hlen, hos, hst⟩
    refine ⟨g.permForm f, os.map g.permObj, g.permState st, ?_, ?_, ?_, ?_⟩
    · cases hw : p.1 with
      | var _ => rw [hw] at hf; cases hf
      | name n => rw [hw] at hf; simp [mapWordName, phiNotation, autNameMap_denoteForm, hf]
    · simpa using hlen
    · intro i
      have hi := hos ⟨i.1, by simpa using i.2⟩
      simp only [List.getElem_map] at hi ⊢
      cases hw : p.2[i.1]'(by simpa using i.2) with
      | var _ => rw [hw] at hi; cases hi
      | name n => rw [hw] at hi; simp [mapWordName, phiNotation, autNameMap_denoteObj, hi]
    · exact (aut_preserves_hasAtomicState g f os st).mpr hst

theorem hasSense_aut (g : PhiFrame.Aut) (e : Expr) :
    HasSense phiNotation phiNotation (e.mapNames (autNameMap g)) ↔
      HasSense phiNotation phiNotation e := by
  simp only [HasSense, hasStateToken_mapNames,
    fits_mapNames phiNotation (autNameEquiv g) (autNameMap_sort g),
    allExposedDenote_aut g]

/-- The global transposition `(ab) ∈ Aut(Φ)` fixing all markers. -/
def swapAut : PhiFrame.Aut := mkAut true (fun _ => 1)

/-- The all-false world of Φ (witness for A19, Appendix D.5). -/
def allFalseWorld : PhiFrame.World := fun _ => false

lemma actWorld_swapAut_allFalse :
    Frame.actWorld swapAut allFalseWorld = allFalseWorld := rfl

/-- Injective maps preserve first-occurrence deduplication. -/
private lemma eraseDups_map_injective {α β : Type*} [BEq α] [LawfulBEq α]
    [BEq β] [LawfulBEq β] (f : α → β) (hf : Function.Injective f) :
    ∀ l : List α, (l.map f).eraseDups = l.eraseDups.map f
  | [] => rfl
  | a :: l => by
      have hfilter : ((l.map f).filter fun b => !(b == f a)) =
          (l.filter fun b => !(b == a)).map f := by
        induction l with
        | nil => rfl
        | cons b tl ih =>
            by_cases h : b = a
            · subst b; simp [List.filter_cons, ih]
            · have h' : f b ≠ f a := fun he => h (hf he)
              simp [List.filter_cons, h, h', ih]
      simp only [List.map_cons, List.eraseDups_cons]
      rw [hfilter, eraseDups_map_injective f hf]
termination_by l => l.length
decreasing_by
  simp_wf
  have h := List.length_filter_le (fun b : α => !(b == a)) l
  simp only [List.length_cons]
  omega

lemma applyWordMap_mapNames (g : PhiFrame.Aut) :
    ∀ (t : Expr) (σ₁ σ₂ : Word → Word),
      (∀ w, σ₁ (mapWordName (autNameMap g) w) = mapWordName (autNameMap g) (σ₂ w)) →
      applyWordMap σ₁ (t.mapNames (autNameMap g)) =
        (applyWordMap σ₂ t).map (Expr.mapNames (autNameMap g))
  | .atom f args, σ₁, σ₂, hσ => by
      simp only [Expr.mapNames, applyWordMap, Option.map_some', List.map_map]
      congr 1; congr 1
      · exact hσ f
      · ext a; exact hσ a
  | .hole x μ, σ₁, σ₂, hσ => by
      simp only [Expr.mapNames, applyWordMap, transportMap]
      have hInjW : Function.Injective (mapWordName (autNameMap g)) := by
        intro w₁ w₂ heq
        cases w₁ <;> cases w₂ <;> simp [mapWordName] at heq ⊢
        · exact heq
        · exact (autNameEquiv g).injective heq
      have hComp : mapCompatible σ₁ (imgHoleMap (mapWordName (autNameMap g)) μ) =
          mapCompatible σ₂ μ := by
        rw [Bool.eq_iff_iff, mapCompatible_eq_true, mapCompatible_eq_true]
        simp only [imgHoleMap, List.mem_map]
        constructor
        · intro h p₁ hp₁ p₂ hp₂ heq
          have h1 := h _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ (by rw [hσ p₁.1, hσ p₂.1, heq])
          rw [hσ p₁.2, hσ p₂.2] at h1; exact hInjW h1
        · intro h _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ heq
          rw [hσ p₁.1, hσ p₂.1] at heq
          rw [hσ p₁.2, hσ p₂.2]
          exact congrArg (mapWordName (autNameMap g)) (h p₁ hp₁ p₂ hp₂ (hInjW heq))
      rw [hComp]
      split_ifs
      · simp only [Option.map_some', Expr.mapNames, Expr.hole.injEq]
        have hImg : imgHoleMap σ₁ (imgHoleMap (mapWordName (autNameMap g)) μ) =
            imgHoleMap (mapWordName (autNameMap g)) (imgHoleMap σ₂ μ) := by
          simp only [imgHoleMap, List.map_map]; congr 1; ext ⟨s, t⟩; simp [hσ]
        rw [hImg]
        have hPairInj : Function.Injective (fun p : Word × Word =>
            (mapWordName (autNameMap g) p.1, mapWordName (autNameMap g) p.2)) :=
          fun p₁ p₂ h => Prod.ext (hInjW (congrArg Prod.fst h)) (hInjW (congrArg Prod.snd h))
        exact eraseDups_map_injective _ hPairInj _
      · rfl
  | .jointNeg es, σ₁, σ₂, hσ => by
      simp only [Expr.mapNames, applyWordMap]
      have hL := applyWordMapList_mapNames g es σ₁ σ₂ hσ
      rw [hL]; cases applyWordMap.applyWordMapList σ₂ es <;> rfl
  | .absNeg w body, σ₁, σ₂, hσ => by
      simp only [Expr.mapNames, applyWordMap]
      have hB := applyWordMap_mapNames g body
        (fun u => if u = .var w then .var w else σ₁ u)
        (fun u => if u = .var w then .var w else σ₂ u)
        (fun u => by
          by_cases hu : u = .var w
          · subst hu; simp [mapWordName]
          · have hne : mapWordName (autNameMap g) u ≠ .var w := by
              cases u with | var v => intro h; cases h; exact hu rfl | name _ => intro h; cases h
            simp [hu, hne, hσ u])
      rw [hB]; cases applyWordMap _ body <;> rfl
  | .series b x c, σ₁, σ₂, hσ => by
      simp only [Expr.mapNames, applyWordMap,
        applyWordMap_mapNames g b σ₁ σ₂ hσ,
        applyWordMap_mapNames g c σ₁ σ₂ hσ]
      cases applyWordMap σ₂ b <;> cases applyWordMap σ₂ c <;> rfl
where
  applyWordMapList_mapNames (g : PhiFrame.Aut) :
      ∀ (es : List Expr) (σ₁ σ₂ : Word → Word),
        (∀ w, σ₁ (mapWordName (autNameMap g) w) = mapWordName (autNameMap g) (σ₂ w)) →
        applyWordMap.applyWordMapList σ₁ (Expr.mapNames.mapNamesList (autNameMap g) es) =
          (applyWordMap.applyWordMapList σ₂ es).map (Expr.mapNames.mapNamesList (autNameMap g))
  | [], _, _, _ => rfl
  | a :: tl, σ₁, σ₂, hσ => by
      simp only [Expr.mapNames.mapNamesList, applyWordMap.applyWordMapList,
        applyWordMap_mapNames g a σ₁ σ₂ hσ,
        applyWordMapList_mapNames g tl σ₁ σ₂ hσ]
      cases applyWordMap σ₂ a <;> cases applyWordMap.applyWordMapList σ₂ tl <;> rfl

lemma dropVacuous_mapNames (φ : Name → Name) :
    ∀ t : Expr, dropVacuous (t.mapNames φ) = (dropVacuous t).mapNames φ
  | .atom _ _ => rfl
  | .hole _ _ => rfl
  | .jointNeg es => by
      simp only [Expr.mapNames, dropVacuous]; congr 1
      induction es with
      | nil => rfl
      | cons a tl ih =>
          simp [Expr.mapNames.mapNamesList, dropVacuous.dropVacuousList,
            dropVacuous_mapNames, ih]
  | .absNeg w body => by
      simp only [Expr.mapNames, dropVacuous, dropVacuous_mapNames]
      have hMem : (.var w ∈ ((dropVacuous body).mapNames φ).freeWords) ↔
          (.var w ∈ (dropVacuous body).freeWords) := by
        rw [freeWords_mapNames, Finset.mem_image]
        constructor
        · rintro ⟨u, hu, huEq⟩; cases u with
          | var v => cases huEq; exact hu
          | name _ => cases huEq
        · intro hw; exact ⟨.var w, hw, rfl⟩
      by_cases hw : .var w ∈ (dropVacuous body).freeWords <;>
        simp [hw, hMem, Expr.mapNames, Expr.mapNames.mapNamesList]
  | .series b x c => by
      simp [Expr.mapNames, dropVacuous, dropVacuous_mapNames]

lemma instVar_mapNames_aut (g : PhiFrame.Aut) (z : Var) (n : Name) (e : Expr) :
    instVar z (autNameMap g n) (e.mapNames (autNameMap g)) =
      (instVar z n e).map (Expr.mapNames (autNameMap g)) := by
  unfold instVar
  rw [applyWordMap_mapNames g e
    (fun w => if w = .var z then .name (autNameMap g n) else w)
    (fun w => if w = .var z then .name n else w)
    (fun w => by cases w with
      | var v => by_cases hv : v = z <;> simp [hv, mapWordName]
      | name m => simp [mapWordName])]
  cases applyWordMap _ e <;> simp [dropVacuous_mapNames]

lemma freeHoles_mapNames (φ : Name → Name) :
    ∀ e : Expr, (e.mapNames φ).freeHoles = e.freeHoles
  | .atom _ _ => rfl
  | .jointNeg es => by
      simp only [Expr.mapNames, Expr.freeHoles]
      induction es with
      | nil => rfl
      | cons a tl ih =>
          simp [Expr.mapNames.mapNamesList, Expr.freeHoles.freeHolesList,
            freeHoles_mapNames, ih]
  | .absNeg _ body => freeHoles_mapNames φ body
  | .hole _ _ => rfl
  | .series b _ c => by simp [Expr.mapNames, Expr.freeHoles, freeHoles_mapNames]

lemma maxVarId_mapNames (φ : Name → Name) :
    ∀ e : Expr, (e.mapNames φ).maxVarId = e.maxVarId
  | .atom f args => by
      have hW : ∀ w, Expr.maxVarId.wordId (mapWordName φ w) = Expr.maxVarId.wordId w := by
        intro w; cases w <;> rfl
      simp only [Expr.mapNames, Expr.maxVarId, hW]
      congr 1; induction args with
      | nil => rfl
      | cons a tl ih => simp [hW, ih]
  | .jointNeg es => by
      simp only [Expr.mapNames, Expr.maxVarId]
      induction es with
      | nil => rfl
      | cons a tl ih =>
          simp [Expr.mapNames.mapNamesList, Expr.maxVarId.maxVarIdList, maxVarId_mapNames, ih]
  | .absNeg _ body => by simp [Expr.mapNames, Expr.maxVarId, maxVarId_mapNames]
  | .hole _ μ => by
      have hW : ∀ w, Expr.maxVarId.wordId (mapWordName φ w) = Expr.maxVarId.wordId w := by
        intro w; cases w <;> rfl
      simp only [Expr.mapNames, Expr.maxVarId, imgHoleMap]
      induction μ with
      | nil => rfl
      | cons p tl ih => simp [hW, ih]
  | .series b _ c => by simp [Expr.mapNames, Expr.maxVarId, maxVarId_mapNames]

lemma freshenBinders_mapNames (φ : Name → Name) (offset : Nat) :
    ∀ e : Expr, (e.mapNames φ).freshenBinders offset = (e.freshenBinders offset).mapNames φ
  | .atom _ _ => by simp [Expr.freshenBinders, Expr.mapNames]
  | .hole _ _ => by simp [Expr.freshenBinders, Expr.mapNames]
  | .jointNeg es => by
      simp only [Expr.mapNames, Expr.freshenBinders]; congr 1
      exact freshenList_mapNames φ offset es
  | .absNeg z body => by
      have hRen : ∀ old fresh (t : Expr),
          (t.mapNames φ).renameVar old fresh = (t.renameVar old fresh).mapNames φ := by
        intro old fresh t
        induction t with
        | atom f args =>
            have hW : ∀ w, (if mapWordName φ w = .var old then .var fresh else mapWordName φ w) =
                mapWordName φ (if w = .var old then .var fresh else w) := by
              intro w; cases w with
              | var v => by_cases hv : v = old <;> simp [hv, mapWordName]
              | name m => simp [mapWordName]
            simp only [Expr.mapNames, Expr.renameVar, List.map_map, hW]
            congr 1; ext a; exact hW a
        | hole x μ =>
            have hW : ∀ w, (if mapWordName φ w = .var old then .var fresh else mapWordName φ w) =
                mapWordName φ (if w = .var old then .var fresh else w) := by
              intro w; cases w with
              | var v => by_cases hv : v = old <;> simp [hv, mapWordName]
              | name m => simp [mapWordName]
            simp only [Expr.mapNames, Expr.renameVar, imgHoleMap, List.map_map]
            congr 1; ext ⟨s, u⟩; simp [hW]
        | jointNeg es ih =>
            simp only [Expr.mapNames, Expr.renameVar]; congr 1
            induction es with
            | nil => rfl
            | cons a tl ihtl =>
                simp [Expr.mapNames.mapNamesList, Expr.renameVar.renameVarList, ih, ihtl]
        | absNeg w b ih =>
            simp only [Expr.mapNames, Expr.renameVar]
            split_ifs <;> simp [Expr.mapNames, ih]
        | series b x c ihb ihc => simp [Expr.mapNames, Expr.renameVar, ihb, ihc]
      simp [Expr.mapNames, Expr.freshenBinders, hRen, freshenBinders_mapNames]
  | .series b x c => by
      simp [Expr.mapNames, Expr.freshenBinders, freshenBinders_mapNames]
termination_by e => e.shapeSize
decreasing_by
  all_goals simp_wf
  all_goals simp [Expr.shapeSize]
  all_goals omega
where
  freshenList_mapNames (φ : Name → Name) (offset : Nat) : ∀ es : List Expr,
      Expr.freshenBinders.freshenList offset (Expr.mapNames.mapNamesList φ es) =
        Expr.mapNames.mapNamesList φ (Expr.freshenBinders.freshenList offset es)
  | [] => by simp [Expr.freshenBinders.freshenList, Expr.mapNames.mapNamesList]
  | e :: es => by
      simp [Expr.mapNames.mapNamesList, Expr.freshenBinders.freshenList,
        freshenBinders_mapNames, freshenList_mapNames]
  termination_by es => Expr.shapeSize.shapeList es
  decreasing_by
    all_goals simp_wf
    all_goals simp [Expr.shapeSize.shapeList]
    all_goals omega

lemma seriesTerm_mapNames_aut (g : PhiFrame.Aut) (b : Expr) (x : HoleId) (c : Expr) (m : Nat) :
    seriesTerm (b.mapNames (autNameMap g)) x (c.mapNames (autNameMap g)) m =
      (seriesTerm b x c m).map (Expr.mapNames (autNameMap g)) := by
  have hSub : ∀ (filler e : Expr),
      substHole x (filler.mapNames (autNameMap g)) (e.mapNames (autNameMap g)) =
        (substHole x filler e).map (Expr.mapNames (autNameMap g)) := by
    intro filler e
    unfold substHole
    rw [maxVarId_mapNames, maxVarId_mapNames]
    set off := max e.maxVarId filler.maxVarId + 1
    have hGo : ∀ t : Expr,
        substHole.go x (filler.mapNames (autNameMap g)) off (t.mapNames (autNameMap g)) =
          (substHole.go x filler off t).map (Expr.mapNames (autNameMap g)) := by
      intro t
      induction t with
      | atom _ _ => rfl
      | jointNeg es ih =>
          simp only [Expr.mapNames, substHole.go]
          suffices ∀ l, substHole.goList x (filler.mapNames (autNameMap g)) off
              (Expr.mapNames.mapNamesList (autNameMap g) l) =
            (substHole.goList x filler off l).map (Expr.mapNames.mapNamesList (autNameMap g)) by
            rw [this es]; cases substHole.goList x filler off es <;> rfl
          intro l
          induction l with
          | nil => rfl
          | cons a tl ihtl =>
              simp only [Expr.mapNames.mapNamesList, substHole.goList,
                ih a (List.mem_cons_self _ _), ihtl (fun u hu => ih u (List.mem_cons_of_mem _ hu))]
              cases substHole.go x filler off a <;> cases substHole.goList x filler off tl <;> rfl
      | absNeg z body ih =>
          simp only [Expr.mapNames, substHole.go, ih]
          cases substHole.go x filler off body <;> rfl
      | hole y μ =>
          simp only [Expr.mapNames, substHole.go]
          split_ifs
          · rw [freshenBinders_mapNames]
            refine applyWordMap_mapNames g _ _ _ (fun w => ?_)
            -- lookupWordMap commutes with injective mapWordName
            have hInjW : Function.Injective (mapWordName (autNameMap g)) := by
              intro w₁ w₂ heq
              cases w₁ <;> cases w₂ <;> simp [mapWordName] at heq ⊢
              · exact heq
              · exact (autNameEquiv g).injective heq
            unfold lookupWordMap imgHoleMap
            induction μ with
            | nil => rfl
            | cons p tl ihtl =>
                simp only [List.map_cons, List.find?_cons]
                have hEqB : (mapWordName (autNameMap g) p.1 == mapWordName (autNameMap g) w) =
                    (p.1 == w) := by
                  rw [Bool.eq_iff_iff]; simp [hInjW.eq_iff]
                rw [hEqB]; cases p.1 == w <;> simp [ihtl]
          · rfl
      | series b' y c' ihb ihc =>
          simp only [Expr.mapNames, substHole.go, ihb]
          cases substHole.go x filler off b' with
          | none => rfl
          | some b'' =>
              simp only [Option.bind_some, Option.map_some']
              split_ifs
              · rfl
              · rw [ihc]; cases substHole.go x filler off c' <;> rfl
    rw [hGo e]
    cases substHole.go x filler off e <;> simp [dropVacuous_mapNames]
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [seriesTerm, ih]
      cases seriesTerm b x c m with
      | none    => rfl
      | some tm => simp [hSub]

/-- **Full Automorphism Equivariance of `refEval` on Φ** (Appendix D.5, A19):
    For every `g ∈ Aut(Φ)`, world `χ`, and expression `e`,
    `refEval (g · χ) (g(e)) = refEval χ e`. -/
theorem refEval_aut_equivariant (g : PhiFrame.Aut) (χ : PhiFrame.World) (e : Expr) :
    refEval phiNotation phiNotation (Frame.actWorld g χ) (e.mapNames (autNameMap g)) =
      refEval phiNotation phiNotation χ e := by
  classical
  suffices ∀ (r : Ordinal.{0}) (t : Expr), exprRank (fun _ => 0) t ≤ r →
      refEval phiNotation phiNotation (Frame.actWorld g χ) (t.mapNames (autNameMap g)) =
        refEval phiNotation phiNotation χ t from
    this (exprRank (fun _ => 0) e) e (le_refl _)
  intro r
  induction r using WellFounded.induction (wellFounded_lt (α := Ordinal.{0})) with
  | h r ih =>
      intro t ht
      -- Unfold refEval once on both sides using WellFounded.fix_eq
      have hUnfold : ∀ (W : PhiFrame.World) (u : Expr),
          refEval phiNotation phiNotation W u =
            match u with
            | .atom f args =>
                decide (∃ (fm : PhiForm) (os : List PhiObj) (st : PhiState),
                  (match f with | .name n => denotePhiForm n = some fm | .var _ => False) ∧
                  ∃ hlen : args.length = os.length,
                  (∀ i : Fin args.length,
                    match args[i] with
                    | .name n => denotePhiObj n = some (os[i.1]'(by omega))
                    | .var _  => False) ∧
                  HasAtomicState phiNotation fm os st ∧
                  W st = true)
            | .jointNeg es =>
                decide (∀ e' ∈ es, refEval phiNotation phiNotation W e' = false)
            | .absNeg z body =>
                if .var z ∈ body.freeWords then
                  match z.sort with
                  | .obj =>
                      decide (∀ o : PhiObj,
                        (∀ n ∈ namesOf body, denotePhiObj n ≠ some o) →
                        ∀ inst, instVar z (nameOfPhiObj o) body = some inst →
                        HasSense phiNotation phiNotation inst →
                        refEval phiNotation phiNotation W inst = false)
                  | .form k =>
                      decide (∀ fm : PhiForm, phiNotation.arity fm = k →
                        (∀ n ∈ namesOf body, denotePhiForm n ≠ some fm) →
                        ∀ inst, instVar z (nameOfPhiForm fm) body = some inst →
                        HasSense phiNotation phiNotation inst →
                        refEval phiNotation phiNotation W inst = false)
                else
                  !(refEval phiNotation phiNotation W body)
            | .hole _ _ => false
            | .series b x c =>
                decide (∀ (_ : ∀ m tm, seriesTerm b x c m = some tm → tm.freeHoles = ∅),
                  ∀ m tm, seriesTerm b x c m = some tm →
                  HasSense phiNotation phiNotation tm →
                  refEval phiNotation phiNotation W tm = false) := by
        intro W u
        conv_lhs => unfold refEval; rw [WellFounded.fix_eq]
        cases u <;> rfl
      rw [hUnfold, hUnfold]
      cases t with
      | hole _ _ => rfl
      | atom f args =>
          simp only [Expr.mapNames, decide_eq_decide]
          constructor
          · rintro ⟨fm', os', st', hf', hlen', hos', hst', hW'⟩
            refine ⟨g.permForm.symm fm', os'.map g.permObj.symm, g.permState.symm st', ?_, ?_, ?_, ?_, ?_⟩
            · cases f with
              | var _ => cases hf'
              | name n =>
                  simp only [mapWordName, autNameMap_denoteForm] at hf'
                  rcases Option.map_eq_some'.mp hf' with ⟨fm, hfm, rfl⟩
                  simpa using hfm
            · simpa using hlen'
            · intro i
              have hi := hos' ⟨i.1, by simp [i.2]⟩
              simp only [List.getElem_map] at hi ⊢
              cases hw : args[i] with
              | var _ => rw [hw] at hi; cases hi
              | name n =>
                  rw [hw] at hi; simp only [mapWordName, autNameMap_denoteObj] at hi
                  rcases Option.map_eq_some'.mp hi with ⟨o, ho, rfl⟩
                  simpa using ho
            · have hback := (aut_preserves_hasAtomicState g (g.permForm.symm fm')
                (os'.map g.permObj.symm) (g.permState.symm st')).mp
              have hId : (os'.map g.permObj.symm).map g.permObj = os' := by simp
              simpa [hId] using hback hst'
            · exact hW'
          · rintro ⟨fm, os, st, hf, hlen, hos, hst, hW⟩
            refine ⟨g.permForm fm, os.map g.permObj, g.permState st, ?_, ?_, ?_, ?_, ?_⟩
            · cases f with
              | var _ => cases hf
              | name n => simp [mapWordName, autNameMap_denoteForm, hf]
            · simpa using hlen
            · intro i
              have hi := hos ⟨i.1, by simpa using i.2⟩
              simp only [List.getElem_map] at hi ⊢
              cases hw : args[i.1]'(by simpa using i.2) with
              | var _ => rw [hw] at hi; cases hi
              | name n => rw [hw] at hi; simp [mapWordName, autNameMap_denoteObj, hi]
            · exact (aut_preserves_hasAtomicState g fm os st).mpr hst
            · simpa [Frame.actWorld] using hW
      | jointNeg es =>
          simp only [Expr.mapNames, decide_eq_decide]
          have hMemList : ∀ u, u ∈ Expr.mapNames.mapNamesList (autNameMap g) es ↔
              ∃ e' ∈ es, e'.mapNames (autNameMap g) = u := by
            intro u; induction es with
            | nil => simp [Expr.mapNames.mapNamesList]
            | cons a tl ihtl => simp [Expr.mapNames.mapNamesList, ihtl]
          constructor
          · intro h e' he'
            have hlt : exprRank (fun _ => 0) e' < r :=
              lt_of_le_of_lt (exprRank_le_listMaxRank (fun _ => 0) he')
                (lt_of_lt_of_le (ordinal_lt_add_one _) ht)
            rw [← ih _ hlt e' (le_refl _)]
            exact h _ ((hMemList _).mpr ⟨e', he', rfl⟩)
          · intro h u hu
            rcases (hMemList u).mp hu with ⟨e', he', rfl⟩
            have hlt : exprRank (fun _ => 0) e' < r :=
              lt_of_le_of_lt (exprRank_le_listMaxRank (fun _ => 0) he')
                (lt_of_lt_of_le (ordinal_lt_add_one _) ht)
            rw [ih _ hlt e' (le_refl _)]
            exact h e' he'
      | absNeg z body =>
          have hMemZ : (.var z ∈ (body.mapNames (autNameMap g)).freeWords) ↔
              (.var z ∈ body.freeWords) := by
            rw [freeWords_mapNames, Finset.mem_image]
            constructor
            · rintro ⟨w, hw, hwEq⟩; cases w with
              | var v => cases hwEq; exact hw
              | name _ => cases hwEq
            · intro hz; exact ⟨.var z, hz, rfl⟩
          simp only [Expr.mapNames, hMemZ]
          by_cases hz : .var z ∈ body.freeWords
          · simp only [hz, ↓reduceIte]
            cases hzSort : z.sort with
            | obj =>
                simp only [decide_eq_decide]
                constructor
                · intro h o hNPlus inst hInst hSen
                  have hlt : exprRank (fun _ => 0) inst < r := by
                    rw [exprRank_instVar (fun _ => 0) hInst]
                    exact lt_of_lt_of_le (ordinal_lt_add_one _) ht
                  rw [← ih _ hlt inst (le_refl _)]
                  have hInst' : instVar z (nameOfPhiObj (g.permObj o))
                      (body.mapNames (autNameMap g)) = some (inst.mapNames (autNameMap g)) := by
                    have hNm : autNameMap g (nameOfPhiObj o) = nameOfPhiObj (g.permObj o) := by
                      simp [autNameMap, denotePhiObj_nameOf]
                    rw [← hNm, instVar_mapNames_aut g z (nameOfPhiObj o) body, hInst]; rfl
                  have hNPlus' : ∀ n ∈ namesOf (body.mapNames (autNameMap g)),
                      denotePhiObj n ≠ some (g.permObj o) := by
                    intro n hn hEq
                    rw [namesOf_mapNames] at hn
                    rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
                    rw [autNameMap_denoteObj] at hEq
                    rcases Option.map_eq_some'.mp hEq with ⟨o', ho', hgo⟩
                    exact hNPlus m hm (by rw [ho', g.permObj.injective hgo])
                  exact h (g.permObj o) hNPlus' _ hInst' ((hasSense_aut g inst).mpr hSen)
                · intro h o' hNPlus' inst' hInst' hSen'
                  let o := g.permObj.symm o'
                  have hNm : autNameMap g (nameOfPhiObj o) = nameOfPhiObj o' := by
                    simp [autNameMap, denotePhiObj_nameOf, o]
                  rw [← hNm, instVar_mapNames_aut g z (nameOfPhiObj o) body,
                    Option.map_eq_some'] at hInst'
                  rcases hInst' with ⟨inst, hInst, rfl⟩
                  have hlt : exprRank (fun _ => 0) inst < r := by
                    rw [exprRank_instVar (fun _ => 0) hInst]
                    exact lt_of_lt_of_le (ordinal_lt_add_one _) ht
                  rw [ih _ hlt inst (le_refl _)]
                  have hNPlus : ∀ n ∈ namesOf body, denotePhiObj n ≠ some o := by
                    intro n hn hEq
                    have h1 := hNPlus' (autNameMap g n)
                      (by rw [namesOf_mapNames]; exact Finset.mem_image_of_mem _ hn)
                    rw [autNameMap_denoteObj, hEq] at h1
                    exact h1 (by simp [o])
                  exact h o hNPlus inst hInst ((hasSense_aut g inst).mp hSen')
            | form k =>
                simp only [decide_eq_decide]
                constructor
                · intro h fm har hNPlus inst hInst hSen
                  have hlt : exprRank (fun _ => 0) inst < r := by
                    rw [exprRank_instVar (fun _ => 0) hInst]
                    exact lt_of_lt_of_le (ordinal_lt_add_one _) ht
                  rw [← ih _ hlt inst (le_refl _)]
                  have hNm : autNameMap g (nameOfPhiForm fm) = nameOfPhiForm (g.permForm fm) := by
                    have hNoObj : denotePhiObj (nameOfPhiForm fm) = none := by cases fm <;> rfl
                    simp [autNameMap, hNoObj, denotePhiForm_nameOf]
                  have hInst' : instVar z (nameOfPhiForm (g.permForm fm))
                      (body.mapNames (autNameMap g)) = some (inst.mapNames (autNameMap g)) := by
                    rw [← hNm, instVar_mapNames_aut g z (nameOfPhiForm fm) body, hInst]; rfl
                  have hNPlus' : ∀ n ∈ namesOf (body.mapNames (autNameMap g)),
                      denotePhiForm n ≠ some (g.permForm fm) := by
                    intro n hn hEq
                    rw [namesOf_mapNames] at hn
                    rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
                    rw [autNameMap_denoteForm] at hEq
                    rcases Option.map_eq_some'.mp hEq with ⟨f', hf', hgf⟩
                    exact hNPlus m hm (by rw [hf', g.permForm.injective hgf])
                  exact h (g.permForm fm) har hNPlus' _ hInst' ((hasSense_aut g inst).mpr hSen)
                · intro h fm' har' hNPlus' inst' hInst' hSen'
                  let fm := g.permForm.symm fm'
                  have hNm : autNameMap g (nameOfPhiForm fm) = nameOfPhiForm fm' := by
                    have hNoObj : denotePhiObj (nameOfPhiForm fm) = none := by cases fm <;> rfl
                    simp [autNameMap, hNoObj, denotePhiForm_nameOf, fm]
                  rw [← hNm, instVar_mapNames_aut g z (nameOfPhiForm fm) body,
                    Option.map_eq_some'] at hInst'
                  rcases hInst' with ⟨inst, hInst, rfl⟩
                  have hlt : exprRank (fun _ => 0) inst < r := by
                    rw [exprRank_instVar (fun _ => 0) hInst]
                    exact lt_of_lt_of_le (ordinal_lt_add_one _) ht
                  rw [ih _ hlt inst (le_refl _)]
                  have hNPlus : ∀ n ∈ namesOf body, denotePhiForm n ≠ some fm := by
                    intro n hn hEq
                    have h1 := hNPlus' (autNameMap g n)
                      (by rw [namesOf_mapNames]; exact Finset.mem_image_of_mem _ hn)
                    rw [autNameMap_denoteForm, hEq] at h1
                    exact h1 (by simp [fm])
                  exact h fm har' hNPlus inst hInst ((hasSense_aut g inst).mp hSen')
          · simp only [hz, ↓reduceIte]
            have hlt : exprRank (fun _ => 0) body < r := lt_of_lt_of_le (ordinal_lt_add_one _) ht
            rw [ih _ hlt body (le_refl _)]
      | series b x c =>
          simp only [Expr.mapNames, decide_eq_decide]
          have hClIff : (∀ m tm', seriesTerm (b.mapNames (autNameMap g)) x
              (c.mapNames (autNameMap g)) m = some tm' → tm'.freeHoles = ∅) ↔
              (∀ m tm, seriesTerm b x c m = some tm → tm.freeHoles = ∅) := by
            constructor
            · intro h m tm htm
              have h1 := h m (tm.mapNames (autNameMap g))
                (by rw [seriesTerm_mapNames_aut, htm]; rfl)
              rwa [freeHoles_mapNames] at h1
            · intro h m tm' htm'
              rw [seriesTerm_mapNames_aut, Option.map_eq_some'] at htm'
              rcases htm' with ⟨tm, htm, rfl⟩
              rw [freeHoles_mapNames]; exact h m tm htm
          constructor
          · intro h hCl m tm htm hSen
            have hlt : exprRank (fun _ => 0) tm < r :=
              lt_of_lt_of_le (exprRank_seriesTerm_lt hCl htm) ht
            rw [← ih _ hlt tm (le_refl _)]
            exact h (hClIff.mpr hCl) m _ (by rw [seriesTerm_mapNames_aut, htm]; rfl)
              ((hasSense_aut g tm).mpr hSen)
          · intro h hCl' m tm' htm' hSen'
            rw [seriesTerm_mapNames_aut, Option.map_eq_some'] at htm'
            rcases htm' with ⟨tm, htm, rfl⟩
            have hCl := hClIff.mp hCl'
            have hlt : exprRank (fun _ => 0) tm < r :=
              lt_of_lt_of_le (exprRank_seriesTerm_lt hCl htm) ht
            rw [ih _ hlt tm (le_refl _)]
            exact h hCl m tm htm ((hasSense_aut g tm).mp hSen')

/-- **Axiom A19 on Φ** (Appendix D.5):
    At `allFalseWorld`, `a ≠ b` agree in sense and truth on every name-free unary formula `Ψ(x)`. -/
theorem phi_A19 (x : Var) (hx : x.sort = .obj) (Ψ : Expr) (hNF : NoNames Ψ) :
    (∀ instA instB,
      instVar x (nameOfPhiObj .a) Ψ = some instA →
      instVar x (nameOfPhiObj .b) Ψ = some instB →
      (HasSense phiNotation phiNotation instA ↔ HasSense phiNotation phiNotation instB) ∧
      refEval phiNotation phiNotation allFalseWorld instA =
        refEval phiNotation phiNotation allFalseWorld instB) := by
  intro instA instB hA hB
  have hMapΨ : Ψ.mapNames (autNameMap swapAut) = Ψ := mapNames_of_noNames _ Ψ hNF
  have hNm : autNameMap swapAut (nameOfPhiObj .a) = nameOfPhiObj .b := rfl
  have hEqInst : instB = instA.mapNames (autNameMap swapAut) := by
    have h1 := instVar_mapNames_aut swapAut x (nameOfPhiObj .a) Ψ
    rw [hNm, hMapΨ, hA, hB] at h1
    exact Option.some.inj h1
  subst hEqInst
  refine ⟨(hasSense_aut swapAut instA).symm, ?_⟩
  have h2 := refEval_aut_equivariant swapAut allFalseWorld instA
  rw [actWorld_swapAut_allFalse] at h2
  exact h2.symm

/-! ### 4.5 D.1, D.2 (A17 Isomorphism Reconstruction), and D.4 (A16 Descriptions) -/

/-- Exact world invariants read by D.2's completely general sentence families. -/
def invHT (W : PhiFrame.World) (i : Nat) : Bool := W (.rHO i)

def markerTrueCount (W : PhiFrame.World) (i : Nat) : Nat :=
  (Finset.univ.filter fun j : Fin (i + 1) => W (.mHO i j) = true).card

def invMC (W : PhiFrame.World) (i k : Nat) : Bool :=
  decide (k ≤ markerTrueCount W i)

def invTT (W : PhiFrame.World) (i : Nat) : Bool := W (.rAB i) && W (.rBA i)
def invFF (W : PhiFrame.World) (i : Nat) : Bool := !W (.rAB i) && !W (.rBA i)
def invMIX (W : PhiFrame.World) (i : Nat) : Bool :=
  (W (.rAB i) && !W (.rBA i)) || (!W (.rAB i) && W (.rBA i))

def invOR (W : PhiFrame.World) (i j : Nat) : Bool :=
  (W (.rAB i) && !W (.rBA i) && W (.rAB j) && !W (.rBA j)) ||
  (!W (.rAB i) && W (.rBA i) && !W (.rAB j) && W (.rBA j))

/-- **D.2 Isomorphism Reconstruction Theorem (A17)**:
    Any two worlds of Φ agreeing on the six invariant families `HT, MC, TT, FF, MIX, OR`
    are isomorphic via an explicit `g ∈ Aut(Φ)`. -/
theorem phi_A17_reconstruct (W W' : PhiFrame.World)
    (hHT  : ∀ i, invHT W i = invHT W' i)
    (hMC  : ∀ i k, invMC W i k = invMC W' i k)
    (hTT  : ∀ i, invTT W i = invTT W' i)
    (hFF  : ∀ i, invFF W i = invFF W' i)
    (hMIX : ∀ i, invMIX W i = invMIX W' i)
    (hOR  : ∀ i j, i ≠ j → invOR W i j = invOR W' i j) :
    Frame.WorldIso W W' := by
  classical
  -- 1. Build marker permutation within each unit i matching true-marker subsets
  have hCountEq : ∀ i, markerTrueCount W i = markerTrueCount W' i := by
    intro i
    have hle1 : markerTrueCount W i ≤ markerTrueCount W' i := by
      have h1 := hMC i (markerTrueCount W i)
      simp only [invMC, le_refl, decide_true] at h1
      exact of_decide_eq_true h1.symm
    have hle2 : markerTrueCount W' i ≤ markerTrueCount W i := by
      have h2 := hMC i (markerTrueCount W' i)
      simp only [invMC, le_refl, decide_true] at h2
      exact of_decide_eq_true h2
    omega
  have hMPermEx : ∀ i, ∃ π : Equiv.Perm (Fin (i + 1)),
      ∀ j, W' (.mHO i (π j)) = W (.mHO i j) := by
    intro i
    let P : Fin (i + 1) → Prop := fun j => W (.mHO i j) = true
    let Q : Fin (i + 1) → Prop := fun j => W' (.mHO i j) = true
    have hCardT : Fintype.card {j // P j} = Fintype.card {j // Q j} := by
      simpa [Fintype.card_subtype, markerTrueCount, P, Q] using hCountEq i
    have hCardF : Fintype.card {j // ¬P j} = Fintype.card {j // ¬Q j} := by
      have h1 := Fintype.card_subtype_compl P
      have h2 := Fintype.card_subtype_compl Q
      omega
    let eT : {j // P j} ≃ {j // Q j} := Fintype.equivOfCardEq hCardT
    let eF : {j // ¬P j} ≃ {j // ¬Q j} := Fintype.equivOfCardEq hCardF
    let π : Equiv.Perm (Fin (i + 1)) :=
      (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr eT eF).trans (Equiv.sumCompl Q))
    refine ⟨π, fun j => ?_⟩
    by_cases hj : P j
    · have hπj : π j = (eT ⟨j, hj⟩).1 := by
        simp [π, Equiv.sumCompl_symm_apply_of_pos hj]
      rw [hπj, (eT ⟨j, hj⟩).2, hj]
    · have hπj : π j = (eF ⟨j, hj⟩).1 := by
        simp [π, Equiv.sumCompl_symm_apply_of_neg hj]
      rw [hπj]
      have h1 : W' (.mHO i (eF ⟨j, hj⟩).1) = false := Bool.eq_false_iff.mpr (eF ⟨j, hj⟩).2
      have h2 : W (.mHO i j) = false := Bool.eq_false_iff.mpr hj
      rw [h1, h2]
  let mPerm : (i : Nat) → Equiv.Perm (Fin (i + 1)) :=
    fun i => Classical.choose (hMPermEx i)
  have hmPerm : ∀ i j, W' (.mHO i (mPerm i j)) = W (.mHO i j) :=
    fun i => Classical.choose_spec (hMPermEx i)
  -- 2. Choose the single global swap bit from any mixed unit i₀ (if one exists)
  let swap : Bool :=
    if hex : ∃ i, invMIX W i = true then
      let i₀ := Classical.choose hex
      decide (W (.rAB i₀) ≠ W' (.rAB i₀))
    else false
  let g := mkAut swap mPerm
  refine ⟨g, ?_⟩
  funext s
  -- Prove W (g.permState.symm s) = W' s by proving W' (g.permState s') = W s' for all s'
  suffices hFwd : ∀ s', W' (g.permState s') = W s' by
    have := hFwd (g.permState.symm s)
    simpa [Frame.actWorld] using this.symm
  intro s'
  cases s' with
  | rHO i => exact (hHT i).symm
  | mHO i j => exact hmPerm i j
  | rAB i =>
      have htt := hTT i; have hff := hFF i; have hmix := hMIX i
      by_cases hM : invMIX W i = true
      · have hex : ∃ k, invMIX W k = true := ⟨i, hM⟩
        let i₀ := Classical.choose hex
        have hM₀ : invMIX W i₀ = true := Classical.choose_spec hex
        have hM₀' : invMIX W' i₀ = true := by rw [← hMIX i₀, hM₀]
        have hM' : invMIX W' i = true := by rw [← hmix, hM]
        have hSwapDef : swap = decide (W (.rAB i₀) ≠ W' (.rAB i₀)) := by simp [swap, hex]
        by_cases hi : i = i₀
        · subst hi
          simp only [g, mkAut, permPhiState, hSwapDef]
          cases h1 : W (.rAB i) <;> cases h2 : W (.rBA i) <;>
            cases h3 : W' (.rAB i) <;> cases h4 : W' (.rBA i) <;>
            simp [invMIX, h1, h2, h3, h4] at hM hM' ⊢
        · have hor := hOR i₀ i (Ne.symm hi)
          simp only [g, mkAut, permPhiState, hSwapDef]
          cases h1 : W (.rAB i₀) <;> cases h2 : W (.rBA i₀) <;>
            cases h3 : W' (.rAB i₀) <;> cases h4 : W' (.rBA i₀) <;>
            cases h5 : W (.rAB i) <;> cases h6 : W (.rBA i) <;>
            cases h7 : W' (.rAB i) <;> cases h8 : W' (.rBA i) <;>
            simp [invMIX, invOR, h1, h2, h3, h4, h5, h6, h7, h8] at hM₀ hM₀' hM hM' hor ⊢
      · -- Non-mixed unit: both orientation bits are equal (TT or FF), so swap is invariant
        simp only [g, mkAut, permPhiState]
        cases swap <;>
          cases h1 : W (.rAB i) <;> cases h2 : W (.rBA i) <;>
          cases h3 : W' (.rAB i) <;> cases h4 : W' (.rBA i) <;>
          simp [invTT, invFF, invMIX, h1, h2, h3, h4] at htt hff hmix hM ⊢
  | rBA i =>
      have htt := hTT i; have hff := hFF i; have hmix := hMIX i
      by_cases hM : invMIX W i = true
      · have hex : ∃ k, invMIX W k = true := ⟨i, hM⟩
        let i₀ := Classical.choose hex
        have hM₀ : invMIX W i₀ = true := Classical.choose_spec hex
        have hM₀' : invMIX W' i₀ = true := by rw [← hMIX i₀, hM₀]
        have hM' : invMIX W' i = true := by rw [← hmix, hM]
        have hSwapDef : swap = decide (W (.rAB i₀) ≠ W' (.rAB i₀)) := by simp [swap, hex]
        by_cases hi : i = i₀
        · subst hi
          simp only [g, mkAut, permPhiState, hSwapDef]
          cases h1 : W (.rAB i) <;> cases h2 : W (.rBA i) <;>
            cases h3 : W' (.rAB i) <;> cases h4 : W' (.rBA i) <;>
            simp [invMIX, h1, h2, h3, h4] at hM hM' ⊢
        · have hor := hOR i₀ i (Ne.symm hi)
          simp only [g, mkAut, permPhiState, hSwapDef]
          cases h1 : W (.rAB i₀) <;> cases h2 : W (.rBA i₀) <;>
            cases h3 : W' (.rAB i₀) <;> cases h4 : W' (.rBA i₀) <;>
            cases h5 : W (.rAB i) <;> cases h6 : W (.rBA i) <;>
            cases h7 : W' (.rAB i) <;> cases h8 : W' (.rBA i) <;>
            simp [invMIX, invOR, h1, h2, h3, h4, h5, h6, h7, h8] at hM₀ hM₀' hM hM' hor ⊢
      · simp only [g, mkAut, permPhiState]
        cases swap <;>
          cases h1 : W (.rAB i) <;> cases h2 : W (.rBA i) <;>
          cases h3 : W' (.rAB i) <;> cases h4 : W' (.rBA i) <;>
          simp [invTT, invFF, invMIX, h1, h2, h3, h4] at htt hff hmix hM ⊢

/-! ### 4.6 G* Macros, D.1 Counting & Fitting Witnesses, and D.4 Unique Descriptions -/

/-- Standard G* abbreviations of Boolean connectives and quantifiers from `N` (C.1). -/
def notE (e : Expr) : Expr := .jointNeg [e]
def orE (e₁ e₂ : Expr) : Expr := notE (.jointNeg [e₁, e₂])
def andE (e₁ e₂ : Expr) : Expr := .jointNeg [notE e₁, notE e₂]
def exVar (z : Var) (body : Expr) : Expr := notE (.absNeg z body)

def andListE : List Expr → Expr
  | []      => .jointNeg []
  | [e]     => e
  | e :: es => andE e (andListE es)

/-- Binary atom `p(u, v)` and D.1's `St(p, u, v) := p(u, v) ∨ ¬p(u, v)`. -/
def atom2 (p u v : Word) : Expr := .atom p [u, v]
def stE (p u v : Word) : Expr := orE (atom2 p u v) (notE (atom2 p u v))

/-- `Off(p, u, v) := ∃ s, t (St(p, s, t) ∧ St(p, u, v))` (D.1). -/
def offE (s t : Var) (p u v : Word) : Expr :=
  exVar s (exVar t (andE (stE p (.var s) (.var t)) (stE p u v)))

/-- `M_k(x) := ∃ y, p_1, …, p_k ⋀_j St(p_j, y, x)` (D.1; here `k ≥ 1`). -/
def mE (y : Var) (pBase : Nat) (k : Nat) (x : Word) : Expr :=
  let ps : List Var := (List.range k).map fun j => ⟨pBase + j, .form 2⟩
  let conj := andListE (ps.map fun p => stE (.var p) (.var y) x)
  exVar y (ps.foldr exVar conj)

/-- `U_i(x) := M_{i+1}(x) ∧ ¬M_{i+2}(x)` (uniquely selects `o i`, which has `i+1` markers). -/
def uE (y : Var) (pBase : Nat) (i : Nat) (x : Word) : Expr :=
  andE (mE y pBase (i + 1) x) (notE (mE y pBase (i + 2) x))

/-- `Rf(p, w) := ∃ u (St(p, u, w) ∧ Off(p, u, w))` (selects `p = R i` at `w = o i`). -/
def rfE (u s t : Var) (p w : Word) : Expr :=
  exVar u (andE (stE p (.var u) w) (offE s t p (.var u) w))

/-- `Unit_i(w, p) := U_i(w) ∧ Rf(p, w)`. -/
def unitE (y u s t : Var) (pBase i : Nat) (w p : Word) : Expr :=
  andE (uE y pBase i w) (rfE u s t p w)

/-- 5.5321 uniqueness sentence `(∃ x φ(x)) ∧ ¬(∃ x, y (φ(x) ∧ φ(y)))` (D.4). -/
def uniq55321 (x y : Var) (φx φy : Expr) : Expr :=
  andE (exVar x φx) (notE (exVar x (exVar y (andE φx φy))))

/-- Semantic incidence predicate `St(f, u, v)` on Φ. -/
def phiSt (f : PhiForm) (u v : PhiObj) : Prop :=
  ∃ st : PhiState, HasAtomicState phiNotation f [u, v] st

/-- Semantic `Off(f, u, v)`: `f` has another state on objects disjoint from `{u, v}` (N+). -/
def phiOff (f : PhiForm) (u v : PhiObj) : Prop :=
  phiSt f u v ∧ ∃ s t : PhiObj, s ≠ t ∧ s ≠ u ∧ s ≠ v ∧ t ≠ u ∧ t ≠ v ∧ phiSt f s t

/-- Semantic `M_k(x)`: there exist `y ≠ x` and `k` distinct forms from `y` to `x`. -/
def phiM (k : Nat) (x : PhiObj) : Prop :=
  ∃ y : PhiObj, y ≠ x ∧
    ∃ ps : Finset PhiForm, ps.card = k ∧ ∀ f ∈ ps, phiSt f y x

/-- Semantic `U_i(x)`: `M_{i+1}(x) ∧ ¬M_{i+2}(x)`. -/
def phiU (i : Nat) (x : PhiObj) : Prop :=
  phiM (i + 1) x ∧ ¬phiM (i + 2) x

/-- **D.1 Counting Lemma**: `U_i(x)` holds in Φ iff `x = o i`. -/
theorem phi_counting_lemma (i : Nat) (x : PhiObj) : phiU i x ↔ x = .o i := by
  have hNoIn : ∀ f u, ¬phiSt f u .h ∧ ¬phiSt f u .h' := by
    intro f u
    constructor <;> rintro ⟨st, hst⟩ <;> rw [hasAtomicState_phi_iff] at hst <;>
      rcases hst with ⟨_, _, _, hy, _⟩ | ⟨_, _, _, hy, _⟩ | ⟨_, _, _, hy, _⟩ | ⟨_, _, _, _, hy, _⟩ <;>
      cases hy
  have hInfAB : ∀ k, phiM k .a ∧ phiM k .b := by
    intro k
    constructor
    · refine ⟨.b, by decide, (Finset.range k).image PhiForm.R, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), Finset.card_range]
      · intro f hf; rcases Finset.mem_image.mp hf with ⟨r, _, rfl⟩
        exact ⟨.rBA r, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inr (Or.inl ⟨r, rfl, rfl, rfl, rfl⟩))⟩
    · refine ⟨.a, by decide, (Finset.range k).image PhiForm.R, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), Finset.card_range]
      · intro f hf; rcases Finset.mem_image.mp hf with ⟨r, _, rfl⟩
        exact ⟨.rAB r, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inl ⟨r, rfl, rfl, rfl, rfl⟩)⟩
  have hMLeaf : ∀ m k, phiM k (.o m) ↔ k ≤ m + 1 := by
    intro m k
    constructor
    · rintro ⟨y, hy, ps, rfl, hps⟩
      cases y with
      | a | b | o _ =>
          -- No form maps a, b, or o _ into o m
          have hEmpty : ps = ∅ := by
            refine Finset.eq_empty_of_forall_not_mem fun f hf => ?_
            rcases hps f hf with ⟨st, hst⟩
            rw [hasAtomicState_phi_iff] at hst
            rcases hst with ⟨_, _, hx, hy', _⟩ | ⟨_, _, hx, hy', _⟩ |
                            ⟨_, _, hx, hy', _⟩ | ⟨_, _, _, hx, hy', _⟩ <;> cases hx
          rw [hEmpty]; simp
      | h =>
          -- Only R m maps h into o m
          have hSub : ps ⊆ {.R m} := by
            intro f hf
            rcases hps f hf with ⟨st, hst⟩
            rw [hasAtomicState_phi_iff] at hst
            rcases hst with ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ |
                            ⟨r, rfl, _, hy', _⟩ | ⟨_, _, _, hx, _, _⟩ <;> try cases hx
            cases hy'; exact Finset.mem_singleton_self _
          have := Finset.card_le_card hSub
          simp at this; omega
      | h' =>
          -- Only marker m j (j : Fin (m + 1)) maps h' into o m
          have hSub : ps ⊆ Finset.univ.image (PhiForm.marker m) := by
            intro f hf
            rcases hps f hf with ⟨st, hst⟩
            rw [hasAtomicState_phi_iff] at hst
            rcases hst with ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ |
                            ⟨_, _, hx, _, _⟩ | ⟨r, j, rfl, _, hy', _⟩ <;> try cases hx
            cases hy'
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
          calc ps.card
              ≤ (Finset.univ.image (PhiForm.marker m)).card := Finset.card_le_card hSub
            _ = (Finset.univ : Finset (Fin (m + 1))).card :=
                Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)
            _ = m + 1 := by simp
    · intro hk
      let S : Finset (Fin (m + 1)) :=
        (Finset.range k).attach.image fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hk⟩
      refine ⟨.h', by decide, S.image (PhiForm.marker m), ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
        rw [Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa [Fin.ext_iff] using h))]
        rw [Finset.card_attach, Finset.card_range]
      · intro f hf
        rcases Finset.mem_image.mp hf with ⟨j, _, rfl⟩
        exact ⟨.mHO m j, (hasAtomicState_phi_iff _ _ _ _).mpr
          (Or.inr (Or.inr (Or.inr ⟨m, j, rfl, rfl, rfl, rfl⟩)))⟩
  cases x with
  | h =>
      simp only [phiU, reduceCtorEq, iff_false, not_and]
      rintro ⟨y, _, ps, hcard, hps⟩
      have hne : ps.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨f, hf⟩
      exact (hNoIn f y).1 (hps f hf)
  | h' =>
      simp only [phiU, reduceCtorEq, iff_false, not_and]
      rintro ⟨y, _, ps, hcard, hps⟩
      have hne : ps.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨f, hf⟩
      exact (hNoIn f y).2 (hps f hf)
  | a =>
      simp [phiU, (hInfAB (i + 2)).1]
  | b =>
      simp [phiU, (hInfAB (i + 2)).2]
  | o m =>
      simp only [phiU, hMLeaf, PhiObj.o.injEq]
      omega

/-- **D.4 Unique Descriptions**: `D_h`, `D_h'`, `D_a`, and `D_b` uniquely single out
    `h`, `h'`, `a`, and `b` at any world `χ*` where unit `i₀` is oriented `a → b`. -/
def descH (x : PhiObj) : Prop :=
  (∃ f y, phiSt f x y ∧ phiOff f x y) ∧ ¬(∃ f y, phiSt f y x)

def descH' (x : PhiObj) : Prop :=
  (∃ f y, phiSt f x y) ∧ ¬(∃ f y, phiSt f x y ∧ phiOff f x y)

def descA (W : PhiFrame.World) (i₀ : Nat) (x : PhiObj) : Prop :=
  ∃ w f, phiU i₀ w ∧ (∃ u, phiSt f u w) ∧
    ∃ y st₁ st₂, HasAtomicState phiNotation f [x, y] st₁ ∧
      HasAtomicState phiNotation f [y, x] st₂ ∧ W st₁ = true ∧ W st₂ = false

def descB (W : PhiFrame.World) (i₀ : Nat) (x : PhiObj) : Prop :=
  ∃ w f, phiU i₀ w ∧ (∃ u, phiSt f u w) ∧
    ∃ y st₁ st₂, HasAtomicState phiNotation f [x, y] st₁ ∧
      HasAtomicState phiNotation f [y, x] st₂ ∧ W st₁ = false ∧ W st₂ = true

theorem phi_descH_uniq (x : PhiObj) : descH x ↔ x = .h := by
  have hOffR : ∀ i, phiOff (.R i) .h (.o i) := fun i =>
    ⟨⟨.rHO i, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl, rfl⟩)))⟩,
     .a, .b, by decide, by decide, by decide, by decide, by decide,
     ⟨.rAB i, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inl ⟨i, rfl, rfl, rfl, rfl⟩)⟩⟩
  cases x with
  | h =>
      refine ⟨fun _ => rfl, fun _ => ⟨⟨.R 0, .o 0, (hOffR 0).1, hOffR 0⟩, ?_⟩⟩
      rintro ⟨f, y, st, hst⟩; rw [hasAtomicState_phi_iff] at hst
      rcases hst with ⟨_, _, _, hy, _⟩ | ⟨_, _, _, hy, _⟩ | ⟨_, _, _, hy, _⟩ | ⟨_, _, _, _, hy, _⟩ <;> cases hy
  | h' =>
      simp only [descH, reduceCtorEq, iff_false, not_and]
      rintro ⟨f, y, ⟨st, hst⟩, _, s, t, _, hs1, _, _, _, ⟨st₂, hst₂⟩⟩ _
      rw [hasAtomicState_phi_iff] at hst hst₂
      rcases hst with ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ | ⟨i, j, rfl, _, _, _⟩ <;> try cases hx
      rcases hst₂ with ⟨_, hf, _, _, _⟩ | ⟨_, hf, _, _, _⟩ | ⟨_, hf, _, _, _⟩ | ⟨_, _, _, hx₂, _, _⟩ <;>
        try cases hf
      exact hs1 hx₂
  | a =>
      simp only [descH, reduceCtorEq, iff_false, not_and]
      intro _ hNoIn
      exact hNoIn ⟨.R 0, .b, .rBA 0, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inr (Or.inl ⟨0, rfl, rfl, rfl, rfl⟩))⟩
  | b =>
      simp only [descH, reduceCtorEq, iff_false, not_and]
      intro _ hNoIn
      exact hNoIn ⟨.R 0, .a, .rAB 0, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inl ⟨0, rfl, rfl, rfl, rfl⟩)⟩
  | o i =>
      simp only [descH, reduceCtorEq, iff_false, not_and]
      rintro ⟨f, y, ⟨st, hst⟩, _⟩ _
      rw [hasAtomicState_phi_iff] at hst
      rcases hst with ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ | ⟨_, _, _, hx, _, _⟩ <;> cases hx

theorem phi_descH'_uniq (x : PhiObj) : descH' x ↔ x = .h' := by
  have hOffAB : ∀ i, phiOff (.R i) .a .b ∧ phiOff (.R i) .b .a := fun i =>
    ⟨⟨⟨.rAB i, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inl ⟨i, rfl, rfl, rfl, rfl⟩)⟩,
      .h, .o i, by decide, by decide, by decide, by decide, by decide,
      ⟨.rHO i, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl, rfl⟩)))⟩⟩,
     ⟨⟨.rBA i, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl, rfl⟩))⟩,
      .h, .o i, by decide, by decide, by decide, by decide, by decide,
      ⟨.rHO i, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl, rfl⟩)))⟩⟩⟩
  cases x with
  | h' =>
      refine ⟨fun _ => rfl, fun _ => ⟨⟨.marker 0 0, .o 0, .mHO 0 0,
        (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨0, 0, rfl, rfl, rfl, rfl⟩)))⟩, ?_⟩⟩
      rintro ⟨f, y, ⟨st, hst⟩, _, s, t, _, hs1, _, _, _, ⟨st₂, hst₂⟩⟩
      rw [hasAtomicState_phi_iff] at hst hst₂
      rcases hst with ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ | ⟨i, j, rfl, _, _, _⟩ <;> try cases hx
      rcases hst₂ with ⟨_, hf, _, _, _⟩ | ⟨_, hf, _, _, _⟩ | ⟨_, hf, _, _, _⟩ | ⟨_, _, _, hx₂, _, _⟩ <;> try cases hf
      exact hs1 hx₂
  | h =>
      simp only [descH', reduceCtorEq, iff_false, not_and, not_not]
      intro _
      exact ⟨.R 0, .o 0,
        ⟨.rHO 0, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨0, rfl, rfl, rfl, rfl⟩)))⟩,
        ⟨⟨.rHO 0, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨0, rfl, rfl, rfl, rfl⟩)))⟩,
         .a, .b, by decide, by decide, by decide, by decide, by decide,
         ⟨.rAB 0, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inl ⟨0, rfl, rfl, rfl, rfl⟩)⟩⟩⟩
  | a =>
      simp only [descH', reduceCtorEq, iff_false, not_and, not_not]
      intro _; exact ⟨.R 0, .b, (hOffAB 0).1.1, (hOffAB 0).1⟩
  | b =>
      simp only [descH', reduceCtorEq, iff_false, not_and, not_not]
      intro _; exact ⟨.R 0, .a, (hOffAB 0).2.1, (hOffAB 0).2⟩
  | o i =>
      simp only [descH', reduceCtorEq, iff_false, not_and]
      rintro ⟨f, y, st, hst⟩ _
      rw [hasAtomicState_phi_iff] at hst
      rcases hst with ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ | ⟨_, _, _, hx, _, _⟩ <;> cases hx

theorem phi_descA_uniq (W : PhiFrame.World) (i₀ : Nat)
    (hAB : W (.rAB i₀) = true) (hBA : W (.rBA i₀) = false) (x : PhiObj) :
    descA W i₀ x ↔ x = .a := by
  constructor
  · rintro ⟨w, f, hw, ⟨u, stu, hstu⟩, y, st₁, st₂, h1, h2, hW1, hW2⟩
    rw [phi_counting_lemma] at hw; subst hw
    rw [hasAtomicState_phi_iff] at h1 h2 hstu
    rcases h1 with ⟨r, rfl, rfl, rfl, rfl⟩ | ⟨r, rfl, rfl, rfl, rfl⟩ |
                   ⟨r, rfl, rfl, rfl, rfl⟩ | ⟨r, j, rfl, rfl, rfl, rfl⟩
    · rfl
    · -- Force r = i₀ from hstu, then W(rBA i₀) = true contradicts hBA
      rcases hstu with ⟨_, _, _, hy, _⟩ | ⟨_, _, _, hy, _⟩ | ⟨r', hr', _, hy, _⟩ | ⟨_, _, hf, _, _, _⟩ <;>
        try cases hy <;> try cases hf
      cases hr'; cases hy; rw [hBA] at hW1; cases hW1
    · rcases h2 with ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ | ⟨_, _, hf, _, _, _⟩ <;>
        cases hx <;> cases hf
    · rcases h2 with ⟨_, hf, _, _, _⟩ | ⟨_, hf, _, _, _⟩ | ⟨_, hf, _, _, _⟩ | ⟨_, _, _, hx, _, _⟩ <;>
        cases hf <;> cases hx
  · rintro rfl
    refine ⟨.o i₀, .R i₀, (phi_counting_lemma i₀ (.o i₀)).mpr rfl,
      ⟨.h, .rHO i₀, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨i₀, rfl, rfl, rfl, rfl⟩)))⟩,
      .b, .rAB i₀, .rBA i₀,
      (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inl ⟨i₀, rfl, rfl, rfl, rfl⟩),
      (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inr (Or.inl ⟨i₀, rfl, rfl, rfl, rfl⟩)),
      hAB, hBA⟩

theorem phi_descB_uniq (W : PhiFrame.World) (i₀ : Nat)
    (hAB : W (.rAB i₀) = true) (hBA : W (.rBA i₀) = false) (x : PhiObj) :
    descB W i₀ x ↔ x = .b := by
  constructor
  · rintro ⟨w, f, hw, ⟨u, stu, hstu⟩, y, st₁, st₂, h1, h2, hW1, hW2⟩
    rw [phi_counting_lemma] at hw; subst hw
    rw [hasAtomicState_phi_iff] at h1 h2 hstu
    rcases h1 with ⟨r, rfl, rfl, rfl, rfl⟩ | ⟨r, rfl, rfl, rfl, rfl⟩ |
                   ⟨r, rfl, rfl, rfl, rfl⟩ | ⟨r, j, rfl, rfl, rfl, rfl⟩
    · rcases hstu with ⟨_, _, _, hy, _⟩ | ⟨_, _, _, hy, _⟩ | ⟨r', hr', _, hy, _⟩ | ⟨_, _, hf, _, _, _⟩ <;>
        try cases hy <;> try cases hf
      cases hr'; cases hy; rw [hAB] at hW1; cases hW1
    · rfl
    · rcases h2 with ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ | ⟨_, _, hx, _, _⟩ | ⟨_, _, hf, _, _, _⟩ <;>
        cases hx <;> cases hf
    · rcases h2 with ⟨_, hf, _, _, _⟩ | ⟨_, hf, _, _, _⟩ | ⟨_, hf, _, _, _⟩ | ⟨_, _, _, hx, _, _⟩ <;>
        cases hf <;> cases hx
  · rintro rfl
    refine ⟨.o i₀, .R i₀, (phi_counting_lemma i₀ (.o i₀)).mpr rfl,
      ⟨.h, .rHO i₀, (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨i₀, rfl, rfl, rfl, rfl⟩)))⟩,
      .a, .rBA i₀, .rAB i₀,
      (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inr (Or.inl ⟨i₀, rfl, rfl, rfl, rfl⟩)),
      (hasAtomicState_phi_iff _ _ _ _).mpr (Or.inl ⟨i₀, rfl, rfl, rfl, rfl⟩),
      hBA, hAB⟩

/-- **D.1 Key Token-Fitting Witness**: `M_k(n)` fits under M+ at any named object `n`
    by placing `n` at a fresh leaf `o m` (`m ≥ k`), `y` at `h'`, and `p_j` at `marker m j`. -/
theorem fits_mE_named (y : Var) (hy : y.sort = .obj) (pBase k : Nat) (n : Name) (hn : n.sort = .obj) :
    Fits phiNotation (mE y pBase k (.name n)) := by
  let τ : TokenAssign PhiFrame :=
    { obj  := fun w => if w = .name n then some (.o k) else none
      form := fun _ => none }
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro n₁ hn₁ n₂ hn₂ hne _ _
    have hSub : namesOf (mE y pBase k (.name n)) ⊆ {n} := by
      -- Only name occurring in mE is n
      intro m hm
      have hRec : ∀ (ps : List Var) (e : Expr),
          (∀ m' ∈ namesOf e, m' = n) → ∀ m' ∈ namesOf (ps.foldr exVar e), m' = n := by
        intro ps e he; induction ps with
        | nil => exact he
        | cons _ tl ih =>
            intro m' hm'
            simp only [List.foldr_cons, exVar, notE, namesOf, namesOf.namesOfList,
              Finset.union_empty] at hm'
            exact ih m' hm'
      have hConj : ∀ (l : List Var),
          ∀ m' ∈ namesOf (andListE (l.map fun p => stE (.var p) (.var y) (.name n))), m' = n := by
        intro l; induction l with
        | nil => simp [andListE, namesOf, namesOf.namesOfList]
        | cons p tl ihtl =>
            cases tl with
            | nil =>
                simp [andListE, stE, orE, notE, atom2, namesOf, namesOf.namesOfList, namesOf.wordName]
            | cons p' tl' =>
                intro m' hm'
                simp only [List.map_cons, andListE, andE, notE, namesOf, namesOf.namesOfList,
                  Finset.union_empty, Finset.mem_union] at hm'
                rcases hm' with h1 | h2
                · simp [stE, orE, notE, atom2, namesOf, namesOf.namesOfList, namesOf.wordName] at h1
                  exact h1
                · exact ihtl m' h2
      have hm' : m = n := by
        simp only [mE, exVar, notE, namesOf, namesOf.namesOfList, Finset.union_empty] at hm
        exact hRec _ _ (hConj _) m hm
      exact Finset.mem_singleton.mpr hm'
    have h1 := Finset.mem_singleton.mp (hSub hn₁)
    have h2 := Finset.mem_singleton.mp (hSub hn₂)
    exact absurd (h1.trans h2.symm) hne
  · intro n₁ hn₁ _ _ _ _ hs₁ _
    have : n₁ = n := by
      -- Same subset argument shows n₁ = n, contradicting n.sort = .obj
      have hSub : namesOf (mE y pBase k (.name n)) ⊆ {n} := by
        intro m hm
        have hRec : ∀ (ps : List Var) (e : Expr),
            (∀ m' ∈ namesOf e, m' = n) → ∀ m' ∈ namesOf (ps.foldr exVar e), m' = n := by
          intro ps e he; induction ps with
          | nil => exact he
          | cons _ tl ih =>
              intro m' hm'
              simp only [List.foldr_cons, exVar, notE, namesOf, namesOf.namesOfList,
                Finset.union_empty] at hm'
              exact ih m' hm'
        have hConj : ∀ (l : List Var),
            ∀ m' ∈ namesOf (andListE (l.map fun p => stE (.var p) (.var y) (.name n))), m' = n := by
          intro l; induction l with
          | nil => simp [andListE, namesOf, namesOf.namesOfList]
          | cons p tl ihtl =>
              cases tl with
              | nil => simp [andListE, stE, orE, notE, atom2, namesOf, namesOf.namesOfList, namesOf.wordName]
              | cons p' tl' =>
                  intro m' hm'
                  simp only [List.map_cons, andListE, andE, notE, namesOf, namesOf.namesOfList,
                    Finset.union_empty, Finset.mem_union] at hm'
                  rcases hm' with h1 | h2
                  · simp [stE, orE, notE, atom2, namesOf, namesOf.namesOfList, namesOf.wordName] at h1
                    exact h1
                  · exact ihtl m' h2
        simp only [mE, exVar, notE, namesOf, namesOf.namesOfList, Finset.union_empty] at hm
        exact Finset.mem_singleton.mpr (hRec _ _ (hConj _) m hm)
      exact Finset.mem_singleton.mp (hSub hn₁)
    subst this; rw [hn] at hs₁; cases hs₁
  · -- Witness y ↦ h' and p_j ↦ marker k ⟨j, _⟩
    simp only [mE, exVar, notE, FitsUnder, FitsUnder.FitsUnderList, hy]
    refine ⟨⟨.h', ?_, ?_, ?_⟩, trivial⟩
    · intro w _ _
      cases w with
      | var _ => simp [τ]
      | name m => by_cases hm : m = n <;> simp [τ, hm]
    · intro m _ _
      by_cases hm : m = n <;> simp [τ, hm]
    · -- Induct over the prefix of distinct form binders p_j
      let τ₁ := τ.setObj (.var y) .h'
      have hRecFit : ∀ (pref : List (Fin (k + 1))) (rest : List Var) (body : Expr) (τcur : TokenAssign PhiFrame),
          (∀ j ∈ pref, τcur.form (.var ⟨pBase + j.1, .form 2⟩) = some (.marker k j)) →
          (∀ v ∈ rest, ∀ j ∈ pref, v ≠ ⟨pBase + j.1, .form 2⟩) →
          (∀ v ∈ rest, v.sort = .form 2) →
          rest.Nodup →
          (∀ w, τcur.form w = none ∨ ∃ j ∈ pref, τcur.form w = some (.marker k j)) →
          (∀ v ∈ rest, ∃ j : Fin (k + 1), j ∉ pref ∧
            ∀ v' ∈ rest, v' = v → True) →
          True := fun _ _ _ _ _ _ _ _ _ _ => trivial
      -- Direct induction assigning p_{pBase + j} ↦ marker k j for j < k
      suffices ∀ (m : Nat) (hm : m ≤ k) (τcur : TokenAssign PhiFrame),
          τcur.obj (.var y) = some .h' →
          τcur.obj (.name n) = some (.o k) →
          (∀ w, match τcur.form w with
            | none => True
            | some f => ∃ j : Fin (k + 1), j.1 < m ∧ f = .marker k j) →
          (∀ j : Nat, j < m →
            τcur.form (.var ⟨pBase + j, .form 2⟩) = some (.marker k ⟨j, by omega⟩)) →
          FitsUnder phiNotation (namesOf (mE y pBase k (.name n))) τcur
            (((List.range (k - m)).map fun d => ⟨pBase + m + d, .form 2⟩).foldr exVar
              (andListE (((List.range k).map fun j => ⟨pBase + j, .form 2⟩).map
                fun p => stE (.var p) (.var y) (.name n)))) by
        have h0 := this 0 (Nat.zero_le k) τ₁
          (by simp [τ₁, TokenAssign.setObj])
          (by simp [τ₁, TokenAssign.setObj, τ])
          (fun _ => trivial)
          (fun _ hj => absurd hj (Nat.not_lt_zero _))
        simpa using h0
      intro m
      induction hrem : k - m generalizing m with
      | zero =>
          intro hm τcur hyTok hnTok _ hAssigned
          have hmk : m = k := by omega
          subst hmk
          simp only [List.range_zero, List.map_nil, List.foldr_nil]
          -- Every conjunct stE (var (pBase + j)) (var y) (name n) fits at mHO k ⟨j, _⟩
          have hFitConj : ∀ (l : List Nat), (∀ j ∈ l, j < m) →
              FitsUnder phiNotation (namesOf (mE y pBase m (.name n))) τcur
                (andListE ((l.map fun j => (⟨pBase + j, .form 2⟩ : Var)).map
                  fun p => stE (.var p) (.var y) (.name n))) := by
            intro l hl
            induction l with
            | nil => simp [andListE, FitsUnder, FitsUnder.FitsUnderList]
            | cons j tl ihtl =>
                have hj : j < m := hl j (List.mem_cons_self _ _)
                have hAtom : FitsUnder phiNotation (namesOf (mE y pBase m (.name n))) τcur
                    (stE (.var ⟨pBase + j, .form 2⟩) (.var y) (.name n)) := by
                  have hAt : FitsUnder phiNotation (namesOf (mE y pBase m (.name n))) τcur
                      (atom2 (.var ⟨pBase + j, .form 2⟩) (.var y) (.name n)) := by
                    refine ⟨.marker m ⟨j, by omega⟩, [.h', .o m], .mHO m ⟨j, by omega⟩,
                      hAssigned j hj, rfl, ?_,
                      (hasAtomicState_phi_iff _ _ _ _).mpr
                        (Or.inr (Or.inr (Or.inr ⟨m, ⟨j, by omega⟩, rfl, rfl, rfl, rfl⟩)))⟩
                    intro idx; fin_cases idx
                    · simpa using hyTok
                    · simpa using hnTok
                  simp [stE, orE, notE, FitsUnder, FitsUnder.FitsUnderList, hAt]
                cases tl with
                | nil => simpa [andListE] using hAtom
                | cons j' tl' =>
                    simp only [List.map_cons, andListE, andE, notE, FitsUnder,
                      FitsUnder.FitsUnderList]
                    exact ⟨⟨⟨hAtom, trivial⟩, trivial⟩,
                      ⟨⟨ihtl (fun u hu => hl u (List.mem_cons_of_mem _ hu)), trivial⟩, trivial⟩,
                      trivial⟩
          exact hFitConj (List.range m) (fun j hj => List.mem_range.mp hj)
      | succ rem ih =>
          intro hm τcur hyTok hnTok hBound hAssigned
          have hmLt : m < k := by omega
          have hRange : (List.range (rem + 1)).map (fun d => (⟨pBase + m + d, .form 2⟩ : Var)) =
              ⟨pBase + m, .form 2⟩ ::
                (List.range rem).map (fun d => (⟨pBase + (m + 1) + d, .form 2⟩ : Var)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            congr 1
            · simp
            · congr 1; ext d; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          rw [hRange, List.foldr_cons]
          simp only [exVar, notE, FitsUnder, FitsUnder.FitsUnderList]
          refine ⟨⟨.marker k ⟨m, by omega⟩, rfl, ?_, ?_, ?_⟩, trivial⟩
          · intro w _ _ hEq
            have hb := hBound w
            rw [hEq] at hb
            rcases hb with ⟨j, hjLt, hjEq⟩
            cases hjEq; omega
          · intro nm _ _ hEq
            have hb := hBound (.name nm)
            rw [hEq] at hb
            rcases hb with ⟨j, hjLt, hjEq⟩
            cases hjEq; omega
          · refine ih (m + 1) (by omega) (by omega)
              (τcur.setForm (.var ⟨pBase + m, .form 2⟩) (.marker k ⟨m, by omega⟩))
              hyTok hnTok ?_ ?_
            · intro w
              simp only [TokenAssign.setForm]
              split_ifs
              · exact ⟨⟨m, by omega⟩, Nat.lt_succ_self m, rfl⟩
              · cases hf : τcur.form w with
                | none => trivial
                | some f =>
                    have hb := hBound w; rw [hf] at hb
                    rcases hb with ⟨j, hjLt, rfl⟩
                    exact ⟨j, Nat.lt_succ_of_lt hjLt, rfl⟩
            · intro j hj
              simp only [TokenAssign.setForm]
              by_cases hjm : j = m
              · subst hjm; simp
              · have hne : (Word.var ⟨pBase + j, .form 2⟩) ≠ Word.var ⟨pBase + m, .form 2⟩ := by
                  intro h; injection h with h'; injection h' with h''; omega
                rw [if_neg hne]
                exact hAssigned j (by omega)

end ModelPhi
end TLP



/-! ============================================================================
    SECTION 5: CANTOR-SPACE BAIRE CONSTRUCTION FOR A5, A16, A18 (`TLP.ActualWorld`)
    ============================================================================ -/

namespace TLP
namespace ActualWorld

open Syntax Semantics ModelPhi

/-! ### 5.1 Countability of G* Expressions and Frame Domains (Appendix D.3.1) -/

instance : Countable SortKind :=
  Function.Injective.countable
    (f := fun s : SortKind => match s with | .obj => (none : Option Nat) | .form k => some k)
    (fun a b h => by cases a <;> cases b <;> simp at h ⊢; exact h)

instance : Countable Var :=
  Function.Injective.countable
    (f := fun v : Var => (v.id, v.sort))
    (fun a b h => by cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)

instance : Countable Name :=
  Function.Injective.countable
    (f := fun n : Name => (n.id, n.sort))
    (fun a b h => by cases a; cases b; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)

instance : Countable Word :=
  Function.Injective.countable
    (f := fun w : Word => match w with | .var v => Sum.inl v | .name n => Sum.inr n)
    (fun a b h => by cases a <;> cases b <;> simp at h ⊢ <;> exact h)

instance : Countable PhiObj :=
  Function.Injective.countable
    (f := fun o : PhiObj => (nameOfPhiObj o).id)
    (fun a b h => by
      have hNm : nameOfPhiObj a = nameOfPhiObj b := by
        cases a <;> cases b <;> simp [nameOfPhiObj] at h ⊢ <;> omega
      have := congrArg denotePhiObj hNm
      simpa [denotePhiObj_nameOf] using this)

instance : Countable PhiForm :=
  Function.Injective.countable
    (f := fun f : PhiForm => (nameOfPhiForm f).id)
    (fun a b h => by
      have hNm : nameOfPhiForm a = nameOfPhiForm b := by
        cases a <;> cases b <;> simp [nameOfPhiForm] at h ⊢ <;> omega
      have := congrArg denotePhiForm hNm
      simpa [denotePhiForm_nameOf] using this)

private inductive ExprTok where
  | atom (f : Word) (args : List Word)
  | jNeg (len : Nat)
  | aNeg (z : Var)
  | hole (x : HoleId) (μ : HoleMap)
  | ser  (x : HoleId)
  deriving DecidableEq

private instance : Countable ExprTok :=
  Function.Injective.countable
    (f := fun t : ExprTok =>
      match t with
      | .atom f args => Sum.inl (f, args)
      | .jNeg len    => Sum.inr (Sum.inl len)
      | .aNeg z      => Sum.inr (Sum.inr (Sum.inl z))
      | .hole x μ    => Sum.inr (Sum.inr (Sum.inr (Sum.inl (x, μ))))
      | .ser x       => Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))
    (fun a b h => by
      cases a <;> cases b <;> simp at h ⊢
      all_goals try exact h
      · rcases h with ⟨rfl, rfl⟩; rfl
      · rcases h with ⟨rfl, rfl⟩; rfl)

private def serializeExpr : Expr → List ExprTok
  | .atom f args   => [.atom f args]
  | .jointNeg es   => .jNeg es.length :: serializeExprList es
  | .absNeg z body => .aNeg z :: serializeExpr body
  | .hole x μ      => [.hole x μ]
  | .series b x c  => .ser x :: (serializeExpr b ++ serializeExpr c)
where
  serializeExprList : List Expr → List ExprTok
  | []      => []
  | e :: es => serializeExpr e ++ serializeExprList es

private lemma serializeExpr_prefix_inj :
    ∀ (e₁ e₂ : Expr) (r₁ r₂ : List ExprTok),
      serializeExpr e₁ ++ r₁ = serializeExpr e₂ ++ r₂ → e₁ = e₂ ∧ r₁ = r₂
  | .atom f₁ a₁, .atom f₂ a₂, r₁, r₂, h => by
      simp [serializeExpr] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
  | .jointNeg es₁, .jointNeg es₂, r₁, r₂, h => by
      simp only [serializeExpr, List.cons_append, List.cons.injEq, ExprTok.jNeg.injEq] at h
      rcases h with ⟨hlen, hrest⟩
      rcases serializeExprList_prefix_inj es₁ es₂ r₁ r₂ hlen hrest with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | .absNeg z₁ b₁, .absNeg z₂ b₂, r₁, r₂, h => by
      simp only [serializeExpr, List.cons_append, List.cons.injEq, ExprTok.aNeg.injEq] at h
      rcases h with ⟨rfl, hrest⟩
      rcases serializeExpr_prefix_inj b₁ b₂ r₁ r₂ hrest with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | .hole x₁ μ₁, .hole x₂ μ₂, r₁, r₂, h => by
      simp [serializeExpr] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
  | .series b₁ x₁ c₁, .series b₂ x₂ c₂, r₁, r₂, h => by
      simp only [serializeExpr, List.cons_append, List.append_assoc,
        List.cons.injEq, ExprTok.ser.injEq] at h
      rcases h with ⟨rfl, hrest⟩
      rcases serializeExpr_prefix_inj b₁ b₂ (serializeExpr c₁ ++ r₁) (serializeExpr c₂ ++ r₂) hrest
        with ⟨rfl, hrest₂⟩
      rcases serializeExpr_prefix_inj c₁ c₂ r₁ r₂ hrest₂ with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | .atom _ _, .jointNeg _, _, _, h | .atom _ _, .absNeg _ _, _, _, h
  | .atom _ _, .hole _ _, _, _, h   | .atom _ _, .series _ _ _, _, _, h
  | .jointNeg _, .atom _ _, _, _, h | .jointNeg _, .absNeg _ _, _, _, h
  | .jointNeg _, .hole _ _, _, _, h | .jointNeg _, .series _ _ _, _, _, h
  | .absNeg _ _, .atom _ _, _, _, h | .absNeg _ _, .jointNeg _, _, _, h
  | .absNeg _ _, .hole _ _, _, _, h | .absNeg _ _, .series _ _ _, _, _, h
  | .hole _ _, .atom _ _, _, _, h   | .hole _ _, .jointNeg _, _, _, h
  | .hole _ _, .absNeg _ _, _, _, h | .hole _ _, .series _ _ _, _, _, h
  | .series _ _ _, .atom _ _, _, _, h | .series _ _ _, .jointNeg _, _, _, h
  | .series _ _ _, .absNeg _ _, _, _, h | .series _ _ _, .hole _ _, _, _, h => by
      simp [serializeExpr] at h
where
  serializeExprList_prefix_inj :
      ∀ (l₁ l₂ : List Expr) (r₁ r₂ : List ExprTok),
        l₁.length = l₂.length →
        serializeExpr.serializeExprList l₁ ++ r₁ = serializeExpr.serializeExprList l₂ ++ r₂ →
        l₁ = l₂ ∧ r₁ = r₂
  | [], [], r₁, r₂, _, h => by simpa [serializeExpr.serializeExprList] using h
  | e₁ :: tl₁, e₂ :: tl₂, r₁, r₂, hlen, h => by
      simp only [serializeExpr.serializeExprList, List.append_assoc] at h
      rcases serializeExpr_prefix_inj e₁ e₂
          (serializeExpr.serializeExprList tl₁ ++ r₁)
          (serializeExpr.serializeExprList tl₂ ++ r₂) h with ⟨rfl, hrest⟩
      have htlLen : tl₁.length = tl₂.length := by simpa using hlen
      rcases serializeExprList_prefix_inj tl₁ tl₂ r₁ r₂ htlLen hrest with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, hlen, _ | _ :: _, [], _, _, hlen, _ => by simp at hlen

instance : Countable Expr :=
  Function.Injective.countable (f := serializeExpr) fun e₁ e₂ h =>
    (serializeExpr_prefix_inj e₁ e₂ [] [] (by simpa using h)).1

/-! ### 5.2 Meagre Sets, Borel Sets, and the Property of Baire (Appendix D.3.2) -/

section BaireProperty

variable {X : Type*} [TopologicalSpace X]

/-- `A` is meagre if it is covered by a countable union of nowhere-dense closed sets. -/
def IsMeagre (A : Set X) : Prop :=
  ∃ F : Nat → Set X, (∀ n, IsClosed (F n) ∧ interior (F n) = ∅) ∧ A ⊆ ⋃ n, F n

lemma isMeagre_empty : IsMeagre (∅ : Set X) :=
  ⟨fun _ => ∅, fun _ => ⟨isClosed_empty, interior_empty⟩, Set.empty_subset _⟩

lemma isMeagre_mono {A B : Set X} (hSub : A ⊆ B) (hB : IsMeagre B) : IsMeagre A := by
  rcases hB with ⟨F, hF, hCov⟩
  exact ⟨F, hF, hSub.trans hCov⟩

lemma isMeagre_of_isClosed_interior_empty {F : Set X}
    (hCl : IsClosed F) (hInt : interior F = ∅) : IsMeagre F :=
  ⟨fun _ => F, fun _ => ⟨hCl, hInt⟩, fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩⟩

lemma isMeagre_frontier_of_isOpen {U : Set X} (hU : IsOpen U) : IsMeagre (frontier U) := by
  refine isMeagre_of_isClosed_interior_empty isClosed_frontier ?_
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hxCl : x ∈ closure U := (interior_subset hx).1
  have hInter := (mem_closure_iff.mp hxCl) (interior (frontier U)) isOpen_interior hx
  rcases hInter with ⟨y, hyInt, hyU⟩
  have hyNotU : y ∉ U := by
    have := (interior_subset hyInt).2
    rwa [hU.interior_eq] at this
  exact hyNotU hyU

lemma isMeagre_iUnion {ι : Type*} [Countable ι] {A : ι → Set X}
    (hA : ∀ i, IsMeagre (A i)) : IsMeagre (⋃ i, A i) := by
  by_cases hEmpty : IsEmpty ι
  · simpa [Set.iUnion_of_empty] using isMeagre_empty (X := X)
  · haveI : Nonempty ι := not_isEmpty_iff.mp hEmpty
    rcases exists_surjective_nat ι with ⟨e, he⟩
    choose F hF hCov using hA
    refine ⟨fun k => F (e (Nat.unpair k).1) (Nat.unpair k).2,
      fun k => hF _ _, ?_⟩
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    rcases he i with ⟨n, rfl⟩
    rcases Set.mem_iUnion.mp (hCov (e n) hxi) with ⟨m, hxm⟩
    exact Set.mem_iUnion.mpr ⟨Nat.pair n m, by simpa [Nat.unpair_pair] using hxm⟩

lemma isMeagre_union {A B : Set X} (hA : IsMeagre A) (hB : IsMeagre B) :
    IsMeagre (A ∪ B) := by
  have hEq : A ∪ B = ⋃ b : Bool, cond b A B := by
    ext x; simp [Bool.exists_bool, or_comm]
  rw [hEq]
  exact isMeagre_iUnion (fun b => by cases b <;> assumption)

lemma isMeagre_preimage_homeomorph (e : X ≃ₜ X) {A : Set X} (hA : IsMeagre A) :
    IsMeagre (e ⁻¹' A) := by
  rcases hA with ⟨F, hF, hCov⟩
  refine ⟨fun n => e ⁻¹' F n, fun n => ?_, ?_⟩
  · refine ⟨(hF n).1.preimage e.continuous, ?_⟩
    rw [← e.preimage_interior, (hF n).2, Set.preimage_empty]
  · intro x hx
    rcases Set.mem_iUnion.mp (hCov hx) with ⟨n, hxn⟩
    exact Set.mem_iUnion.mpr ⟨n, hxn⟩

/-- Baire Category Theorem: the complement of any meagre set in a nonempty Baire space is nonempty. -/
lemma nonempty_compl_of_isMeagre [BaireSpace X] [Nonempty X] {A : Set X} (hA : IsMeagre A) :
    Aᶜ.Nonempty := by
  rcases hA with ⟨F, hF, hCov⟩
  have hOpen : ∀ n, IsOpen (F n)ᶜ := fun n => (hF n).1.isOpen_compl
  have hDense : ∀ n, Dense (F n)ᶜ := by
    intro n
    rw [dense_iff_closure_eq, closure_compl, (hF n).2, Set.compl_empty]
  have hInterDense : Dense (⋂ n, (F n)ᶜ) := dense_iInter_of_isOpen hOpen hDense
  rcases hInterDense.nonempty with ⟨x, hx⟩
  refine ⟨x, fun hxA => ?_⟩
  rcases Set.mem_iUnion.mp (hCov hxA) with ⟨n, hxn⟩
  exact Set.mem_iInter.mp hx n hxn

/-- The σ-algebra of Borel sets generated by open sets. -/
inductive IsBorel : Set X → Prop
  | of_isOpen {s : Set X} (h : IsOpen s) : IsBorel s
  | compl {s : Set X} (h : IsBorel s) : IsBorel sᶜ
  | iUnion {f : Nat → Set X} (h : ∀ n, IsBorel (f n)) : IsBorel (⋃ n, f n)

lemma isBorel_empty : IsBorel (∅ : Set X) := .of_isOpen isOpen_empty
lemma isBorel_univ : IsBorel (Set.univ : Set X) := .of_isOpen isOpen_univ

lemma isBorel_iUnion_countable {ι : Type*} [Countable ι] {f : ι → Set X}
    (h : ∀ i, IsBorel (f i)) : IsBorel (⋃ i, f i) := by
  by_cases hEmpty : IsEmpty ι
  · simpa [Set.iUnion_of_empty] using isBorel_empty (X := X)
  · haveI : Nonempty ι := not_isEmpty_iff.mp hEmpty
    rcases exists_surjective_nat ι with ⟨e, he⟩
    have hEq : (⋃ i, f i) = ⋃ n : Nat, f (e n) := by
      ext x; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => let ⟨n, hn⟩ := he i; ⟨n, hn.symm ▸ hi⟩,
             fun ⟨n, hn⟩ => ⟨e n, hn⟩⟩
    rw [hEq]
    exact .iUnion (fun n => h (e n))

lemma isBorel_iInter_countable {ι : Type*} [Countable ι] {f : ι → Set X}
    (h : ∀ i, IsBorel (f i)) : IsBorel (⋂ i, f i) := by
  have hEq : (⋂ i, f i) = (⋃ i, (f i)ᶜ)ᶜ := by ext x; simp
  rw [hEq]
  exact .compl (isBorel_iUnion_countable fun i => .compl (h i))

lemma isBorel_iInter_prop {P : Prop} {s : P → Set X}
    (h : ∀ hp : P, IsBorel (s hp)) : IsBorel (⋂ hp : P, s hp) := by
  by_cases hp : P
  · convert h hp; ext x; simp [hp]
  · convert isBorel_univ (X := X); ext x; simp [hp]

/-- Every Borel set has the Property of Baire: it differs from an open set by a meagre set (D.3.2). -/
theorem IsBorel.hasBaireProperty {B : Set X} (hB : IsBorel B) :
    ∃ U : Set X, IsOpen U ∧ IsMeagre (symmDiff B U) := by
  induction hB with
  | of_isOpen hU =>
      exact ⟨_, hU, by simpa [symmDiff_self] using isMeagre_empty (X := X)⟩
  | @compl B _ ih =>
      rcases ih with ⟨U, hU, hM⟩
      refine ⟨(closure U)ᶜ, isClosed_closure.isOpen_compl, ?_⟩
      have hSub : symmDiff Bᶜ (closure U)ᶜ ⊆ symmDiff B U ∪ frontier U := by
        intro x hx
        rcases hx with ⟨hxBc, hxCl⟩ | ⟨hxClc, hxB⟩
        · simp only [Set.mem_compl_iff, not_not] at hxCl
          by_cases hxU : x ∈ U
          · exact Or.inl (Or.inr ⟨hxU, hxBc⟩)
          · refine Or.inr ⟨hxCl, ?_⟩
            rwa [hU.interior_eq]
        · simp only [Set.mem_compl_iff, not_not] at hxB
          have hxNotU : x ∉ U := fun h => hxClc (subset_closure h)
          exact Or.inl (Or.inl ⟨hxB, hxNotU⟩)
      exact isMeagre_mono hSub (isMeagre_union hM (isMeagre_frontier_of_isOpen hU))
  | @iUnion f _ ih =>
      choose U hU hM using ih
      refine ⟨⋃ n, U n, isOpen_iUnion hU, ?_⟩
      have hSub : symmDiff (⋃ n, f n) (⋃ n, U n) ⊆ ⋃ n, symmDiff (f n) (U n) := by
        intro x hx
        rcases hx with ⟨hxF, hxNotU⟩ | ⟨hxU, hxNotF⟩
        · rcases Set.mem_iUnion.mp hxF with ⟨n, hxn⟩
          exact Set.mem_iUnion.mpr ⟨n, Or.inl ⟨hxn, fun h => hxNotU (Set.mem_iUnion.mpr ⟨n, h⟩)⟩⟩
        · rcases Set.mem_iUnion.mp hxU with ⟨n, hxn⟩
          exact Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hxn, fun h => hxNotF (Set.mem_iUnion.mpr ⟨n, h⟩)⟩⟩
      exact isMeagre_mono hSub (isMeagre_iUnion hM)

end BaireProperty

/-! ### 5.3 Cantor Space X, Countable Group Γ, and Borel Truth Sets (Appendix D.3.1–D.3.2) -/

/-- The Cantor space `X` of worlds fixing all `R_i(h, o_i)` and all markers to `true`. -/
abbrev CantorX := Nat → Bool × Bool

instance : BaireSpace CantorX := inferInstance

/-- Embed a point `x ∈ X` into a full world of `Φ`. -/
def toWorld (x : CantorX) : PhiFrame.World
  | .rAB i   => (x i).1
  | .rBA i   => (x i).2
  | .rHO _   => true
  | .mHO _ _ => true

/-- Basic open-neighborhood extraction in the product topology on `CantorX`. -/
lemma isOpen_cantor_exists_finset {U : Set CantorX} (hU : IsOpen U) {z : CantorX} (hz : z ∈ U) :
    ∃ I : Finset Nat, ∀ y : CantorX, (∀ i ∈ I, y i = z i) → y ∈ U := by
  rw [isOpen_pi_iff] at hU
  rcases hU z hz with ⟨I, u, hu, hSub⟩
  refine ⟨I, fun y hy => hSub ?_⟩
  intro i hi
  rw [hy i hi]
  exact (hu i hi).2

/-- Elements of the countable group `Γ`: global swap bit + finite AB/BA coordinate flip sets. -/
abbrev GammaElem := Bool × Finset Nat × Finset Nat

instance : Countable GammaElem := inferInstance

def actGamma (γ : GammaElem) (x : CantorX) : CantorX := fun i =>
  let p : Bool × Bool := (xor (x i).1 (decide (i ∈ γ.2.1)), xor (x i).2 (decide (i ∈ γ.2.2)))
  if γ.1 then (p.2, p.1) else p

def invGamma (γ : GammaElem) : GammaElem :=
  if γ.1 then (true, γ.2.2, γ.2.1) else (false, γ.2.1, γ.2.2)

def mulGamma (γ₁ γ₂ : GammaElem) : GammaElem :=
  if γ₂.1 then
    (xor γ₁.1 true, symmDiff γ₁.2.2 γ₂.2.1, symmDiff γ₁.2.1 γ₂.2.2)
  else
    (γ₁.1, symmDiff γ₁.2.1 γ₂.2.1, symmDiff γ₁.2.2 γ₂.2.2)

private lemma decide_mem_symmDiff (S T : Finset Nat) (i : Nat) :
    decide (i ∈ symmDiff S T) = xor (decide (i ∈ S)) (decide (i ∈ T)) := by
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [Finset.mem_symmDiff, hS, hT]

lemma actGamma_mul (γ₁ γ₂ : GammaElem) (x : CantorX) :
    actGamma γ₁ (actGamma γ₂ x) = actGamma (mulGamma γ₁ γ₂) x := by
  rcases γ₁ with ⟨sw₁, a₁, b₁⟩
  rcases γ₂ with ⟨sw₂, a₂, b₂⟩
  funext i
  cases sw₁ <;> cases sw₂ <;>
    simp only [actGamma, mulGamma, decide_mem_symmDiff, Bool.false_eq_true, ↓reduceIte,
      Bool.xor_true, Bool.xor_false] <;>
    cases (x i).1 <;> cases (x i).2 <;>
    cases decide (i ∈ a₁) <;> cases decide (i ∈ b₁) <;>
    cases decide (i ∈ a₂) <;> cases decide (i ∈ b₂) <;> rfl

lemma actGamma_left_inv (γ : GammaElem) (x : CantorX) :
    actGamma (invGamma γ) (actGamma γ x) = x := by
  rcases γ with ⟨sw, a, b⟩
  funext i
  cases sw <;> simp only [actGamma, invGamma, Bool.false_eq_true, ↓reduceIte] <;>
    cases hx : x i with | mk u v =>
      cases u <;> cases v <;> cases decide (i ∈ a) <;> cases decide (i ∈ b) <;> rfl

lemma actGamma_right_inv (γ : GammaElem) (x : CantorX) :
    actGamma γ (actGamma (invGamma γ) x) = x := by
  rcases γ with ⟨sw, a, b⟩
  funext i
  cases sw <;> simp only [actGamma, invGamma, Bool.false_eq_true, ↓reduceIte] <;>
    cases hx : x i with | mk u v =>
      cases u <;> cases v <;> cases decide (i ∈ a) <;> cases decide (i ∈ b) <;> rfl

lemma continuous_actGamma (γ : GammaElem) : Continuous (actGamma γ) := by
  apply continuous_pi
  intro i
  exact continuous_of_discreteTopology.comp (continuous_apply i)

/-- Each `γ ∈ Γ` acts on `CantorX` as a homeomorphism. -/
def actGammaHomeo (γ : GammaElem) : CantorX ≃ₜ CantorX where
  toFun             := actGamma γ
  invFun            := actGamma (invGamma γ)
  left_inv          := actGamma_left_inv γ
  right_inv         := actGamma_right_inv γ
  continuous_toFun  := continuous_actGamma γ
  continuous_invFun := continuous_actGamma (invGamma γ)

/-- Truth set `B_e = { x ∈ X | refEval (toWorld x) e = true }`. -/
def truthSet (e : Expr) : Set CantorX :=
  { x | refEval phiNotation phiNotation (toWorld x) e = true }

private lemma refEval_unfold_phi (W : PhiFrame.World) (u : Expr) :
    refEval phiNotation phiNotation W u =
      match u with
      | .atom f args =>
          open Classical in
          decide (∃ (fm : PhiForm) (os : List PhiObj) (st : PhiState),
            (match f with | .name n => denotePhiForm n = some fm | .var _ => False) ∧
            ∃ hlen : args.length = os.length,
            (∀ i : Fin args.length,
              match args[i] with
              | .name n => denotePhiObj n = some (os[i.1]'(by omega))
              | .var _  => False) ∧
            HasAtomicState phiNotation fm os st ∧
            W st = true)
      | .jointNeg es =>
          open Classical in
          decide (∀ e' ∈ es, refEval phiNotation phiNotation W e' = false)
      | .absNeg z body =>
          open Classical in
          if .var z ∈ body.freeWords then
            match z.sort with
            | .obj =>
                decide (∀ o : PhiObj,
                  (∀ n ∈ namesOf body, denotePhiObj n ≠ some o) →
                  ∀ inst, instVar z (nameOfPhiObj o) body = some inst →
                  HasSense phiNotation phiNotation inst →
                  refEval phiNotation phiNotation W inst = false)
            | .form k =>
                decide (∀ fm : PhiForm, phiNotation.arity fm = k →
                  (∀ n ∈ namesOf body, denotePhiForm n ≠ some fm) →
                  ∀ inst, instVar z (nameOfPhiForm fm) body = some inst →
                  HasSense phiNotation phiNotation inst →
                  refEval phiNotation phiNotation W inst = false)
          else
            !(refEval phiNotation phiNotation W body)
      | .hole _ _ => false
      | .series b x c =>
          open Classical in
          decide (∀ (_ : ∀ m tm, seriesTerm b x c m = some tm → tm.freeHoles = ∅),
            ∀ m tm, seriesTerm b x c m = some tm →
            HasSense phiNotation phiNotation tm →
            refEval phiNotation phiNotation W tm = false) := by
  conv_lhs => unfold refEval; rw [WellFounded.fix_eq]
  cases u <;> rfl

/-- **Borel Semantics without an A11 Oracle** (Appendix D.3.1):
    For every expression `e`, its truth set `B_e ⊆ X` is Borel, proved by transfinite
    induction on `exprRank`. -/
theorem truthSet_isBorel (e : Expr) : IsBorel (truthSet e) := by
  classical
  suffices ∀ (r : Ordinal.{0}) (t : Expr), exprRank (fun _ => 0) t ≤ r →
      IsBorel (truthSet t) from
    this (exprRank (fun _ => 0) e) e (le_refl _)
  intro r
  induction r using WellFounded.induction (wellFounded_lt (α := Ordinal.{0})) with
  | h r ih =>
      intro t ht
      cases t with
      | hole _ _ =>
          have hEq : truthSet (.hole _ _) = ∅ := by
            ext x; simp [truthSet, refEval_unfold_phi]
          rw [hEq]; exact isBorel_empty
      | atom f args =>
          -- Every atom's truth set is either ∅, univ, or a clopen single-coordinate cylinder
          by_cases hSt : ∃ (fm : PhiForm) (os : List PhiObj) (st : PhiState),
              (match f with | .name n => denotePhiForm n = some fm | .var _ => False) ∧
              ∃ hlen : args.length = os.length,
              (∀ i : Fin args.length,
                match args[i] with
                | .name n => denotePhiObj n = some (os[i.1]'(by omega))
                | .var _  => False) ∧
              HasAtomicState phiNotation fm os st
          · rcases hSt with ⟨fm, os, st, hfm, hlen, hos, hAtom⟩
            have hEq : truthSet (.atom f args) = { x : CantorX | toWorld x st = true } := by
              ext x
              simp only [truthSet, refEval_unfold_phi, Set.mem_setOf_eq, decide_eq_true_eq]
              constructor
              · rintro ⟨fm', os', st', hfm', hlen', hos', hAtom', hW⟩
                -- Unique state determined by f and args (via D2 on PhiFrame)
                have hFmEq : fm' = fm := by
                  cases f with
                  | var _ => cases hfm
                  | name n => exact Option.some.inj (hfm'.symm.trans hfm)
                subst hFmEq
                have hOsEq : os' = os := by
                  refine List.ext_getElem (hlen'.symm.trans hlen) fun k hk₁ hk₂ => ?_
                  have h1 := hos' ⟨k, by omega⟩
                  have h2 := hos ⟨k, by omega⟩
                  cases hw : args[k]'(by omega) with
                  | var _ => rw [hw] at h2; cases h2
                  | name n =>
                      rw [hw] at h1 h2
                      exact Option.some.inj (h1.symm.trans h2)
                subst hOsEq
                have hStEq : st' = st := by
                  rcases hAtom' with ⟨_, h1⟩
                  rcases hAtom with ⟨_, h2⟩
                  exact PhiFrame_D2 (sameSlotMap_of_hasSlotMap h1 h2)
                rwa [← hStEq]
              · intro hW
                exact ⟨fm, os, st, hfm, hlen, hos, hAtom, hW⟩
            rw [hEq]
            apply IsBorel.of_isOpen
            cases st with
            | rAB i =>
                exact isOpen_discrete.preimage (continuous_fst.comp (continuous_apply i))
            | rBA i =>
                exact isOpen_discrete.preimage (continuous_snd.comp (continuous_apply i))
            | rHO _ | mHO _ _ =>
                simpa [toWorld] using isOpen_univ
          · have hEq : truthSet (.atom f args) = ∅ := by
              ext x
              simp only [truthSet, refEval_unfold_phi, Set.mem_setOf_eq, Set.mem_empty_iff_false,
                iff_false, decide_eq_true_eq]
              rintro ⟨fm, os, st, hfm, hlen, hos, hAtom, _⟩
              exact hSt ⟨fm, os, st, hfm, hlen, hos, hAtom⟩
            rw [hEq]; exact isBorel_empty
      | jointNeg es =>
          have hEq : truthSet (.jointNeg es) = ⋂ e' : { u // u ∈ es }, (truthSet e'.1)ᶜ := by
            ext x
            simp [truthSet, refEval_unfold_phi, Bool.eq_false_iff]
          rw [hEq]
          refine isBorel_iInter_countable fun ⟨e', he'⟩ => .compl ?_
          have hlt : exprRank (fun _ => 0) e' < r :=
            lt_of_le_of_lt (exprRank_le_listMaxRank (fun _ => 0) he')
              (lt_of_lt_of_le (ordinal_lt_add_one _) ht)
          exact ih _ hlt e' (le_refl _)
      | absNeg z body =>
          by_cases hz : .var z ∈ body.freeWords
          · cases hzSort : z.sort with
            | obj =>
                have hEq : truthSet (.absNeg z body) =
                    ⋂ o : PhiObj,
                      ⋂ (_ : ∀ n ∈ namesOf body, denotePhiObj n ≠ some o),
                        ⋂ inst : Expr,
                          ⋂ (_ : instVar z (nameOfPhiObj o) body = some inst),
                            ⋂ (_ : HasSense phiNotation phiNotation inst),
                              (truthSet inst)ᶜ := by
                  ext x
                  simp [truthSet, refEval_unfold_phi, hz, hzSort, Bool.eq_false_iff]
                rw [hEq]
                refine isBorel_iInter_countable fun o =>
                  isBorel_iInter_prop fun _ =>
                    isBorel_iInter_countable fun inst =>
                      isBorel_iInter_prop fun hInst =>
                        isBorel_iInter_prop fun _ => .compl ?_
                have hlt : exprRank (fun _ => 0) inst < r := by
                  rw [exprRank_instVar (fun _ => 0) hInst]
                  exact lt_of_lt_of_le (ordinal_lt_add_one _) ht
                exact ih _ hlt inst (le_refl _)
            | form k =>
                have hEq : truthSet (.absNeg z body) =
                    ⋂ fm : PhiForm,
                      ⋂ (_ : phiNotation.arity fm = k),
                        ⋂ (_ : ∀ n ∈ namesOf body, denotePhiForm n ≠ some fm),
                          ⋂ inst : Expr,
                            ⋂ (_ : instVar z (nameOfPhiForm fm) body = some inst),
                              ⋂ (_ : HasSense phiNotation phiNotation inst),
                                (truthSet inst)ᶜ := by
                  ext x
                  simp [truthSet, refEval_unfold_phi, hz, hzSort, Bool.eq_false_iff]
                rw [hEq]
                refine isBorel_iInter_countable fun fm =>
                  isBorel_iInter_prop fun _ =>
                    isBorel_iInter_prop fun _ =>
                      isBorel_iInter_countable fun inst =>
                        isBorel_iInter_prop fun hInst =>
                          isBorel_iInter_prop fun _ => .compl ?_
                have hlt : exprRank (fun _ => 0) inst < r := by
                  rw [exprRank_instVar (fun _ => 0) hInst]
                  exact lt_of_lt_of_le (ordinal_lt_add_one _) ht
                exact ih _ hlt inst (le_refl _)
          · have hEq : truthSet (.absNeg z body) = (truthSet body)ᶜ := by
              ext x
              simp [truthSet, refEval_unfold_phi, hz]
            rw [hEq]
            exact .compl (ih _ (lt_of_lt_of_le (ordinal_lt_add_one _) ht) body (le_refl _))
      | series b x c =>
          have hEq : truthSet (.series b x c) =
              ⋂ (_ : ∀ m tm, seriesTerm b x c m = some tm → tm.freeHoles = ∅),
                ⋂ m : Nat,
                  ⋂ tm : Expr,
                    ⋂ (_ : seriesTerm b x c m = some tm),
                      ⋂ (_ : HasSense phiNotation phiNotation tm),
                        (truthSet tm)ᶜ := by
            ext w
            simp [truthSet, refEval_unfold_phi, Bool.eq_false_iff]
          rw [hEq]
          refine isBorel_iInter_prop fun hCl =>
            isBorel_iInter_countable fun m =>
              isBorel_iInter_countable fun tm =>
                isBorel_iInter_prop fun htm =>
                  isBorel_iInter_prop fun _ => .compl ?_
          exact ih _ (lt_of_le_of_lt (le_refl _) (lt_of_lt_of_le (exprRank_seriesTerm_lt hCl htm) ht))
            tm (le_refl _)

/-! ### 5.4 Simultaneous Γ-Invariant Good Set G and Proofs of A5, A16-Witness, A18 -/

/-- Worlds in `X` where `S \ T` is finite (`{ i | (x i) = (true, false) }.Finite`). -/
def finSMinusT : Set CantorX :=
  { x | { i : Nat | (x i).1 = true ∧ (x i).2 = false }.Finite }

/-- Worlds in `X` where `T \ S` is finite (`{ i | (x i) = (false, true) }.Finite`). -/
def finTMinusS : Set CantorX :=
  { x | { i : Nat | (x i).1 = false ∧ (x i).2 = true }.Finite }

private lemma isMeagre_avoid_pair (target : Bool × Bool) :
    IsMeagre { x : CantorX | { i : Nat | x i = target }.Finite } := by
  let F : Nat → Set CantorX := fun N => { x | ∀ i ≥ N, x i ≠ target }
  refine ⟨F, fun N => ⟨?_, ?_⟩, ?_⟩
  · have hEq : F N = ⋂ i : { k : Nat // N ≤ k }, { x : CantorX | x i.1 ≠ target } := by
      ext x; simp [F]
    rw [hEq]
    refine isClosed_iInter fun ⟨i, _⟩ => ?_
    exact (isClosed_discrete (s := {target}ᶜ)).preimage (continuous_apply i)
  · ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rcases isOpen_cantor_exists_finset isOpen_interior hx with ⟨I, hI⟩
    let m : Nat := max N (I.sup id + 1)
    let y : CantorX := Function.update x m target
    have hyAgree : ∀ i ∈ I, y i = x i := by
      intro i hi
      have hne : i ≠ m := by
        have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
        omega
      exact Function.update_of_ne hne target x
    have hyInF : y ∈ F N := interior_subset (hI y hyAgree)
    have hContr := hyInF m (le_max_left _ _)
    simp [y] at hContr
  · intro x hx
    rcases hx.bddAbove with ⟨N, hN⟩
    refine Set.mem_iUnion.mpr ⟨N + 1, fun i hi hEq => ?_⟩
    have hle : i ≤ N := hN hEq
    omega

lemma isMeagre_finSMinusT : IsMeagre finSMinusT := by
  convert isMeagre_avoid_pair (true, false) using 1
  ext x; simp [finSMinusT, Prod.ext_iff]

lemma isMeagre_finTMinusS : IsMeagre finTMinusS := by
  convert isMeagre_avoid_pair (false, true) using 1
  ext x; simp [finTMinusS, Prod.ext_iff]

/-- Chosen open approximation `U_e` for each Borel truth set `B_e` (Appendix D.3.2). -/
noncomputable def approxOpen (e : Expr) : Set CantorX :=
  Classical.choose (truthSet_isBorel e).hasBaireProperty

lemma approxOpen_isOpen (e : Expr) : IsOpen (approxOpen e) :=
  (Classical.choose_spec (truthSet_isBorel e).hasBaireProperty).1

lemma approxOpen_meagre (e : Expr) : IsMeagre (symmDiff (truthSet e) (approxOpen e)) :=
  (Classical.choose_spec (truthSet_isBorel e).hasBaireProperty).2

/-- Exceptional meagre set for all propositions plus finite orientation differences. -/
noncomputable def badBase : Set CantorX :=
  (⋃ e : Expr, symmDiff (truthSet e) (approxOpen e) ∪ frontier (approxOpen e)) ∪
    finSMinusT ∪ finTMinusS

lemma isMeagre_badBase : IsMeagre badBase :=
  isMeagre_union
    (isMeagre_union
      (isMeagre_iUnion fun e =>
        isMeagre_union (approxOpen_meagre e) (isMeagre_frontier_of_isOpen (approxOpen_isOpen e)))
      isMeagre_finSMinusT)
    isMeagre_finTMinusS

/-- `Γ`-saturated exceptional meagre set. -/
noncomputable def badGamma : Set CantorX :=
  ⋃ γ : GammaElem, (actGammaHomeo γ) ⁻¹' badBase

lemma isMeagre_badGamma : IsMeagre badGamma :=
  isMeagre_iUnion fun γ => isMeagre_preimage_homeomorph (actGammaHomeo γ) isMeagre_badBase

/-- The simultaneous `Γ`-invariant comeagre good set `G ⊆ X` (Appendix D.3.2). -/
noncomputable def goodSet : Set CantorX := badGammaᶜ

theorem goodSet_nonempty : goodSet.Nonempty :=
  nonempty_compl_of_isMeagre isMeagre_badGamma

theorem goodSet_invariant (γ : GammaElem) {x : CantorX} (hx : x ∈ goodSet) :
    actGamma γ x ∈ goodSet := by
  intro hBad
  rcases Set.mem_iUnion.mp hBad with ⟨γ', hMem⟩
  apply hx
  refine Set.mem_iUnion.mpr ⟨mulGamma γ' γ, ?_⟩
  change actGamma (mulGamma γ' γ) x ∈ badBase
  rw [← actGamma_mul]
  exact hMem

lemma goodSet_not_badBase {x : CantorX} (hx : x ∈ goodSet) : x ∉ badBase := by
  intro hB
  apply hx
  refine Set.mem_iUnion.mpr ⟨(false, ∅, ∅), ?_⟩
  have hId : actGamma (false, ∅, ∅) x = x := by
    funext i; cases x i; simp [actGamma]
  change actGamma (false, ∅, ∅) x ∈ badBase
  rwa [hId]

/-- Relative local constancy of every proposition `e` on `G` (Appendix D.3.2). -/
theorem goodSet_locally_constant (e : Expr) {z : CantorX} (hz : z ∈ goodSet) :
    ∃ I : Finset Nat, ∀ y ∈ goodSet, (∀ i ∈ I, y i = z i) →
      refEval phiNotation phiNotation (toWorld y) e =
        refEval phiNotation phiNotation (toWorld z) e := by
  have hzNotBad := goodSet_not_badBase hz
  have hzNotSymm : z ∉ symmDiff (truthSet e) (approxOpen e) :=
    fun h => hzNotBad (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨e, Or.inl h⟩)))
  have hzNotFr : z ∉ frontier (approxOpen e) :=
    fun h => hzNotBad (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨e, Or.inr h⟩)))
  by_cases hzU : z ∈ approxOpen e
  · rcases isOpen_cantor_exists_finset (approxOpen_isOpen e) hzU with ⟨I, hI⟩
    refine ⟨I, fun y hyG hyEq => ?_⟩
    have hyU : y ∈ approxOpen e := hI y hyEq
    have hyNotSymm : y ∉ symmDiff (truthSet e) (approxOpen e) :=
      fun h => goodSet_not_badBase hyG (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨e, Or.inl h⟩)))
    have hzT : z ∈ truthSet e := by
      by_contra h; exact hzNotSymm (Or.inr ⟨hzU, h⟩)
    have hyT : y ∈ truthSet e := by
      by_contra h; exact hyNotSymm (Or.inr ⟨hyU, h⟩)
    simp only [truthSet, Set.mem_setOf_eq] at hzT hyT
    rw [hyT, hzT]
  · have hzNotCl : z ∉ closure (approxOpen e) := by
      intro hCl
      exact hzNotFr ⟨hCl, by rwa [(approxOpen_isOpen e).interior_eq]⟩
    rcases isOpen_cantor_exists_finset isClosed_closure.isOpen_compl hzNotCl with ⟨I, hI⟩
    refine ⟨I, fun y hyG hyEq => ?_⟩
    have hyNotU : y ∉ approxOpen e := fun h => hI y hyEq (subset_closure h)
    have hyNotSymm : y ∉ symmDiff (truthSet e) (approxOpen e) :=
      fun h => goodSet_not_badBase hyG (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨e, Or.inl h⟩)))
    have hzNotT : z ∉ truthSet e := fun h => hzNotSymm (Or.inl ⟨h, hzU⟩)
    have hyNotT : y ∉ truthSet e := fun h => hyNotSymm (Or.inl ⟨h, hyNotU⟩)
    have hzF : refEval phiNotation phiNotation (toWorld z) e = false :=
      Bool.eq_false_iff.mpr hzNotT
    have hyF : refEval phiNotation phiNotation (toWorld y) e = false :=
      Bool.eq_false_iff.mpr hyNotT
    rw [hyF, hzF]

/-- Selected point `x* ∈ G` and actual world `χ*` of `Φ` (simultaneously serving A5, A16, A18). -/
noncomputable def xStar : CantorX := Classical.choose goodSet_nonempty
lemma xStar_mem_goodSet : xStar ∈ goodSet := Classical.choose_spec goodSet_nonempty

noncomputable def actualWorldPhi : PhiFrame.World := toWorld xStar

/-- `S \ T` is infinite at `x*`, supplying `i₀ ∈ S \ T` for D.4's `A16` descriptions `D_a, D_b`. -/
theorem actualWorldPhi_sMinusT_infinite :
    { i : Nat | actualWorldPhi (.rAB i) = true ∧ actualWorldPhi (.rBA i) = false }.Infinite := by
  intro hFin
  exact goodSet_not_badBase xStar_mem_goodSet (Or.inl (Or.inr hFin))

theorem actualWorldPhi_exists_mixed_unit :
    ∃ i₀ : Nat, actualWorldPhi (.rAB i₀) = true ∧ actualWorldPhi (.rBA i₀) = false :=
  actualWorldPhi_sMinusT_infinite.nonempty

/-- **Axiom A18 on Φ** (Appendix D.3.3):
    If a world `W` is isomorphic to `χ*` (which A17 guarantees whenever `W` shares `χ*`'s
    completely general truths) and changes the truth of `p`, then there is a strictly smaller
    finite alteration `W'` changing `p` — so `W` is never an inclusion-minimal alteration. -/
theorem phi_A18 (p : Expr) (W : PhiFrame.World)
    (hIso : Frame.WorldIso W actualWorldPhi)
    (hDiff : refEval phiNotation phiNotation W p ≠
             refEval phiNotation phiNotation actualWorldPhi p) :
    ∃ W' : PhiFrame.World,
      { a : PhiState | W' a ≠ actualWorldPhi a } ⊂ { a : PhiState | W a ≠ actualWorldPhi a } ∧
      refEval phiNotation phiNotation W' p ≠
        refEval phiNotation phiNotation actualWorldPhi p := by
  classical
  -- 1. Any world isomorphic to χ* in Φ is either χ* itself or swap(a, b)(χ*)
  rcases hIso with ⟨g, hg⟩
  rcases aut_classification g with ⟨swap, mPerm, _, _, hState⟩
  have hWForm : ∀ s, W s = actualWorldPhi (permPhiState swap mPerm s) := by
    intro s
    have h1 := congrFun hg (g.permState s)
    simp only [Frame.actWorld, Equiv.symm_apply_apply] at h1
    rw [hState] at h1
    exact h1
  cases swap with
  | false =>
      -- All markers in χ* are true, so mPerm fixes χ* identically, forcing W = χ*
      have hWeq : W = actualWorldPhi := by
        funext s
        rw [hWForm s]
        cases s <;> rfl
      exact absurd (by rw [hWeq]) hDiff
  | true =>
      -- W = χ† = toWorld (actGamma (true, ∅, ∅) x*)
      let xDag : CantorX := actGamma (true, ∅, ∅) xStar
      have hWDag : W = toWorld xDag := by
        funext s
        rw [hWForm s]
        cases s with
        | rAB i => simp [actualWorldPhi, toWorld, permPhiState, xDag, actGamma]
        | rBA i => simp [actualWorldPhi, toWorld, permPhiState, xDag, actGamma]
        | rHO i => rfl
        | mHO i j => rfl
      have hxDagG : xDag ∈ goodSet := goodSet_invariant (true, ∅, ∅) xStar_mem_goodSet
      -- 2. Relative local constancy at x† yields a finite witness set I
      rcases goodSet_locally_constant p hxDagG with ⟨I, hI⟩
      -- 3. Flip x* only on coordinates in I where (x* i).1 ≠ (x* i).2
      let Idiff : Finset Nat := I.filter fun i => (xStar i).1 ≠ (xStar i).2
      let x' : CantorX := actGamma (false, Idiff, Idiff) xStar
      have hx'G : x' ∈ goodSet := goodSet_invariant (false, Idiff, Idiff) xStar_mem_goodSet
      have hx'Agree : ∀ i ∈ I, x' i = xDag i := by
        intro i hi
        by_cases hne : (xStar i).1 ≠ (xStar i).2
        · have hiMem : i ∈ Idiff := Finset.mem_filter.mpr ⟨hi, hne⟩
          cases h1 : (xStar i).1 <;> cases h2 : (xStar i).2 <;>
            simp [h1, h2] at hne <;>
            simp [x', xDag, actGamma, hiMem, h1, h2]
        · push_neg at hne
          have hiNotMem : i ∉ Idiff := fun h => (Finset.mem_filter.mp h).2 (by simp [hne])
          simp [x', xDag, actGamma, hiNotMem, hne]
      let W' : PhiFrame.World := toWorld x'
      have hDiffW' : refEval phiNotation phiNotation W' p ≠
          refEval phiNotation phiNotation actualWorldPhi p := by
        rw [show refEval phiNotation phiNotation W' p =
              refEval phiNotation phiNotation (toWorld xDag) p from hI x' hx'G hx'Agree]
        rwa [← hWDag]
      -- 4. Δ(W') ⊆ Δ(W) and the inclusion is strict since S \ T is infinite while Idiff is finite
      have hSub : { a : PhiState | W' a ≠ actualWorldPhi a } ⊆
                  { a : PhiState | W a ≠ actualWorldPhi a } := by
        intro a ha
        simp only [Set.mem_setOf_eq, W', hWDag, actualWorldPhi] at ha ⊢
        cases a with
        | rHO _ | mHO _ _ => exact absurd rfl ha
        | rAB i =>
            simp only [toWorld, x', xDag, actGamma, Bool.false_eq_true, ↓reduceIte,
              Finset.not_mem_empty, decide_false, Bool.xor_false] at ha ⊢
            by_cases hi : i ∈ Idiff
            · exact (Finset.mem_filter.mp hi).2.symm
            · simp [hi] at ha
        | rBA i =>
            simp only [toWorld, x', xDag, actGamma, Bool.false_eq_true, ↓reduceIte,
              Finset.not_mem_empty, decide_false, Bool.xor_false] at ha ⊢
            by_cases hi : i ∈ Idiff
            · exact (Finset.mem_filter.mp hi).2
            · simp [hi] at ha
      have hStrict : { a : PhiState | W' a ≠ actualWorldPhi a } ⊂
                     { a : PhiState | W a ≠ actualWorldPhi a } := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨hSub, fun hEq => ?_⟩
        -- Pick k ∈ (S \ T) \ Idiff (exists since S \ T is infinite)
        have hInfDiff :
            ({ i : Nat | actualWorldPhi (.rAB i) = true ∧ actualWorldPhi (.rBA i) = false } \
              (Idiff : Set Nat)).Infinite :=
          actualWorldPhi_sMinusT_infinite.diff Idiff.finite_toSet
        rcases hInfDiff.nonempty with ⟨k, ⟨hkAB, hkBA⟩, hkNotMem⟩
        have hkInW : PhiState.rAB k ∈ { a : PhiState | W a ≠ actualWorldPhi a } := by
          simp only [Set.mem_setOf_eq, hWDag, actualWorldPhi, toWorld, xDag, actGamma,
            Finset.not_mem_empty, decide_false, Bool.xor_false, ↓reduceIte]
          simp only [actualWorldPhi, toWorld] at hkAB hkBA
          rw [hkAB, hkBA]; decide
        rw [← hEq] at hkInW
        simp only [Set.mem_setOf_eq, W', actualWorldPhi, toWorld, x', actGamma,
          Bool.false_eq_true, ↓reduceIte] at hkInW
        have hkNotFin : k ∉ Idiff := hkNotMem
        simp [hkNotFin] at hkInW
      exact ⟨W', hStrict, hDiffW'⟩

end ActualWorld
end TLP



/-! ============================================================================
    SECTION 6: APPENDIX C FINITE-RECORD DECIDER FOR A11 (`TLP.Compiler`)
    ============================================================================ -/

namespace TLP
namespace Compiler

open Syntax Semantics ModelPhi

/-! ### 6.1 Whole-Input Width Bound and Budget Invariant (Appendix C.3) -/

/-- Free variable-bag size of a single expression node (including binder letter at `absNeg`). -/
def Expr.nodeVarBagSize : Expr → Nat
  | .atom f args   => ((insert f args.toFinset).filter fun w => !w.isName).card
  | .jointNeg es   => ((Expr.freeWords (.jointNeg es)).filter fun w => !w.isName).card
  | .absNeg z body => ((insert (.var z) body.freeWords).filter fun w => !w.isName).card
  | .hole _ μ      => (((μ.map Prod.snd).toFinset).filter fun w => !w.isName).card
  | .series b _ c  => ((b.freeWords ∪ c.freeWords).filter fun w => !w.isName).card

/-- Maximum variable-bag width `w` over all written nodes of an expanded input (C.3). -/
def Expr.maxWidth : Expr → Nat
  | e@(.atom _ _)    => e.nodeVarBagSize
  | e@(.jointNeg es) => max e.nodeVarBagSize (maxWidthList es)
  | e@(.absNeg _ b)  => max e.nodeVarBagSize b.maxWidth
  | e@(.hole _ _)    => e.nodeVarBagSize
  | e@(.series b _ c) => max e.nodeVarBagSize (max b.maxWidth c.maxWidth)
where
  maxWidthList : List Expr → Nat
  | []      => 0
  | e :: es => max e.maxWidth (maxWidthList es)

/-- Whole-input budget parameters `Q = max(1, w + n)` and `b = 4Q + 2n + 8` (C.3). -/
structure Budget where
  w : Nat
  n : Nat

def Budget.ofExpr (e : Expr) : Budget :=
  { w := e.maxWidth, n := (namesOf e).card }

def Budget.Q (B : Budget) : Nat := max 1 (B.w + B.n)
def Budget.b (B : Budget) : Nat := 4 * B.Q + 2 * B.n + 8

/-- **C.3 Budget Invariant**: live bag (`≤ Q`) + promoted parameter names (`≤ Q`)
    + auxiliary boundary roles (`≤ Q`) + original names (`n`) fit strictly below `b`. -/
theorem Budget.threeQ_add_n_lt_b (B : Budget) : 3 * B.Q + B.n < B.b := by
  unfold Budget.b Budget.Q
  omega

theorem Budget.Q_pos (B : Budget) : 0 < B.Q := by
  unfold Budget.Q
  omega

theorem Budget.b_ge_12 (B : Budget) : 12 ≤ B.b := by
  have hQ := B.Q_pos
  unfold Budget.b
  omega

/-! ### 6.2 Finite Token Structure H_b and Back-and-Forth Extension (Appendix C.4) -/

/-- Objects of the finite uncoloured token structure `H_b`: 4 hubs + `b` leaves. -/
inductive HbObj (b : Nat) where
  | h | h' | a | bObj
  | o (u : Fin b)
  deriving DecidableEq, Repr

/-- Forms of `H_b`: `b` R-forms and `b` markers per unit. -/
inductive HbForm (b : Nat) where
  | R (u : Fin b)
  | marker (u : Fin b) (j : Fin b)
  deriving DecidableEq, Repr

def hbObjEquiv (b : Nat) : HbObj b ≃ Fin 4 ⊕ Fin b where
  toFun
    | .h    => .inl 0
    | .h'   => .inl 1
    | .a    => .inl 2
    | .bObj => .inl 3
    | .o u  => .inr u
  invFun
    | .inl ⟨0, _⟩ => .h
    | .inl ⟨1, _⟩ => .h'
    | .inl ⟨2, _⟩ => .a
    | .inl ⟨3, _⟩ => .bObj
    | .inr u      => .o u
  left_inv  := fun x => by cases x <;> rfl
  right_inv := fun x => by
    rcases x with i | u
    · fin_cases i <;> rfl
    · rfl

def hbFormEquiv (b : Nat) : HbForm b ≃ Fin b ⊕ (Fin b × Fin b) where
  toFun
    | .R u        => .inl u
    | .marker u j => .inr (u, j)
  invFun
    | .inl u      => .R u
    | .inr (u, j) => .marker u j
  left_inv  := fun f => by cases f <;> rfl
  right_inv := fun f => by rcases f with u | ⟨u, j⟩ <;> rfl

instance (b : Nat) : Fintype (HbObj b) := Fintype.ofEquiv _ (hbObjEquiv b).symm
instance (b : Nat) : Fintype (HbForm b) := Fintype.ofEquiv _ (hbFormEquiv b).symm

/-- Decidable atomic incidence relation of `H_b` (C.4). -/
def hbInc {b : Nat} : HbForm b → HbObj b → HbObj b → Bool
  | .R _, .a, .bObj             => true
  | .R _, .bObj, .a             => true
  | .R u, .h, .o v              => decide (u = v)
  | .marker u _, .h', .o v      => decide (u = v)
  | _, _, _                     => false

def HbObj.unitOf {b : Nat} : HbObj b → Option (Fin b)
  | .o u => some u
  | _    => none

def HbForm.unitOf {b : Nat} : HbForm b → Fin b
  | .R u        => u
  | .marker u _ => u

/-- Touched units in `H_b` determined by finite active object and form sets. -/
def touchedHbUnits {b : Nat} (objs : Finset (HbObj b)) (forms : Finset (HbForm b)) :
    Finset (Fin b) :=
  (objs.biUnion fun x => match x.unitOf with | some u => {u} | none => ∅) ∪
    forms.image HbForm.unitOf

lemma card_touchedHbUnits_le {b : Nat} (objs : Finset (HbObj b)) (forms : Finset (HbForm b)) :
    (touchedHbUnits objs forms).card ≤ objs.card + forms.card := by
  have h1 : (objs.biUnion fun x => match x.unitOf with | some u => ({u} : Finset (Fin b)) | none => ∅).card
      ≤ objs.card := by
    calc (objs.biUnion _).card
        ≤ ∑ x ∈ objs, (match x.unitOf with | some u => ({u} : Finset (Fin b)) | none => ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ objs, 1 := Finset.sum_le_sum fun x _ => by cases x <;> simp [HbObj.unitOf]
      _ = objs.card := by simp
  have h2 : (forms.image HbForm.unitOf).card ≤ forms.card := Finset.card_image_le
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

/-- **C.4 Back-and-Forth Unit Extension**: whenever fewer than `b` identities are retained in `H_b`,
    an untouched fresh unit `u : Fin b` always exists to mate a new unit of `Ω`. -/
theorem exists_fresh_hbUnit {b : Nat} (objs : Finset (HbObj b)) (forms : Finset (HbForm b))
    (hCap : objs.card + forms.card < b) :
    ∃ u : Fin b, u ∉ touchedHbUnits objs forms := by
  have hLt : (touchedHbUnits objs forms).card < (Finset.univ : Finset (Fin b)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (card_touchedHbUnits_le objs forms) hCap
  have hNe : touchedHbUnits objs forms ≠ Finset.univ := fun hEq => by rw [hEq] at hLt; omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hLt with ⟨u, _, hu⟩
  exact ⟨u, hu⟩

/-- **C.4 Back-and-Forth Marker Extension**: in any touched unit `u`, whenever fewer than `b`
    forms are retained, a fresh marker `marker u j` exists outside `forms`. -/
theorem exists_fresh_hbMarker {b : Nat} (forms : Finset (HbForm b)) (u : Fin b)
    (hCap : forms.card < b) :
    ∃ j : Fin b, HbForm.marker u j ∉ forms := by
  let used : Finset (Fin b) := Finset.univ.filter fun j => HbForm.marker u j ∈ forms
  have hInj : Set.InjOn (HbForm.marker u) (used : Set (Fin b)) :=
    fun _ _ _ _ h => by cases h; rfl
  have hSub : used.image (HbForm.marker u) ⊆ forms := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.mp hj).2
  have hCard : used.card < (Finset.univ : Finset (Fin b)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc used.card
        = (used.image (HbForm.marker u)).card := (Finset.card_image_of_injOn hInj).symm
      _ ≤ forms.card := Finset.card_le_card hSub
      _ < b := hCap
  rcases Finset.exists_mem_notMem_of_card_lt_card hCard with ⟨j, _, hj⟩
  exact ⟨j, fun hMem => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hMem⟩)⟩

/-! ### 6.3 Finite World Profiles, Decidable Realizability, and M_P (Appendix C.5) -/

/-- Cap a natural number at `b` (`b` represents "at least `b`"). -/
def cap (b k : Nat) : Fin (b + 1) :=
  ⟨min k b, Nat.lt_succ_of_le (Nat.min_le_right k b)⟩

lemma cap_val (b k : Nat) : (cap b k).1 = min k b := rfl

/-- Exact arithmetic condition for `(t, f)` to be realizable as capped true/false counts
    on a unit of residual marker capacity `capSize` (C.5). -/
def pairFitsCap (b capSize : Nat) (t f : Fin (b + 1)) : Bool :=
  (decide (t.1 < b) && decide (f.1 < b) && decide (t.1 + f.1 = capSize)) ||
  (decide (t.1 = b) && decide (f.1 < b) && decide (b + f.1 ≤ capSize)) ||
  (decide (t.1 < b) && decide (f.1 = b) && decide (t.1 + b ≤ capSize)) ||
  (decide (t.1 = b) && decide (f.1 = b) && decide (2 * b ≤ capSize))

/-- **C.5 Marker-Capacity Arithmetic Lemma**: `pairFitsCap b N t f = true` iff there exists
    `k ≤ N` true markers whose capped true/false counts are `(t, f)`. -/
theorem pairFitsCap_iff (b N : Nat) (t f : Fin (b + 1)) :
    pairFitsCap b N t f = true ↔ ∃ k ≤ N, cap b k = t ∧ cap b (N - k) = f := by
  have htLe : t.1 ≤ b := Nat.le_of_lt_succ t.2
  have hfLe : f.1 ≤ b := Nat.le_of_lt_succ f.2
  constructor
  · intro h
    simp only [pairFitsCap, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (((⟨ht, hf⟩, hsum) | (⟨ht, hf⟩, hle)) | (⟨ht, hf⟩, hle)) | (⟨ht, hf⟩, hle)
    · refine ⟨t.1, by omega, Fin.ext (by simp [cap, Nat.min_eq_left htLe]),
        Fin.ext (by simp [cap]; omega)⟩
    · refine ⟨N - f.1, Nat.sub_le N f.1,
        Fin.ext (by simp [cap]; omega),
        Fin.ext (by simp [cap]; omega)⟩
    · refine ⟨t.1, by omega,
        Fin.ext (by simp [cap]; omega),
        Fin.ext (by simp [cap]; omega)⟩
    · refine ⟨b, by omega,
        Fin.ext (by simp [cap]; omega),
        Fin.ext (by simp [cap]; omega)⟩
  · rintro ⟨k, hkN, hkt, hkf⟩
    have htEq : min k b = t.1 := congrArg Fin.val hkt
    have hfEq : min (N - k) b = f.1 := congrArg Fin.val hkf
    simp only [pairFitsCap, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hkb : k < b <;> by_cases hnb : N - k < b
    · left; left; left; omega
    · left; right; omega
    · left; left; right; omega
    · right; omega

/-- Tail-permitted capped marker pair: at least one of `t` or `f` is saturated at `b` (C.5). -/
def tailPermitted (b : Nat) (t f : Fin (b + 1)) : Bool :=
  decide (t.1 = b) || decide (f.1 = b)

lemma pairFitsCap_of_tail {b N : Nat} (hN : 2 * b ≤ N) (t f : Fin (b + 1)) :
    pairFitsCap b N t f = true ↔ tailPermitted b t f = true := by
  have htLe : t.1 ≤ b := Nat.le_of_lt_succ t.2
  have hfLe : f.1 ≤ b := Nat.le_of_lt_succ f.2
  simp only [pairFitsCap, tailPermitted, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Anonymous unit type at cap `b`: 3 `R`-bits + capped true/false marker counts (C.5). -/
structure AnonUnitType (b : Nat) where
  rAB    : Bool
  rBA    : Bool
  rHO    : Bool
  tCount : Fin (b + 1)
  fCount : Fin (b + 1)
  deriving DecidableEq, Repr

def anonUnitTypeEquiv (b : Nat) :
    AnonUnitType b ≃ Bool × Bool × Bool × Fin (b + 1) × Fin (b + 1) where
  toFun τ := (τ.rAB, τ.rBA, τ.rHO, τ.tCount, τ.fCount)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (b : Nat) : Fintype (AnonUnitType b) :=
  Fintype.ofEquiv _ (anonUnitTypeEquiv b).symm

/-- Read the `b`-capped anonymous unit type of unit `i` in world `W` of `Φ`. -/
def unitTypeOfWorld (b : Nat) (W : PhiFrame.World) (i : Nat) : AnonUnitType b :=
  let t : Nat := markerTrueCount W i
  { rAB    := W (.rAB i)
    rBA    := W (.rBA i)
    rHO    := W (.rHO i)
    tCount := cap b t
    fCount := cap b (i + 1 - t) }

lemma markerTrueCount_le (W : PhiFrame.World) (i : Nat) :
    markerTrueCount W i ≤ i + 1 := by
  unfold markerTrueCount
  calc (Finset.univ.filter fun j : Fin (i + 1) => W (.mHO i j) = true).card
      ≤ (Finset.univ : Finset (Fin (i + 1))).card := Finset.card_filter_le _ _
    _ = i + 1 := by simp

lemma unitTypeOfWorld_fits (b : Nat) (W : PhiFrame.World) (i : Nat) :
    pairFitsCap b (i + 1) (unitTypeOfWorld b W i).tCount (unitTypeOfWorld b W i).fCount = true := by
  rw [pairFitsCap_iff]
  exact ⟨markerTrueCount W i, markerTrueCount_le W i, rfl, rfl⟩

/-- Finite head-cut `headBound = max (2b) (pinned.sup id + 1)`:
    every `i ∈ pinned` lies below `headBound`, and every `i ≥ headBound` is an anonymous tail unit. -/
def headBound (b : Nat) (pinned : Finset Nat) : Nat :=
  max (2 * b) (pinned.sup id + 1)

def headAnon (b : Nat) (pinned : Finset Nat) : Finset Nat :=
  (Finset.range (headBound b pinned)).filter (· ∉ pinned)

lemma headBound_gt_pinned (b : Nat) (pinned : Finset Nat) {i : Nat} (hi : i ∈ pinned) :
    i < headBound b pinned := by
  have hle : i ≤ pinned.sup id := Finset.le_sup (f := id) hi
  unfold headBound; omega

lemma headBound_ge_two_b (b : Nat) (pinned : Finset Nat) : 2 * b ≤ headBound b pinned :=
  le_max_left _ _

lemma not_mem_pinned_of_ge_headBound (b : Nat) (pinned : Finset Nat) {i : Nat}
    (hi : headBound b pinned ≤ i) : i ∉ pinned := by
  intro hMem
  have := headBound_gt_pinned b pinned hMem
  omega

/-- Decidable C.5 realizability condition for anonymous unit quotas `q` outside `pinned`. -/
def IsRealizableAnon (b : Nat) (pinned : Finset Nat)
    (q : AnonUnitType b → Fin (b + 1)) : Prop :=
  (∃ assign : headAnon b pinned → AnonUnitType b,
    (∀ i : headAnon b pinned,
      pairFitsCap b (i.1 + 1) (assign i).tCount (assign i).fCount = true) ∧
    (∀ τ : AnonUnitType b,
      let cnt := (Finset.univ.filter fun i : headAnon b pinned => assign i = τ).card
      if (q τ).1 < b then
        cnt ≤ (q τ).1 ∧
        (tailPermitted b τ.tCount τ.fCount = false → cnt = (q τ).1)
      else
        tailPermitted b τ.tCount τ.fCount = false → b ≤ cnt)) ∧
  (∃ τ_sat : AnonUnitType b,
    tailPermitted b τ_sat.tCount τ_sat.fCount = true ∧ (q τ_sat).1 = b)

/-- `IsRealizableAnon` is automatically decidable by finite search over `headAnon → AnonUnitType b`. -/
instance (b : Nat) (pinned : Finset Nat) (q : AnonUnitType b → Fin (b + 1)) :
    Decidable (IsRealizableAnon b pinned q) := by
  unfold IsRealizableAnon
  infer_instance

/-- World `W` has anonymous quota `q` outside `pinned` (i.e., for each type `τ`,
    the capped cardinality of `{ i ∉ pinned | unitTypeOfWorld b W i = τ }` is `q τ`). -/
def WorldHasAnonQuotas (b : Nat) (pinned : Finset Nat)
    (q : AnonUnitType b → Fin (b + 1)) (W : PhiFrame.World) : Prop :=
  ∀ τ : AnonUnitType b,
    let S : Set Nat := { i | i ∉ pinned ∧ unitTypeOfWorld b W i = τ }
    if (q τ).1 < b then
      ∃ F : Finset Nat, (F : Set Nat) = S ∧ F.card = (q τ).1
    else
      ∃ F : Finset Nat, (F : Set Nat) ⊆ S ∧ b ≤ F.card

private def makeRemList {α : Type*} (deficit : α → Nat) : List α → List α
  | []      => []
  | a :: tl => List.replicate (deficit a) a ++ makeRemList deficit tl

private lemma count_replicate_eq {α : Type*} [DecidableEq α] (k : Nat) (x y : α) :
    (List.replicate k x).count y = if y = x then k else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [List.replicate_succ, List.count_cons, ih]
      by_cases h : y = x
      · subst h; simp
      · have hne : (x == y) = false := beq_false_of_ne (Ne.symm h)
        simp [h, hne]

private lemma count_makeRemList {α : Type*} [DecidableEq α] (deficit : α → Nat) :
    ∀ (L : List α), L.Nodup → ∀ a : α,
      (makeRemList deficit L).count a = if a ∈ L then deficit a else 0
  | [], _, _ => by simp [makeRemList]
  | x :: tl, hNodup, a => by
      rcases List.nodup_cons.mp hNodup with ⟨hxNot, htlNodup⟩
      simp only [makeRemList, List.count_append, count_replicate_eq,
        count_makeRemList deficit tl htlNodup, List.mem_cons]
      by_cases hax : a = x
      · subst hax; simp [hxNot]
      · simp [hax]

private lemma mem_makeRemList_pos {α : Type*} (deficit : α → Nat) :
    ∀ (L : List α) (x : α), x ∈ makeRemList deficit L → 0 < deficit x
  | [], _, h => by cases h
  | a :: tl, x, h => by
      simp only [makeRemList, List.mem_append, List.mem_replicate] at h
      rcases h with ⟨hne, rfl⟩ | htl
      · exact Nat.pos_of_ne_zero hne
      · exact mem_makeRemList_pos deficit tl x htl

/-- **C.5 Necessity**: every world realizing anonymous quotas `q` satisfies `IsRealizableAnon`. -/
theorem realizable_of_world (b : Nat) (pinned : Finset Nat)
    (q : AnonUnitType b → Fin (b + 1)) (W : PhiFrame.World)
    (hW : WorldHasAnonQuotas b pinned q W) :
    IsRealizableAnon b pinned q := by
  classical
  refine ⟨⟨fun i => unitTypeOfWorld b W i.1, fun i => unitTypeOfWorld_fits b W i.1, ?_⟩, ?_⟩
  · intro τ
    let cnt := (Finset.univ.filter fun i : headAnon b pinned => unitTypeOfWorld b W i.1 = τ).card
    have hHeadSub : ∀ i : headAnon b pinned, unitTypeOfWorld b W i.1 = τ →
        i.1 ∈ { k : Nat | k ∉ pinned ∧ unitTypeOfWorld b W k = τ } := fun i hi =>
      ⟨(Finset.mem_filter.mp i.2).2, hi⟩
    have hHeadMapCard :
        ((headAnon b pinned).filter fun k => unitTypeOfWorld b W k = τ).card = cnt := by
      let e : { i : headAnon b pinned // unitTypeOfWorld b W i.1 = τ } ≃
              { k : Nat // k ∈ (headAnon b pinned).filter fun k => unitTypeOfWorld b W k = τ } :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩
          invFun := fun y => ⟨⟨y.1, (Finset.mem_filter.mp y.2).1⟩, (Finset.mem_filter.mp y.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h1 := Fintype.card_congr e
      simpa [cnt, Fintype.card_subtype] using h1.symm
    have hNoTail : tailPermitted b τ.tCount τ.fCount = false →
        ∀ k, k ∉ pinned → unitTypeOfWorld b W k = τ → k ∈ headAnon b pinned := by
      intro hNoT k hkP hkEq
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hkP⟩
      by_contra hGe
      have hGe' : headBound b pinned ≤ k := Nat.le_of_not_lt hGe
      have h2b : 2 * b ≤ k + 1 := by have := headBound_ge_two_b b pinned; omega
      have hFit := unitTypeOfWorld_fits b W k
      rw [hkEq, pairFitsCap_of_tail h2b] at hFit
      rw [hNoT] at hFit; cases hFit
    have hqτ := hW τ
    dsimp only at hqτ
    split_ifs with hlt
    · rw [if_pos hlt] at hqτ
      rcases hqτ with ⟨F, hFset, hFcard⟩
      have hSubF : ((headAnon b pinned).filter fun k => unitTypeOfWorld b W k = τ) ⊆ F := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkH, hkT⟩
        have : k ∈ (F : Set Nat) := by rw [hFset]; exact ⟨(Finset.mem_filter.mp hkH).2, hkT⟩
        exact this
      refine ⟨by rw [← hHeadMapCard, ← hFcard]; exact Finset.card_le_card hSubF, fun hNoT => ?_⟩
      have hSupF : F ⊆ ((headAnon b pinned).filter fun k => unitTypeOfWorld b W k = τ) := by
        intro k hk
        have hMem : k ∈ { k : Nat | k ∉ pinned ∧ unitTypeOfWorld b W k = τ } := by
          rw [← hFset]; exact hk
        exact Finset.mem_filter.mpr ⟨hNoTail hNoT k hMem.1 hMem.2, hMem.2⟩
      rw [← hHeadMapCard, Finset.Subset.antisymm hSubF hSupF, hFcard]
    · rw [if_neg hlt] at hqτ
      rcases hqτ with ⟨F, hFsub, hFcard⟩
      intro hNoT
      have hSupF : F ⊆ ((headAnon b pinned).filter fun k => unitTypeOfWorld b W k = τ) := by
        intro k hk
        have hMem := hFsub hk
        exact Finset.mem_filter.mpr ⟨hNoTail hNoT k hMem.1 hMem.2, hMem.2⟩
      rw [← hHeadMapCard]
      exact hFcard.trans (Finset.card_le_card hSupF)
  · -- Pigeonhole on the infinite tail `{ headBound + n | n : Nat }` gives a saturated tail type
    let fTail : Nat → AnonUnitType b := fun n => unitTypeOfWorld b W (headBound b pinned + n)
    rcases Finite.exists_infinite_fiber fTail with ⟨τ_sat, hInf⟩
    have hTailPerm : tailPermitted b τ_sat.tCount τ_sat.fCount = true := by
      rcases hInf.nonempty with ⟨n, hn⟩
      have h2b : 2 * b ≤ headBound b pinned + n + 1 := by
        have := headBound_ge_two_b b pinned; omega
      have hFit := unitTypeOfWorld_fits b W (headBound b pinned + n)
      rw [show unitTypeOfWorld b W (headBound b pinned + n) = τ_sat from hn,
          pairFitsCap_of_tail h2b] at hFit
      exact hFit
    refine ⟨τ_sat, hTailPerm, ?_⟩
    have hqSat := hW τ_sat
    dsimp only at hqSat
    by_cases hlt : (q τ_sat).1 < b
    · rw [if_pos hlt] at hqSat
      rcases hqSat with ⟨F, hFset, _⟩
      -- Every n in the infinite fiber maps injectively into F, contradicting F.finite_toSet
      have hSub : (fun n => headBound b pinned + n) '' (fTail ⁻¹' {τ_sat}) ⊆ (F : Set Nat) := by
        rintro _ ⟨n, hn, rfl⟩
        rw [hFset]
        exact ⟨not_mem_pinned_of_ge_headBound b pinned (Nat.le_add_right _ _), hn⟩
      have hInfImg : ((fun n => headBound b pinned + n) '' (fTail ⁻¹' {τ_sat})).Infinite :=
        hInf.image (fun x _ y _ h => by omega)
      exact absurd (F.finite_toSet.subset hSub) hInfImg
    · have hLe := Nat.le_of_lt_succ (q τ_sat).2
      omega

/-- **C.5 Sufficiency (Constructive World Existence)**:
    every realizable anonymous quota `q` is explicitly realized by a world `W` of `Φ`! -/
theorem world_of_realizable (b : Nat) (pinned : Finset Nat)
    (q : AnonUnitType b → Fin (b + 1))
    (hReal : IsRealizableAnon b pinned q) :
    ∃ W : PhiFrame.World, WorldHasAnonQuotas b pinned q W := by
  classical
  rcases hReal with ⟨⟨assign, hAssignFit, hAssignCnt⟩, ⟨τ_sat, hSatTail, hSatEq⟩⟩
  let headCnt (τ : AnonUnitType b) : Nat :=
    (Finset.univ.filter fun i : headAnon b pinned => assign i = τ).card
  let deficit (τ : AnonUnitType b) : Nat := (q τ).1 - headCnt τ
  let allTypes : List (AnonUnitType b) := (Finset.univ : Finset (AnonUnitType b)).toList
  let remList : List (AnonUnitType b) := makeRemList deficit allTypes
  let H : Nat := headBound b pinned
  -- Assign every anonymous unit `i` a target type `target i`
  let target (i : Nat) : AnonUnitType b :=
    if hH : i ∈ headAnon b pinned then
      assign ⟨i, hH⟩
    else if hR : i - H < remList.length then
      remList[i - H]'hR
    else
      τ_sat
  -- Every anonymous unit's target type fits its marker capacity `i + 1`
  have hTargetFits : ∀ i, i ∉ pinned →
      pairFitsCap b (i + 1) (target i).tCount (target i).fCount = true := by
    intro i hiP
    by_cases hH : i ∈ headAnon b pinned
    · simp only [target, dif_pos hH]; exact hAssignFit ⟨i, hH⟩
    · simp only [target, dif_neg hH]
      have hiGe : H ≤ i := by
        by_contra hlt
        exact hH (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge hlt), hiP⟩)
      have h2b : 2 * b ≤ i + 1 := by have := headBound_ge_two_b b pinned; omega
      rw [pairFitsCap_of_tail h2b]
      split_ifs with hR
      · have hPos : 0 < deficit (remList[i - H]'hR) :=
          mem_makeRemList_pos deficit allTypes _ (List.getElem_mem hR)
        set τ := remList[i - H]'hR
        have hCntSpec := hAssignCnt τ
        dsimp only at hCntSpec
        cases hT : tailPermitted b τ.tCount τ.fCount with
        | true => rfl
        | false =>
            split_ifs at hCntSpec with hlt
            · have hEq := hCntSpec.2 hT
              have : deficit τ = 0 := by simp only [deficit, headCnt]; omega
              omega
            · have hGe := hCntSpec hT
              have hLe := Nat.le_of_lt_succ (q τ).2
              have : deficit τ = 0 := by simp only [deficit, headCnt]; omega
              omega
      · exact hSatTail
  -- For each anonymous unit `i`, pick `k i ≤ i + 1` true markers realizing `(target i).tCount/fCount`
  let kTrue (i : Nat) : Nat :=
    if hiP : i ∉ pinned then
      Classical.choose ((pairFitsCap_iff b (i + 1) _ _).mp (hTargetFits i hiP))
    else 0
  let W : PhiFrame.World := fun s =>
    match s with
    | .rAB i   => (target i).rAB
    | .rBA i   => (target i).rBA
    | .rHO i   => (target i).rHO
    | .mHO i j => decide (j.1 < kTrue i)
  have hWorldType : ∀ i, i ∉ pinned → unitTypeOfWorld b W i = target i := by
    intro i hiP
    have hSpec := Classical.choose_spec ((pairFitsCap_iff b (i + 1) _ _).mp (hTargetFits i hiP))
    have hkEq : kTrue i = Classical.choose ((pairFitsCap_iff b (i + 1) _ _).mp (hTargetFits i hiP)) :=
      dif_pos hiP
    have hCntM : markerTrueCount W i = kTrue i := by
      unfold markerTrueCount
      have hkLe : kTrue i ≤ i + 1 := by rw [hkEq]; exact hSpec.1
      have hEqFin : (Finset.univ.filter fun j : Fin (i + 1) => decide (j.1 < kTrue i) = true) =
          (Finset.range (kTrue i)).attach.image fun x =>
            ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hkLe⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_image, Finset.mem_attach, Subtype.exists]
        constructor
        · intro hj; exact ⟨j.1, Finset.mem_range.mpr hj, Fin.ext rfl⟩
        · rintro ⟨m, hm, hEq⟩; rw [← hEq]; exact Finset.mem_range.mp hm
      change (Finset.univ.filter fun j : Fin (i + 1) => decide (j.1 < kTrue i) = true).card = kTrue i
      rw [hEqFin, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa [Fin.ext_iff] using h)),
          Finset.card_attach, Finset.card_range]
    unfold unitTypeOfWorld
    cases ht : target i
    simp only [W, hCntM, hkEq]
    rcases hSpec with ⟨_, h1, h2⟩
    rw [ht] at h1 h2
    simp [h1, h2]
  -- Verify WorldHasAnonQuotas b pinned q W
  refine ⟨W, fun τ => ?_⟩
  dsimp only
  -- Helper: count of indices `k < remList.length` with `remList[k] = τ` equals `deficit τ`
  let remIdxs : Finset Nat := (Finset.range remList.length).filter fun k =>
    if hk : k < remList.length then remList[k]'hk = τ else false
  have hRemCard : remIdxs.card = deficit τ := by
    have hCountList : ∀ (L : List (AnonUnitType b)),
        ((Finset.range L.length).filter fun k =>
          if hk : k < L.length then L[k]'hk = τ else false).card = L.count τ := by
      intro L
      induction L using List.reverseRecOn with
      | nil => simp
      | append_singleton l a ih =>
          rw [List.length_append, List.length_singleton, Finset.range_succ, Finset.filter_insert,
              List.count_append, List.count_singleton]
          have hFilterPre : ((Finset.range l.length).filter fun k =>
              if hk : k < l.length + 1 then (l ++ [a])[k]'hk = τ else false) =
              (Finset.range l.length).filter fun k =>
                if hk : k < l.length then l[k]'hk = τ else false := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨hk, h⟩
              refine ⟨hk, ?_⟩
              rw [dif_pos (by omega), List.getElem_append_left hk] at h
              rwa [dif_pos hk]
            · rintro ⟨hk, h⟩
              refine ⟨hk, ?_⟩
              rw [dif_pos hk] at h
              rw [dif_pos (by omega), List.getElem_append_left hk]
              exact h
          have hNotMem : l.length ∉ (Finset.range l.length).filter fun k =>
              if hk : k < l.length + 1 then (l ++ [a])[k]'hk = τ else false := by
            intro h; have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega
          have hLast : (if hk : l.length < l.length + 1 then (l ++ [a])[l.length]'hk = τ else false)
              ↔ a = τ := by
            rw [dif_pos (Nat.lt_succ_self _), List.getElem_append_right (le_refl _)]
            simp
          by_cases ha : a = τ
          · have hCond : (if hk : l.length < l.length + 1 then (l ++ [a])[l.length]'hk = τ else false) :=
              hLast.mpr ha
            rw [if_pos hCond, Finset.card_insert_of_notMem hNotMem, hFilterPre, ih, ha]
            simp
          · have hCond : ¬(if hk : l.length < l.length + 1 then (l ++ [a])[l.length]'hk = τ else false) :=
              fun h => ha (hLast.mp h)
            rw [if_neg hCond, hFilterPre, ih]
            have hne : (a == τ) = false := beq_false_of_ne ha
            simp [hne]
    rw [hCountList remList]
    have hNodup : allTypes.Nodup := Finset.nodup_toList _
    rw [count_makeRemList deficit allTypes hNodup τ]
    simp [allTypes]
  let headIdxs : Finset Nat := (headAnon b pinned).filter fun i => target i = τ
  have hHeadCard : headIdxs.card = headCnt τ := by
    let e : { i : headAnon b pinned // assign i = τ } ≃ { i : Nat // i ∈ headIdxs } :=
      { toFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, by simp [target, x.1.2, x.2]⟩⟩
        invFun := fun y =>
          let hH := (Finset.mem_filter.mp y.2).1
          ⟨⟨y.1, hH⟩, by
            have hT := (Finset.mem_filter.mp y.2).2
            simpa [target, hH] using hT⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := Fintype.card_congr e
    simpa [headCnt, Fintype.card_subtype] using h1.symm
  let tailRemIdxs : Finset Nat := remIdxs.image (H + ·)
  have hDisj : Disjoint headIdxs tailRemIdxs := by
    rw [Finset.disjoint_left]
    intro i hiH hiT
    have hLt : i < H := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hiH).1).1
    rcases Finset.mem_image.mp hiT with ⟨k, _, rfl⟩
    omega
  have hUnionCard : (headIdxs ∪ tailRemIdxs).card = headCnt τ + deficit τ := by
    rw [Finset.card_union_of_disjoint hDisj, hHeadCard,
        Finset.card_image_of_injective _ (fun x y h => by omega), hRemCard]
  have hUnionSub : ∀ i ∈ headIdxs ∪ tailRemIdxs, i ∉ pinned ∧ unitTypeOfWorld b W i = τ := by
    intro i hi
    rcases Finset.mem_union.mp hi with hiH | hiT
    · rcases Finset.mem_filter.mp hiH with ⟨hInH, hT⟩
      have hiP : i ∉ pinned := (Finset.mem_filter.mp hInH).2
      exact ⟨hiP, (hWorldType i hiP).trans hT⟩
    · rcases Finset.mem_image.mp hiT with ⟨k, hk, rfl⟩
      have hiP : H + k ∉ pinned := not_mem_pinned_of_ge_headBound b pinned (Nat.le_add_right _ _)
      have hNotH : H + k ∉ headAnon b pinned := by
        intro h; have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega
      rcases Finset.mem_filter.mp hk with ⟨hkR, hkEq⟩
      have hkLt : k < remList.length := Finset.mem_range.mp hkR
      rw [dif_pos hkLt] at hkEq
      refine ⟨hiP, (hWorldType (H + k) hiP).trans ?_⟩
      simp only [target, dif_neg hNotH, Nat.add_sub_cancel_left, dif_pos hkLt, hkEq]
  split_ifs with hlt
  · -- Case (q τ).1 < b: τ ≠ τ_sat, so exact set is headIdxs ∪ tailRemIdxs
    have hNeSat : τ ≠ τ_sat := fun hEq => by subst hEq; omega
    refine ⟨headIdxs ∪ tailRemIdxs, ?_, ?_⟩
    · ext i
      simp only [Finset.mem_coe, Set.mem_setOf_eq]
      constructor
      · exact hUnionSub i
      · rintro ⟨hiP, hiW⟩
        rw [hWorldType i hiP] at hiW
        by_cases hH : i ∈ headAnon b pinned
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hH, hiW⟩)
        · have hiGe : H ≤ i := by
            by_contra hltH
            exact hH (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge hltH), hiP⟩)
          simp only [target, dif_neg hH] at hiW
          split_ifs at hiW with hR
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i - H, ?_, by omega⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hR, by rw [dif_pos hR]; exact hiW⟩
          · exact absurd hiW.symm hNeSat
    · have hLe : headCnt τ ≤ (q τ).1 := by
        have hC := hAssignCnt τ; dsimp only at hC; rw [if_pos hlt] at hC; exact hC.1
      rw [hUnionCard]; simp only [deficit]; omega
  · -- Case (q τ).1 = b: headIdxs ∪ tailRemIdxs already has ≥ b elements
    have hqEq : (q τ).1 = b := by have := Nat.le_of_lt_succ (q τ).2; omega
    refine ⟨headIdxs ∪ tailRemIdxs, fun i hi => hUnionSub i hi, ?_⟩
    rw [hUnionCard]; simp only [deficit, hqEq]; omega

/-- Finite semantic representative `M_P` for a realizable `b`-profile:
    retains pinned units and gives `b` copies of each occurring anonymous unit type (C.5). -/
structure MPState (b : Nat) (pinned : Finset Nat) where
  tag : Sum { i // i ∈ pinned } (AnonUnitType b × Fin b)
  deriving DecidableEq

instance (b : Nat) (pinned : Finset Nat) : Fintype (MPState b pinned) :=
  Fintype.ofEquiv _
    { toFun := MPState.mk
      invFun := MPState.tag
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### 6.4 Exact Orbit Periodicity and Terminating Structural Compiler (Appendix C.6, C.8) -/

section OrbitCycle

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Iterate `F` starting from `cur` until a previously visited record repeats.
    Termination is proved structurally via `Fintype.card K - seen.card` (no fuel hacks). -/
def orbitCycleGo (F : K → K) (cur : K) (seen : Finset K) (acc : List K) : List K :=
  if h : cur ∈ seen then
    acc
  else
    orbitCycleGo F (F cur) (insert cur seen) (cur :: acc)
termination_by Fintype.card K - seen.card
decreasing_by
  have hlt : seen.card < (insert cur seen).card :=
    Finset.card_lt_card (Finset.ssubset_insert h)
  have hle : (insert cur seen).card ≤ Fintype.card K := Finset.card_le_univ _
  omega

/-- Finite list of all distinct records visited in the orbit `k₀, F(k₀), F²(k₀), …` (C.8). -/
def orbitCycle (F : K → K) (k₀ : K) : List K :=
  orbitCycleGo F k₀ ∅ []

private lemma orbit_periodic (F : K → K) (k₀ : K) {p n : Nat}
    (hp : p < n) (heq : F^[n] k₀ = F^[p] k₀) :
    ∀ m : Nat, ∃ i < n, F^[m] k₀ = F^[i] k₀ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_cases hm : m < n
      · exact ⟨m, hm, rfl⟩
      · have hge : n ≤ m := Nat.le_of_not_lt hm
        have hlt : m - n + p < m := by omega
        rcases ih (m - n + p) hlt with ⟨i, hi, hEqI⟩
        refine ⟨i, hi, ?_⟩
        calc F^[m] k₀
            = F^[m - n + n] k₀     := by congr 1; omega
          _ = F^[m - n] (F^[n] k₀) := Function.iterate_add_apply F (m - n) n k₀
          _ = F^[m - n] (F^[p] k₀) := by rw [heq]
          _ = F^[m - n + p] k₀     := (Function.iterate_add_apply F (m - n) p k₀).symm
          _ = F^[i] k₀             := hEqI

private lemma mem_orbitCycleGo_iff (F : K → K) (k₀ : K) :
    ∀ (rem : Nat) (cur : K) (seen : Finset K) (acc : List K) (n : Nat),
      Fintype.card K - seen.card = rem →
      cur = F^[n] k₀ →
      (∀ x, x ∈ seen ↔ x ∈ acc) →
      (∀ x, x ∈ seen ↔ ∃ i < n, F^[i] k₀ = x) →
      ∀ x, x ∈ orbitCycleGo F cur seen acc ↔ ∃ m : Nat, F^[m] k₀ = x := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
      intro cur seen acc n hrem hcur hSA hSeen x
      unfold orbitCycleGo
      split_ifs with hMem
      · rw [← hSA]
        rcases (hSeen cur).mp hMem with ⟨p, hp, hpeq⟩
        have hEqNP : F^[n] k₀ = F^[p] k₀ := hcur.symm.trans hpeq.symm
        constructor
        · intro hx
          rcases (hSeen x).mp hx with ⟨i, _, rfl⟩
          exact ⟨i, rfl⟩
        · rintro ⟨m, rfl⟩
          rcases orbit_periodic F k₀ hp hEqNP m with ⟨i, hi, hEqI⟩
          rw [hEqI]
          exact (hSeen _).mpr ⟨i, hi, rfl⟩
      · have hlt : seen.card < (insert cur seen).card :=
          Finset.card_lt_card (Finset.ssubset_insert hMem)
        have hle : (insert cur seen).card ≤ Fintype.card K := Finset.card_le_univ _
        have hremLt : Fintype.card K - (insert cur seen).card < rem := by omega
        refine ih _ hremLt (F cur) (insert cur seen) (cur :: acc) (n + 1) rfl ?_ ?_ ?_ x
        · rw [hcur, ← Function.iterate_succ_apply' F n k₀]
        · intro y; simp [hSA]
        · intro y
          simp only [Finset.mem_insert, hSeen]
          constructor
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact ⟨n, Nat.lt_succ_self n, hcur.symm⟩
            · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | rfl
            · exact Or.inr ⟨i, hlt', rfl⟩
            · exact Or.inl hcur.symm

/-- **C.8 Whole-Record Eventual Periodicity Theorem**:
    `k ∈ orbitCycle F k₀` iff `k = F^[m] k₀` for some `m : Nat`.
    Consequently, a countable joint negation over all `m ∈ ℕ` equals the finite joint negation
    over `orbitCycle F k₀`. -/
theorem mem_orbitCycle_iff (F : K → K) (k₀ k : K) :
    k ∈ orbitCycle F k₀ ↔ ∃ m : Nat, F^[m] k₀ = k :=
  mem_orbitCycleGo_iff F k₀ (Fintype.card K - (∅ : Finset K).card) k₀ ∅ [] 0 rfl rfl
    (fun _ => by simp) (fun _ => by simp) k

theorem orbit_jointNeg_eq_cycle (F : K → K) (k₀ : K) (P : K → Bool) :
    (orbitCycle F k₀).all P = true ↔ ∀ m : Nat, P (F^[m] k₀) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h m
    exact h (F^[m] k₀) ((mem_orbitCycle_iff F k₀ _).mpr ⟨m, rfl⟩)
  · intro h k hk
    rcases (mem_orbitCycle_iff F k₀ k).mp hk with ⟨m, rfl⟩
    exact h m

end OrbitCycle

/-! ### 6.5 Abstract Finite-Record Algebra, C.7 Preservation, and A11 Bridge -/

/-- Abstract finite-record algebra over a finite record carrier `K` (C.6–C.7),
    capturing the exact operations on atoms, finite `N`, abstractions, port-reindexed holes,
    and series (with written-descriptor observations computed separately from the semantic orbit). -/
structure RecordAlgebra where
  K           : Type
  [finK       : Fintype K]
  [decK       : DecidableEq K]
  atomRec     : Word → List Word → K
  jointNegRec : List K → K
  absNegRec   : Var → K → K
  portReindex : HoleMap → K → K
  /-- Combines written-descriptor data (from `b` and `c`) with the finite semantic orbit records. -/
  seriesRec   : Expr → Expr → List K → K

attribute [instance] RecordAlgebra.finK RecordAlgebra.decK

/-- **C.8 Structural Compiler `Compile(E, Γ)`**:
    terminates on every finite `Expr` by structural recursion on `E` and `orbitCycle` on `K`. -/
def compileExpr (A : RecordAlgebra) (Γ : HoleId → A.K) : Expr → A.K
  | .atom f args   => A.atomRec f args
  | .jointNeg es   => A.jointNegRec (compileList A Γ es)
  | .absNeg z body => A.absNegRec z (compileExpr A Γ body)
  | .hole x μ      => A.portReindex μ (Γ x)
  | .series b x c  =>
      let k₀ := compileExpr A Γ b
      let stepFn (k : A.K) : A.K := compileExpr A (Function.update Γ x k) c
      A.seriesRec b c (orbitCycle stepFn k₀)
where
  compileList (A : RecordAlgebra) (Γ : HoleId → A.K) : List Expr → List A.K
  | []      => []
  | e :: es => compileExpr A Γ e :: compileList A Γ es

/-- Abstract reference-semantics specification for the C.7 Preservation Theorem.
    Encapsulates `Safe`, `Obs`, and facts `(F1)`, `(F2)`, `(F3)` from Appendix C.7. -/
structure PreservationSpec (A : RecordAlgebra) where
  /-- Predicate `Correct k T`: record `k` agrees with `Obs(T)` on every safe index of `T`. -/
  Correct        : A.K → Expr → Prop
  /-- Syntactic promise that `T` is map-admissible. -/
  MapAdmissible  : Expr → Prop
  /-- Simultaneous hole substitution `E[σ]` (normalized composite). -/
  substEnv       : (HoleId → Expr) → Expr → Expr
  /-- F1 + Case 1 (Atom): atomic records match reference observations. -/
  ok_atom        : ∀ σ f args, MapAdmissible (substEnv σ (.atom f args)) →
                     Correct (A.atomRec f args) (substEnv σ (.atom f args))
  /-- F1 + F2 + Case 2 (Mapped hole): port reindexing preserves safe observations. -/
  ok_hole        : ∀ σ x μ k, MapAdmissible (substEnv σ (.hole x μ)) →
                     Correct k (σ x) →
                     Correct (A.portReindex μ k) (substEnv σ (.hole x μ))
  /-- F1 + Case 3 (Finite N): finite joint negation preserves correctness. -/
  ok_jointNeg    : ∀ σ es ks, MapAdmissible (substEnv σ (.jointNeg es)) →
                     es.length = ks.length →
                     (∀ i : Fin es.length,
                       Correct (ks[i.1]'(by omega)) (substEnv σ es[i])) →
                     Correct (A.jointNegRec ks) (substEnv σ (.jointNeg es))
  /-- F1 + Case 3 subexpression admissibility. -/
  adm_jointNeg   : ∀ σ es, MapAdmissible (substEnv σ (.jointNeg es)) →
                     ∀ e ∈ es, MapAdmissible (substEnv σ e)
  /-- F1 + F3 + Case 4 (Abstraction N over z.B, including newly vacuous binders). -/
  ok_absNeg      : ∀ σ z body k, MapAdmissible (substEnv σ (.absNeg z body)) →
                     Correct k (substEnv σ body) →
                     Correct (A.absNegRec z k) (substEnv σ (.absNeg z body))
  adm_absNeg     : ∀ σ z body, MapAdmissible (substEnv σ (.absNeg z body)) →
                     MapAdmissible (substEnv σ body)
  /-- Series term sequence `T_m` under filler environment `σ`. -/
  serTermEnv     : (HoleId → Expr) → Expr → HoleId → Expr → Nat → Expr
  serTerm_zero   : ∀ σ b x c, serTermEnv σ b x c 0 = substEnv σ b
  serTerm_succ   : ∀ σ b x c m,
                     serTermEnv σ b x c (m + 1) =
                       substEnv (Function.update σ x (serTermEnv σ b x c m)) c
  /-- Map-admissibility of a series guarantees every operational term `T_m` is map-admissible. -/
  adm_serTerm    : ∀ σ b x c, MapAdmissible (substEnv σ (.series b x c)) →
                     ∀ m, MapAdmissible (serTermEnv σ b x c m)
  /-- Case 5 (Series): if every term `T_m` has a correct record inside `orb`,
      and every record in `orb` is correct for some `T_m`, then `seriesRec` is correct. -/
  ok_series      : ∀ σ b x c (orb : List A.K),
                     MapAdmissible (substEnv σ (.series b x c)) →
                     (∀ m, ∃ k ∈ orb, Correct k (serTermEnv σ b x c m)) →
                     (∀ k ∈ orb, ∃ m, Correct k (serTermEnv σ b x c m)) →
                     Correct (A.seriesRec b c orb) (substEnv σ (.series b x c))

/-- **Appendix C.7 Preservation Theorem**:
    For every written `G*` expression `E`, if every hole record `Γ x` is correct for filler `σ x`
    and the normalized composite `E[σ]` is map-admissible, then `compileExpr A Γ E` is correct
    for `E[σ]`. Proved by structural induction on `E`, inner `ℕ`-induction on series terms `T_m`,
    and `mem_orbitCycle_iff` for finite cycle truncation. -/
theorem compileExpr_preserves (A : RecordAlgebra) (S : PreservationSpec A) :
    ∀ (E : Expr) (Γ : HoleId → A.K) (σ : HoleId → Expr),
      S.MapAdmissible (S.substEnv σ E) →
      (∀ x ∈ E.freeHoles, S.Correct (Γ x) (σ x)) →
      S.Correct (compileExpr A Γ E) (S.substEnv σ E)
  | .atom f args, _, σ, hAdm, _ =>
      S.ok_atom σ f args hAdm
  | .hole x μ, Γ, σ, hAdm, hEnv =>
      S.ok_hole σ x μ (Γ x) hAdm (hEnv x (by simp [Expr.freeHoles]))
  | .jointNeg es, Γ, σ, hAdm, hEnv => by
      simp only [compileExpr]
      have hLen : ∀ l : List Expr, l.length = (compileExpr.compileList A Γ l).length := by
        intro l; induction l with
        | nil => rfl
        | cons _ tl ih => simp [compileExpr.compileList, ih]
      refine S.ok_jointNeg σ es (compileExpr.compileList A Γ es) hAdm (hLen es) ?_
      intro ⟨i, hi⟩
      have hMem : es[i] ∈ es := List.getElem_mem hi
      have hGet : (compileExpr.compileList A Γ es)[i]'(by rw [← hLen es]; exact hi) =
          compileExpr A Γ es[i] := by
        clear hAdm hEnv hMem
        induction es generalizing i with
        | nil => cases hi
        | cons a tl ihtl =>
            cases i with
            | zero => rfl
            | succ j => exact ihtl j (Nat.lt_of_succ_lt_succ hi)
      rw [hGet]
      have hFreeSub : es[i].freeHoles ⊆ (Expr.jointNeg es).freeHoles := by
        clear hAdm hEnv hGet
        induction es generalizing i with
        | nil => cases hi
        | cons a tl ihtl =>
            cases i with
            | zero => exact Finset.subset_union_left
            | succ j =>
                exact (ihtl j (Nat.lt_of_succ_lt_succ hi)).trans Finset.subset_union_right
      exact compileExpr_preserves A S es[i] Γ σ
        (S.adm_jointNeg σ es hAdm es[i] hMem)
        (fun x hx => hEnv x (hFreeSub hx))
  | .absNeg z body, Γ, σ, hAdm, hEnv => by
      simp only [compileExpr]
      exact S.ok_absNeg σ z body (compileExpr A Γ body) hAdm
        (compileExpr_preserves A S body Γ σ (S.adm_absNeg σ z body hAdm) hEnv)
  | .series b x c, Γ, σ, hAdm, hEnv => by
      simp only [compileExpr]
      let k₀ : A.K := compileExpr A Γ b
      let stepFn : A.K → A.K := fun k => compileExpr A (Function.update Γ x k) c
      -- Inner ℕ-induction: every `stepFn^[m] k₀` is correct for `T_m` before truncation (C.7–C.8)
      have hStepOk : ∀ m : Nat, S.Correct (stepFn^[m] k₀) (S.serTermEnv σ b x c m) := by
        intro m
        induction m with
        | zero =>
            rw [Function.iterate_zero_apply, S.serTerm_zero]
            exact compileExpr_preserves A S b Γ σ
              (by rw [← S.serTerm_zero σ b x c]; exact S.adm_serTerm σ b x c hAdm 0)
              (fun y hy => hEnv y (by simp [Expr.freeHoles, hy]))
        | succ m ih =>
            rw [Function.iterate_succ_apply', S.serTerm_succ]
            refine compileExpr_preserves A S c
              (Function.update Γ x (stepFn^[m] k₀))
              (Function.update σ x (S.serTermEnv σ b x c m))
              (by rw [← S.serTerm_succ σ b x c m]; exact S.adm_serTerm σ b x c hAdm (m + 1)) ?_
            intro y hy
            by_cases hyx : y = x
            · subst hyx; simp [ih]
            · simp only [Function.update_of_ne hyx]
              exact hEnv y (by simp [Expr.freeHoles, hy, hyx])
      refine S.ok_series σ b x c (orbitCycle stepFn k₀) hAdm ?_ ?_
      · intro m
        exact ⟨stepFn^[m] k₀, (mem_orbitCycle_iff stepFn k₀ _).mpr ⟨m, rfl⟩, hStepOk m⟩
      · intro k hk
        rcases (mem_orbitCycle_iff stepFn k₀ k).mp hk with ⟨m, rfl⟩
        exact ⟨m, hStepOk m⟩

/-- **A11 Formal `Partrec` Bridge**:
    Any `Computable` tautology decider `D : DefData × Sign → Bool` over `Primcodable` inputs
    immediately yields a `Partrec` witness satisfying axiom `A11` on promised inputs. -/
theorem A11_of_computable_decider
    {F : Frame} {Λ : Set F.World} (L : LangInterface F Λ)
    (D : L.DefData × L.Sign → Bool)
    (hComp : letI := L.encDef; letI := L.encSign; Computable D)
    (hSpec : ∀ Δ e, L.Admitted Δ e → L.HasSense Δ e →
      (D (Δ, e) = true ↔ ∀ χ ∈ Λ, L.eval Δ e χ = true)) :
    letI := L.encSign
    letI := L.encDef
    ∃ f : L.DefData × L.Sign →. Bool,
      Partrec f ∧
      ∀ Δ e, L.Admitted Δ e → L.HasSense Δ e →
        ∃ b, b ∈ f (Δ, e) ∧ (b = true ↔ ∀ χ ∈ Λ, L.eval Δ e χ = true) := by
  letI := L.encSign
  letI := L.encDef
  refine ⟨fun p => Part.some (D p), hComp.partrec, fun Δ e hAdm hSen => ?_⟩
  exact ⟨D (Δ, e), Part.mem_some _, hSpec Δ e hAdm hSen⟩

end Compiler
end TLP



/-! ============================================================================
    SECTION 7: INDEPENDENCE COUNTERMODELS (APPENDIX B, `TLP.Independence`)
    ============================================================================ -/

namespace TLP
namespace Independence

open Syntax Semantics ModelPhi ActualWorld Compiler

/-! ### 7.1 B.1 Transfer Lemma (Axioms Independent of χ*) -/

/-- Axioms of `IsTLPModel` that do not mention `actual` (`χ*`):
    A4, A6a, A6s, A7, A8, A11, A13, A14, A17, A19 (Appendix B.1). -/
structure IsActualFreeModel (S : TLPStructure) : Prop where
  A4  : S.Λ = Set.univ
  A6a : ∃ emb : Frame.Emb S.M S.F,
          ∀ (χ : S.Λ) (m : S.M.State), S.μ χ m = χ.1 (emb.mapState m)
  A6s : ∀ emb : Frame.Emb S.M S.F,
          (∀ (χ : S.Λ) (m : S.M.State), S.μ χ m = χ.1 (emb.mapState m)) →
          ∀ P ∈ S.Π, ∀ D' : Finset S.M.State,
            D'.Nonempty → (hSub : D' ⊆ P.D) →
            open Classical in
            D'.attach.image (fun d => P.r ⟨d.1, hSub d.2⟩) ≠ D'.image emb.mapState
  A7  : ∀ s : S.F.FinSituation, ∃ P ∈ S.Π, ∃ χ : S.Λ, P.hasSenseAt (S.μ χ) s
  A8  : S.lang.wellFoundedDefs
  A11 : letI := S.lang.encSign
        letI := S.lang.encDef
        ∃ f : S.lang.DefData × S.lang.Sign →. Bool,
          Partrec f ∧
          ∀ Δ e, S.lang.Admitted Δ e → S.lang.HasSense Δ e →
            ∃ b, b ∈ f (Δ, e) ∧
              (b = true ↔ ∀ χ ∈ S.Λ, S.lang.eval Δ e χ = true)
  A11_finTokenSlots : ∀ P ∈ S.Π, ∀ d ∈ P.D, Finite (S.M.Slot (S.M.formOf d))
  A13 : ∀ o : S.F.Obj, ∃ a : S.F.State, ∃ o' : S.F.Obj,
          o' ≠ o ∧ o ∈ S.F.objsOf a ∧ o' ∈ S.F.objsOf a
  A14 : ∀ a : S.F.State, ∃ o₁ o₂ : S.F.Obj,
          o₁ ≠ o₂ ∧ o₁ ∈ S.F.objsOf a ∧ o₂ ∈ S.F.objsOf a
  A17 : ∀ χ₁ ∈ S.Λ, ∀ χ₂ ∈ S.Λ,
          (∀ Δ e, S.lang.NameFree e → S.lang.HasSense Δ e →
            S.lang.eval Δ e χ₁ = S.lang.eval Δ e χ₂) →
          Frame.WorldIso χ₁ χ₂
  A19 : ∃ χ ∈ S.Λ, ∃ o₁ o₂ : S.F.Obj, o₁ ≠ o₂ ∧
          ∀ Ψ, S.lang.NameFreeUnary Ψ →
            S.lang.senseUnary Ψ o₁ = S.lang.senseUnary Ψ o₂ ∧
            S.lang.evalUnary Ψ o₁ χ = S.lang.evalUnary Ψ o₂ χ

/-- **B.1 Transfer**: Changing only the actual world `χ*` preserves all 10 actual-free axioms. -/
theorem transfer_actualFree (S : TLPStructure) (h : IsActualFreeModel S)
    (newActual : Option { χ // χ ∈ S.Λ }) :
    IsActualFreeModel { S with actual := newActual } := h

/-- Helper: extract the 10 actual-free axioms from any full TLP model. -/
def IsTLPModel.toActualFree {S : TLPStructure} (h : IsTLPModel S) : IsActualFreeModel S where
  A4                := h.A4
  A6a               := h.A6a
  A6s               := h.A6s
  A7                := h.A7
  A8                := h.A8
  A11               := h.A11
  A11_finTokenSlots := h.A11_finTokenSlots
  A13               := h.A13
  A14               := h.A14
  A17               := h.A17
  A19               := h.A19

/-! ### 7.2 B.2 Unit Frames (General Template for Lemma G) -/

/-- Specification of a unit frame (Appendix B.2): finitely many hubs and hub forms,
    plus identical units `i : Nat` carrying a leaf `o i`, template forms, and `i + 1` markers
    from a fixed marker source hub. -/
structure UnitFrameSpec where
  HubObj        : Type
  [finHubObj    : Fintype HubObj]
  [decHubObj    : DecidableEq HubObj]
  HubForm       : Type
  [finHubForm   : Fintype HubForm]
  [decHubForm   : DecidableEq HubForm]
  hubArity      : HubForm → Nat
  hubStates     : (f : HubForm) → Finset (Fin (hubArity f) → HubObj)
  markerSource  : HubObj
  TplForm       : Type
  [finTplForm   : Fintype TplForm]
  [decTplForm   : DecidableEq TplForm]
  tplArity      : TplForm → Nat
  /-- Each template state fills its slots with either a hub object (`inl`) or the unit's leaf (`inr ()`). -/
  tplStates     : (f : TplForm) → Finset (Fin (tplArity f) → HubObj ⊕ Unit)

attribute [instance] UnitFrameSpec.finHubObj UnitFrameSpec.decHubObj
  UnitFrameSpec.finHubForm UnitFrameSpec.decHubForm
  UnitFrameSpec.finTplForm UnitFrameSpec.decTplForm

/-- Realize a `UnitFrameSpec` as a `Frame`. -/
def UnitFrameSpec.toFrame (U : UnitFrameSpec) : Frame.{0} where
  Obj    := U.HubObj ⊕ Nat
  Form   := U.HubForm ⊕ (Nat × U.TplForm) ⊕ ((i : Nat) × Fin (i + 1))
  Slot
    | .inl f            => Fin (U.hubArity f)
    | .inr (.inl (_, t)) => Fin (U.tplArity t)
    | .inr (.inr _)     => Fin 2
  State  :=
    ((f : U.HubForm) × { s // s ∈ U.hubStates f }) ⊕
    ((i : Nat) × (t : U.TplForm) × { s // s ∈ U.tplStates t }) ⊕
    ((i : Nat) × Fin (i + 1))
  formOf
    | .inl ⟨f, _⟩       => .inl f
    | .inr (.inl ⟨i, t, _⟩) => .inr (.inl (i, t))
    | .inr (.inr ⟨i, j⟩) => .inr (.inr ⟨i, j⟩)
  κ
    | .inl ⟨_, s⟩, p => some (.inl (s.1 p))
    | .inr (.inl ⟨i, _, s⟩), p =>
        match s.1 p with
        | .inl h  => some (.inl h)
        | .inr () => some (.inr i)
    | .inr (.inr ⟨_, _⟩), ⟨0, _⟩ => some (.inl U.markerSource)
    | .inr (.inr ⟨i, _⟩), ⟨1, _⟩ => some (.inr i)

/-! ### 7.3 B.4–B.9: Countermodels for A4, A5, A6a, A6s, A7, A8 -/

/-! #### B.4: Countermodel for A4 (`Λ_1 ⊊ {0,1}^𝔸`) -/

def LambdaB4 : Set PhiFrame.World :=
  { W | ¬(W (.rAB 0) = true ∧ W (.rBA 0) = true) }

theorem B4_A4_fails : LambdaB4 ≠ Set.univ := by
  intro hEq
  have hMem : (fun _ : PhiState => true) ∈ LambdaB4 := by rw [hEq]; trivial
  exact hMem ⟨rfl, rfl⟩

/-! #### B.5: Countermodel for A5 (No actual world; A16 & A18 vacuous; rest by B.1) -/

theorem B5_A5_fails (S : TLPStructure) (h : IsActualFreeModel S) :
    let S_B5 : TLPStructure := { S with actual := none }
    ¬ S_B5.actual.isSome ∧
    IsActualFreeModel S_B5 ∧
    (∀ χstar, S_B5.actual = some χstar → False) := by
  refine ⟨by decide, transfer_actualFree S h none, fun _ hEq => by cases hEq⟩

/-! #### B.6: Countermodel for A6a (Disjoint external medium `F'` outside `𝔸`) -/

/-- Ambient disjoint union separating frame states (`inl`) from external medium states (`inr`). -/
def B6_mediumStates : Set (PhiState ⊕ PhiState) := Set.range Sum.inr
def B6_worldStates  : Set (PhiState ⊕ PhiState) := Set.range Sum.inl

theorem B6_A6a_fails : Disjoint B6_mediumStates B6_worldStates := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, rfl⟩ ⟨_, h⟩
  cases h

/-- Valuation of the external medium copy `μ(χ)(s') = χ(s)` (Appendix B.6). -/
def B6_val (χ : PhiFrame.World) : PhiFrame.World := χ

/-! #### B.7: Countermodel for A6s (Unrestricted Π admits a self-depicting picture) -/

/-- Identity picture on `{rAB 0}` whose projection satisfies `r(D) = D` (Appendix B.7). -/
def selfDepictingPic : Picture PhiFrame PhiFrame where
  D        := {.rAB 0}
  nonempty := Finset.singleton_nonempty (.rAB 0)
  ρ        := Subtype.val
  ρ_inj    := Subtype.val_injective
  τForm    := ⟨Subtype.val, Subtype.val_injective⟩
  τSlot    := fun _ => Equiv.refl (Fin 2)
  r        := Subtype.val
  r_compat := fun d => by
    refine ⟨rfl, fun p => ?_⟩
    dsimp [Frame.projSlotMap]
    cases h : PhiFrame.κ d.1 p <;> rfl
  r_unique := fun d a ha => by
    apply PhiFrame_D2
    refine sameSlotMap_of_hasSlotMap ha ?_
    refine ⟨rfl, fun p => ?_⟩
    dsimp [Frame.projSlotMap]
    cases h : PhiFrame.κ d.1 p <;> rfl

theorem B7_A6s_fails :
    ∃ D' : Finset PhiState, D'.Nonempty ∧ (hSub : D' ⊆ selfDepictingPic.D) ∧
      open Classical in
      D'.attach.image (fun d => selfDepictingPic.r ⟨d.1, hSub d.2⟩) = D' := by
  refine ⟨{.rAB 0}, Finset.singleton_nonempty _, Subset.rfl, ?_⟩
  ext x; simp [selfDepictingPic]

/-! #### B.8: Countermodel for A7 (`Φ + Q(h, h', z), Q2(h', h, z2)`) -/

/-- Frame `Φ_Q` adding hubs `z, z2` and two ternary states `Q(h, h', z)`, `Q2(h', h, z2)` (B.8). -/
def PhiQFrame : Frame.{0} where
  Obj    := PhiObj ⊕ Bool
  Form   := PhiForm ⊕ Bool
  Slot
    | .inl _ => Fin 2
    | .inr _ => Fin 3
  State  := PhiState ⊕ Bool
  formOf
    | .inl s => .inl s.formOf
    | .inr b => .inr b
  κ
    | .inl s, p        => (s.κ p).map Sum.inl
    | .inr false, ⟨0, _⟩ => some (.inl .h)
    | .inr false, ⟨1, _⟩ => some (.inl .h')
    | .inr false, ⟨2, _⟩ => some (.inr false)
    | .inr true,  ⟨0, _⟩ => some (.inl .h')
    | .inr true,  ⟨1, _⟩ => some (.inl .h)
    | .inr true,  ⟨2, _⟩ => some (.inr true)

/-- **B.8 A7 Failure**: No picture in `PhiQFrame` satisfying hereditary `A6s` can depict
    the two-state situation `{ Q ↦ true, Q2 ↦ true }`. -/
theorem B8_A7_fails :
    let sQ : PhiQFrame.FinSituation :=
      ⟨{.inr false, .inr true}, ⟨.inr false, by simp⟩, fun _ => true⟩
    ∀ (P : Picture PhiQFrame PhiQFrame) (χ : PhiQFrame.World),
      P.hasSenseAt χ sQ →
      ∃ D' : Finset PhiQFrame.State, D'.Nonempty ∧ (hSub : D' ⊆ P.D) ∧
        open Classical in
        D'.attach.image (fun d => P.r ⟨d.1, hSub d.2⟩) = D' := by
  classical
  intro sQ P χ ⟨hDom, _⟩
  -- Every token state in P.D must have 3 slots (since P.r preserves multiplicity into {inr false, inr true})
  have hSubTern : P.D ⊆ ({.inr false, .inr true} : Finset PhiQFrame.State) := by
    intro d hd
    have hrdMem : P.r ⟨d, hd⟩ ∈ ({.inr false, .inr true} : Finset PhiQFrame.State) := by
      change P.r ⟨d, hd⟩ ∈ sQ.dom
      rw [hDom]
      exact Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩
    rcases P.sameMultiplicity ⟨d, hd⟩ with ⟨eS, _, _⟩
    cases d with
    | inr b => cases b <;> simp
    | inl st =>
        -- Slot(formOf (inl st)) = Fin 2, while Slot(formOf (P.r ⟨inl st, hd⟩)) = Fin 3
        have hCard : Fintype.card (PhiQFrame.Slot (PhiQFrame.formOf (.inl st))) =
            Fintype.card (PhiQFrame.Slot (PhiQFrame.formOf (P.r ⟨.inl st, hd⟩))) := by
          have hIsTern : ∃ b : Bool, P.r ⟨.inl st, hd⟩ = .inr b := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hrdMem
            rcases hrdMem with h1 | h2
            · exact ⟨false, h1⟩
            · exact ⟨true, h2⟩
          rcases hIsTern with ⟨b, hb⟩
          rw [hb] at eS ⊢
          exact Fintype.card_congr eS
        have hIsTern : ∃ b : Bool, P.r ⟨.inl st, hd⟩ = .inr b := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hrdMem
          rcases hrdMem with h1 | h2
          · exact ⟨false, h1⟩
          · exact ⟨true, h2⟩
        rcases hIsTern with ⟨b, hb⟩
        rw [hb] at eS
        have h23 : Fintype.card (Fin 2) = Fintype.card (Fin 3) := Fintype.card_congr eS
        simp at h23
  -- Compare cardinalities: 2 = |sQ.dom| = |P.r(P.D)| ≤ |P.D| ≤ |{inr false, inr true}| = 2
  have hCardLe : ({.inr false, .inr true} : Finset PhiQFrame.State).card ≤ P.D.card := by
    calc ({.inr false, .inr true} : Finset PhiQFrame.State).card
        = (P.D.attach.image P.r).card := congrArg Finset.card hDom
      _ ≤ P.D.attach.card             := Finset.card_image_le
      _ = P.D.card                    := Finset.card_attach
  have hEqD : P.D = {.inr false, .inr true} :=
    Finset.eq_of_subset_of_card_le hSubTern hCardLe
  refine ⟨P.D, P.nonempty, Subset.rfl, ?_⟩
  exact hDom.symm.trans hEqD.symm

/-! #### B.9: Countermodel for A8 (Circular definition `d := ¬d`) -/

def circularDefEntries : List (Nat × DefExpr) :=
  [(0, .jNeg [.defSym 0])]

theorem B9_A8_fails :
    ¬ ∃ rank : Nat → Nat,
      ∀ id rhs, (id, rhs) ∈ circularDefEntries →
        ∀ id', id' ∈ DefTable.defSyms rhs → rank id' < rank id := by
  rintro ⟨rank, hwf⟩
  have hMem : (0, DefExpr.jNeg [.defSym 0]) ∈ circularDefEntries := by simp [circularDefEntries]
  have hSym : 0 ∈ DefTable.defSyms (.jNeg [.defSym 0]) := by
    simp [DefTable.defSyms, DefTable.defSyms.defSymsList]
  exact Nat.lt_irrefl (rank 0) (hwf 0 _ hMem 0 hSym)

/-! ### 7.4 B.10: Countermodel for A11 (`Φ ⊔ P_L` for infinite non-recursive `L ⊆ ℕ≥2`) -/

/-- Proof via `Nat.Partrec.Code` countability + Cantor diagonalization that there exists an
    infinite set `L ⊆ { n | 2 ≤ n }` with no `Partrec` characteristic decider. -/
theorem exists_infinite_nonrecursive_ge_two :
    ∃ L : Set Nat, L.Infinite ∧ (∀ n ∈ L, 2 ≤ n) ∧
      ¬ ∃ f : Nat →. Bool, Partrec f ∧
          ∀ n : Nat, ∃ b, b ∈ f n ∧ (b = true ↔ n ∈ L) := by
  classical
  -- Every Partrec decider f : Nat →. Bool is realized by some Nat.Partrec.Code
  have hDecCode : ∀ (L : Set Nat),
      (∃ f : Nat →. Bool, Partrec f ∧ ∀ n, ∃ b, b ∈ f n ∧ (b = true ↔ n ∈ L)) →
      ∃ c : Nat.Partrec.Code, ∀ n, (1 ∈ c.eval n ↔ n ∈ L) := by
    rintro L ⟨f, hf, hSpec⟩
    let b2n : Bool → Nat := fun b => if b then 1 else 0
    have hCompB2N : Computable b2n :=
      Computable.cond Computable.id (Computable.const 1) (Computable.const 0)
    have hNatRec : Nat.Partrec (fun n => (f n).map b2n) :=
      Partrec.nat_iff.mp (hCompB2N.partrec.comp hf)
    rcases Nat.Partrec.Code.exists_code.mp hNatRec with ⟨c, hc⟩
    refine ⟨c, fun n => ?_⟩
    rw [hc]
    rcases hSpec n with ⟨b, hbMem, hbIff⟩
    constructor
    · intro h1
      rcases Part.mem_map_iff.mp h1 with ⟨b', hb'Mem, hb'Eq⟩
      have hbb' : b' = b := Part.mem_unique hb'Mem hbMem
      subst hbb'
      cases b
      · simp [b2n] at hb'Eq
      · exact hbIff.mp rfl
    · intro hn
      have hbTrue : b = true := hbIff.mpr hn
      subst hbTrue
      exact Part.mem_map_iff.mpr ⟨true, hbMem, rfl⟩
  -- Enumerate all Nat.Partrec.Code via Countable (Encodable → Countable)
  rcases exists_surjective_nat Nat.Partrec.Code with ⟨enumC, hEnumC⟩
  -- Diagonalize on odd indices 2k + 3 while forcing all even indices 2k + 2 into L
  let L : Set Nat :=
    { n | (∃ k : Nat, n = 2 * k + 2) ∨
          (∃ k : Nat, n = 2 * k + 3 ∧ 1 ∉ (enumC k).eval (2 * k + 3)) }
  refine ⟨L, ?_, ?_, ?_⟩
  · -- Infinite: contains 2k + 2 for every k
    refine Set.infinite_of_injective_forall_mem (f := fun k : Nat => 2 * k + 2)
      (fun _ _ h => by omega) (fun k => Or.inl ⟨k, rfl⟩)
  · -- Every element is ≥ 2
    rintro n (⟨k, rfl⟩ | ⟨k, rfl, _⟩) <;> omega
  · -- Non-recursive: any decider's code `enumC k` contradicts itself at `2k + 3`
    intro hDec
    rcases hDecCode L hDec with ⟨c, hc⟩
    rcases hEnumC c with ⟨k, rfl⟩
    have hAt := hc (2 * k + 3)
    have hMemL : 2 * k + 3 ∈ L ↔ 1 ∉ (enumC k).eval (2 * k + 3) := by
      simp only [L, Set.mem_setOf_eq]
      constructor
      · rintro (⟨m, hm⟩ | ⟨m, hm, hNot⟩)
        · omega
        · have : m = k := by omega
          subst this; exact hNot
      · intro hNot
        exact Or.inr ⟨k, rfl, hNot⟩
    rw [hMemL] at hAt
    tauto

/-- Frame `Φ ⊔ P_L` adding directed `Q`-paths of length `n` for each `n ∈ L` (Appendix B.10). -/
def PhiPLFrame (L : Set Nat) : Frame.{0} where
  Obj    := PhiObj ⊕ ((n : { n // n ∈ L }) × Fin (n.1 + 1))
  Form   := PhiForm ⊕ Unit
  Slot   := fun _ => Fin 2
  State  := PhiState ⊕ ((n : { n // n ∈ L }) × Fin n.1)
  formOf
    | .inl s => .inl s.formOf
    | .inr _ => .inr ()
  κ
    | .inl s, p               => (s.κ p).map Sum.inl
    | .inr ⟨n, k⟩, ⟨0, _⟩     => some (.inr ⟨n, k.castSucc⟩)
    | .inr ⟨n, k⟩, ⟨1, _⟩     => some (.inr ⟨n, k.succ⟩)

/-- **B.10 A11 Failure**: On `Φ ⊔ P_L` for a non-recursive set `L ⊆ ℕ≥2`, any computable
    family of sentences `S_n` that is a tautology iff `n ∈ L` rules out any `Partrec` decider. -/
theorem B10_A11_fails :
    ∃ L : Set Nat, L.Infinite ∧ (∀ n ∈ L, 2 ≤ n) ∧
      ∀ {Sign DefData : Type} [Primcodable Sign] [Primcodable DefData]
        (Δ₀ : DefData) (S : Nat → Sign) (_hCompS : Computable S)
        (evalTaut : DefData → Sign → Prop)
        (_hEquiv : ∀ n : Nat, evalTaut Δ₀ (S n) ↔ n ∈ L),
        ¬ ∃ f : DefData × Sign →. Bool,
            Partrec f ∧
            ∀ n : Nat, ∃ b, b ∈ f (Δ₀, S n) ∧ (b = true ↔ evalTaut Δ₀ (S n)) := by
  rcases exists_infinite_nonrecursive_ge_two with ⟨L, hInf, hGe, hNonRec⟩
  refine ⟨L, hInf, hGe, ?_⟩
  intro Sign DefData _ _ Δ₀ S hCompS evalTaut hEquiv ⟨f, hf, hSpec⟩
  apply hNonRec
  let g : Nat →. Bool := fun n => f (Δ₀, S n)
  have hg : Partrec g := hf.comp ((Computable.const Δ₀).pair hCompS).partrec
  refine ⟨g, hg, fun n => ?_⟩
  rcases hSpec n with ⟨b, hbMem, hbIff⟩
  exact ⟨b, hbMem, hbIff.trans (hEquiv n)⟩

/-! ### 7.5 B.11–B.13: Countermodels for A13, A14, A16 -/

/-! #### B.11: Countermodel for A13 (`Φ + idle object z`) -/

def PhiIdleFrame : Frame.{0} where
  Obj    := Option PhiObj
  Form   := PhiForm
  Slot   := fun _ => Fin 2
  State  := PhiState
  formOf := PhiState.formOf
  κ      := fun s p => (s.κ p).map some

theorem B11_A13_fails :
    ¬ ∀ o : PhiIdleFrame.Obj, ∃ a : PhiIdleFrame.State, ∃ o' : PhiIdleFrame.Obj,
        o' ≠ o ∧ o ∈ PhiIdleFrame.objsOf a ∧ o' ∈ PhiIdleFrame.objsOf a := by
  intro h
  rcases h none with ⟨a, _, _, ⟨p, hp⟩, _⟩
  cases hκ : a.κ p <;> simp [PhiIdleFrame, hκ] at hp

/-! #### B.12: Countermodel for A14 (`Φ + unary states V_k(o_k)`) -/

def PhiUnaryFrame : Frame.{0} where
  Obj    := PhiObj
  Form   := PhiForm ⊕ Nat
  Slot
    | .inl _ => Fin 2
    | .inr _ => Fin 1
  State  := PhiState ⊕ Nat
  formOf
    | .inl s => .inl s.formOf
    | .inr k => .inr k
  κ
    | .inl s, p => s.κ p
    | .inr k, _ => some (.o k)

theorem B12_A14_fails :
    ¬ ∀ a : PhiUnaryFrame.State, ∃ o₁ o₂ : PhiUnaryFrame.Obj,
        o₁ ≠ o₂ ∧ o₁ ∈ PhiUnaryFrame.objsOf a ∧ o₂ ∈ PhiUnaryFrame.objsOf a := by
  intro h
  rcases h (.inr 0) with ⟨o₁, o₂, hne, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩⟩
  simp [PhiUnaryFrame] at hp₁ hp₂
  exact hne (hp₁.symm.trans hp₂)

/-! #### B.13: Countermodel for A16 (`Φ` with `χ*_=`, where `S = T = ∅`) -/

/-- World `χ*_=` of `Φ`: every `R_i(h, o_i)` and marker is `true`, and `S = T = ∅` (B.13). -/
def worldEqB13 : PhiFrame.World
  | .rAB _   => false
  | .rBA _   => false
  | .rHO _   => true
  | .mHO _ _ => true

lemma actWorld_swapAut_B13 : Frame.actWorld swapAut worldEqB13 = worldEqB13 := by
  funext s
  cases s <;> rfl

/-- **B.13 A16 Failure**: At `worldEqB13`, `a` and `b` agree in sense and truth on every
    name-free unary formula `Ψ(x)`, so no completely general description singles out `a`. -/
theorem B13_A16_fails (x : Var) (Ψ : Expr) (hNF : NoNames Ψ)
    (instA instB : Expr)
    (hA : instVar x (nameOfPhiObj .a) Ψ = some instA)
    (hB : instVar x (nameOfPhiObj .b) Ψ = some instB) :
    (HasSense phiNotation phiNotation instA ↔ HasSense phiNotation phiNotation instB) ∧
    refEval phiNotation phiNotation worldEqB13 instA =
      refEval phiNotation phiNotation worldEqB13 instB := by
  have hMapΨ : Ψ.mapNames (autNameMap swapAut) = Ψ := mapNames_of_noNames _ Ψ hNF
  have hNm : autNameMap swapAut (nameOfPhiObj .a) = nameOfPhiObj .b := rfl
  have hEqInst : instB = instA.mapNames (autNameMap swapAut) := by
    have h1 := instVar_mapNames_aut swapAut x (nameOfPhiObj .a) Ψ
    rw [hNm, hMapΨ, hA, hB] at h1
    exact Option.some.inj h1
  subst hEqInst
  refine ⟨(hasSense_aut swapAut instA).symm, ?_⟩
  have h2 := refEval_aut_equivariant swapAut worldEqB13 instA
  rw [actWorld_swapAut_B13] at h2
  exact h2.symm

/-- **B.13 A18 Holds**: Every world isomorphic to `worldEqB13` equals `worldEqB13`,
    so no non-trivial alteration preserves its completely general truths. -/
theorem B13_A18_holds (W : PhiFrame.World) (hIso : Frame.WorldIso W worldEqB13) :
    W = worldEqB13 := by
  rcases hIso with ⟨g, hg⟩
  rcases aut_classification g with ⟨swap, mPerm, _, _, hState⟩
  funext s
  have h1 := congrFun hg (g.permState s)
  simp only [Frame.actWorld, Equiv.symm_apply_apply, hState] at h1
  rw [h1]
  cases swap <;> cases s <;> rfl

/-! ### 7.6 B.3 & B.14: The Column Frame Ξ (Countermodel for A17, proving A17 ⊬ D12) -/

/-- Objects of the two-level column frame `Ξ`: hub `g`, columns `c u`, sub-leaves `o u j` (B.3). -/
inductive XiObj where
  | g
  | c (u : Nat)
  | o (u j : Nat)
  deriving DecidableEq, Repr

/-- Forms of `Ξ`: `B u j` and markers `marker u j k` (`k < j + 1`). -/
inductive XiForm where
  | B (u j : Nat)
  | marker (u j : Nat) (k : Fin (j + 1))
  deriving DecidableEq, Repr

/-- States of `Ξ`: `bEdge u j` = `B_{u,j}(c_u, o_{u,j})` and `mEdge u j k` = `f_{u,j,k}(g, o_{u,j})`. -/
inductive XiState where
  | bEdge (u j : Nat)
  | mEdge (u j : Nat) (k : Fin (j + 1))
  deriving DecidableEq, Repr

def XiFrame : Frame.{0} where
  Obj    := XiObj
  Form   := XiForm
  Slot   := fun _ => Fin 2
  State  := XiState
  formOf
    | .bEdge u j   => .B u j
    | .mEdge u j k => .marker u j k
  κ
    | .bEdge u _, ⟨0, _⟩   => some (.c u)
    | .bEdge u j, ⟨1, _⟩   => some (.o u j)
    | .mEdge _ _ _, ⟨0, _⟩ => some .g
    | .mEdge u j _, ⟨1, _⟩ => some (.o u j)

private lemma xi_aut_mem_objsOf (a : XiFrame.Aut) (s : XiState) (x : XiObj) :
    a.permObj x ∈ XiFrame.objsOf (a.permState s) ↔ x ∈ XiFrame.objsOf s := by
  rcases a.map_κ s with ⟨hForm, hκ⟩
  constructor
  · rintro ⟨p, hp⟩
    rw [hκ p] at hp
    rcases Option.map_eq_some'.mp hp.symm with ⟨y, hy, hgy⟩
    subst (a.permObj.injective hgy)
    exact ⟨_, hy⟩
  · rintro ⟨q, hq⟩
    let p : Fin 2 := hForm.symm ▸ (a.permSlot (XiFrame.formOf s) q)
    refine ⟨p, ?_⟩
    rw [hκ p]
    have hp : hForm ▸ p = a.permSlot (XiFrame.formOf s) q := by cases hForm; rfl
    rw [hp, Equiv.symm_apply_apply, hq]; rfl

private lemma xi_objsOf_eq_bEdge (u j : Nat) :
    XiFrame.objsOf (.bEdge u j) = {.c u, .o u j} := by
  ext x; simp only [Frame.objsOf, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp⟩; fin_cases p <;> simp [XiFrame] at hp <;> simp [hp]
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private lemma xi_objsOf_eq_mEdge (u j : Nat) (k : Fin (j + 1)) :
    XiFrame.objsOf (.mEdge u j k) = {.g, .o u j} := by
  ext x; simp only [Frame.objsOf, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp⟩; fin_cases p <;> simp [XiFrame] at hp <;> simp [hp]
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private lemma xi_aut_sameObjsOf (a : XiFrame.Aut) (s₁ s₂ : XiState) :
    XiFrame.objsOf (a.permState s₁) = XiFrame.objsOf (a.permState s₂) ↔
      XiFrame.objsOf s₁ = XiFrame.objsOf s₂ := by
  constructor <;> intro h <;> ext x
  · have := congrFun (congrArg Membership.mem h) (a.permObj x)
    simpa [xi_aut_mem_objsOf] using this
  · have := congrFun (congrArg Membership.mem h) (a.permObj.symm x)
    have hL : x ∈ XiFrame.objsOf (a.permState s₁) ↔ a.permObj.symm x ∈ XiFrame.objsOf s₁ := by
      simpa using xi_aut_mem_objsOf a s₁ (a.permObj.symm x)
    have hR : x ∈ XiFrame.objsOf (a.permState s₂) ↔ a.permObj.symm x ∈ XiFrame.objsOf s₂ := by
      simpa using xi_aut_mem_objsOf a s₂ (a.permObj.symm x)
    rw [hL, hR, h]

/-- A state in `Ξ` has a distinct twin with the same `objsOf` iff it is an `mEdge` at level `j ≥ 1`. -/
private def xiHasTwin (s : XiState) : Prop :=
  ∃ s' : XiState, s' ≠ s ∧ XiFrame.objsOf s' = XiFrame.objsOf s

private lemma xiHasTwin_iff (s : XiState) :
    xiHasTwin s ↔ ∃ u j k, 1 ≤ j ∧ s = .mEdge u j k := by
  constructor
  · rintro ⟨s', hne, hEq⟩
    cases s with
    | bEdge u j =>
        rw [xi_objsOf_eq_bEdge] at hEq
        cases s' with
        | bEdge u' j' =>
            rw [xi_objsOf_eq_bEdge] at hEq
            have hc : XiObj.c u' ∈ ({XiObj.c u, XiObj.o u j} : Set XiObj) := by rw [← hEq]; simp
            have ho : XiObj.o u' j' ∈ ({XiObj.c u, XiObj.o u j} : Set XiObj) := by rw [← hEq]; simp
            simp at hc ho
            rcases ho with ⟨rfl, rfl⟩
            exact absurd rfl hne
        | mEdge u' j' k' =>
            rw [xi_objsOf_eq_mEdge] at hEq
            have hg : XiObj.g ∈ ({XiObj.c u, XiObj.o u j} : Set XiObj) := by rw [← hEq]; simp
            simp at hg
    | mEdge u j k =>
        rw [xi_objsOf_eq_mEdge] at hEq
        cases s' with
        | bEdge u' j' =>
            rw [xi_objsOf_eq_bEdge] at hEq
            have hc : XiObj.c u' ∈ ({XiObj.g, XiObj.o u j} : Set XiObj) := by rw [← hEq]; simp
            simp at hc
        | mEdge u' j' k' =>
            rw [xi_objsOf_eq_mEdge] at hEq
            have ho : XiObj.o u' j' ∈ ({XiObj.g, XiObj.o u j} : Set XiObj) := by rw [← hEq]; simp
            simp at ho
            rcases ho with ⟨rfl, rfl⟩
            have hPos : 1 ≤ j := by
              by_contra h0
              have hj0 : j = 0 := by omega
              subst hj0
              have : k' = k := Subsingleton.elim k' k
              exact hne (congrArg _ this)
            exact ⟨u, j, k, hPos, rfl⟩
  · rintro ⟨u, j, k, hj, rfl⟩
    let k' : Fin (j + 1) := if k.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : k' ≠ k := by
      intro hEq
      have hVal := congrArg Fin.val hEq
      by_cases hk0 : k.1 = 0 <;> simp [k', hk0] at hVal
    exact ⟨.mEdge u j k', fun h => hne (by cases h; rfl),
      (xi_objsOf_eq_mEdge u j k').trans (xi_objsOf_eq_mEdge u j k).symm⟩

private lemma xi_aut_fixes_g (a : XiFrame.Aut) : a.permObj .g = .g := by
  -- `g` is the unique object belonging to two twin-bearing states with distinct `objsOf`
  have hProp : ∀ x : XiObj,
      (∃ s₁ s₂ : XiState, xiHasTwin s₁ ∧ xiHasTwin s₂ ∧
        XiFrame.objsOf s₁ ≠ XiFrame.objsOf s₂ ∧
        x ∈ XiFrame.objsOf s₁ ∧ x ∈ XiFrame.objsOf s₂) ↔ x = .g := by
    intro x
    constructor
    · rintro ⟨s₁, s₂, ht₁, ht₂, hNe, hx₁, hx₂⟩
      rcases (xiHasTwin_iff s₁).mp ht₁ with ⟨u₁, j₁, k₁, _, rfl⟩
      rcases (xiHasTwin_iff s₂).mp ht₂ with ⟨u₂, j₂, k₂, _, rfl⟩
      rw [xi_objsOf_eq_mEdge, xi_objsOf_eq_mEdge] at hNe hx₁ hx₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
      rcases hx₁ with rfl | rfl
      · rfl
      · rcases hx₂ with h | h
        · cases h
        · exact absurd (by rw [h]) hNe
    · rintro rfl
      refine ⟨.mEdge 0 1 0, .mEdge 1 1 0,
        (xiHasTwin_iff _).mpr ⟨0, 1, 0, le_refl 1, rfl⟩,
        (xiHasTwin_iff _).mpr ⟨1, 1, 0, le_refl 1, rfl⟩, ?_,
        ⟨0, rfl⟩, ⟨0, rfl⟩⟩
      intro hEq
      rw [xi_objsOf_eq_mEdge, xi_objsOf_eq_mEdge] at hEq
      have : XiObj.o 0 1 ∈ ({XiObj.g, XiObj.o 1 1} : Set XiObj) := by rw [← hEq]; simp
      simp at this
  have hImg : ∃ s₁ s₂ : XiState, xiHasTwin s₁ ∧ xiHasTwin s₂ ∧
      XiFrame.objsOf s₁ ≠ XiFrame.objsOf s₂ ∧
      a.permObj .g ∈ XiFrame.objsOf s₁ ∧ a.permObj .g ∈ XiFrame.objsOf s₂ := by
    rcases (hProp .g).mpr rfl with ⟨s₁, s₂, ht₁, ht₂, hNe, hg₁, hg₂⟩
    refine ⟨a.permState s₁, a.permState s₂, ?_, ?_, ?_,
      (xi_aut_mem_objsOf a s₁ .g).mpr hg₁, (xi_aut_mem_objsOf a s₂ .g).mpr hg₂⟩
    · rcases ht₁ with ⟨s', hne, hEq⟩
      exact ⟨a.permState s', fun h => hne (a.permState.injective h), (xi_aut_sameObjsOf a _ _).mpr hEq⟩
    · rcases ht₂ with ⟨s', hne, hEq⟩
      exact ⟨a.permState s', fun h => hne (a.permState.injective h), (xi_aut_sameObjsOf a _ _).mpr hEq⟩
    · intro hEq; exact hNe ((xi_aut_sameObjsOf a _ _).mp hEq)
  exact (hProp (a.permObj .g)).mp hImg

/-- **Wreath-Product Column Constraint on `Aut(Ξ)`** (Appendix B.3):
    Every automorphism of `Ξ` permutes columns `c u ↦ c (π u)`, preserves sub-leaf levels `j`,
    and maps `bEdge u j ↦ bEdge (π u) j`. -/
theorem xi_aut_column_perm (a : XiFrame.Aut) :
    ∃ π : Equiv.Perm Nat, ∀ u j : Nat, a.permState (.bEdge u j) = .bEdge (π u) j := by
  classical
  have hg := xi_aut_fixes_g a
  -- Sub-leaves are precisely the objects sharing a state with `g` (other than `g` itself)
  have hLeafChar : ∀ x : XiObj, (x ≠ .g ∧ ∃ s, .g ∈ XiFrame.objsOf s ∧ x ∈ XiFrame.objsOf s) ↔
      ∃ u j, x = .o u j := by
    intro x
    constructor
    · rintro ⟨hne, s, hgS, hxS⟩
      cases s with
      | bEdge u j => rw [xi_objsOf_eq_bEdge] at hgS; simp at hgS
      | mEdge u j k =>
          rw [xi_objsOf_eq_mEdge] at hxS; simp at hxS
          rcases hxS with rfl | rfl
          · exact absurd rfl hne
          · exact ⟨u, j, rfl⟩
    · rintro ⟨u, j, rfl⟩
      exact ⟨by decide, .mEdge u j 0, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have hLeafImg : ∀ u j, ∃ u' j', a.permObj (.o u j) = .o u' j' := by
    intro u j
    refine (hLeafChar (a.permObj (.o u j))).mp ⟨?_, a.permState (.mEdge u j 0), ?_, ?_⟩
    · intro hEq; have := a.permObj.injective (hEq.trans hg.symm); cases this
    · rw [← hg, xi_aut_mem_objsOf]; exact ⟨0, rfl⟩
    · exact (xi_aut_mem_objsOf a _ _).mpr ⟨1, rfl⟩
  -- Every automorphism preserves the level `j` of a sub-leaf `o u j` (marker count = j + 1)
  have hLevelEq : ∀ u j u' j', a.permObj (.o u j) = .o u' j' → j' = j := by
    intro u j u' j' ho
    have hMapM : ∀ k : Fin (j + 1), ∃ k' : Fin (j' + 1), a.permState (.mEdge u j k) = .mEdge u' j' k' := by
      intro k
      have hgM : .g ∈ XiFrame.objsOf (a.permState (.mEdge u j k)) := by
        rw [← hg, xi_aut_mem_objsOf]; exact ⟨0, rfl⟩
      have hoM : .o u' j' ∈ XiFrame.objsOf (a.permState (.mEdge u j k)) := by
        rw [← ho, xi_aut_mem_objsOf]; exact ⟨1, rfl⟩
      cases hs : a.permState (.mEdge u j k) with
      | bEdge _ _ => rw [hs, xi_objsOf_eq_bEdge] at hgM; simp at hgM
      | mEdge u₂ j₂ k₂ =>
          rw [hs, xi_objsOf_eq_mEdge] at hoM; simp at hoM
          rcases hoM with ⟨rfl, rfl⟩; exact ⟨k₂, rfl⟩
    have hInvM : ∀ k' : Fin (j' + 1), ∃ k : Fin (j + 1), a.permState (.mEdge u j k) = .mEdge u' j' k' := by
      intro k'
      have hgM : .g ∈ XiFrame.objsOf (a.permState.symm (.mEdge u' j' k')) := by
        have := (xi_aut_mem_objsOf a (a.permState.symm (.mEdge u' j' k')) .g).mp
        rw [Equiv.apply_symm_apply, hg] at this; exact this ⟨0, rfl⟩
      have hoM : .o u j ∈ XiFrame.objsOf (a.permState.symm (.mEdge u' j' k')) := by
        have := (xi_aut_mem_objsOf a (a.permState.symm (.mEdge u' j' k')) (.o u j)).mp
        rw [Equiv.apply_symm_apply, ho] at this; exact this ⟨1, rfl⟩
      cases hs : a.permState.symm (.mEdge u' j' k') with
      | bEdge _ _ => rw [hs, xi_objsOf_eq_bEdge] at hgM; simp at hgM
      | mEdge u₂ j₂ k₂ =>
          rw [hs, xi_objsOf_eq_mEdge] at hoM; simp at hoM
          rcases hoM with ⟨rfl, rfl⟩
          exact ⟨k₂, by rw [← hs, Equiv.apply_symm_apply]⟩
    let f : Fin (j + 1) → Fin (j' + 1) := fun k => Classical.choose (hMapM k)
    have hf : ∀ k, a.permState (.mEdge u j k) = .mEdge u' j' (f k) := fun k => Classical.choose_spec (hMapM k)
    have hfInj : Function.Injective f := fun k₁ k₂ h => by
      have := a.permState.injective ((hf k₁).trans (by rw [h, ← hf k₂])); cases this; rfl
    have hfSurj : Function.Surjective f := fun k' => by
      rcases hInvM k' with ⟨k, hk⟩
      refine ⟨k, ?_⟩; have := (hf k).symm.trans hk; cases this; rfl
    have hCard := Fintype.card_congr (Equiv.ofBijective f ⟨hfInj, hfSurj⟩)
    simp only [Fintype.card_fin, Nat.add_right_cancel_iff] at hCard
    exact hCard.symm
  -- Column objects `c u` map to column objects `c (π u)`
  have hColImg : ∀ u, ∃ u', a.permObj (.c u) = .c u' := by
    intro u
    cases hx : a.permObj (.c u) with
    | c u' => exact ⟨u', rfl⟩
    | g => exact absurd (a.permObj.injective (hx.trans hg.symm)) (by decide)
    | o u' j' =>
        have hPre := (hLeafChar (a.permObj (.c u))).mpr ⟨u', j', hx⟩
        rcases hPre.2 with ⟨s, hgS, hcS⟩
        have hgPre : .g ∈ XiFrame.objsOf (a.permState.symm s) := by
          have := (xi_aut_mem_objsOf a (a.permState.symm s) .g).mp
          rw [Equiv.apply_symm_apply, hg] at this; exact this hgS
        have hcPre : .c u ∈ XiFrame.objsOf (a.permState.symm s) := by
          have := (xi_aut_mem_objsOf a (a.permState.symm s) (.c u)).mp
          rw [Equiv.apply_symm_apply] at this; exact this hcS
        cases hs : a.permState.symm s with
        | bEdge _ _ => rw [hs, xi_objsOf_eq_bEdge] at hgPre; simp at hgPre
        | mEdge _ _ _ => rw [hs, xi_objsOf_eq_mEdge] at hcPre; simp at hcPre
  have hColInv : ∀ u', ∃ u, a.permObj (.c u) = .c u' := by
    intro u'
    cases hx : a.permObj.symm (.c u') with
    | c u => exact ⟨u, by rw [← hx, Equiv.apply_symm_apply]⟩
    | g =>
        have : XiObj.c u' = .g := by rw [← Equiv.apply_symm_apply a.permObj (.c u'), hx, hg]
        cases this
    | o u j =>
        rcases hLeafImg u j with ⟨u₂, j₂, h2⟩
        have : XiObj.c u' = .o u₂ j₂ := by rw [← Equiv.apply_symm_apply a.permObj (.c u'), hx, h2]
        cases this
  let πFun : Nat → Nat := fun u => Classical.choose (hColImg u)
  have hπ : ∀ u, a.permObj (.c u) = .c (πFun u) := fun u => Classical.choose_spec (hColImg u)
  have hπInj : Function.Injective πFun := fun u₁ u₂ h => by
    have := a.permObj.injective ((hπ u₁).trans (by rw [h, ← hπ u₂])); cases this; rfl
  have hπSurj : Function.Surjective πFun := fun u' => by
    rcases hColInv u' with ⟨u, hu⟩
    refine ⟨u, ?_⟩; have := (hπ u).symm.trans hu; cases this; rfl
  let π : Equiv.Perm Nat := Equiv.ofBijective πFun ⟨hπInj, hπSurj⟩
  refine ⟨π, fun u j => ?_⟩
  rcases hLeafImg u j with ⟨u', j', ho⟩
  have hjEq : j' = j := hLevelEq u j u' j' ho
  subst hjEq
  have hcM : .c (π u) ∈ XiFrame.objsOf (a.permState (.bEdge u j)) := by
    change .c (πFun u) ∈ _; rw [← hπ u, xi_aut_mem_objsOf]; exact ⟨0, rfl⟩
  have hoM : .o u' j ∈ XiFrame.objsOf (a.permState (.bEdge u j)) := by
    rw [← ho, xi_aut_mem_objsOf]; exact ⟨1, rfl⟩
  cases hs : a.permState (.bEdge u j) with
  | mEdge _ _ _ => rw [hs, xi_objsOf_eq_mEdge] at hcM; simp at hcM
  | bEdge u₂ j₂ =>
      rw [hs, xi_objsOf_eq_bEdge] at hcM hoM
      simp at hcM hoM
      rcases hoM with ⟨rfl, rfl⟩
      rw [hcM]

/-- Countable family `D` of eventually alternating sequences `w(01)^ω`, with every finite prefix
    repeated infinitely often (Appendix B.14). -/
def seqD (u j : Nat) : Bool :=
  let m := (Nat.unpair u).1
  let len := (Nat.unpair m).1
  let bits := (Nat.unpair m).2
  if j < len then bits.testBit j else decide ((j - len) % 2 = 0)

/-- Non-eventually-periodic sequence `γ` (`1` at triangular numbers `k(k+1)/2`, `0` elsewhere). -/
def seqGamma (j : Nat) : Bool :=
  open Classical in decide (∃ k : Nat, j = k * (k + 1) / 2)

lemma seqD_eventually_alt (u : Nat) :
    ∃ N : Nat, ∀ j ≥ N, seqD u (j + 1) = !(seqD u j) := by
  let len := (Nat.unpair (Nat.unpair u).1).1
  refine ⟨len, fun j hj => ?_⟩
  have h1 : ¬ (j < len) := by omega
  have h2 : ¬ (j + 1 < len) := by omega
  simp only [seqD, h1, h2, ↓reduceIte]
  have hSub : j + 1 - len = (j - len) + 1 := by omega
  rw [hSub]
  omega

private lemma tri_mono {a b : Nat} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

private lemma tri_succ (k : Nat) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have hEven : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  rcases hEven with ⟨q, hq⟩
  have h1 : (k + 1) * (k + 2) = 2 * (q + k + 1) := by linarith
  omega

lemma seqGamma_not_eventually_alt :
    ¬ ∃ N : Nat, ∀ j ≥ N, seqGamma (j + 1) = !(seqGamma j) := by
  rintro ⟨N, hAlt⟩
  let k : Nat := N + 3
  let j : Nat := k * (k + 1) / 2 + 1
  have hjGe : N ≤ j := by
    have : k ≤ k * (k + 1) / 2 := by
      have : 2 * k ≤ k * (k + 1) := by nlinarith
      omega
    omega
  have hNotTri : ∀ t, k * (k + 1) / 2 < t → t < (k + 1) * (k + 2) / 2 → seqGamma t = false := by
    intro t hlt1 hlt2
    classical
    rw [seqGamma, decide_eq_false_iff_not]
    rintro ⟨m, rfl⟩
    by_cases hmk : m ≤ k
    · have := tri_mono hmk; omega
    · have := tri_mono (show k + 1 ≤ m by omega); omega
  have hNext : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := tri_succ k
  have h1 : seqGamma j = false := hNotTri j (by omega) (by omega)
  have h2 : seqGamma (j + 1) = false := hNotTri (j + 1) (by omega) (by omega)
  have hContr := hAlt j hjGe
  rw [h1, h2] at hContr
  cases hContr

/-- Two worlds `W₁` (columns `D`) and `W₂` (columns `D ∪ {γ}`) of `Ξ` (Appendix B.14). -/
def xiWorld1 : XiFrame.World
  | .bEdge u j   => seqD u j
  | .mEdge _ _ _ => true

def xiWorld2 : XiFrame.World
  | .bEdge 0 j       => seqGamma j
  | .bEdge (u + 1) j => seqD u j
  | .mEdge _ _ _     => true

/-- **B.14 A17 Failure**: `xiWorld1` and `xiWorld2` are not isomorphic in `Ξ`
    (while every finite prefix type is saturated in both, so they share all profiles and
    all completely general truths). -/
theorem B14_xi_worlds_not_iso : ¬ Frame.WorldIso xiWorld1 xiWorld2 := by
  rintro ⟨a, ha⟩
  rcases xi_aut_column_perm a with ⟨π, hπ⟩
  have hEq : ∀ j : Nat, seqGamma j = seqD (π.symm 0) j := by
    intro j
    have h1 := congrFun ha (.bEdge 0 j)
    have hSymm : a.permState.symm (.bEdge 0 j) = .bEdge (π.symm 0) j := by
      apply a.permState.injective
      rw [Equiv.apply_symm_apply, hπ (π.symm 0) j, Equiv.apply_symm_apply]
    simpa [Frame.actWorld, hSymm, xiWorld1, xiWorld2] using h1.symm
  rcases seqD_eventually_alt (π.symm 0) with ⟨N, hAlt⟩
  exact seqGamma_not_eventually_alt ⟨N, fun j hj => by rw [hEq j, hEq (j + 1)]; exact hAlt j hj⟩

/-- `Ξ`'s actual-world column sequences `β*_u = 1^{u+1} 0 (0^{u+1} 1)^ω` (Appendix B.14). -/
def xiBetaStar (u j : Nat) : Bool :=
  if j < u + 1 then true
  else if j = u + 1 then false
  else decide ((j + 1) % (u + 2) = 0)

/-- **B.14 Infinite Pairwise Column Separation**: distinct columns of `Ξ`'s actual world
    differ at infinitely many levels (driving A18 via finite profile replacement). -/
theorem B14_xiBetaStar_inf_diff {u v : Nat} (hne : u ≠ v) :
    { j : Nat | xiBetaStar u j ≠ xiBetaStar v j }.Infinite := by
  suffices ∀ a b : Nat, a < b → { j : Nat | xiBetaStar a j ≠ xiBetaStar b j }.Infinite by
    rcases lt_or_gt_of_ne hne with h | h
    · exact this u v h
    · simpa [ne_comm] using this v u h
  intro a b hab
  let f : Nat → Nat := fun k => ((k + 1) * (b + 2) + 1) * (a + 2) - 1
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro k₁ k₂ hEq
    have hPos₁ : 1 ≤ ((k₁ + 1) * (b + 2) + 1) * (a + 2) := by nlinarith
    have hPos₂ : 1 ≤ ((k₂ + 1) * (b + 2) + 1) * (a + 2) := by nlinarith
    have h1 : ((k₁ + 1) * (b + 2) + 1) * (a + 2) = ((k₂ + 1) * (b + 2) + 1) * (a + 2) := by omega
    have h2 : (k₁ + 1) * (b + 2) + 1 = (k₂ + 1) * (b + 2) + 1 :=
      Nat.eq_of_mul_eq_mul_right (by omega) h1
    have h3 : (k₁ + 1) * (b + 2) = (k₂ + 1) * (b + 2) := by omega
    have h4 : k₁ + 1 = k₂ + 1 := Nat.eq_of_mul_eq_mul_right (by omega) h3
    omega
  · intro k
    have hPos : 1 ≤ ((k + 1) * (b + 2) + 1) * (a + 2) := by nlinarith
    have hSucc : f k + 1 = ((k + 1) * (b + 2) + 1) * (a + 2) := by simp only [f]; omega
    have hGtB : b + 1 < f k := by
      have : 2 * (b + 2) ≤ ((k + 1) * (b + 2) + 1) * (a + 2) := by nlinarith
      omega
    have hGtA : a + 1 < f k := by omega
    have hA : xiBetaStar a (f k) = true := by
      have h1 : ¬ (f k < a + 1) := by omega
      have h2 : f k ≠ a + 1 := by omega
      simp only [xiBetaStar, h1, h2, ↓reduceIte, hSucc, Nat.mul_mod_left, decide_true]
    have hB : xiBetaStar b (f k) = false := by
      have h1 : ¬ (f k < b + 1) := by omega
      have h2 : f k ≠ b + 1 := by omega
      simp only [xiBetaStar, h1, h2, ↓reduceIte, hSucc, decide_eq_false_iff_not]
      have hMod : (((k + 1) * (b + 2) + 1) * (a + 2)) % (b + 2) = a + 2 := by
        have hEqM : ((k + 1) * (b + 2) + 1) * (a + 2) =
            (a + 2) + (b + 2) * ((k + 1) * (a + 2)) := by ring
        rw [hEqM, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hMod]; omega
    simp [hA, hB]

/-! ### 7.7 B.15 & B.16: Countermodels for A18 and A19 -/

/-! #### B.15: Countermodel for A18 (`Φ` with `χ*_→`, where `S = ℕ`, `T = ∅`) -/

/-- World `χ*_→` of `Φ`: `rAB i = true`, `rBA i = false`, all `rHO` and markers `true` (B.15). -/
def worldDirB15 : PhiFrame.World
  | .rAB _   => true
  | .rBA _   => false
  | .rHO _   => true
  | .mHO _ _ => true

/-- Swapped world `χ† = swap(a, b) · χ*_→`: isomorphic to `χ*_→`, hence identical general truths. -/
def worldDirB15Dag : PhiFrame.World := Frame.actWorld swapAut worldDirB15

/-- Proposition `q := ∀ p (p(b, a) ∧ ¬p(a, b))` evaluated on worlds of `Φ` (B.15):
    true at `W` iff `W(rBA i) = true ∧ W(rAB i) = false` for all `i`. -/
def evalQB15 (W : PhiFrame.World) : Prop :=
  ∀ i : Nat, W (.rBA i) = true ∧ W (.rAB i) = false

/-- **B.15 A18 Failure**: `worldDirB15Dag` is isomorphic to `worldDirB15` (so it shares all
    completely general truths), changes `q` from false to true, and is **inclusion-minimal**
    among all `q`-changing alterations of `worldDirB15`! -/
theorem B15_A18_fails :
    Frame.WorldIso worldDirB15 worldDirB15Dag ∧
    ¬ evalQB15 worldDirB15 ∧
    evalQB15 worldDirB15Dag ∧
    ∀ W' : PhiFrame.World,
      { s | W' s ≠ worldDirB15 s } ⊂ { s | worldDirB15Dag s ≠ worldDirB15 s } →
      ¬ evalQB15 W' := by
  refine ⟨⟨swapAut, rfl⟩, ?_, ?_, ?_⟩
  · intro h; exact absurd (h 0).1 (by decide)
  · intro i; exact ⟨rfl, rfl⟩
  · intro W' hSSub hQ
    rcases Set.ssubset_iff_exists.mp hSSub with ⟨_, s, hsDag, hsNotW'⟩
    simp only [Set.mem_setOf_eq, not_not] at hsDag hsNotW'
    cases s with
    | rHO _ | mHO _ _ => exact hsDag rfl
    | rAB i =>
        have h1 := (hQ i).2
        rw [hsNotW'] at h1
        cases h1
    | rBA i =>
        have h1 := (hQ i).1
        rw [hsNotW'] at h1
        cases h1

/-! #### B.16: Countermodel for A19 (Rigid frame `ζ`) -/

/-- The rigid frame `ζ`: hub `h` (`none`), leaves `o n` (`some n`), and `n + 1` markers
    `f_{n, j}(h, o_n)` per leaf (Appendix B.16). -/
def ZetaFrame : Frame.{0} where
  Obj    := Option Nat
  Form   := (n : Nat) × Fin (n + 1)
  Slot   := fun _ => Fin 2
  State  := (n : Nat) × Fin (n + 1)
  formOf := id
  κ
    | ⟨_, _⟩, ⟨0, _⟩ => some none
    | ⟨n, _⟩, ⟨1, _⟩ => some (some n)

/-- World-independent frame property `H(x)` ("no incoming edge") and `U_n(x)` ("in-degree `n+1`"). -/
def zetaInEdge (s : ZetaFrame.State) (x : ZetaFrame.Obj) : Prop :=
  ZetaFrame.κ s 1 = some x

def zetaH (x : ZetaFrame.Obj) : Prop := ¬ ∃ s, zetaInEdge s x

def zetaU (n : Nat) (x : ZetaFrame.Obj) : Prop :=
  ∃ S : Finset ZetaFrame.State, S.card = n + 1 ∧ ∀ s, s ∈ S ↔ zetaInEdge s x

lemma zetaH_iff (x : ZetaFrame.Obj) : zetaH x ↔ x = none := by
  cases x with
  | none =>
      refine ⟨fun _ => rfl, fun _ ⟨⟨n, j⟩, h⟩ => ?_⟩
      simp [zetaInEdge, ZetaFrame] at h
  | some n =>
      refine ⟨fun h => absurd ⟨⟨n, 0⟩, rfl⟩ h, fun h => by cases h⟩

lemma zetaU_iff (n : Nat) (x : ZetaFrame.Obj) : zetaU n x ↔ x = some n := by
  cases x with
  | none =>
      refine ⟨?_, fun h => by cases h⟩
      rintro ⟨S, hCard, hMem⟩
      have hEmpty : S = ∅ := Finset.eq_empty_of_forall_not_mem fun s hs => by
        have := (hMem s).mp hs; cases s; simp [zetaInEdge, ZetaFrame] at this
      rw [hEmpty] at hCard; simp at hCard
  | some m =>
      constructor
      · rintro ⟨S, hCard, hMem⟩
        let Fm : Finset ZetaFrame.State := Finset.univ.image (fun j : Fin (m + 1) => (⟨m, j⟩ : ZetaFrame.State))
        have hEqS : S = Fm := by
          ext ⟨k, j⟩
          rw [hMem]
          simp only [zetaInEdge, ZetaFrame, Option.some.injEq, Fm, Finset.mem_image,
            Finset.mem_univ, true_and]
          constructor
          · rintro rfl; exact ⟨j, rfl⟩
          · rintro ⟨j', h⟩; cases h; rfl
        have hFmCard : Fm.card = m + 1 := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
          simp
        rw [hEqS, hFmCard] at hCard
        congr 1; omega
      · rintro hEq; cases hEq
        let Fn : Finset ZetaFrame.State := Finset.univ.image (fun j : Fin (n + 1) => (⟨n, j⟩ : ZetaFrame.State))
        refine ⟨Fn, ?_, fun ⟨k, j⟩ => ?_⟩
        · rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]; simp
        · simp only [Fn, Finset.mem_image, Finset.mem_univ, true_and, zetaInEdge, ZetaFrame,
            Option.some.injEq]
          exact ⟨fun ⟨_, h⟩ => by cases h; rfl, fun h => by subst h; exact ⟨j, rfl⟩⟩

/-- **B.16 A19 Failure**: In `ZetaFrame`, every two distinct objects `o₁ ≠ o₂` are separated by
    one of the world-independent name-free frame descriptions `H` or `U_n` — so no world has
    two distinct indiscernible objects. -/
theorem B16_A19_fails (o₁ o₂ : ZetaFrame.Obj) (hne : o₁ ≠ o₂) :
    (zetaH o₁ ∧ ¬ zetaH o₂) ∨ ∃ n : Nat, zetaU n o₁ ∧ ¬ zetaU n o₂ := by
  cases o₁ with
  | none =>
      exact Or.inl ⟨(zetaH_iff none).mpr rfl, fun h => hne ((zetaH_iff o₂).mp h).symm⟩
  | some n =>
      exact Or.inr ⟨n, (zetaU_iff n (some n)).mpr rfl, fun h => hne ((zetaU_iff n o₂).mp h).symm⟩

end Independence
end TLP

