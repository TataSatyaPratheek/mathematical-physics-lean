/-
  Homotopy Type Theory (HoTT) foundations.

  "Physics and mathematics have been in a close partnership for a very
  long time." -- Edward Witten

  Lean 4 has proof irrelevance and UIP, so true HoTT is not directly
  expressible. We work around this by defining a custom path type as
  an inductive in Type (not Prop), working synthetically, and being
  explicit that univalence is an axiom.

  Axioms used in this file:
    - `univalence` : HEquiv α β → HPath α β
    - `univalence_transport` : transport along ua(e) computes as e.toFun
    - `S1`, `S1.base`, `S1.loop`, `S1.rec`, `S1.rec_base`, `S1.rec_loop`
      (the circle as an axiomatic higher inductive type)
    - `S1.Cover`, `S1.Cover_base`, `S1.Cover_loop`
      (universal cover of S1, axiomatized rather than constructed)
    - `pi1_circle_iso_int` : π₁(S¹) ≅ ℤ
      (axiomatized — the full proof requires detailed universal cover analysis)

  Contents:
    - Custom Path type with groupoid structure (proven)
    - Homotopy between functions (proven)
    - Contractible types, h-levels (proven)
    - Quasi-inverse equivalences (proven)
    - Univalence axiom
    - Higher inductive type: the circle S1 (axiomatic)
    - Winding number and π₁(S¹) ≅ ℤ (axiomatized)
-/

import MathPhysics.Algebra.Group

/-! ### Relationship to TypeTheory.Basic

This module parallels `TypeTheory.Basic` but uses a different naming convention
(`HPath` vs `Path`, `HEquiv` vs `Equiv`) to avoid namespace conflicts. The
mathematical content is the same: both define identity types in `Type u` to
escape Lean's proof-irrelevant `Prop`. The key additions here beyond
TypeTheory.Basic are:
- The univalence axiom
- The circle S¹ as a higher inductive type
- The computation π₁(S¹) ≅ ℤ
-/

namespace MathPhysics

namespace HoTT

universe u v w

-- ============================================================================
-- Section 1: Path type
-- ============================================================================

/-- The identity/path type, living in `Type u` to avoid Lean's proof
    irrelevance for `Prop`. In HoTT, `HPath a b` represents the type of
    identifications (paths) between `a` and `b`. -/
inductive HPath {α : Type u} : α → α → Type u where
  | refl (a : α) : HPath a a

namespace HPath

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Symmetry (inverse) of a path: if `a = b` then `b = a`. -/
def symm : {a b : α} → HPath a b → HPath b a
  | _, _, .refl a => .refl a

/-- Transitivity (concatenation) of paths: if `a = b` and `b = c` then `a = c`. -/
def trans : {a b c : α} → HPath a b → HPath b c → HPath a c
  | _, _, _, .refl _, q => q

/-- Action on paths (functorial action): applying a function to both endpoints. -/
def ap (f : α → β) : {a b : α} → HPath a b → HPath (f a) (f b)
  | _, _, .refl a => .refl (f a)

/-- Transport along a path: given a type family `P` and a path `a = b`,
    we can transport an element of `P a` to `P b`. -/
def transport (P : α → Type v) : {a b : α} → HPath a b → P a → P b
  | _, _, .refl _ => id

-- ============================================================================
-- Section 2: Path groupoid laws
-- ============================================================================

/-- Left unit law: `refl ⬝ p = p`. -/
theorem trans_refl_left : {a b : α} → (p : HPath a b) →
    trans (refl a) p = p
  | _, _, _ => rfl

/-- Right unit law: `p ⬝ refl = p`. -/
theorem trans_refl_right : {a b : α} → (p : HPath a b) →
    trans p (refl b) = p
  | _, _, .refl _ => rfl

/-- Associativity: `(p ⬝ q) ⬝ r = p ⬝ (q ⬝ r)`. -/
theorem trans_assoc : {a b c d : α} →
    (p : HPath a b) → (q : HPath b c) → (r : HPath c d) →
    trans (trans p q) r = trans p (trans q r)
  | _, _, _, _, .refl _, _, _ => rfl

/-- Left inverse: `p⁻¹ ⬝ p = refl`. -/
theorem symm_trans : {a b : α} → (p : HPath a b) →
    trans (symm p) p = refl b
  | _, _, .refl _ => rfl

/-- Right inverse: `p ⬝ p⁻¹ = refl`. -/
theorem trans_symm : {a b : α} → (p : HPath a b) →
    trans p (symm p) = refl a
  | _, _, .refl _ => rfl

/-- Double inverse: `(p⁻¹)⁻¹ = p`. -/
theorem symm_symm : {a b : α} → (p : HPath a b) →
    symm (symm p) = p
  | _, _, .refl _ => rfl

/-- Inverse of a composition: `(p ⬝ q)⁻¹ = q⁻¹ ⬝ p⁻¹`. -/
theorem symm_trans_dist : {a b c : α} → (p : HPath a b) → (q : HPath b c) →
    symm (trans p q) = trans (symm q) (symm p)
  | _, _, _, .refl _, .refl _ => rfl

/-- `ap` preserves `refl`. -/
theorem ap_refl (f : α → β) (a : α) :
    ap f (refl a) = refl (f a) :=
  rfl

/-- `ap` distributes over `trans`. -/
theorem ap_trans (f : α → β) : {a b c : α} → (p : HPath a b) → (q : HPath b c) →
    ap f (trans p q) = trans (ap f p) (ap f q)
  | _, _, _, .refl _, _ => rfl

/-- `ap` distributes over `symm`. -/
theorem ap_symm (f : α → β) : {a b : α} → (p : HPath a b) →
    ap f (symm p) = symm (ap f p)
  | _, _, .refl _ => rfl

/-- `ap` composes with function composition. -/
theorem ap_comp (f : α → β) (g : β → γ) : {a b : α} → (p : HPath a b) →
    ap g (ap f p) = ap (g ∘ f) p
  | _, _, .refl _ => rfl

/-- `ap id` is the identity on paths. -/
theorem ap_id : {a b : α} → (p : HPath a b) →
    ap id p = p
  | _, _, .refl _ => rfl

/-- Transport over `refl` is the identity function. -/
theorem transport_refl (P : α → Type v) (a : α) (x : P a) :
    transport P (refl a) x = x :=
  rfl

/-- Transport composes along path concatenation. -/
theorem transport_trans (P : α → Type v) : {a b c : α} →
    (p : HPath a b) → (q : HPath b c) → (x : P a) →
    transport P (trans p q) x = transport P q (transport P p x)
  | _, _, _, .refl _, _, _ => rfl

/-- `transport` respects `ap` — naturality of transport. -/
theorem transport_ap_nat {α : Type u} {β : Type v} (f : α → β)
    (P : β → Type w) : {a b : α} → (p : HPath a b) → (x : P (f a)) →
    transport (P ∘ f) p x = transport P (ap f p) x
  | _, _, .refl _, _ => rfl

/-- Path induction (the J-eliminator): given a motive that holds for `refl`,
    it holds for all paths. This is the fundamental elimination principle. -/
def pathInd {α : Type u}
    (C : (a b : α) → HPath a b → Type v)
    (crefl : ∀ (a : α), C a a (refl a)) :
    {a b : α} → (p : HPath a b) → C a b p
  | _, _, .refl x => crefl x

/-- Based path induction (the J-eliminator with fixed left endpoint). -/
def basedPathInd {α : Type u} (a : α)
    (C : (b : α) → HPath a b → Type v)
    (crefl : C a (refl a)) :
    {b : α} → (p : HPath a b) → C b p
  | _, .refl _ => crefl

/-- Convert a propositional equality to an HPath.
    This embeds Lean's built-in equality into the HoTT path type. -/
def ofEq {a b : α} (h : a = b) : HPath a b := by
  subst h; exact refl a

end HPath

-- ============================================================================
-- Section 3: Homotopy between functions
-- ============================================================================

/-- A homotopy between two functions `f g : α → β` is a family of paths
    `f x = g x` for every `x`. This is the pointwise notion of "sameness"
    for functions in HoTT. -/
def Homotopy {α : Type u} {β : Type v} (f g : α → β) : Type (max u v) :=
  ∀ (x : α), HPath (f x) (g x)

namespace Homotopy

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Reflexivity: every function is homotopic to itself. -/
def refl (f : α → β) : Homotopy f f :=
  fun x => HPath.refl (f x)

/-- Symmetry: homotopy is symmetric. -/
def symm {f g : α → β} (h : Homotopy f g) : Homotopy g f :=
  fun x => (h x).symm

/-- Transitivity: homotopy is transitive. -/
def trans {f g h : α → β} (p : Homotopy f g) (q : Homotopy g h) :
    Homotopy f h :=
  fun x => (p x).trans (q x)

end Homotopy

-- ============================================================================
-- Section 4: Contractible types and h-levels
-- ============================================================================

/-- A type is contractible (h-level -2) if it has a center of contraction
    and every element is path-equal to the center. -/
structure IsContr (α : Type u) : Type u where
  /-- The center of contraction. -/
  center : α
  /-- Every point is path-equal to the center. -/
  contract : ∀ (a : α), HPath a center

/-- A type is a mere proposition (h-level -1) if any two elements are
    path-equal. In classical HoTT, propositions have at most one element
    up to paths. -/
structure IsProp (α : Type u) : Type u where
  /-- Any two elements are connected by a path. -/
  eq : ∀ (a b : α), HPath a b

/-- A type is a set (h-level 0) if any two parallel paths between the
    same endpoints are themselves path-equal. This corresponds to UIP
    holding for that particular type. -/
structure IsSet (α : Type u) : Type u where
  /-- Any two paths with the same endpoints are path-equal. -/
  eq_paths : ∀ {a b : α} (p q : HPath a b), HPath p q

/-- A contractible type is a proposition. -/
def IsContr.toIsProp {α : Type u} (hc : IsContr α) : IsProp α where
  eq := fun a b =>
    (hc.contract a).trans (hc.contract b).symm

/-- A type that is a proposition is a set.

    **Note on Lean's UIP**: This proof exploits Lean 4's definitional uniqueness of
    identity proofs (UIP/Axiom K). Pattern matching on `p` and `q` reduces both to
    `.refl`, making them definitionally equal. In genuine HoTT (without UIP), this
    theorem requires a more subtle argument: one shows that `IsProp α` implies all
    loop spaces `HPath p q` are inhabited by `(hp.eq a b).symm.trans (hp.eq a b)`,
    then argues this path equals any given path via higher coherence. The proof below
    is valid in Lean 4 but does not faithfully model HoTT reasoning. -/
def IsProp.toIsSet {α : Type u} (_hp : IsProp α) : IsSet α where
  eq_paths := fun p q =>
    match p, q with
    | .refl _, .refl _ => HPath.refl _

-- ============================================================================
-- Section 5: Equivalences
-- ============================================================================

/-- A function has a quasi-inverse if there is a map going back such that
    both composites are homotopic to the identity.

    **Important**: `QInv f` is NOT a mere proposition in HoTT — a function can
    have multiple quasi-inverses that are not path-equal. The standard HoTT notion
    of equivalence uses either contractible fibres or half-adjoint equivalences,
    both of which ARE propositions. We use `QInv` here for simplicity, noting that
    `HEquiv` (which bundles `QInv`) inherits this non-propositional character.
    For most purposes, the choice of quasi-inverse is immaterial, but care is needed
    when constructing types that depend on equivalences (e.g., univalence). -/
structure QInv {α : Type u} {β : Type v} (f : α → β) : Type (max u v) where
  /-- The quasi-inverse map. -/
  inv : β → α
  /-- Right inverse: `f ∘ inv ~ id`. -/
  right_inv : Homotopy (f ∘ inv) id
  /-- Left inverse: `inv ∘ f ~ id`. -/
  left_inv : Homotopy (inv ∘ f) id

/-- A bundled equivalence between types, consisting of a function together
    with a proof that it has a quasi-inverse. -/
structure HEquiv (α : Type u) (β : Type v) : Type (max u v) where
  /-- The forward map. -/
  toFun : α → β
  /-- The proof that the forward map has a quasi-inverse. -/
  qinv : QInv toFun

namespace HEquiv

/-- The identity equivalence. -/
def refl (α : Type u) : HEquiv α α where
  toFun := id
  qinv := {
    inv := id
    right_inv := fun _ => HPath.refl _
    left_inv := fun _ => HPath.refl _
  }

/-- The inverse of an equivalence is an equivalence. -/
def symm {α : Type u} {β : Type v} (e : HEquiv α β) : HEquiv β α where
  toFun := e.qinv.inv
  qinv := {
    inv := e.toFun
    right_inv := e.qinv.left_inv
    left_inv := e.qinv.right_inv
  }

/-- Equivalences compose: if `α ≃ β` and `β ≃ γ`, then `α ≃ γ`. -/
def trans {α : Type u} {β : Type v} {γ : Type w}
    (e₁ : HEquiv α β) (e₂ : HEquiv β γ) : HEquiv α γ where
  toFun := e₂.toFun ∘ e₁.toFun
  qinv := {
    inv := e₁.qinv.inv ∘ e₂.qinv.inv
    right_inv := fun c =>
      -- Goal: HPath ((e₂.toFun ∘ e₁.toFun) ((e₁.qinv.inv ∘ e₂.qinv.inv) c)) (id c)
      -- i.e., HPath (e₂.toFun (e₁.toFun (e₁.qinv.inv (e₂.qinv.inv c)))) c
      let b := e₂.qinv.inv c
      let step1 : HPath (e₁.toFun (e₁.qinv.inv b)) b :=
        e₁.qinv.right_inv b
      let step2 : HPath (e₂.toFun b) c :=
        e₂.qinv.right_inv c
      (HPath.ap e₂.toFun step1).trans step2
    left_inv := fun a =>
      -- Goal: HPath ((e₁.qinv.inv ∘ e₂.qinv.inv) ((e₂.toFun ∘ e₁.toFun) a)) (id a)
      -- i.e., HPath (e₁.qinv.inv (e₂.qinv.inv (e₂.toFun (e₁.toFun a)))) a
      let b := e₁.toFun a
      let step1 : HPath (e₂.qinv.inv (e₂.toFun b)) b :=
        e₂.qinv.left_inv b
      let step2 : HPath (e₁.qinv.inv b) a :=
        e₁.qinv.left_inv a
      (HPath.ap e₁.qinv.inv step1).trans step2
  }

end HEquiv

-- ============================================================================
-- Section 6: Univalence axiom
-- ============================================================================

/-- The univalence axiom: equivalence of types gives rise to a path between
    them. In full HoTT, `ua` is itself part of an equivalence
    `(α ≃ β) ≃ (α = β)`. Since Lean has UIP, we cannot prove the inverse
    direction is coherent, so we state only the forward map as an axiom. -/
axiom univalence : {α β : Type u} → HEquiv α β → HPath α β

/-- Transport along univalence computes: transporting along `ua(e)` with
    a value `a : α` yields `e.toFun a : β`. We axiomatize this computation
    rule since it is essential for using univalence. -/
axiom univalence_transport :
  {α β : Type u} → (e : HEquiv α β) → (a : α) →
    HPath (HPath.transport id (univalence e) a) (e.toFun a)

-- ============================================================================
-- Section 7: Higher Inductive Types — The Circle S1
-- ============================================================================

/-- The circle S1, defined axiomatically as a higher inductive type.

    In HoTT, S1 is generated by:
    - `base : S1`    — a point
    - `loop : base = base` — a non-trivial loop

    Since Lean does not support HITs natively, we axiomatize S1 and its
    recursion principle. -/
axiom S1 : Type

/-- The base point of the circle. -/
axiom S1.base : S1

/-- The generating loop of the circle: a path from `base` to `base`.
    This is the fundamental non-trivial path that generates π₁(S¹). -/
axiom S1.loop : HPath S1.base S1.base

/-- The recursion principle for S1: to define a function `S1 → β`,
    it suffices to give a point `b : β` (the image of base) and a
    loop `l : HPath b b` (the image of the generating loop). -/
axiom S1.rec {β : Type v} (b : β) (l : HPath b b) : S1 → β

/-- Computation rule for S1.rec on base: `S1.rec b l base = b`.
    Stated as an HPath rather than definitional equality since S1 is axiomatic. -/
axiom S1.rec_base {β : Type v} (b : β) (l : HPath b b) :
  HPath (S1.rec b l S1.base) b

/-- Computation rule for S1.rec on loop: the action of `S1.rec b l` on
    the generating loop yields `l`, up to conjugation by the base computation.
    Since `ap (rec b l) loop : HPath (rec b l base) (rec b l base)` and
    `l : HPath b b`, the conjugation `rec_base ⬝ l ⬝ rec_base⁻¹` mediates
    between these endpoints. -/
axiom S1.rec_loop {β : Type v} (b : β) (l : HPath b b) :
  HPath (HPath.ap (S1.rec b l) S1.loop)
        ((S1.rec_base b l).trans (l.trans (S1.rec_base b l).symm))

-- ============================================================================
-- Section 8: Winding number and π₁(S¹) ≅ ℤ
--
-- The fundamental theorem of the circle: the loop space Ω(S¹, base)
-- is equivalent to the integers. This is proven via the universal cover
-- construction, where the fibre over base is ℤ and monodromy along
-- the generating loop is the successor function n ↦ n + 1.
--
-- The winding number map sends a loop to the integer obtained by
-- transporting 0 along the loop in the universal cover. This map
-- is a group isomorphism π₁(S¹) → ℤ, the simplest nontrivial
-- computation in algebraic topology.
-- ============================================================================

/-- The universal cover of S1, defined as a type family over S1.
    Over `base` it is the integers, and monodromy along `loop` is
    the successor function.

    **Axiomatized**: In principle, this could be constructed from `S1.rec`
    and `univalence` by defining `Cover := S1.rec Type ℤ (ua succ_equiv)`.
    However, the construction requires showing that this definition is
    well-typed and computing its transport, which is beyond the current
    formalization. We axiomatize the cover and its key properties instead. -/
axiom S1.Cover : S1 → Type

/-- The fibre of the universal cover over `base` is equivalent to the integers.
    **Axiomatized**: Would follow from `S1.rec_base` applied to the Cover construction. -/
axiom S1.Cover_base : HEquiv (S1.Cover S1.base) Int

/-- Transport along the loop in the cover corresponds to the successor function
    on the integers.
    **Axiomatized**: Would follow from `S1.rec_loop` and `univalence_transport`. -/
axiom S1.Cover_loop :
  ∀ (n : S1.Cover S1.base),
    HPath (HPath.transport S1.Cover S1.loop n)
          (S1.Cover_base.qinv.inv (S1.Cover_base.toFun n + 1))

/-- The winding number map: given a loop on S1 based at `base`, we get an
    integer by transporting 0 in the universal cover along the loop. -/
noncomputable def windingNumber (p : HPath S1.base S1.base) : Int :=
  S1.Cover_base.toFun (HPath.transport S1.Cover p
    (S1.Cover_base.qinv.inv 0))

/-- The loop space at base of S1 carries a group structure under
    path concatenation. -/
noncomputable instance loopSpaceGroup :
    MathPhysics.Group (HPath S1.base S1.base) where
  mul := HPath.trans
  mul_assoc := fun a b c => HPath.trans_assoc a b c
  one := HPath.refl S1.base
  one_mul := fun a => HPath.trans_refl_left a
  mul_one := fun a => HPath.trans_refl_right a
  inv := HPath.symm
  mul_left_inv := fun a => HPath.symm_trans a

/-- The integers form a group under addition.
    All group laws are decided by `omega` (linear integer arithmetic). -/
instance intAddGroup : MathPhysics.Group Int where
  mul := (· + ·)
  mul_assoc := fun a b c => by omega
  one := 0
  one_mul := fun a => by omega
  mul_one := fun a => by omega
  inv := fun n => -n
  mul_left_inv := fun a => by omega

/-- **Axiom** (not a theorem): π₁(S¹) ≅ ℤ.
    The fundamental group of the circle is isomorphic to the integers.

    A genuine proof would show that `windingNumber` defined above is a
    group isomorphism by establishing:
    1. `windingNumber` is a homomorphism (additive on path concatenation)
    2. `windingNumber (loop^n) = n` (surjectivity)
    3. `windingNumber p = 0 → p = refl` (injectivity, via the encode-decode method)
    Each step requires detailed analysis of the universal cover. -/
axiom pi1_circle_iso_int :
  MathPhysics.GroupIso (HPath S1.base S1.base) Int

-- ============================================================================
-- Section 9: Additional path space theorems
-- ============================================================================

/-- If `α` is contractible, then all path spaces in `α` are contractible.
    This is a key fact about h-levels: contractible types are (-2)-truncated,
    hence all their path spaces are also contractible. -/
def IsContr.pathContr {α : Type u} (hc : IsContr α) (a b : α) :
    IsContr (HPath a b) where
  center := (hc.contract a).trans (hc.contract b).symm
  contract := fun p =>
    match a, b, p with
    | _, _, .refl x =>
      -- Need: HPath (.refl x) ((hc.contract x).trans (hc.contract x).symm)
      -- When hc.contract x is .refl x, this reduces to HPath (.refl x) (.refl x)
      match hc.contract x with
      | .refl _ => HPath.refl _

end HoTT

end MathPhysics
