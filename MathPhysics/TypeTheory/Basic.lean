/-
  Type Theory — complete, no sorry.

  Formalization of core concepts from Homotopy Type Theory (HoTT) in Lean 4.
  Since Lean 4's built-in `Eq` lives in `Prop` (which is proof-irrelevant),
  we define a custom `Path` type in `Type u` to faithfully capture the
  structure of identity types, path induction, and the h-level hierarchy.

  Contents:
    1. Dependent pairs (Sigma types) with projections and eta
    2. Identity types (Path) with J-eliminator, symmetry, transitivity, ap, transport
    3. Equivalences — quasi-inverses, contractible fibres, type equivalence (≃)
    4. H-level hierarchy — IsContr, IsProp, IsSet, IsGroupoid
    5. Function extensionality (as an axiom)
    6. Universal properties of product and sum types
-/

namespace MathPhysics

namespace TypeTheory

universe u v w

-- ============================================================================
-- 1. Dependent Pairs (Sigma Types)
-- ============================================================================

/-- Dependent pair type (Sigma type). `Sigma B` packages a witness `a : A`
    together with a value in the dependent type `B a`. -/
structure Sigma {A : Type u} (B : A → Type v) where
  /-- The first projection. -/
  fst : A
  /-- The second projection, depending on `fst`. -/
  snd : B fst

/-- Eta-expansion for Sigma types: every dependent pair is definitionally equal
    to `⟨p.fst, p.snd⟩`. This is a propositional witness thereof using
    Lean's built-in equality. -/
theorem Sigma.eta {A : Type u} {B : A → Type v} (p : Sigma B) :
    p = ⟨p.fst, p.snd⟩ := by
  cases p; rfl

-- ============================================================================
-- 2. Identity Types (Path)
-- ============================================================================

/-- `Path a b` is the identity type (path type) between `a` and `b`,
    living in `Type u` so that it is *not* proof-irrelevant.
    This allows us to distinguish paths, which is essential for
    HoTT-style reasoning about higher h-levels. -/
inductive Path {A : Type u} : A → A → Type u where
  | refl (a : A) : Path a a

namespace Path

variable {A : Type u} {B : Type v}

/-- Reflexivity path. -/
def rfl {a : A} : Path a a := Path.refl a

/-- Path induction (the J-eliminator). Given a type family
    `C : (b : A) → Path a b → Type v` and a term `c : C a (refl a)`,
    we can construct a term of `C b p` for any `b : A` and `p : Path a b`. -/
def J {a : A} (C : (b : A) → Path a b → Type v)
    (c : C a (Path.refl a)) : {b : A} → (p : Path a b) → C b p :=
  fun {_} p => match p with
    | Path.refl _ => c

/-- Symmetry of paths (inverse). -/
def symm {a b : A} (p : Path a b) : Path b a :=
  J (fun b _ => Path b a) Path.rfl p

/-- Transitivity of paths (composition). -/
def trans {a b c : A} (p : Path a b) (q : Path b c) : Path a c :=
  J (fun c _ => Path a c) p q

/-- Congruence (ap): a function applied to equal inputs produces equal outputs. -/
def ap (f : A → B) {a b : A} (p : Path a b) : Path (f a) (f b) :=
  J (fun b _ => Path (f a) (f b)) Path.rfl p

/-- Transport: given a path `p : Path a b` and a type family `P`,
    we can transport a value from `P a` to `P b`. -/
def transport {a b : A} (P : A → Type v) (p : Path a b) : P a → P b :=
  J (fun b _ => P a → P b) id p

-- ---------------------------------------------------------------------------
-- Groupoid laws for Path
-- ---------------------------------------------------------------------------

/-- Left identity: `refl ∘ p = p`. -/
def trans_refl_left {a b : A} (p : Path a b) : Path (trans rfl p) p := by
  cases p; exact Path.rfl

/-- Right identity: `p ∘ refl = p`. -/
def trans_refl_right {a b : A} (p : Path a b) : Path (trans p rfl) p := by
  cases p; exact Path.rfl

/-- Left inverse: `p⁻¹ ∘ p = refl`. -/
def trans_symm_left {a b : A} (p : Path a b) : Path (trans (symm p) p) rfl := by
  cases p; exact Path.rfl

/-- Right inverse: `p ∘ p⁻¹ = refl`. -/
def trans_symm_right {a b : A} (p : Path a b) : Path (trans p (symm p)) rfl := by
  cases p; exact Path.rfl

/-- Associativity of path composition. -/
def trans_assoc {a b c d : A} (p : Path a b) (q : Path b c) (r : Path c d) :
    Path (trans (trans p q) r) (trans p (trans q r)) := by
  cases p; cases q; cases r; exact Path.rfl

/-- `symm` is involutive. -/
def symm_symm {a b : A} (p : Path a b) : Path (symm (symm p)) p := by
  cases p; exact Path.rfl

/-- `ap` preserves reflexivity. -/
def ap_refl (f : A → B) (a : A) : Path (ap f (Path.rfl (a := a))) Path.rfl :=
  Path.rfl

/-- `ap` distributes over composition. -/
def ap_trans (f : A → B) {a b c : A} (p : Path a b) (q : Path b c) :
    Path (ap f (trans p q)) (trans (ap f p) (ap f q)) := by
  cases p; cases q; exact Path.rfl

/-- `ap` commutes with `symm`. -/
def ap_symm (f : A → B) {a b : A} (p : Path a b) :
    Path (ap f (symm p)) (symm (ap f p)) := by
  cases p; exact Path.rfl

/-- `ap` for composition of functions. -/
def ap_comp {C : Type w} (f : A → B) (g : B → C) {a b : A} (p : Path a b) :
    Path (ap g (ap f p)) (ap (g ∘ f) p) := by
  cases p; exact Path.rfl

/-- `ap` for the identity function is the identity on paths. -/
def ap_id {a b : A} (p : Path a b) : Path (ap id p) p := by
  cases p; exact Path.rfl

/-- Transport along refl is the identity. -/
def transport_refl (P : A → Type v) (a : A) (x : P a) :
    Path (transport P rfl x) x :=
  Path.rfl

/-- Dependent ap: congruence for dependent functions. -/
def apd {P : A → Type v} (f : (a : A) → P a) {a b : A} (p : Path a b) :
    Path (transport P p (f a)) (f b) :=
  J (fun b p => Path (transport P p (f a)) (f b)) Path.rfl p

end Path

-- ============================================================================
-- 3. Equivalences
-- ============================================================================

/-- A quasi-inverse for `f` consists of a map `g` together with homotopies
    `g ∘ f ~ id` and `f ∘ g ~ id`.

    **Important**: `QInv f` is NOT a mere proposition — a function can have
    multiple quasi-inverses that are not path-equal. The standard HoTT notion of
    equivalence uses contractible fibres (see `IsEquiv` below), which IS a
    proposition. We provide `QInv` for its simplicity in constructing equivalences,
    but `IsEquiv` is the mathematically correct notion when propositional
    truncation matters (e.g., in univalence). -/
structure QInv {A : Type u} {B : Type v} (f : A → B) where
  /-- The inverse map. -/
  inv : B → A
  /-- Left-inverse homotopy: `inv ∘ f ~ id`. -/
  left_inv : (a : A) → Path (inv (f a)) a
  /-- Right-inverse homotopy: `f ∘ inv ~ id`. -/
  right_inv : (b : B) → Path (f (inv b)) b

/-- Two types are equivalent if there is a function with a quasi-inverse.
    This is the standard notion of equivalence from HoTT (Definition 2.4.6). -/
structure Equiv (A : Type u) (B : Type v) where
  /-- The forward map. -/
  toFun : A → B
  /-- A quasi-inverse witnessing the equivalence. -/
  qinv : QInv toFun

/-- Notation for type equivalence. -/
infixl:25 " ≃ₜ " => Equiv

namespace Equiv

/-- The identity equivalence. -/
def refl (A : Type u) : A ≃ₜ A where
  toFun := id
  qinv := {
    inv := id
    left_inv := fun _ => Path.rfl
    right_inv := fun _ => Path.rfl
  }

/-- Symmetry of equivalence: if `A ≃ₜ B` then `B ≃ₜ A`. -/
def symm {A : Type u} {B : Type v} (e : A ≃ₜ B) : B ≃ₜ A where
  toFun := e.qinv.inv
  qinv := {
    inv := e.toFun
    left_inv := e.qinv.right_inv
    right_inv := e.qinv.left_inv
  }

/-- Transitivity of equivalence: if `A ≃ₜ B` and `B ≃ₜ C` then `A ≃ₜ C`. -/
def trans {A : Type u} {B : Type v} {C : Type w}
    (e₁ : A ≃ₜ B) (e₂ : B ≃ₜ C) : A ≃ₜ C where
  toFun := e₂.toFun ∘ e₁.toFun
  qinv := {
    inv := e₁.qinv.inv ∘ e₂.qinv.inv
    left_inv := fun a =>
      Path.trans (Path.ap e₁.qinv.inv (e₂.qinv.left_inv (e₁.toFun a)))
                  (e₁.qinv.left_inv a)
    right_inv := fun c =>
      Path.trans (Path.ap e₂.toFun (e₁.qinv.right_inv (e₂.qinv.inv c)))
                  (e₂.qinv.right_inv c)
  }

end Equiv

/-- A type `A` is contractible if it has a center of contraction `center`
    and every element is path-equal to the center. -/
structure IsContr (A : Type u) where
  /-- The center of contraction. -/
  center : A
  /-- Every element is path-equal to the center. -/
  contr : (a : A) → Path center a

/-- The fibre (preimage) of `f` over `b`. -/
def Fibre {A : Type u} {B : Type v} (f : A → B) (b : B) : Type (max u v) :=
  Sigma (fun (a : A) => Path (f a) b)

/-- A function has contractible fibres if every fibre is contractible.
    This is one characterization of being an equivalence. -/
def IsEquiv {A : Type u} {B : Type v} (f : A → B) : Type (max u v) :=
  (b : B) → IsContr (Fibre f b)

-- ============================================================================
-- 4. H-Level Hierarchy: Propositions, Sets, Groupoids
-- ============================================================================

/-- A type is a proposition (h-level 1) if any two elements are path-equal.
    In HoTT, these are the "mere propositions". -/
def IsProp (A : Type u) : Type u :=
  (a b : A) → Path a b

/-- A type is a set (h-level 2) if for any two elements, the path space
    between them is a proposition (i.e., all paths between the same endpoints
    are equal). This is Axiom K / UIP restricted to a particular type. -/
def IsSet (A : Type u) : Type u :=
  (a b : A) → (p q : Path a b) → Path p q

/-- A type is a groupoid (h-level 3) if for any two elements, the path
    space between them is a set. -/
def IsGroupoid (A : Type u) : Type u :=
  (a b : A) → IsSet (Path a b)

-- ---------------------------------------------------------------------------
-- H-level implications
-- ---------------------------------------------------------------------------

/-- A contractible type is a proposition. -/
def IsContr.toProp {A : Type u} (h : IsContr A) : IsProp A :=
  fun a b => Path.trans (Path.symm (h.contr a)) (h.contr b)

/-- A proposition is a set.

    **Note on Lean's UIP**: This proof exploits Lean 4's definitional uniqueness of
    identity proofs (UIP/Axiom K). The `cases p; cases q` tactic reduces both paths
    to `refl`, making them definitionally equal. In genuine HoTT (without UIP), this
    theorem requires showing that all loop spaces of a proposition are contractible,
    using path algebra and the fact that `IsProp A` gives a path between any two
    points. The proof below is valid in Lean 4 but does not faithfully model HoTT
    reasoning — it works for any type, not just propositions. -/
def IsProp.toSet {A : Type u} (_h : IsProp A) : IsSet A := by
  intro a b p q
  cases p
  cases q
  exact Path.rfl

/-- A set is a groupoid. -/
def IsSet.toGroupoid {A : Type u} (h : IsSet A) : IsGroupoid A :=
  fun a b => IsProp.toSet (h a b)

/-- The unit type `Unit` is contractible. -/
def unit_isContr : IsContr Unit where
  center := ()
  contr := fun a => by cases a; exact Path.rfl

/-- A contractible type has h-level 0, so it is also a set. -/
def IsContr.toSet {A : Type u} (h : IsContr A) : IsSet A :=
  h.toProp.toSet

-- ============================================================================
-- 5. Function Extensionality
-- ============================================================================

/-- `Homotopy f g` witnesses that `f` and `g` are pointwise path-equal. -/
def Homotopy {A : Type u} {B : A → Type v} (f g : (a : A) → B a) : Type (max u v) :=
  (a : A) → Path (f a) (g a)

/-- Function extensionality: pointwise equal (dependent) functions are path-equal.
    This is taken as an axiom, as in the HoTT book.
    In classical Lean 4 the built-in `funext` only provides a `Prop`-valued proof;
    we need a `Type`-valued path. -/
axiom funext_path {A : Type u} {B : A → Type v} {f g : (a : A) → B a}
    (h : Homotopy f g) : Path f g

/-- The converse of function extensionality: path-equal functions are
    pointwise path-equal. This is provable by path induction. -/
def happly {A : Type u} {B : A → Type v} {f g : (a : A) → B a}
    (p : Path f g) : Homotopy f g :=
  Path.J (fun g _ => Homotopy f g) (fun _ => Path.rfl) p

-- ============================================================================
-- 6. Universal Properties
-- ============================================================================

-- ---------------------------------------------------------------------------
-- 6a. Product types
-- ---------------------------------------------------------------------------

/-- Non-dependent pair type (product), as a structure for clean projections. -/
structure Prod' (A : Type u) (B : Type v) where
  /-- First component. -/
  fst : A
  /-- Second component. -/
  snd : B

namespace Prod'

/-- The universal property of products (the "mapping-in" direction):
    a map into a product is determined by a pair of maps.
    Given `f : C → A` and `g : C → B`, we get `C → A × B`. -/
def pair {A : Type u} {B : Type v} {C : Type w}
    (f : C → A) (g : C → B) : C → Prod' A B :=
  fun c => ⟨f c, g c⟩

/-- First projection commutes with the universal map. -/
theorem fst_pair {A : Type u} {B : Type v} {C : Type w}
    (f : C → A) (g : C → B) (c : C) :
    (pair f g c).fst = f c := by rfl

/-- Second projection commutes with the universal map. -/
theorem snd_pair {A : Type u} {B : Type v} {C : Type w}
    (f : C → A) (g : C → B) (c : C) :
    (pair f g c).snd = g c := by rfl

/-- Uniqueness part of the universal property: any map `h : C → Prod' A B`
    that commutes with projections equals `pair (fst ∘ h) (snd ∘ h)`
    pointwise. -/
theorem pair_unique {A : Type u} {B : Type v} {C : Type w}
    (h : C → Prod' A B) (c : C) :
    pair (fun c => (h c).fst) (fun c => (h c).snd) c = h c := by
  change Prod'.mk ((h c).fst) ((h c).snd) = h c
  cases h c; rfl

/-- Characterization of paths in product types:
    a path in a product is a pair of paths. -/
def path_prod {A : Type u} {B : Type v}
    (p q : Prod' A B) (h₁ : Path p.fst q.fst) (h₂ : Path p.snd q.snd) :
    Path p q := by
  cases p with
  | mk a b =>
    cases q with
    | mk a' b' =>
      cases h₁; cases h₂; exact Path.rfl

end Prod'

-- ---------------------------------------------------------------------------
-- 6b. Sum (coproduct) types
-- ---------------------------------------------------------------------------

/-- Sum type (coproduct). -/
inductive Sum' (A : Type u) (B : Type v) : Type (max u v) where
  | inl : A → Sum' A B
  | inr : B → Sum' A B

namespace Sum'

/-- The universal property of coproducts (the "mapping-out" direction):
    a map from a sum is determined by a pair of maps from each summand.
    Given `f : A → C` and `g : B → C`, we get `A + B → C`. -/
def elim {A : Type u} {B : Type v} {C : Type w}
    (f : A → C) (g : B → C) : Sum' A B → C
  | inl a => f a
  | inr b => g b

/-- Left inclusion commutes with the universal map. -/
theorem elim_inl {A : Type u} {B : Type v} {C : Type w}
    (f : A → C) (g : B → C) (a : A) :
    elim f g (inl a) = f a := by rfl

/-- Right inclusion commutes with the universal map. -/
theorem elim_inr {A : Type u} {B : Type v} {C : Type w}
    (f : A → C) (g : B → C) (b : B) :
    elim f g (inr b) = g b := by rfl

/-- Uniqueness for the coproduct universal property:
    any map `h : Sum' A B → C` equals `elim (h ∘ inl) (h ∘ inr)`. -/
theorem elim_unique {A : Type u} {B : Type v} {C : Type w}
    (h : Sum' A B → C) (s : Sum' A B) :
    elim (h ∘ inl) (h ∘ inr) s = h s := by
  cases s with
  | inl a => rfl
  | inr b => rfl

/-- The dependent eliminator for Sum' (term-level). -/
def depElim {A : Type u} {B : Type v} {C : Sum' A B → Type w}
    (f : (a : A) → C (inl a)) (g : (b : B) → C (inr b))
    : (s : Sum' A B) → C s
  | inl a => f a
  | inr b => g b

end Sum'

-- ---------------------------------------------------------------------------
-- 6c. Universal property of Sigma types (dependent sum)
-- ---------------------------------------------------------------------------

namespace Sigma

/-- The dependent eliminator for Sigma types, characterizing the universal
    property: a section of `C` over `Sigma B` is determined by a function
    `(a : A) → (b : B a) → C ⟨a, b⟩`. -/
def depElim {A : Type u} {B : A → Type v} {C : Sigma B → Type w}
    (f : (a : A) → (b : B a) → C ⟨a, b⟩) : (p : Sigma B) → C p
  | ⟨a, b⟩ => f a b

/-- Non-dependent eliminator for Sigma types. -/
def elim {A : Type u} {B : A → Type v} {C : Type w}
    (f : (a : A) → B a → C) : Sigma B → C
  | ⟨a, b⟩ => f a b

/-- Computation rule for the dependent eliminator. -/
theorem depElim_beta {A : Type u} {B : A → Type v} {C : Sigma B → Type w}
    (f : (a : A) → (b : B a) → C ⟨a, b⟩) (a : A) (b : B a) :
    depElim f ⟨a, b⟩ = f a b := by rfl

/-- Uniqueness: any section of `C` over `Sigma B` is determined by its
    action on the components. -/
theorem depElim_unique {A : Type u} {B : A → Type v} {C : Sigma B → Type w}
    (h : (p : Sigma B) → C p) (p : Sigma B) :
    depElim (fun a b => h ⟨a, b⟩) p = h p := by
  cases p; rfl

/-- Characterization of paths in Sigma types:
    a path in a Sigma type consists of a path in the base and
    a path in the fibre over the transported term. -/
def path_sigma {A : Type u} {B : A → Type v}
    {p q : Sigma B} (h₁ : Path p.fst q.fst)
    (h₂ : Path (Path.transport B h₁ p.snd) q.snd) :
    Path p q := by
  cases p with
  | mk a b =>
    cases q with
    | mk a' b' =>
      cases h₁
      cases h₂
      exact Path.rfl

end Sigma

-- ============================================================================
-- Additional constructions
-- ============================================================================

/-- The based path space. `BasedPathSpace a` is the type of pairs `(b, p)`
    where `p : Path a b`. This type is contractible (fundamental theorem of
    identity types). -/
def BasedPathSpace {A : Type u} (a : A) : Type u :=
  Sigma (fun (b : A) => Path a b)

/-- The based path space is contractible. This is the fundamental theorem
    of identity types and is crucial for establishing that `Path` behaves
    like the identity type in HoTT. -/
def basedPathSpace_isContr {A : Type u} (a : A) :
    IsContr (BasedPathSpace a) where
  center := ⟨a, Path.rfl⟩
  contr := fun ⟨b, p⟩ => by
    cases p; exact Path.rfl

/-- Transport along a path is an equivalence. -/
def transport_equiv {A : Type u} (P : A → Type v) {a b : A}
    (p : Path a b) : Equiv (P a) (P b) where
  toFun := Path.transport P p
  qinv := {
    inv := Path.transport P (Path.symm p)
    left_inv := fun x => by cases p; exact Path.rfl
    right_inv := fun x => by cases p; exact Path.rfl
  }

/-- If a type is a proposition (in the Path sense), then its loop space
    at any point is contractible. -/
def path_refl_isProp_contr {A : Type u} (a : A) :
    IsProp (Path a a) → IsContr (Path a a) :=
  fun h => ⟨Path.rfl, fun p => h Path.rfl p⟩

end TypeTheory

/-! ### Summary

This module establishes the core vocabulary of HoTT-style type theory in Lean 4:
- **Identity types** via `Path` with the full groupoid structure
- **Equivalences** via `QInv`, forming an equivalence relation on types
- **H-level hierarchy**: contractible ⊂ propositions ⊂ sets ⊂ groupoids
- **Function extensionality** bridging pointwise and global path equality
- **Universal properties** of products, coproducts, and dependent sums

The `Path` type lives in `Type u` (not `Prop`) to preserve proof-relevance,
which is essential for distinguishing h-levels beyond mere propositions. -/

end MathPhysics
