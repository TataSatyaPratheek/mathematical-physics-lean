/-
  Categories arising in physics.

  "The purpose of abstraction is not to be vague, but to create a new
  semantic level in which one can be absolutely precise."
  — Saunders Mac Lane (1986)

  "The introduction of the cipher 0 or the group concept was general nonsense
  too, and mathematics was more or less stagnating for thousands of years
  because nobody was around to take such childish steps."
  — Alexander Grothendieck, "Récoltes et Semailles" (1985–1987)

  Connects the abstract category theory to concrete mathematical physics:
  - Sections of fibre bundles form a category-theoretic structure
  - Cocycle conditions on transition functions (cf. [SGA4] descent theory)
  - Bridge between CategoryTheory/Basic.lean and FibreBundles/Basic.lean

  References:
    [ML71]  S. Mac Lane, "Categories for the Working Mathematician",
            Springer GTM 5 (1971).
    [BaD95] J.C. Baez, J. Dolan, "Higher-dimensional algebra and topological
            quantum field theory", J. Math. Phys. 36 (1995) 6073–6105.
    [Gro57] A. Grothendieck, "Sur quelques points d'algèbre homologique"
            (Tôhoku Math. J. 9, 1957). — The framework of abelian categories
            applies directly to the categories of sections and connections.
    [SGA4]  M. Artin, A. Grothendieck, J.L. Verdier, "Théorie des topos et
            cohomologie étale des schémas" (Springer LNM 269/270/305, 1972–1973).
            — Descent data on fibre bundles is a special case of topos-theoretic
            descent along a covering sieve.
    [Gro60] A. Grothendieck, J. Dieudonné, "Éléments de géométrie algébrique"
            (Publ. Math. IHÉS, 1960–1967). — The pullback section construction
            below is a special case of base change for sheaves of modules.
-/

import MathPhysics.CategoryTheory.Basic
import MathPhysics.FibreBundles.Basic

namespace MathPhysics

universe u

namespace PhysicsCategories

-- ═══════════════════════════════════════════
-- SECTIONS AS MORPHISMS
-- ═══════════════════════════════════════════

/-- A global section of a fibre bundle: a right inverse of the projection. -/
structure BundleSection {E B F : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    (b : FibreBundle E B F) where
  /-- The section as a map B → E. -/
  toFun : B → E
  /-- The section is a right inverse of projection. -/
  section_proj : ∀ (x : B), b.proj (toFun x) = x

/-- THEOREM: A section followed by projection is the identity. -/
theorem section_proj_id {E B F : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    (b : FibreBundle E B F) (s : BundleSection b) (x : B) :
    b.proj (s.toFun x) = x := s.section_proj x

-- ═══════════════════════════════════════════
-- TYPE CATEGORY THEOREMS
-- ═══════════════════════════════════════════

/-- THEOREM: Composition in the Type category is function composition. -/
theorem type_comp_is_function_comp {A B C : Type u} (f : A → B) (g : B → C) (x : A) :
    @Category.comp (Type u) typeCategory A B C g f x = g (f x) := rfl

/-- THEOREM: Identity in the Type category is the identity function. -/
theorem type_id_is_identity (A : Type u) (x : A) :
    @Category.id (Type u) typeCategory A x = x := rfl

-- ═══════════════════════════════════════════
-- PULLBACK SECTIONS
-- ═══════════════════════════════════════════

/-- A pullback section: given a bundle morphism f : E₁ → E₂ over the identity,
    a section of E₂ pulls back to a section of E₁ (when the morphism is
    a fibrewise isomorphism). -/
axiom pullback_section_exists {E₁ E₂ B F₁ F₂ : Type u}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    [TopologicalSpace B] [TopologicalSpace F₁] [TopologicalSpace F₂]
    (b₁ : FibreBundle E₁ B F₁)
    (b₂ : FibreBundle E₂ B F₂)
    (f : BundleMorphism b₁ b₂)
    (s : BundleSection b₂)
    -- f is fibrewise surjective
    (h_surj : ∀ (e₂ : E₂), ∃ (e₁ : E₁), f.totalMap e₁ = e₂) :
    BundleSection b₁

-- ═══════════════════════════════════════════
-- TRANSITION FUNCTIONS
-- ═══════════════════════════════════════════

/-- Transition functions from local trivializations satisfy the cocycle condition:
    g₂₃ ∘ g₁₂ = g₁₃ on triple overlaps U₁ ∩ U₂ ∩ U₃.

    This is the fundamental descent datum for fibre bundles — the composition
    of transition functions is associative and consistent (cf. [SGA4] descent).

    Note: the previous version of this axiom stated a tautological consequence
    of `left_inv` (applying t₃.invFun ∘ t₃.toFun). The correct cocycle condition
    relates three *distinct* transition functions. This is now a theorem proved
    from the `cocycle_condition` in FibreBundles/Basic.lean. -/
theorem local_triv_cocycle {E B F : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    (bundle : FibreBundle E B F)
    (t₁ t₂ t₃ : LocalTrivialization bundle)
    (p : B × F)
    (h₁ : t₁.baseSet p.1) (h₂ : t₂.baseSet p.1) :
    transitionFunction t₂ t₃ (transitionFunction t₁ t₂ p) =
    transitionFunction t₁ t₃ p :=
  cocycle_condition t₁ t₂ t₃ p h₁ h₂

end PhysicsCategories

end MathPhysics
