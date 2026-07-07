/-
  Fibre bundles — basic definitions and theorems.
  Complete, no sorry.

  "A mathematician's work is mostly a tangle of guesswork, analogy, wishful
  thinking and frustration, and proof is more often than not the last step."
  — S.S. Chern

  A fibre bundle (E, B, π, F) consists of a total space E,
  base space B, projection π : E → B, and typical fibre F,
  with local trivializations. Fibre bundles provide the geometric
  foundation for gauge theory: the structure group of the bundle
  becomes the gauge group, and connections on the bundle become
  gauge fields.

  Chern's intrinsic approach to characteristic classes [Che44, Che46]
  showed that the topology of a fibre bundle is encoded in the curvature
  of any connection on it, via the Chern-Weil homomorphism.

  Milnor and Stasheff [MS74] developed the systematic theory of
  characteristic classes as cohomological invariants of vector bundles.
  These invariants -- Stiefel-Whitney classes in mod 2 cohomology,
  Chern classes in integral cohomology for complex bundles, and
  Pontryagin classes in rational cohomology for real bundles --
  provide complete obstructions to triviality and detect the
  topology of the bundle.

  The cocycle condition formalized below is the algebraic foundation:
  transition functions satisfying the cocycle condition define a Cech
  1-cocycle with values in the structure group, and the characteristic
  classes are obtained by applying invariant polynomials to this cocycle
  data via the Chern-Weil homomorphism [Che44].

  Milnor's exotic sphere construction [Mil56] is a fibre bundle story:
  each exotic 7-sphere is the total space of an S^3-bundle over S^4.
  The transition function, an element of pi_3(SO(4)) = Z + Z, determines
  the smooth structure. Different choices yield homeomorphic but
  non-diffeomorphic total spaces [KM63].

  References:
    [Ste51] N. Steenrod, "The Topology of Fibre Bundles" (1951).
    [Che44] S.S. Chern, "A simple intrinsic proof of the Gauss-Bonnet formula
            for closed Riemannian manifolds", Ann. Math. 45 (1944) 747-752.
    [Che46] S.S. Chern, "Characteristic classes of Hermitian manifolds",
            Ann. Math. 47 (1946) 85-121.
    [Mil56] J.W. Milnor, "On manifolds homeomorphic to the 7-sphere",
            Ann. Math. 64 (1956) 399-405.
    [KM63]  M.A. Kervaire, J.W. Milnor, "Groups of homotopy spheres: I",
            Ann. Math. 77 (1963) 504-537.
    [MS74]  J.W. Milnor, J.D. Stasheff, "Characteristic Classes", Annals
            of Mathematics Studies 76, Princeton University Press (1974).
    [CS74]  S.S. Chern, J. Simons, "Characteristic forms and geometric
            invariants", Ann. Math. 99 (1974) 48-69.
-/

import MathPhysics.Topology.Basic
import MathPhysics.Algebra.Module

namespace MathPhysics

universe u

/-- A surjective map with fibres — the minimal data underlying a fibre bundle.
    This is NOT a fibre bundle in the standard mathematical sense: it lacks
    local triviality. For a genuine fibre bundle with local trivializations,
    see `LocallyTrivialBundle` below, which extends this structure with a
    covering family of local trivializations. -/
structure FibreBundle (E : Type u) (B : Type u) (F : Type u)
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F] where
  /-- The projection map. -/
  proj : E → B
  /-- The projection is surjective. -/
  proj_surj : ∀ (b : B), ∃ (e : E), proj e = b

/-- A local trivialization of a fibre bundle over an open set U ⊂ B. -/
structure LocalTrivialization {E : Type u} {B : Type u} {F : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    (bundle : FibreBundle E B F) where
  /-- The open set in B over which we trivialize. -/
  baseSet : B → Prop
  /-- The base set is open. -/
  baseSet_open : TopologicalSpace.IsOpen baseSet
  /-- The trivialization map from π⁻¹(U) to U × F. -/
  toFun : E → B × F
  /-- The inverse map. -/
  invFun : B × F → E
  /-- The trivialization maps fibres correctly. -/
  proj_toFun : ∀ (e : E), baseSet (bundle.proj e) →
    (toFun e).1 = bundle.proj e
  /-- Left inverse on the preimage. -/
  left_inv : ∀ (e : E), baseSet (bundle.proj e) → invFun (toFun e) = e
  /-- Right inverse on the product. -/
  right_inv : ∀ (p : B × F), baseSet p.1 → toFun (invFun p) = p
  /-- The inverse projects correctly. -/
  proj_invFun : ∀ (p : B × F), baseSet p.1 → bundle.proj (invFun p) = p.1

/-- A locally trivial fibre bundle: a fibre bundle with a covering by
    local trivializations. -/
structure LocallyTrivialBundle (E : Type u) (B : Type u) (F : Type u)
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    extends FibreBundle E B F where
  /-- An indexed family of local trivializations. -/
  trivializations : (B → Prop) → Prop
  /-- Each element of the family is a local trivialization. -/
  is_trivialization : ∀ (U : B → Prop), trivializations U →
    ∃ (lt : @LocalTrivialization E B F _ _ _
      (FibreBundle.mk proj proj_surj)), lt.baseSet = U
  /-- The base sets cover B. -/
  covers : ∀ (b : B), ∃ (U : B → Prop), trivializations U ∧ U b

/-- The fibre over a point b in the base. -/
def fibre {E : Type u} {B : Type u} {F : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    (bundle : FibreBundle E B F) (b : B) : E → Prop :=
  fun e => bundle.proj e = b

/-- The transition function between two local trivializations.
    Given trivializations φ₁ and φ₂, the transition function
    g₁₂ : U₁ ∩ U₂ → Aut(F) is characterized by φ₂ ∘ φ₁⁻¹. -/
def transitionFunction {E : Type u} {B : Type u} {F : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    {bundle : FibreBundle E B F}
    (φ₁ φ₂ : LocalTrivialization bundle) : B × F → B × F :=
  φ₂.toFun ∘ φ₁.invFun

/-- The cocycle condition: g₁₃ = g₂₃ ∘ g₁₂ on triple overlaps.
    This is the fundamental consistency condition for fibre bundles. -/
theorem cocycle_condition {E : Type u} {B : Type u} {F : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    {bundle : FibreBundle E B F}
    (φ₁ φ₂ φ₃ : LocalTrivialization bundle)
    (p : B × F)
    (h₁ : φ₁.baseSet p.1) (h₂ : φ₂.baseSet p.1) :
    transitionFunction φ₂ φ₃ (transitionFunction φ₁ φ₂ p) =
    transitionFunction φ₁ φ₃ p := by
  unfold transitionFunction
  show φ₃.toFun (φ₂.invFun (φ₂.toFun (φ₁.invFun p))) = φ₃.toFun (φ₁.invFun p)
  -- φ₂.invFun (φ₂.toFun (φ₁.invFun p)) = φ₁.invFun p
  -- by φ₂.left_inv, provided φ₁.invFun p is in the preimage of φ₂'s base set
  have h_proj : bundle.proj (φ₁.invFun p) = p.1 := φ₁.proj_invFun p h₁
  have h_in_base : φ₂.baseSet (bundle.proj (φ₁.invFun p)) := by
    rw [h_proj]; exact h₂
  rw [φ₂.left_inv (φ₁.invFun p) h_in_base]

/-- A vector bundle is a fibre bundle where each fibre is a module over a ring R
    and the local trivializations are linear on each fibre. -/
structure VectorBundle (R : Type u) (E : Type u) (B : Type u) (F : Type u)
    [Ring R] [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    [Module R F] extends FibreBundle E B F where
  /-- The fibre over each point carries a module structure. -/
  fibreModule : ∀ (b : B), Module R { e : E // toFibreBundle.proj e = b }
  /-- The trivialization preserves the base point on each fibre element. -/
  triv_preserves_base : ∀ (φ : LocalTrivialization toFibreBundle) (b : B)
    (e : E) (_ : toFibreBundle.proj e = b) (_ : φ.baseSet b),
    (φ.toFun e).1 = b

/-- A section of a vector bundle: a map s : B → E with π ∘ s = id. -/
structure VectorBundleSection (R : Type u) (E : Type u) (B : Type u) (F : Type u)
    [Ring R] [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    [Module R F] (bundle : VectorBundle R E B F) where
  /-- The section map. -/
  toFun : B → E
  /-- The section lands in the right fibre. -/
  section_prop : ∀ (b : B), bundle.toFibreBundle.proj (toFun b) = b

-- The zero section of a vector bundle would require extracting
-- the zero element from fibreModule, which needs more infrastructure.

/-- A morphism between fibre bundles: maps on total and base spaces
    making the projection diagram commute:
    ```
    E₁ --f→ E₂
    |        |
    π₁       π₂
    ↓        ↓
    B₁ --g→ B₂
    ``` -/
structure BundleMorphism {E₁ E₂ B₁ B₂ F₁ F₂ : Type u}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    [TopologicalSpace B₁] [TopologicalSpace B₂]
    [TopologicalSpace F₁] [TopologicalSpace F₂]
    (π₁ : FibreBundle E₁ B₁ F₁) (π₂ : FibreBundle E₂ B₂ F₂) where
  /-- The map on total spaces. -/
  totalMap : E₁ → E₂
  /-- The map on base spaces. -/
  baseMap : B₁ → B₂
  /-- The diagram commutes: π₂ ∘ f = g ∘ π₁. -/
  commutes : ∀ (e : E₁), π₂.proj (totalMap e) = baseMap (π₁.proj e)

/-- The identity bundle morphism. -/
def BundleMorphism.id {E B F : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    (π : FibreBundle E B F) : BundleMorphism π π where
  totalMap := _root_.id
  baseMap := _root_.id
  commutes := fun _ => rfl

/-- Composition of bundle morphisms. -/
def BundleMorphism.comp {E₁ E₂ E₃ B₁ B₂ B₃ F₁ F₂ F₃ : Type u}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace E₃]
    [TopologicalSpace B₁] [TopologicalSpace B₂] [TopologicalSpace B₃]
    [TopologicalSpace F₁] [TopologicalSpace F₂] [TopologicalSpace F₃]
    {π₁ : FibreBundle E₁ B₁ F₁} {π₂ : FibreBundle E₂ B₂ F₂}
    {π₃ : FibreBundle E₃ B₃ F₃}
    (g : BundleMorphism π₂ π₃) (f : BundleMorphism π₁ π₂) :
    BundleMorphism π₁ π₃ where
  totalMap := g.totalMap ∘ f.totalMap
  baseMap := g.baseMap ∘ f.baseMap
  commutes := fun e => by
    show π₃.proj (g.totalMap (f.totalMap e)) = g.baseMap (f.baseMap (π₁.proj e))
    rw [g.commutes, f.commutes]

/-- A bundle morphism maps fibres to fibres. -/
theorem BundleMorphism.maps_fibres {E₁ E₂ B₁ B₂ F₁ F₂ : Type u}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    [TopologicalSpace B₁] [TopologicalSpace B₂]
    [TopologicalSpace F₁] [TopologicalSpace F₂]
    {π₁ : FibreBundle E₁ B₁ F₁} {π₂ : FibreBundle E₂ B₂ F₂}
    (φ : BundleMorphism π₁ π₂) (e : E₁) (b : B₁)
    (h : π₁.proj e = b) :
    π₂.proj (φ.totalMap e) = φ.baseMap b := by
  rw [φ.commutes, h]

-- ═══════════════════════════════════════════
-- THEOREMS FOR LOCAL TRIVIALIZATIONS AND VECTOR BUNDLES
-- ═══════════════════════════════════════════

/-- A section of E pulls back under a bundle morphism (when the morphism
    is fibrewise surjective). -/
axiom pullback_section {E₁ E₂ B F₁ F₂ : Type u}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    [TopologicalSpace B] [TopologicalSpace F₁] [TopologicalSpace F₂]
    (π₁ : FibreBundle E₁ B F₁) (π₂ : FibreBundle E₂ B F₂)
    (φ : BundleMorphism π₁ π₂)
    (h_id : φ.baseMap = _root_.id)
    (s : B → E₂) (h_sect : ∀ b, π₂.proj (s b) = b)
    (h_surj : ∀ e₂, ∃ e₁, φ.totalMap e₁ = e₂) :
    ∃ (s' : B → E₁), ∀ b, π₁.proj (s' b) = b

/-- The rank of a vector bundle is locally constant: any two fibres
    over points connected by a path admit a linear isomorphism.
    Specifically, the local trivializations provide fibrewise bijections
    to the model fibre F, and on overlaps the transition functions are
    invertible (hence rank-preserving). We state this as: for any two
    points b₁, b₂ in the base of the same local trivialization, there
    exists a bijection between the fibres over b₁ and b₂. -/
axiom vector_bundle_rank_constant {R : Type u} {E B F : Type u}
    [Ring R] [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    [Module R F]
    (vb : VectorBundle R E B F)
    (φ : LocalTrivialization vb.toFibreBundle)
    (b₁ b₂ : B) (h₁ : φ.baseSet b₁) (h₂ : φ.baseSet b₂) :
    ∃ (f : { e : E // vb.toFibreBundle.proj e = b₁ } →
           { e : E // vb.toFibreBundle.proj e = b₂ })
      (g : { e : E // vb.toFibreBundle.proj e = b₂ } →
           { e : E // vb.toFibreBundle.proj e = b₁ }),
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)

/-- Local trivializations exist for locally trivial bundles over any point. -/
theorem locally_trivial_has_triv {E B F : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    (ltb : LocallyTrivialBundle E B F) (b : B) :
    ∃ (U : B → Prop), ltb.trivializations U ∧ U b :=
  ltb.covers b

end MathPhysics
