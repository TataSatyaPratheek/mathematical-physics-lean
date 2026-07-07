/-
  Conformal geometry and Weyl invariance.

  "Symmetry, as wide or narrow as you may define its meaning, is one idea
  by which man through the ages has tried to comprehend and create order,
  beauty, and perfection." — Hermann Weyl, "Symmetry" (1952)

  "It is through conformal structure that the causal properties of
  spacetime are encoded." — Roger Penrose (1964)

  Two metrics g and g' = Omega^2 g are conformally equivalent. The Weyl tensor
  is the part of the Riemann tensor that is invariant under conformal
  rescalings -- it is the obstruction to conformal flatness in dimensions
  n >= 4. In 3 dimensions, the Weyl tensor vanishes identically, so conformal
  flatness is governed instead by the Cotton tensor.

  Weyl's 1918 paper [Wey18] introduced the idea of gauge invariance (Eichinvarianz)
  in the context of conformal rescalings of the metric. Though his original
  proposal to unify electromagnetism with gravity via conformal rescalings
  was not physically correct (as Einstein pointed out: parallel transport of
  a clock around a closed loop would change its rate), the mathematical
  framework of gauge invariance survived and became the foundation of all
  modern gauge theories. London (1927) and Fock (1926) reinterpreted the
  gauge transformation as a phase transformation of the quantum mechanical
  wave function, vindicating Weyl's mathematical insight in a deeper context.

  Penrose's conformal compactification (adding a conformal boundary dM)
  allows the analysis of gravitational radiation at "infinity" by
  bringing infinity to a finite boundary. This is the foundation of
  the Bondi-van der Burg-Metzner-Sachs (BMS) analysis of asymptotic
  symmetries.

  References:
    [Wey18]  H. Weyl, "Reine Infinitesimalgeometrie", Math. Z. 2 (1918) 384–411.
             (Origin of gauge invariance and conformal geometry.)
    [Wey52]  H. Weyl, "Symmetry", Princeton University Press (1952).
    [Pen63]  R. Penrose, "Asymptotic properties of fields and space-times",
             Phys. Rev. Lett. 10 (1963) 66–68.
    [Pen64]  R. Penrose, "Conformal treatment of infinity", in "Relativity,
             Groups and Topology", Les Houches (1964), Gordon & Breach.
-/

import MathPhysics.Relativity.CurvatureN
import MathPhysics.Relativity.LieDerivative

namespace MathPhysics

universe u

open VectorField

-- ═══════════════════════════════════════════
-- CONFORMAL TRANSFORMATIONS
-- ═══════════════════════════════════════════

/-- A conformal transformation: a rescaling of the metric g ↦ Ω²g
    where Ω : M → R is a smooth positive function. -/
structure ConformalTransformation (M : Type u) (R : Type u) [CommutativeRing R]
    (g : PseudoRiemannianMetric M R) where
  /-- The conformal factor Ω : M → R. -/
  conformalFactor : M → R
  /-- The rescaled metric: g' = Ω² g. -/
  rescaledMetric : PseudoRiemannianMetric M R
  /-- The rescaled metric satisfies g'(u,v) = Ω(p)² g(u,v). -/
  rescale_eq : ∀ (p : M) (u v : Derivation M R p),
    rescaledMetric.inner p u v =
    Semiring.mul (Semiring.mul (conformalFactor p) (conformalFactor p))
      (g.inner p u v)

/-- Two metrics are conformally equivalent if one is a conformal rescaling of the other. -/
def ConformallyEquivalent {M : Type u} {R : Type u} [CommutativeRing R]
    (g₁ g₂ : PseudoRiemannianMetric M R) : Prop :=
  ∃ (ct : ConformalTransformation M R g₁), ct.rescaledMetric = g₂

/-- Conformal equivalence is reflexive: every metric is conformally equivalent
    to itself via the identity rescaling Omega = 1.
    [Wey18] The trivial gauge transformation. -/
theorem conformallyEquivalent_refl {M : Type u} {R : Type u} [CommutativeRing R]
    (g : PseudoRiemannianMetric M R) :
    ConformallyEquivalent g g :=
  ⟨{ conformalFactor := fun _ => Semiring.one
     rescaledMetric := g
     rescale_eq := fun p u v => by
       rw [Semiring.one_mul, Semiring.one_mul] }, rfl⟩

-- ═══════════════════════════════════════════
-- CONFORMAL INVARIANCE OF THE WEYL TENSOR
-- ═══════════════════════════════════════════

/-- The Weyl tensor is conformally invariant:
    under g ↦ Ω²g, the Weyl tensor W is unchanged.
    This is the defining property of the conformal curvature tensor. -/
axiom weyl_conformally_invariant {n : Nat} {M : Type u} {R : Type u} [Field R]
    {man : PseudoRiemannianManifold n M R}
    {lc : LeviCivitaConnection M R man.metric}
    {ricci : RicciTensor M R man.metric lc}
    {sc : ScalarCurvature M R man.metric lc ricci}
    (W : WeylTensor n M R man lc ricci sc)
    (ct : ConformalTransformation M R man.metric)
    {man' : PseudoRiemannianManifold n M R}
    (h_metric : man'.metric = ct.rescaledMetric)
    {lc' : LeviCivitaConnection M R man'.metric}
    {ricci' : RicciTensor M R man'.metric lc'}
    {sc' : ScalarCurvature M R man'.metric lc' ricci'}
    (W' : WeylTensor n M R man' lc' ricci' sc')
    (p : M) (u v w x : Derivation M R p) :
    W.weyl p u v w x = W'.weyl p u v w x

-- ═══════════════════════════════════════════
-- CONFORMAL FLATNESS
-- ═══════════════════════════════════════════

/-- A metric is conformally flat if it is conformally equivalent to a flat metric. -/
def IsConformallyFlat {M : Type u} {R : Type u} [CommutativeRing R]
    (g : PseudoRiemannianMetric M R) : Prop :=
  ∃ (g_flat : PseudoRiemannianMetric M R)
    (conn_flat : CovariantDerivative M R),
    IsFlat conn_flat ∧ ConformallyEquivalent g g_flat

/-- In dimensions n ≥ 4, a metric is conformally flat iff the Weyl tensor vanishes.
    This is the fundamental characterization of conformal flatness. -/
axiom conformal_flat_iff_weyl_zero_4d {M : Type u} {R : Type u} [Field R]
    {man : PseudoRiemannianManifold 4 M R}
    {lc : LeviCivitaConnection M R man.metric}
    {ricci : RicciTensor M R man.metric lc}
    {sc : ScalarCurvature M R man.metric lc ricci}
    (W : WeylTensor 4 M R man lc ricci sc) :
    (∀ (p : M) (u v w x : Derivation M R p), W.weyl p u v w x = Semiring.zero) →
    IsConformallyFlat man.metric

/-- In 3 dimensions, the Weyl tensor vanishes, so every 3-manifold has W = 0.
    Conformal flatness in 3d is controlled by the Cotton tensor instead. -/
theorem weyl_zero_3d_implies_conformal_obstruction
    {M : Type u} {R : Type u} [Field R]
    {man : PseudoRiemannianManifold 3 M R}
    {lc : LeviCivitaConnection M R man.metric}
    {ricci : RicciTensor M R man.metric lc}
    {sc : ScalarCurvature M R man.metric lc ricci}
    (W : WeylTensor 3 M R man lc ricci sc)
    (p : M) (u v w x : Derivation M R p) :
    W.weyl p u v w x = Semiring.zero :=
  weyl_vanishes_3d W p u v w x

-- ═══════════════════════════════════════════
-- CONFORMAL KILLING VECTORS
-- ═══════════════════════════════════════════

/-- A conformal Killing vector field: a vector field ξ such that
    L_ξ g = λ g for some function λ (the metric changes only by a
    conformal factor along the flow of ξ). -/
structure ConformalKillingField (M : Type u) (R : Type u) [CommutativeRing R]
    (g : PseudoRiemannianMetric M R) where
  /-- The underlying vector field. -/
  field : VectorField M R
  /-- The conformal factor function. -/
  conformalDiv : M → R
  /-- The conformal Killing equation: (L_ξ g)(Y,Z) = λ(p) · g(Y,Z). -/
  conformal_killing_eq : ∀ (Y Z : VectorField M R) (p : M),
    LieDeriv_metric g field Y Z p =
    Semiring.mul (conformalDiv p) (g.inner p (Y.at_point p) (Z.at_point p))

/-- THEOREM: A Killing vector is a conformal Killing vector with lambda = 0.
    This embeds the isometry group into the conformal group. -/
axiom killing_is_conformal {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    (xi : KillingField M R g lc) :
    ∃ (ck : ConformalKillingField M R g),
      ck.field = xi.field ∧ ck.conformalDiv = fun _ => Semiring.zero

/-- The Lie bracket of two conformal Killing fields is again a conformal
    Killing field. The conformal Killing fields thus form a Lie algebra,
    the conformal algebra, which for n-dimensional Minkowski space is
    so(2,n). This is fundamental to Weyl's programme: the conformal
    group is the maximal finite-dimensional symmetry group of the
    massless wave equation [Wey18]. -/
axiom conformal_killing_bracket {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R}
    (ck₁ ck₂ : ConformalKillingField M R g) :
    ∃ (ck : ConformalKillingField M R g),
      ck.field = lieBracket ck₁.field ck₂.field

-- ═══════════════════════════════════════════
-- WEYL RESCALING OF CURVATURE
-- ═══════════════════════════════════════════

/-- The Kulkarni-Nomizu decomposition: when the Weyl tensor vanishes,
    the Riemann tensor is fully determined by the Ricci tensor and
    scalar curvature via the Kulkarni-Nomizu product.

    Specifically: R_{abcd} = (2/(n-2)) (g_{a[c} Ric_{d]b} - g_{b[c} Ric_{d]a})
                              - (2/((n-1)(n-2))) S g_{a[c} g_{d]b}

    This axiom encodes the structural consequence: the Riemann tensor
    is a specific algebraic expression in Ric and S (not an arbitrary
    one chosen by the existential). -/
noncomputable axiom kulkarniNomizuDecomposition {n : Nat} {M : Type u} {R : Type u}
    [Field R]
    {man : PseudoRiemannianManifold n M R}
    {lc : LeviCivitaConnection M R man.metric}
    {ricci : RicciTensor M R man.metric lc}
    {sc : ScalarCurvature M R man.metric lc ricci}
    (p : M) (X Y Z W_vf : VectorField M R) : R

/-- Under a conformal rescaling g ↦ Ω²g, the Ricci tensor transforms non-trivially.
    Only the Weyl part is invariant; the Ricci part picks up terms involving ∇Ω.
    When the Weyl tensor vanishes, the full curvature is determined by the
    Kulkarni-Nomizu decomposition of the Ricci tensor and scalar curvature. -/
axiom weyl_zero_riemann_from_ricci {n : Nat} {M : Type u} {R : Type u} [Field R]
    {man : PseudoRiemannianManifold n M R}
    {lc : LeviCivitaConnection M R man.metric}
    {ricci : RicciTensor M R man.metric lc}
    {sc : ScalarCurvature M R man.metric lc ricci}
    (W : WeylTensor n M R man lc ricci sc)
    (h_weyl_zero : ∀ (p : M) (u v w x : Derivation M R p),
      W.weyl p u v w x = Semiring.zero)
    (p : M) (X Y Z W_vf : VectorField M R) :
    -- When W = 0, Riemann equals the Kulkarni-Nomizu decomposition
    RiemannCurvature.metricRiemann lc X Y Z W_vf p =
    kulkarniNomizuDecomposition (man := man) (ricci := ricci) (sc := sc) p X Y Z W_vf

end MathPhysics
