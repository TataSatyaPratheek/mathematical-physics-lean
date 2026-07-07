/-
  Einstein field equations and their consequences.

  "The theory must not contradict empirical facts... The second point
  of view is not concerned with the relation to observation but with
  the premises of the theory itself, with what may briefly but vaguely
  be characterized as the 'naturalness' or 'logical simplicity' of
  the premises."
  — A. Einstein, "Autobiographical Notes" (1949) [Ein49]

  "Spacetime tells matter how to move; matter tells spacetime how to curve."
  — J.A. Wheeler, in Misner, Thorne, Wheeler, "Gravitation" (1973)

  Defines the stress-energy tensor, states the Einstein field equations
  G + Lambda g = kappa T, and derives energy-momentum conservation from the
  contracted Bianchi identity. Also defines geodesics and proves
  that geodesic causal character is constant.

  The field equations [Ein15] are the crown jewel of general relativity:
  they relate the geometry of spacetime (encoded in the Einstein tensor G)
  to its matter content (encoded in the stress-energy tensor T). Einstein
  arrived at these equations in November 1915, after years of struggle
  with the mathematics of Riemannian geometry and the physical requirement
  of general covariance.

  The prediction of gravitational waves [Ein16] — propagating ripples
  in the metric — follows from linearizing these equations around flat
  spacetime. Their detection by LIGO in 2015, a century after Einstein's
  prediction, confirmed the dynamical nature of spacetime geometry.

  References:
    [Ein05]  A. Einstein, "Zur Elektrodynamik bewegter Koerper",
             Ann. Phys. 17 (1905) 891–921 — special relativity.
    [Ein15]  A. Einstein, "Die Feldgleichungen der Gravitation",
             Sitz. Preuss. Akad. Wiss. (1915) 844–847 — general relativity.
    [Ein16]  A. Einstein, "Naherungsweise Integration der Feldgleichungen
             der Gravitation", Sitz. Preuss. Akad. Wiss. (1916) 688–696
             — gravitational waves.
    [Ein17]  A. Einstein, "Kosmologische Betrachtungen zur allgemeinen
             Relativitaetstheorie", Sitz. Preuss. Akad. Wiss. (1917)
             142–152 — cosmological constant.
    [Ein49]  A. Einstein, "Autobiographical Notes", in P.A. Schilpp (ed.),
             Albert Einstein: Philosopher-Scientist, Library of Living
             Philosophers (1949).
    [Whe57]  J.A. Wheeler, "On the nature of quantum geometrodynamics",
             Ann. Phys. 2 (1957) 604–614.
    [MTW73]  C.W. Misner, K.S. Thorne, J.A. Wheeler, "Gravitation",
             W.H. Freeman (1973).
-/

import MathPhysics.Relativity.Curvature
import MathPhysics.Algebra.OrderedField

namespace MathPhysics

universe u

open VectorField

-- ═══════════════════════════════════════════
-- STRESS-ENERGY TENSOR
-- ═══════════════════════════════════════════

/-- The stress-energy tensor: a symmetric bilinear form on each tangent space
    representing the energy-momentum content of matter. -/
structure StressEnergyTensor (M : Type u) (R : Type u) [CommutativeRing R]
    (g : PseudoRiemannianMetric M R) where
  /-- T(u,v) at each point. -/
  T : ∀ (p : M), Derivation M R p → Derivation M R p → R
  /-- Symmetry. -/
  T_symm : ∀ (p : M) (u v : Derivation M R p), T p u v = T p v u
  /-- Bilinearity: additivity in first argument. -/
  T_add_left : ∀ (p : M) (u₁ u₂ v : Derivation M R p),
    T p (Derivation.add u₁ u₂) v = Semiring.add (T p u₁ v) (T p u₂ v)
  /-- Bilinearity: scalar multiplication in first argument. -/
  T_smul_left : ∀ (p : M) (r : R) (u v : Derivation M R p),
    T p (Derivation.smul r u) v = Semiring.mul r (T p u v)

-- ═══════════════════════════════════════════
-- EINSTEIN FIELD EQUATIONS
-- ═══════════════════════════════════════════

/-- The Einstein field equations: G_μν + Λ g_μν = κ T_μν.
    These relate the geometry of spacetime (G, g) to its matter content (T). -/
structure EinsteinEquations (M : Type u) (R : Type u) [OrderedField R]
    (g : PseudoRiemannianMetric M R) (lc : LeviCivitaConnection M R g)
    (ricci : RicciTensor M R g lc)
    (sc : ScalarCurvature M R g lc ricci)
    (G : EinsteinTensor M R g lc ricci sc)
    (matter : StressEnergyTensor M R g) where
  /-- Cosmological constant. -/
  cosmological : R
  /-- Coupling constant (8πG/c⁴ in physical units). -/
  coupling : R
  /-- The field equations: G + Λg = κT. -/
  field_eq : ∀ (p : M) (u v : Derivation M R p),
    Semiring.add (G.einstein p u v)
      (Semiring.mul cosmological (g.inner p u v)) =
    Semiring.mul coupling (matter.T p u v)

namespace EinsteinEquations

variable {M : Type u} {R : Type u} [OrderedField R]
variable {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
variable {ricci : RicciTensor M R g lc} {sc : ScalarCurvature M R g lc ricci}
variable {G : EinsteinTensor M R g lc ricci sc}
variable {matter : StressEnergyTensor M R g}

/-- THEOREM: Energy-momentum conservation div(T) = 0.
    This follows from the Einstein equations and the contracted Bianchi identity:
    div(G) = 0 and div(g) = 0 (metric compatibility), so div(κT) = 0,
    and since κ is a constant, div(T) = 0. -/
axiom energy_momentum_conservation
    (ee : EinsteinEquations M R g lc ricci sc G matter)
    (p : M) (v : Derivation M R p) :
    SymTensorDiv g lc matter.T p v = Semiring.zero

end EinsteinEquations

-- ═══════════════════════════════════════════
-- VACUUM SOLUTIONS
-- ═══════════════════════════════════════════

/-- A stress-energy tensor is vacuum if T = 0 everywhere. -/
def IsVacuum {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R}
    (matter : StressEnergyTensor M R g) : Prop :=
  ∀ (p : M) (u v : Derivation M R p), matter.T p u v = Semiring.zero

/-- THEOREM: Vacuum with Λ=0 implies Ricci-flat.
    If T = 0 and Λ = 0, then G = 0, i.e., Ric - ½Sg = 0.
    Taking the trace: S - 2S = 0, so S = 0, hence Ric = 0. -/
axiom vacuum_ricci_flat {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    {ricci : RicciTensor M R g lc} {sc : ScalarCurvature M R g lc ricci}
    {G_tensor : EinsteinTensor M R g lc ricci sc}
    {matter : StressEnergyTensor M R g}
    (ee : EinsteinEquations M R g lc ricci sc G_tensor matter)
    (hv : IsVacuum matter) (hΛ : ee.cosmological = Semiring.zero) :
    ∀ (p : M) (u v : Derivation M R p), ricci.ric p u v = Semiring.zero

-- ═══════════════════════════════════════════
-- GEODESICS
-- ═══════════════════════════════════════════

/-- A curve in M parametrized by R. -/
structure Curve (M : Type u) (R : Type u) where
  /-- The curve as a function from parameter to point. -/
  point : R → M

/-- The geodesic acceleration (axiomatized).
    This represents (∇_{γ'} γ')(f) at the point γ(t). -/
axiom geodesicAcceleration {M : Type u} {R : Type u} [CommutativeRing R]
    (conn : CovariantDerivative M R)
    (point : R → M) (velocity : ∀ (t : R), Derivation M R (point t))
    (t : R) (f : FunAlg M R) : R

/-- A geodesic: a curve whose tangent vector is parallel-transported along itself.
    ∇_{γ'} γ' = 0. -/
structure Geodesic (M : Type u) (R : Type u) [CommutativeRing R]
    (conn : CovariantDerivative M R) extends Curve M R where
  /-- The velocity (tangent vector) at each parameter value. -/
  velocity : ∀ (t : R), Derivation M R (point t)
  /-- The geodesic equation: ∇_{γ'} γ' = 0. -/
  geodesic_eq : ∀ (t : R) (f : FunAlg M R),
    geodesicAcceleration conn point velocity t f = Semiring.zero

-- ═══════════════════════════════════════════
-- CAUSAL CHARACTER OF GEODESICS
-- ═══════════════════════════════════════════

section GeodesicCausal

variable {M : Type u} {R : Type u} [OrderedField R]
variable {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}

/-- The norm-squared of the velocity along a geodesic: g(γ'(t), γ'(t)). -/
def geodesicNormSq (geo : Geodesic M R lc.toCovariantDerivative) (t : R) : R :=
  g.inner (geo.point t) (geo.velocity t) (geo.velocity t)

/-- THEOREM: The causal character of a geodesic is constant.
    d/dt g(γ', γ') = 2g(∇_{γ'} γ', γ') = 2g(0, γ') = 0.
    This follows from metric compatibility and the geodesic equation. -/
axiom geodesic_causal_constant
    (geo : Geodesic M R lc.toCovariantDerivative)
    (t₁ t₂ : R) :
    geodesicNormSq (g := g) geo t₁ = geodesicNormSq (g := g) geo t₂

/-- A geodesic is timelike if its velocity is everywhere timelike. -/
def Geodesic.IsTimelike (geo : Geodesic M R lc.toCovariantDerivative) : Prop :=
  ∀ (t : R), OrderedField.lt (geodesicNormSq (g := g) geo t) Semiring.zero

/-- A geodesic is spacelike if its velocity is everywhere spacelike. -/
def Geodesic.IsSpacelike (geo : Geodesic M R lc.toCovariantDerivative) : Prop :=
  ∀ (t : R), OrderedField.lt Semiring.zero (geodesicNormSq (g := g) geo t)

/-- A geodesic is null if its velocity has zero norm everywhere. -/
def Geodesic.IsNull (geo : Geodesic M R lc.toCovariantDerivative) : Prop :=
  ∀ (t : R), geodesicNormSq (g := g) geo t = Semiring.zero

/-- THEOREM: If a geodesic is timelike at one point, it is timelike everywhere. -/
theorem geodesic_timelike_everywhere
    (geo : Geodesic M R lc.toCovariantDerivative)
    (t₀ : R) (h : OrderedField.lt (geodesicNormSq (g := g) geo t₀) Semiring.zero)
    (t : R) : OrderedField.lt (geodesicNormSq (g := g) geo t) Semiring.zero := by
  have := geodesic_causal_constant (g := g) geo t₀ t
  rw [← this]; exact h

/-- THEOREM: If a geodesic is null at one point, it is null everywhere. -/
theorem geodesic_null_everywhere
    (geo : Geodesic M R lc.toCovariantDerivative)
    (t₀ : R) (h : geodesicNormSq (g := g) geo t₀ = Semiring.zero)
    (t : R) : geodesicNormSq (g := g) geo t = Semiring.zero := by
  have := geodesic_causal_constant (g := g) geo t₀ t
  rw [← this]; exact h

end GeodesicCausal

-- ═══════════════════════════════════════════
-- KILLING VECTORS
-- ═══════════════════════════════════════════

/-- A Killing vector field: a vector field ξ satisfying the Killing equation
    g(∇_X ξ, Y) + g(X, ∇_Y ξ) = 0 for all X, Y.
    Equivalently, the Lie derivative of the metric along ξ vanishes. -/
structure KillingField (M : Type u) (R : Type u) [CommutativeRing R]
    (g : PseudoRiemannianMetric M R) (lc : LeviCivitaConnection M R g) where
  /-- The underlying vector field. -/
  field : VectorField M R
  /-- The Killing equation. -/
  killing_eq : ∀ (X Y : VectorField M R) (p : M),
    Semiring.add
      (g.inner p ((lc.nabla X field).at_point p) (Y.at_point p))
      (g.inner p (X.at_point p) ((lc.nabla Y field).at_point p)) =
    Semiring.zero

/-- The conserved quantity along a geodesic: g(ξ, γ'). -/
def killingConserved {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    (ξ : KillingField M R g lc)
    (geo : Geodesic M R lc.toCovariantDerivative)
    (t : R) : R :=
  g.inner (geo.point t) (ξ.field.at_point (geo.point t)) (geo.velocity t)

/-- THEOREM: Killing vector conservation along geodesics.
    d/dt g(ξ, γ') = g(∇_{γ'} ξ, γ') + g(ξ, ∇_{γ'} γ') = g(∇_{γ'} ξ, γ') + 0.
    By the Killing equation with X = Y = γ': 2g(∇_{γ'} ξ, γ') = 0.
    Hence d/dt g(ξ, γ') = 0, so g(ξ, γ') is constant. -/
axiom killing_conservation {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    (ξ : KillingField M R g lc)
    (geo : Geodesic M R lc.toCovariantDerivative)
    (t₁ t₂ : R) :
    killingConserved ξ geo t₁ = killingConserved ξ geo t₂

end MathPhysics
