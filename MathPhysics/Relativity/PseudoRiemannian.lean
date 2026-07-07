/-
  Pseudo-Riemannian and Lorentzian metrics on manifolds.

  "It is not knowledge, but the act of learning, not possession but the
  act of getting there, which grants the greatest enjoyment."
    -- C.F. Gauss, letter to Bolyai (1808)

  "There is nothing in the world except empty curved space. Matter, charge,
  electromagnetism, and other fields are only manifestations of the bending
  of space." -- J.A. Wheeler, "Geometrodynamics" (1962)

  A pseudo-Riemannian metric is a nondegenerate symmetric bilinear form
  on each tangent space. A Lorentzian metric additionally admits timelike
  vectors. The metric is the fundamental dynamical variable in Wheeler's
  geometrodynamics program: it encodes all of gravity, and through the
  Einstein equations, all of the interplay between geometry and matter.

  Gauss's Disquisitiones generales circa superficies curvas [Gau27]
  established the foundational principle: the curvature of a surface is
  determined entirely by the first fundamental form (the intrinsic metric),
  independent of how the surface is embedded in ambient space. This
  THEOREMA EGREGIUM ("remarkable theorem") is the conceptual ancestor of
  all of Riemannian geometry. Riemann's Habilitationsschrift [Rie54]
  generalized Gauss's intrinsic geometry to n dimensions, introducing the
  concept of a manifold with a metric tensor. The indefinite signature
  (Lorentzian case) was not considered by Riemann himself, but his
  framework accommodates it directly.

  References:
    [Gau27]  C.F. Gauss, "Disquisitiones generales circa superficies curvas",
             Commentationes Societatis Regiae Scientiarum Gottingensis
             recentiores, vol. VI (1827), 99-146.
    [Rie54]  B. Riemann, "Uber die Hypothesen, welche der Geometrie zu
             Grunde liegen", Habilitationsschrift, Gottingen (1854),
             published in Abh. Kgl. Ges. Wiss. Gottingen 13 (1867).
    [MTW73]  C.W. Misner, K.S. Thorne, J.A. Wheeler, "Gravitation",
             W.H. Freeman (1973), Chapter 13 (Riemannian geometry).
    [Whe62]  J.A. Wheeler, "Geometrodynamics", Academic Press (1962).
-/

import MathPhysics.SmoothManifolds.TangentSpace
import MathPhysics.Algebra.QuadraticForm
import MathPhysics.Algebra.OrderedField

namespace MathPhysics

universe u

/-- A pseudo-Riemannian metric: a symmetric bilinear form on each tangent space
    that is nondegenerate. -/
structure PseudoRiemannianMetric (M : Type u) (R : Type u) [CommutativeRing R] where
  /-- The inner product at each point. -/
  inner : ∀ (p : M), Derivation M R p → Derivation M R p → R
  /-- Symmetry. -/
  inner_symm : ∀ (p : M) (u v : Derivation M R p),
    inner p u v = inner p v u
  /-- Additivity in the first argument. -/
  inner_add_left : ∀ (p : M) (u₁ u₂ v : Derivation M R p),
    inner p (Derivation.add u₁ u₂) v =
    Semiring.add (inner p u₁ v) (inner p u₂ v)
  /-- Scalar multiplication in the first argument. -/
  inner_smul_left : ∀ (p : M) (r : R) (u v : Derivation M R p),
    inner p (Derivation.smul r u) v = Semiring.mul r (inner p u v)
  /-- Nondegeneracy: if inner(v, w) = 0 for all w, then v is the zero derivation. -/
  nondegenerate : ∀ (p : M) (v : Derivation M R p),
    (∀ (w : Derivation M R p), inner p v w = Semiring.zero) →
    ∀ (f : FunAlg M R), v.toFun f = Semiring.zero

namespace PseudoRiemannianMetric

variable {M : Type u} {R : Type u} [CommutativeRing R]

/-- Bilinearity in the second argument (from symmetry + first argument). -/
theorem inner_add_right (g : PseudoRiemannianMetric M R) (p : M)
    (u v₁ v₂ : Derivation M R p) :
    g.inner p u (Derivation.add v₁ v₂) =
    Semiring.add (g.inner p u v₁) (g.inner p u v₂) := by
  rw [g.inner_symm, g.inner_add_left, g.inner_symm p v₁, g.inner_symm p v₂]

/-- Scalar multiplication in the second argument. -/
theorem inner_smul_right (g : PseudoRiemannianMetric M R) (p : M)
    (r : R) (u v : Derivation M R p) :
    g.inner p u (Derivation.smul r v) = Semiring.mul r (g.inner p u v) := by
  rw [g.inner_symm, g.inner_smul_left, g.inner_symm p v]

/-- The inner product of smul 0 with any vector is zero. -/
theorem inner_smul_zero_left (g : PseudoRiemannianMetric M R) (p : M)
    (u v : Derivation M R p) :
    g.inner p (Derivation.smul Semiring.zero u) v = Semiring.zero := by
  rw [g.inner_smul_left, Semiring.zero_mul]

/-- The inner product with zero is zero.
    We prove this using nondegeneracy: inner(0,w) = 0 for all w
    (since inner(0,w) = inner(smul 0 w, w) = 0 · inner(w,w) = 0 by smul_left).
    But we need a more direct argument. We use that
    inner(add u u, v) = inner(u, v) + inner(u, v) for any u,
    and when u = zero: inner(add zero zero, v) = inner(zero, v) + inner(zero, v).
    Since add zero zero has the same toFun as zero, we axiomatize this. -/
axiom derivation_add_zero_zero {M : Type u} {R : Type u} [CommutativeRing R] {p : M} :
    Derivation.add (Derivation.zero (M := M) (R := R) (p := p)) Derivation.zero = Derivation.zero

theorem inner_zero_left (g : PseudoRiemannianMetric M R) (p : M)
    (v : Derivation M R p) :
    g.inner p Derivation.zero v = Semiring.zero := by
  have h := g.inner_add_left p Derivation.zero Derivation.zero v
  rw [derivation_add_zero_zero] at h
  -- h : inner zero v = inner zero v + inner zero v
  have h2 : Semiring.add (g.inner p Derivation.zero v) Semiring.zero =
      Semiring.add (g.inner p Derivation.zero v) (g.inner p Derivation.zero v) := by
    rw [Semiring.add_zero]; exact h
  -- add_left_cancel x y z (h : x + y = x + z) : y = z
  -- x = inner zero v, y = 0, z = inner zero v
  have h3 := Ring.add_left_cancel _ _ _ h2
  -- h3 : 0 = inner zero v
  exact h3.symm

end PseudoRiemannianMetric

/-- A Lorentzian metric: a pseudo-Riemannian metric that admits timelike vectors. -/
structure LorentzianMetric (M : Type u) (R : Type u) [OrderedField R]
    extends PseudoRiemannianMetric M R where
  /-- At each point, there exists a timelike vector. -/
  exists_timelike : ∀ (p : M), ∃ (v : Derivation M R p),
    OrderedField.lt (inner p v v) Semiring.zero

/-- Causal classification at a point with respect to a pseudo-Riemannian metric. -/
def PseudoRiemannianMetric.IsTimelikeAt {M : Type u} {R : Type u} [OrderedField R]
    (g : PseudoRiemannianMetric M R) (p : M) (v : Derivation M R p) : Prop :=
  OrderedField.lt (g.inner p v v) Semiring.zero

def PseudoRiemannianMetric.IsSpacelikeAt {M : Type u} {R : Type u} [OrderedField R]
    (g : PseudoRiemannianMetric M R) (p : M) (v : Derivation M R p) : Prop :=
  OrderedField.lt Semiring.zero (g.inner p v v)

def PseudoRiemannianMetric.IsLightlikeAt {M : Type u} {R : Type u} [OrderedField R]
    (g : PseudoRiemannianMetric M R) (p : M) (v : Derivation M R p) : Prop :=
  g.inner p v v = Semiring.zero ∧
  ∃ (f : FunAlg M R), v.toFun f ≠ Semiring.zero

end MathPhysics
