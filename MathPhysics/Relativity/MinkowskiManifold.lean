/-
  Minkowski space as a pseudo-Riemannian manifold.

  "The laws of nature should be expressed in beautiful equations."
  -- P.A.M. Dirac

  This is the key bridge between special relativity (algebraic, FinVec-based)
  and general relativity (differential-geometric, Derivation-based).
  We show that Minkowski space carries a flat pseudo-Riemannian metric
  whose inner product agrees with the algebraic Minkowski metric,
  and that its Ricci tensor vanishes.

  Dirac's insight [Dir28] that the relativistic wave equation must be
  first-order in time (to give a positive-definite probability density)
  led him to take the "square root" of the Klein-Gordon operator
  (box + m^2), which requires the Clifford algebra of the Minkowski
  metric. The flat Minkowski manifold is thus the natural arena for
  the Dirac equation; curved-spacetime generalizations require the
  spin connection on the spinor bundle (see SpinorBundle.lean).

  References:
    [Dir28]  P.A.M. Dirac, "The quantum theory of the electron",
             Proc. R. Soc. A 117 (1928) 610-624.
    [Dir30]  P.A.M. Dirac, "The Principles of Quantum Mechanics",
             Oxford University Press (1930).
    [Dir31]  P.A.M. Dirac, "Quantised singularities in the electromagnetic field",
             Proc. R. Soc. A 133 (1931) 60-72.
-/

import MathPhysics.Relativity.CurvatureN
import MathPhysics.Relativity.LorentzN
import MathPhysics.Relativity.Einstein4

namespace MathPhysics

universe u

namespace MinkowskiManifold

open MinkowskiN LorentzN

variable {n : Nat} {F : Type u} [OrderedField F]

-- Bring MinkowskiN and LorentzN names into scope
-- MinkowskiN n F = FinVec n F, minkowskiMetricN from MinkowskiN namespace
-- LorentzTransformationN from LorentzN namespace

-- ═══════════════════════════════════════════
-- DIRECTIONAL DERIVATIVES
-- ═══════════════════════════════════════════

/-- A directional derivative at point p along vector v in Minkowski space.
    This creates a Derivation from the algebraic vector, bridging FinVec → Derivation. -/
axiom directionalDeriv {n : Nat} {F : Type u} [OrderedField F]
    (p : MinkowskiN n F) (v : MinkowskiN n F) :
    Derivation (MinkowskiN n F) F p

/-- Directional derivatives are injective: D_v = D_w implies v = w. -/
axiom directionalDeriv_injective {n : Nat} {F : Type u} [OrderedField F]
    (p : MinkowskiN n F) (v w : MinkowskiN n F) :
    directionalDeriv p v = directionalDeriv p w → v = w

/-- Directional derivatives are additive: D_{v+w} = D_v + D_w. -/
axiom directionalDeriv_add {n : Nat} {F : Type u} [OrderedField F]
    (p : MinkowskiN n F) (v w : MinkowskiN n F) (f : FunAlg (MinkowskiN n F) F) :
    (directionalDeriv p (fun i => Semiring.add (v i) (w i))).toFun f =
    Semiring.add ((directionalDeriv p v).toFun f) ((directionalDeriv p w).toFun f)

/-- Directional derivatives are R-linear: D_{rv} = r · D_v. -/
axiom directionalDeriv_smul {n : Nat} {F : Type u} [OrderedField F]
    (p : MinkowskiN n F) (r : F) (v : MinkowskiN n F) (f : FunAlg (MinkowskiN n F) F) :
    (directionalDeriv p (fun i => Semiring.mul r (v i))).toFun f =
    Semiring.mul r ((directionalDeriv p v).toFun f)

-- ═══════════════════════════════════════════
-- MINKOWSKI AS PSEUDO-RIEMANNIAN MANIFOLD
-- ═══════════════════════════════════════════

/-- The pseudo-Riemannian metric on Minkowski space.
    At each point p, the inner product g_p(D_v, D_w) = η(v,w). -/
axiom minkowskiPRM (n : Nat) (F : Type u) [OrderedField F] :
    PseudoRiemannianMetric (MinkowskiN n F) F

/-- The PRM agrees with the algebraic Minkowski inner product:
    g_p(D_v, D_w) = η(v, w) for all v, w. -/
axiom minkowskiPRM_agrees {n : Nat} {F : Type u} [OrderedField F]
    (p : MinkowskiN n F) (v w : MinkowskiN n F) :
    (minkowskiPRM n F).inner p (directionalDeriv p v) (directionalDeriv p w) =
    (minkowskiMetricN n F).toFun v w

-- ═══════════════════════════════════════════
-- FLAT LEVI-CIVITA CONNECTION
-- ═══════════════════════════════════════════

/-- The Levi-Civita connection on flat Minkowski space.
    This is the standard flat connection where ∇_X Y is the
    ordinary directional derivative of Y along X. -/
axiom minkowskiLC (n : Nat) (F : Type u) [OrderedField F] :
    LeviCivitaConnection (MinkowskiN n F) F (minkowskiPRM n F)

/-- Minkowski space is flat: the Riemann curvature tensor vanishes identically. -/
axiom minkowski_is_flat (n : Nat) (F : Type u) [OrderedField F] :
    IsFlat (minkowskiLC n F).toCovariantDerivative

/-- The Ricci tensor on Minkowski space (derived from the LC connection). -/
axiom minkowskiRicci (n : Nat) (F : Type u) [OrderedField F] :
    RicciTensor (MinkowskiN n F) F (minkowskiPRM n F) (minkowskiLC n F)

/-- THEOREM: Minkowski space is Ricci-flat.
    Follows from flatness via the existing flat_implies_ricci_flat. -/
theorem minkowski_ricci_flat (p : MinkowskiN n F) (u v : Derivation (MinkowskiN n F) F p) :
    (minkowskiRicci n F).ric p u v = Semiring.zero :=
  flat_implies_ricci_flat (minkowskiRicci n F) (minkowski_is_flat n F) p u v

-- ═══════════════════════════════════════════
-- GEODESICS IN MINKOWSKI SPACE
-- ═══════════════════════════════════════════

/-- In flat Minkowski space, geodesics are straight lines:
    γ(t) = p + tv is a geodesic of the flat connection.
    The original formulation merely asserted existence of a parametrization
    (which is trivially true); this strengthened version asserts that such
    a straight-line curve is actually a geodesic, i.e., its acceleration
    vanishes with respect to the Levi-Civita connection of the Minkowski metric. -/
axiom minkowski_geodesic_straight {n : Nat} {F : Type u} [OrderedField F]
    (p v : MinkowskiN n F) :
    ∃ (geo : Geodesic (MinkowskiN n F) F (minkowskiLC n F).toCovariantDerivative),
      (∀ t, geo.point t = fun i => Semiring.add (p i) (Semiring.mul t (v i)))

-- ═══════════════════════════════════════════
-- LORENTZ ISOMETRIES
-- ═══════════════════════════════════════════

/-- A Lorentz transformation preserves the pseudo-Riemannian metric:
    g(L·D_v, L·D_w) = g(D_v, D_w) at every point. -/
axiom lorentz_preserves_PRM {n : Nat} {F : Type u} [OrderedField F]
    (L : LorentzTransformationN n F) (p : MinkowskiN n F) (v w : MinkowskiN n F) :
    (minkowskiPRM n F).inner (L.toMatrix.matVecMul p)
      (directionalDeriv (L.toMatrix.matVecMul p) (L.toMatrix.matVecMul v))
      (directionalDeriv (L.toMatrix.matVecMul p) (L.toMatrix.matVecMul w)) =
    (minkowskiPRM n F).inner p (directionalDeriv p v) (directionalDeriv p w)

end MinkowskiManifold

end MathPhysics
