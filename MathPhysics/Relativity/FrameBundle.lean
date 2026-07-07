/-
  Frame bundles and their connection to general relativity.

  "The purely algebraic theory of a semi-simple Lie group is one of the
  most beautiful and complete chapters of algebra."
  -- Elie Cartan, "Les groupes de transformations continus, infinis, simples" (1909)

  The frame bundle FM of a manifold M is a principal GL(n)-bundle whose
  fibres are ordered bases (frames) of the tangent space. For a
  pseudo-Riemannian manifold, restricting to orthonormal frames gives
  an O(1,n-1)-bundle. The Levi-Civita connection arises as a principal
  connection on this orthonormal frame bundle.

  Cartan's method of moving frames (repere mobile) is the natural
  language for the frame bundle. The connection 1-form on the frame
  bundle is a Lie-algebra-valued form, and the curvature arises as
  its exterior covariant derivative. Cartan's generalized spaces [Car22]
  provided the geometric framework for Einstein's general relativity,
  and the symmetric spaces [Car25] gave a complete classification of
  homogeneous Riemannian geometries via Lie-theoretic data.

  References:
    [Car22]  E. Cartan, "Sur les espaces generalises et la theorie de la
             relativite", C. R. Acad. Sci. Paris 174 (1922) 734-737.
    [Car25]  E. Cartan, "Sur une classe remarquable d'espaces de Riemann",
             Bull. Soc. Math. France 54 (1926) 214-264; 55 (1927) 114-134.
-/

import MathPhysics.FibreBundles.Connection
import MathPhysics.Relativity.Geodesics
import MathPhysics.Algebra.Representation

namespace MathPhysics

universe u

namespace FrameBundle

variable {M : Type u} {R : Type u} [CommutativeRing R]

-- ═══════════════════════════════════════════
-- FRAMES
-- ═══════════════════════════════════════════

/-- A frame at point p: an ordered collection of n derivations (basis vectors)
    at p. This is an element of the fibre of the frame bundle over p. -/
structure Frame (M : Type u) (R : Type u) [CommutativeRing R]
    (n : Nat) (p : M) where
  /-- The basis vectors: n derivations at p. -/
  basis : Fin n → Derivation M R p

/-- An orthonormal frame with respect to a pseudo-Riemannian metric:
    g(eᵢ, eⱼ) = ηᵢⱼ where η is the Minkowski metric signature. -/
structure OrthonormalFrame (M : Type u) (R : Type u) [CommutativeRing R]
    (n : Nat) (p : M) (g : PseudoRiemannianMetric M R)
    extends Frame M R n p where
  /-- Orthonormality: g(eᵢ, eⱼ) = ηᵢⱼ. -/
  orthonormal : ∀ (i j : Fin n),
    g.inner p (basis i) (basis j) =
    if i.val = 0 ∧ j.val = 0 then Ring.neg Semiring.one
    else if i = j then Semiring.one
    else Semiring.zero

-- ═══════════════════════════════════════════
-- FRAME BUNDLE TOTAL SPACE
-- ═══════════════════════════════════════════

/-- The total space of the frame bundle: pairs (point, frame at that point). -/
structure FrameBundleTotal (M : Type u) (R : Type u) [CommutativeRing R] (n : Nat) where
  /-- The base point. -/
  basePoint : M
  /-- The frame at that point. -/
  frame : Frame M R n basePoint

/-- The total space of the orthonormal frame bundle. -/
structure OrthonormalFrameBundleTotal (M : Type u) (R : Type u) [CommutativeRing R]
    (n : Nat) (g : PseudoRiemannianMetric M R) where
  /-- The base point. -/
  basePoint : M
  /-- The orthonormal frame at that point. -/
  frame : OrthonormalFrame M R n basePoint g

-- ═══════════════════════════════════════════
-- CONNECTION ↔ COVARIANT DERIVATIVE
-- ═══════════════════════════════════════════

/-- A principal connection on the frame bundle induces a covariant derivative.
    This is the fundamental theorem linking the principal bundle perspective
    (gauge theory) with the GR perspective (covariant derivatives). -/
axiom connection_induces_nabla {M : Type u} {R : Type u} [CommutativeRing R]
    {n : Nat}
    {g : PseudoRiemannianMetric M R}
    -- Given a principal connection on the orthonormal frame bundle
    -- (abstractly: the connection data)
    (conn_data : ∀ (p : M), OrthonormalFrame M R n p g → OrthonormalFrame M R n p g) :
    -- It induces a covariant derivative on M
    CovariantDerivative M R

/-- The Levi-Civita connection arises from a principal connection on the
    orthonormal frame bundle that is torsion-free. -/
axiom levi_civita_is_principal {M : Type u} {R : Type u} [CommutativeRing R]
    {n : Nat}
    {g : PseudoRiemannianMetric M R}
    (lc : LeviCivitaConnection M R g) :
    -- The LC connection comes from frame bundle transport
    ∃ (transport : ∀ (p : M), OrthonormalFrame M R n p g → OrthonormalFrame M R n p g),
      connection_induces_nabla transport = lc.toCovariantDerivative

/-- The curvature of the principal connection on the frame bundle
    corresponds to the Riemann curvature tensor.
    A flat Levi-Civita connection implies the frame bundle has trivial holonomy:
    parallel transport of any frame around a closed loop returns the same frame. -/
axiom principal_curvature_is_riemann {M : Type u} {R : Type u} [CommutativeRing R]
    {n : Nat}
    {g : PseudoRiemannianMetric M R}
    (lc : LeviCivitaConnection M R g)
    (h_flat : IsFlat lc.toCovariantDerivative) :
    -- Flat connection ⟹ frame bundle holonomy is trivial:
    -- parallel transporting any basis vector around any loop returns it unchanged
    ∀ (loop : Curve M R) (t₀ t₁ : R)
      (h_closed : loop.point t₁ = loop.point t₀)
      (fr : Frame M R n (loop.point t₀)) (i : Fin n) (f : FunAlg M R),
      (holonomy lc.toCovariantDerivative loop t₀ t₁ h_closed (fr.basis i)).toFun f =
      (fr.basis i).toFun f

-- ═══════════════════════════════════════════
-- FRAME TRANSFORMATIONS
-- ═══════════════════════════════════════════

/-- A frame transformation: a function on derivations acting on frames.
    In the full theory this would be an element of GL(n,R) acting on the
    frame bundle fibre via its vector representation. -/
def frameTransform {n : Nat} {p : M} (A : Derivation M R p → Derivation M R p)
    (fr : Frame M R n p) : Frame M R n p where
  basis := fun i => A (fr.basis i)

/-- The identity transformation preserves frames. -/
theorem frameTransform_id {n : Nat} {p : M} (fr : Frame M R n p) :
    frameTransform id fr = fr := rfl

end FrameBundle

end MathPhysics
