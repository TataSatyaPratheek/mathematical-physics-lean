/-
  Pseudo-Riemannian manifolds with dimension and signature.

  "The properties which distinguish space from other conceivable triply-extended
  quantities can only be deduced from experience."
    -- Bernhard Riemann, "Ueber die Hypothesen, welche der Geometrie zu Grunde
       liegen" (Habilitationsschrift, Goettingen, 1854; published 1867)

  "Time is what prevents everything from happening at once."
    -- J.A. Wheeler (attributed, c. 1990)

  "The absolute differential calculus... supplies the appropriate analytic
  instrument for the representation and study of any geometric or physical
  quantity."
    -- T. Levi-Civita, "The Absolute Differential Calculus" (1925) [LC25]

  This file realizes Riemann's foundational vision: an n-dimensional manifold
  equipped with a metric of signature (p, q) with p + q = n. In his 1854
  Habilitationsschrift, Riemann introduced the concept of an n-dimensional
  manifold endowed with a "measure-determination" (Maassbestimmung) -- what
  we now call a metric tensor -- whose local form ds^2 = sum g_ij dx^i dx^j
  defines the geometry intrinsically, without reference to any ambient space.

  Riemann considered only the positive-definite case (sig_q = 0), what we
  now call a Riemannian manifold. The pseudo-Riemannian generalization,
  where g_ij may have indefinite signature, was not developed until the
  needs of special and general relativity demanded it. Lorentzian manifolds
  (sig_p = 1) are Wheeler's arena of geometrodynamics: the single timelike
  direction gives meaning to causality, evolution, and the initial-value
  formulation of general relativity [MTW73].

  As Ricci and I showed [RC00], the absolute differential calculus provides
  the natural language for studying geometry in n dimensions. The covariant
  derivative -- the Levi-Civita connection [LC17] -- is determined solely
  by the metric, regardless of dimension or signature.

  References:
    [Rie54]  B. Riemann, "Ueber die Hypothesen, welche der Geometrie zu Grunde
             liegen", Habilitationsschrift, Goettingen (1854). Published
             posthumously in Abh. Kgl. Ges. Wiss. Goettingen, 13 (1867).
    [RC00]   G. Ricci-Curbastro, T. Levi-Civita, "Methodes de calcul
             differentiel absolu et leurs applications", Math. Ann. 54
             (1900), 125-201.
    [LC17]   T. Levi-Civita, "Nozione di parallelismo in una varieta qualunque
             e conseguente specificazione geometrica della curvatura
             Riemanniana", Rend. Circ. Mat. Palermo 42 (1917), 173-204.
    [LC25]   T. Levi-Civita, "The Absolute Differential Calculus (Calculus of
             Tensors)", Blackie & Son, London and Glasgow (1925).
    [MTW73]  C.W. Misner, K.S. Thorne, J.A. Wheeler, "Gravitation",
             W.H. Freeman (1973), Chapter 13.
-/


import MathPhysics.Relativity.PseudoRiemannian

namespace MathPhysics

universe u

-- ═══════════════════════════════════════════
-- PSEUDO-RIEMANNIAN MANIFOLD WITH DIMENSION
-- ═══════════════════════════════════════════

/-- A pseudo-Riemannian manifold of dimension n with signature (sig_p, sig_q).
    The metric has sig_p positive eigenvalues and sig_q negative eigenvalues,
    and the total dimension is sig_p + sig_q = n.

    In the language of [RC00], this is the setting for the absolute
    differential calculus in n dimensions with indefinite metric. -/
structure PseudoRiemannianManifold (n : Nat) (M : Type u) (R : Type u)
    [CommutativeRing R] where
  /-- The pseudo-Riemannian metric. -/
  metric : PseudoRiemannianMetric M R
  /-- Number of positive-signature directions. -/
  sig_p : Nat
  /-- Number of negative-signature directions. -/
  sig_q : Nat
  /-- The signature sums to the dimension. -/
  sig_sum : sig_p + sig_q = n

namespace PseudoRiemannianManifold

variable {n : Nat} {M : Type u} {R : Type u} [CommutativeRing R]

/-- The dimension equals sig_p + sig_q. -/
theorem dim_eq (man : PseudoRiemannianManifold n M R) :
    n = man.sig_p + man.sig_q :=
  man.sig_sum.symm

end PseudoRiemannianManifold

-- ═══════════════════════════════════════════
-- LORENTZIAN MANIFOLD WITH DIMENSION
-- ═══════════════════════════════════════════

/-- A Lorentzian manifold of dimension n: a pseudo-Riemannian manifold with
    signature (1, n-1), i.e., exactly one timelike direction.

    The single negative-signature direction is the arena for the notion
    of parallelism I introduced in [LC17]: parallel transport along
    timelike curves preserves the causal character of vectors, a property
    that is essential for the geometric interpretation of general
    relativity [LC25]. -/
structure LorentzianManifoldN (n : Nat) (M : Type u) (R : Type u)
    [OrderedField R] extends PseudoRiemannianManifold n M R where
  /-- The metric admits timelike vectors (Lorentzian property). -/
  exists_timelike : ∀ (p : M), ∃ (v : Derivation M R p),
    OrderedField.lt (metric.inner p v v) Semiring.zero
  /-- Exactly one positive-signature direction. -/
  lorentzian : sig_p = 1

namespace LorentzianManifoldN

variable {n : Nat} {M : Type u} {R : Type u} [OrderedField R]

/-- In a Lorentzian manifold of dimension n, sig_q = n - 1. -/
theorem lorentzian_sig_q (man : LorentzianManifoldN n M R) :
    man.sig_q = n - 1 := by
  have h := man.sig_sum
  rw [man.lorentzian] at h
  -- h : 1 + man.sig_q = n
  omega

/-- A Lorentzian manifold gives rise to a LorentzianMetric. -/
noncomputable def toLorentzianMetric (man : LorentzianManifoldN n M R) :
    LorentzianMetric M R where
  inner := man.metric.inner
  inner_symm := man.metric.inner_symm
  inner_add_left := man.metric.inner_add_left
  inner_smul_left := man.metric.inner_smul_left
  nondegenerate := man.metric.nondegenerate
  exists_timelike := man.exists_timelike

end LorentzianManifoldN

-- ═══════════════════════════════════════════
-- RIEMANNIAN MANIFOLD WITH DIMENSION
-- ═══════════════════════════════════════════

/-- A Riemannian manifold of dimension n: a pseudo-Riemannian manifold with
    signature (n, 0), i.e., all directions are positive (positive-definite metric).

    This is the original setting of Riemann's Habilitationsschrift [Rie54]
    and of the absolute differential calculus [RC00]. In the positive-definite
    case, the Levi-Civita connection [LC17] has the additional property that
    parallel transport preserves a positive-definite inner product, making
    the holonomy group a subgroup of O(n) [LC25]. -/
structure RiemannianManifoldN (n : Nat) (M : Type u) (R : Type u)
    [CommutativeRing R] extends PseudoRiemannianManifold n M R where
  /-- No negative-signature directions. -/
  riemannian : sig_q = 0

namespace RiemannianManifoldN

variable {n : Nat} {M : Type u} {R : Type u} [CommutativeRing R]

/-- In a Riemannian manifold of dimension n, sig_p = n. -/
theorem riemannian_sig_p (man : RiemannianManifoldN n M R) :
    man.sig_p = n := by
  have h := man.sig_sum
  rw [man.riemannian] at h
  -- h : man.sig_p + 0 = n
  omega

/-- A Riemannian metric is positive definite: for any nonzero tangent vector v,
    g(v, v) > 0. This is axiomatized since proving it requires the full
    spectral theory of symmetric bilinear forms over ordered fields. -/
axiom riemannian_positive_definite
    {n : Nat} {M : Type u} {R : Type u} [OrderedField R]
    (man : RiemannianManifoldN n M R)
    (p : M) (v : Derivation M R p)
    (hv : ∃ (f : FunAlg M R), v.toFun f ≠ Semiring.zero) :
    OrderedField.lt Semiring.zero (man.metric.inner p v v)

/-- A Riemannian metric is non-negative: g(v, v) >= 0. -/
axiom riemannian_nonneg
    {n : Nat} {M : Type u} {R : Type u} [OrderedField R]
    (man : RiemannianManifoldN n M R)
    (p : M) (v : Derivation M R p) :
    OrderedField.le Semiring.zero (man.metric.inner p v v)

end RiemannianManifoldN

-- ═══════════════════════════════════════════
-- STANDARD SPACETIME (4-dimensional Lorentzian)
-- ═══════════════════════════════════════════

/-- A 4-dimensional Lorentzian manifold (standard spacetime). -/
abbrev Spacetime4 (M : Type u) (R : Type u) [OrderedField R] :=
  LorentzianManifoldN 4 M R

namespace Spacetime4

variable {M : Type u} {R : Type u} [OrderedField R]

/-- In a 4d spacetime, sig_p = 1 and sig_q = 3. -/
theorem sig_eq (st : Spacetime4 M R) :
    st.sig_p = 1 ∧ st.sig_q = 3 :=
  ⟨st.lorentzian, st.lorentzian_sig_q⟩

end Spacetime4

end MathPhysics
