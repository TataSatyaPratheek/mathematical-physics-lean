/-
  Dimension-dependent curvature results.

  "It is not knowledge, but the act of learning, not possession but the
  act of getting there, which grants the greatest enjoyment."
    -- C.F. Gauss, letter to Bolyai (1808)

  "Few, but ripe." (Pauca sed matura.)
    -- C.F. Gauss, personal motto

  The Weyl tensor (trace-free part of Riemann), and key results:
  - In n=3, the Weyl tensor vanishes identically.
  - In n=2, Riemann is determined by scalar curvature.
  - In n=2, the Einstein tensor vanishes.
  - In n=3, vacuum implies flatness.

  These are stated as axioms since the proofs require index
  computations with a basis that we cannot easily perform
  in a coordinate-free formulation.

  Gauss [Gau27] showed that in two dimensions, a single scalar function
  (the Gaussian curvature K) suffices to characterize the intrinsic
  geometry. Riemann [Rie54] generalized this to n dimensions via the
  sectional curvature. The decomposition of the Riemann tensor into Weyl,
  Ricci, and scalar parts generalizes Gauss's insight to higher dimensions.
  The Weyl tensor measures conformal curvature -- the part that persists
  under conformal rescaling -- and its vanishing in n <= 3 explains why
  low-dimensional gravity has no propagating degrees of freedom.

  Christoffel [Chr69] first computed the transformation law for what
  are now called the Christoffel symbols, enabling explicit curvature
  calculations in arbitrary coordinates.

  References:
    [Gau27]  C.F. Gauss, "Disquisitiones generales circa superficies curvas",
             Commentationes Societatis Regiae Scientiarum Gottingensis
             recentiores, vol. VI (1827), 99-146.
    [Rie54]  B. Riemann, "Ueber die Hypothesen, welche der Geometrie zu
             Grunde liegen", Habilitationsschrift, Goettingen (1854),
             published in Abh. Kgl. Ges. Wiss. Goettingen 13 (1867).
    [Chr69]  E.B. Christoffel, "Ueber die Transformation der homogenen
             Differentialausdruecke zweiten Grades", J. reine angew. Math.
             70 (1869), 46-70.
-/

import MathPhysics.Relativity.Curvature
import MathPhysics.Relativity.PseudoRiemannianN

namespace MathPhysics

universe u

open VectorField

-- ═══════════════════════════════════════════
-- WEYL TENSOR
-- ═══════════════════════════════════════════

/-- The trace of the Weyl tensor: contraction over the first and third indices.
    W^a_{uav} = 0 for any u, v. Axiomatized since it requires a basis/trace mechanism. -/
noncomputable axiom weylTrace (n : Nat) (M : Type u) (R : Type u) [Field R]
    (man : PseudoRiemannianManifold n M R)
    (lc : LeviCivitaConnection M R man.metric)
    (ricci : RicciTensor M R man.metric lc)
    (sc : ScalarCurvature M R man.metric lc ricci)
    (p : M) (u v : Derivation M R p) : R

/-- The Weyl tensor: the trace-free (conformal) part of the Riemann tensor.
    W(X,Y,Z,W) = R(X,Y,Z,W) - (corrections involving Ricci and scalar curvature).
    In n dimensions:
      W = R - 2/(n-2) (Ric ∧ g) + 2/((n-1)(n-2)) S (g ∧ g)
    where ∧ denotes the Kulkarni-Nomizu product.
    The Weyl tensor is conformally invariant and completely trace-free. -/
structure WeylTensor (n : Nat) (M : Type u) (R : Type u) [Field R]
    (man : PseudoRiemannianManifold n M R)
    (lc : LeviCivitaConnection M R man.metric)
    (ricci : RicciTensor M R man.metric lc)
    (sc : ScalarCurvature M R man.metric lc ricci) where
  /-- The Weyl tensor evaluated at a point on four tangent vectors. -/
  weyl : ∀ (p : M), Derivation M R p → Derivation M R p →
    Derivation M R p → Derivation M R p → R
  /-- Antisymmetry in the first pair: W(u,v,w,x) = -W(v,u,w,x). -/
  weyl_antisymm_12 : ∀ (p : M) (u v w x : Derivation M R p),
    weyl p u v w x = Ring.neg (weyl p v u w x)
  /-- Antisymmetry in the second pair: W(u,v,w,x) = -W(u,v,x,w). -/
  weyl_antisymm_34 : ∀ (p : M) (u v w x : Derivation M R p),
    weyl p u v w x = Ring.neg (weyl p u v x w)
  /-- Pair symmetry: W(u,v,w,x) = W(w,x,u,v). -/
  weyl_pair_symm : ∀ (p : M) (u v w x : Derivation M R p),
    weyl p u v w x = weyl p w x u v
  /-- Trace-free property: the contraction of the Weyl tensor over any
      pair of indices vanishes. The Weyl tensor satisfies W^a_{uav} = 0,
      stated via the axiomatized trace operation. -/
  weyl_trace_free : ∀ (p : M) (u v : Derivation M R p),
    weylTrace n M R man lc ricci sc p u v = Semiring.zero

-- ═══════════════════════════════════════════
-- DIMENSION-DEPENDENT CURVATURE RESULTS
-- ═══════════════════════════════════════════

/-- In 3 dimensions, the Weyl tensor vanishes identically.
    This is because the Weyl tensor has (n^2)(n^2-1)/12 - n(n+1)/2 independent
    components, which equals 0 when n=3.
    Consequently, in 3d the Riemann tensor is fully determined by
    the Ricci tensor and scalar curvature. -/
axiom weyl_vanishes_3d
    {M : Type u} {R : Type u} [Field R]
    {man : PseudoRiemannianManifold 3 M R}
    {lc : LeviCivitaConnection M R man.metric}
    {ricci : RicciTensor M R man.metric lc}
    {sc : ScalarCurvature M R man.metric lc ricci}
    (W : WeylTensor 3 M R man lc ricci sc)
    (p : M) (u v w x : Derivation M R p) :
    W.weyl p u v w x = Semiring.zero

/-- In 2 dimensions, the Riemann tensor is completely determined by
    the scalar curvature:
      R(X,Y,Z,W) = S/2 · (g(X,Z)g(Y,W) - g(X,W)g(Y,Z))
    where S is the scalar curvature. This is because a 2d manifold
    has only one independent component of curvature. -/
axiom riemann_2d_scalar
    {M : Type u} {R : Type u} [Field R]
    {man : PseudoRiemannianManifold 2 M R}
    {lc : LeviCivitaConnection M R man.metric}
    {ricci : RicciTensor M R man.metric lc}
    {sc : ScalarCurvature M R man.metric lc ricci}
    (p : M) (X Y Z W : VectorField M R) :
    let g := man.metric
    RiemannCurvature.metricRiemann lc X Y Z W p =
    Semiring.mul
      (Semiring.mul
        (Field.field_inv (Semiring.add (Semiring.one : R) Semiring.one))
        (sc.scalar p))
      (Semiring.add
        (Semiring.mul (g.inner p (X.at_point p) (Z.at_point p))
                      (g.inner p (Y.at_point p) (W.at_point p)))
        (Ring.neg
          (Semiring.mul (g.inner p (X.at_point p) (W.at_point p))
                        (g.inner p (Y.at_point p) (Z.at_point p)))))

/-- In 2 dimensions, the Einstein tensor G = Ric - (1/2)Sg vanishes identically.
    This is because in 2d, Ric = (S/2)g (the Ricci tensor is pure trace),
    so G = (S/2)g - (S/2)g = 0.
    This means the Einstein equations are vacuous in 2d:
    there are no dynamical degrees of freedom for gravity. -/
axiom einstein_vanishes_2d
    {M : Type u} {R : Type u} [Field R]
    {man : PseudoRiemannianManifold 2 M R}
    {lc : LeviCivitaConnection M R man.metric}
    {ricci : RicciTensor M R man.metric lc}
    {sc : ScalarCurvature M R man.metric lc ricci}
    (G : EinsteinTensor M R man.metric lc ricci sc)
    (p : M) (u v : Derivation M R p) :
    G.einstein p u v = Semiring.zero

/-- In 3 dimensions, vacuum (Ric = 0) implies flatness (Riem = 0).
    Since the Weyl tensor vanishes in 3d, the full Riemann tensor is
    determined by the Ricci tensor and scalar curvature.
    If Ric = 0, then S = 0 (since S is the trace of Ric), and therefore
    the entire Riemann tensor vanishes. -/
axiom vacuum_3d_flat
    {M : Type u} {R : Type u} [Field R]
    {man : PseudoRiemannianManifold 3 M R}
    {lc : LeviCivitaConnection M R man.metric}
    {ricci : RicciTensor M R man.metric lc}
    (h_ricci_flat : ∀ (p : M) (u v : Derivation M R p),
      ricci.ric p u v = Semiring.zero) :
    IsFlat lc.toCovariantDerivative

-- ═══════════════════════════════════════════
-- CONSEQUENCES
-- ═══════════════════════════════════════════

/-- In 3 dimensions, the Riemann tensor is fully determined by Ricci and scalar curvature:
    R(X,Y,Z,W) = g(X,Z)Ric(Y,W) - g(X,W)Ric(Y,Z) + g(Y,W)Ric(X,Z) - g(Y,Z)Ric(X,W)
                  - S/2 (g(X,Z)g(Y,W) - g(X,W)g(Y,Z)).
    This is a restatement of the vanishing of the Weyl tensor. -/
axiom riemann_3d_from_ricci
    {M : Type u} {R : Type u} [Field R]
    {man : PseudoRiemannianManifold 3 M R}
    {lc : LeviCivitaConnection M R man.metric}
    {ricci : RicciTensor M R man.metric lc}
    {sc : ScalarCurvature M R man.metric lc ricci}
    (p : M) (X Y Z W : VectorField M R) :
    let g := man.metric
    RiemannCurvature.metricRiemann lc X Y Z W p =
    Semiring.add
      (Semiring.add
        (Semiring.add
          (Semiring.mul (g.inner p (X.at_point p) (Z.at_point p))
                        (ricci.ric p (Y.at_point p) (W.at_point p)))
          (Ring.neg
            (Semiring.mul (g.inner p (X.at_point p) (W.at_point p))
                          (ricci.ric p (Y.at_point p) (Z.at_point p)))))
        (Semiring.add
          (Semiring.mul (g.inner p (Y.at_point p) (W.at_point p))
                        (ricci.ric p (X.at_point p) (Z.at_point p)))
          (Ring.neg
            (Semiring.mul (g.inner p (Y.at_point p) (Z.at_point p))
                          (ricci.ric p (X.at_point p) (W.at_point p))))))
      (Ring.neg
        (Semiring.mul
          (Semiring.mul
            (Field.field_inv (Semiring.add (Semiring.one : R) Semiring.one))
            (sc.scalar p))
          (Semiring.add
            (Semiring.mul (g.inner p (X.at_point p) (Z.at_point p))
                          (g.inner p (Y.at_point p) (W.at_point p)))
            (Ring.neg
              (Semiring.mul (g.inner p (X.at_point p) (W.at_point p))
                            (g.inner p (Y.at_point p) (Z.at_point p)))))))

/-- In dimensions n >= 4, the Weyl tensor can be nonzero, carrying
    the gravitational degrees of freedom that propagate (gravitational
    waves). Unlike in 3D (where Weyl vanishes identically by dimension
    counting), in 4D there exist Ricci-flat manifolds (vacuum solutions)
    that are NOT flat -- the Schwarzschild and Kerr solutions are examples.

    We state: in 4D, Ricci-flatness does NOT imply flatness. This is the
    negation of the 3D result `vacuum_3d_flat`. The Weyl tensor provides
    independent curvature degrees of freedom.

    NOTE: The previous formulation `not (forall W : WeylTensor, W.weyl = 0)`
    was quantified over all WeylTensor STRUCTURES -- a logical error.
    It asserted no such structure can exist, rather than making a geometric
    claim about specific manifolds. -/
axiom vacuum_not_implies_flat_4d
    {M : Type u} {R : Type u} [Field R]
    {man : PseudoRiemannianManifold 4 M R}
    {lc : LeviCivitaConnection M R man.metric}
    {ricci : RicciTensor M R man.metric lc} :
    -- The implication (Ric = 0 → flat) does NOT hold universally in 4D.
    -- Contrast with `vacuum_3d_flat` where this implication holds in 3D.
    ¬(∀ (_ : ∀ (p : M) (u v : Derivation M R p),
          ricci.ric p u v = Semiring.zero),
        IsFlat lc.toCovariantDerivative)

-- ═══════════════════════════════════════════
-- SECTIONAL CURVATURE IN LOW DIMENSIONS
-- ═══════════════════════════════════════════

/-- In 2 dimensions, the sectional curvature equals half the scalar curvature.
    Since there is only one independent 2-plane at each point,
    K = S/2. -/
axiom sectional_2d_scalar
    {M : Type u} {R : Type u} [Field R]
    {man : PseudoRiemannianManifold 2 M R}
    {lc : LeviCivitaConnection M R man.metric}
    {ricci : RicciTensor M R man.metric lc}
    {sc : ScalarCurvature M R man.metric lc ricci}
    (X Y : VectorField M R) (p : M)
    (h_indep : areaElementSq man.metric p (X.at_point p) (Y.at_point p) ≠ Semiring.zero) :
    sectionalCurvature lc X Y p =
    Semiring.mul (Field.field_inv (Semiring.add (Semiring.one : R) Semiring.one))
      (sc.scalar p)

/-- Constant sectional curvature K₀ implies the Riemann tensor takes the form
    R(X,Y,Z,W) = K₀ (g(X,Z)g(Y,W) - g(X,W)g(Y,Z)). -/
axiom constant_curvature_riemann
    {M : Type u} {R : Type u} [Field R]
    {g : PseudoRiemannianMetric M R}
    {lc : LeviCivitaConnection M R g}
    (K₀ : R)
    (h_const : HasConstantCurvature lc K₀)
    (X Y Z W : VectorField M R) (p : M) :
    RiemannCurvature.metricRiemann lc X Y Z W p =
    Semiring.mul K₀
      (Semiring.add
        (Semiring.mul (g.inner p (X.at_point p) (Z.at_point p))
                      (g.inner p (Y.at_point p) (W.at_point p)))
        (Ring.neg
          (Semiring.mul (g.inner p (X.at_point p) (W.at_point p))
                        (g.inner p (Y.at_point p) (Z.at_point p)))))

/-- Zero sectional curvature is equivalent to flatness. -/
axiom sectional_zero_iff_flat
    {M : Type u} {R : Type u} [Field R]
    {g : PseudoRiemannianMetric M R}
    {lc : LeviCivitaConnection M R g} :
    HasConstantCurvature lc (Semiring.zero : R) ↔ IsFlat lc.toCovariantDerivative

/-- Embedding of natural numbers into a ring by repeated addition of 1.
    natCast 0 = 0, natCast (n+1) = natCast n + 1. -/
noncomputable def natCast {R : Type u} [CommutativeRing R] : Nat → R
  | 0 => Semiring.zero
  | n + 1 => Semiring.add (natCast n) Semiring.one

/-- The Ricci tensor of a constant curvature space form.
    For a manifold of dimension n with constant sectional curvature K₀:
      Ric(u,v) = (n-1) K₀ g(u,v).
    The factor (n-1) comes from tracing the curvature tensor over one index:
    R^a_{bac} has (n-1) independent terms when the curvature takes the form
    K₀ (delta^a_c g_{bd} - delta^a_d g_{bc}).

    NOTE: Previous versions omitted the (n-1) factor, making the axiom
    wrong by a dimension-dependent scalar. This has been corrected using
    natCast for the (n-1) prefactor. In dimension 2, Ric = K₀ g;
    in dimension 3, Ric = 2 K₀ g; in dimension 4, Ric = 3 K₀ g. -/
axiom constant_curvature_ricci {n : Nat}
    {M : Type u} {R : Type u} [Field R]
    {man : PseudoRiemannianManifold n M R}
    {lc : LeviCivitaConnection M R man.metric}
    {ricci : RicciTensor M R man.metric lc}
    (K₀ : R)
    (h_const : HasConstantCurvature lc K₀)
    (p : M) (u v : Derivation M R p) :
    ricci.ric p u v = Semiring.mul
      (Semiring.mul (natCast (n - 1)) K₀) (man.metric.inner p u v)

end MathPhysics
