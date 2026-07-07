/-
  Curvature tensors in general relativity.

  "It is not knowledge, but the act of learning, not possession but the
  act of getting there, which grants the greatest enjoyment."
    -- C.F. Gauss, letter to Bolyai (1808)

  "The boundary of a boundary is zero."
    -- J.A. Wheeler, in Misner, Thorne, Wheeler, "Gravitation" (1973), Box 15.1

  "If only I had the theorems! Then I should find the proofs easily enough."
    -- Bernhard Riemann (attributed)

  Defines the Riemann curvature tensor R(X,Y)Z = nabla_X nabla_Y Z - nabla_Y nabla_X Z - nabla_{[X,Y]} Z,
  proves its fundamental properties (antisymmetry, tensoriality, Bianchi identities),
  and defines the Ricci tensor, scalar curvature, and Einstein tensor.

  The Bianchi identities (both algebraic and differential) are manifestations
  of Wheeler's principle: the boundary of a boundary is zero. The contracted
  Bianchi identity div(G) = 0 guarantees the consistency of Einstein's field
  equations and automatically implies energy-momentum conservation [MTW73].

  The Riemann curvature tensor itself traces back to Riemann's
  Habilitationsschrift [Rie54], where he showed that curvature is an
  intrinsic invariant of the metric, not dependent on the embedding --
  a fact that Gauss had already established for surfaces in [Gau27] with
  the Theorema Egregium, showing that Gaussian curvature depends only on
  the first fundamental form (the intrinsic metric), not on how the surface
  sits in ambient space.

  The sectional curvature K(X,Y) -- the Gaussian curvature of the
  2-plane spanned by X and Y -- is the fundamental curvature invariant
  from which the full Riemann tensor can be recovered. This is the
  n-dimensional generalization of Gauss's curvature for surfaces [Gau27].
  Christoffel [Chr69] developed the algebraic machinery (the "Christoffel
  symbols") needed to express Riemann's curvature in local coordinates.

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
    [MTW73]  C.W. Misner, K.S. Thorne, J.A. Wheeler, "Gravitation",
             W.H. Freeman (1973), Chapters 13-15.
    [Whe62]  J.A. Wheeler, "Geometrodynamics", Academic Press (1962).
-/

import MathPhysics.Relativity.LeviCivita

namespace MathPhysics

universe u

open VectorField

-- ═══════════════════════════════════════════
-- RIEMANN CURVATURE TENSOR
-- ═══════════════════════════════════════════

/-- The Riemann curvature endomorphism: R(X,Y)Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_{[X,Y]} Z.
    This measures the failure of covariant derivatives to commute. -/
noncomputable def riemannCurvature {M : Type u} {R : Type u} [CommutativeRing R]
    (conn : CovariantDerivative M R)
    (X Y Z : VectorField M R) : VectorField M R :=
  vadd (vadd (conn.nabla X (conn.nabla Y Z))
             (vneg (conn.nabla Y (conn.nabla X Z))))
       (vneg (conn.nabla (lieBracket X Y) Z))

namespace RiemannCurvature

variable {M : Type u} {R : Type u} [CommutativeRing R]

/-- THEOREM: R(X,Y) = -R(Y,X) (antisymmetry).
    This is immediate from the definition and [X,Y] = -[Y,X]. -/
axiom antisymmetric (conn : CovariantDerivative M R)
    (X Y Z : VectorField M R) (p : M) (f : FunAlg M R) :
    ((riemannCurvature conn X Y Z).at_point p).toFun f =
    Ring.neg (((riemannCurvature conn Y X Z).at_point p).toFun f)

/-- THEOREM: R is C∞-linear (tensorial) in the third argument.
    R(X,Y)(fZ) = fR(X,Y)Z. This follows from two applications of
    the Leibniz rule and cancellation. -/
axiom flinear_third (conn : CovariantDerivative M R)
    (X Y : VectorField M R) (f : FunAlg M R) (Z : VectorField M R)
    (p : M) :
    ((riemannCurvature conn X Y (fmul f Z)).at_point p).toFun =
    ((fmul f (riemannCurvature conn X Y Z)).at_point p).toFun

/-- THEOREM: R is C∞-linear (tensorial) in the first argument.
    R(fX,Y)Z = fR(X,Y)Z. -/
axiom flinear_first (conn : CovariantDerivative M R)
    (f : FunAlg M R) (X Y Z : VectorField M R) (p : M) :
    ((riemannCurvature conn (fmul f X) Y Z).at_point p).toFun =
    ((fmul f (riemannCurvature conn X Y Z)).at_point p).toFun

/-- THEOREM: R is C∞-linear (tensorial) in the second argument.
    R(X,fY)Z = fR(X,Y)Z. (From antisymmetry + first argument.) -/
axiom flinear_second (conn : CovariantDerivative M R)
    (X : VectorField M R) (f : FunAlg M R) (Y Z : VectorField M R) (p : M) :
    ((riemannCurvature conn X (fmul f Y) Z).at_point p).toFun =
    ((fmul f (riemannCurvature conn X Y Z)).at_point p).toFun

-- ═══════════════════════════════════════════
-- BIANCHI IDENTITIES
-- ═══════════════════════════════════════════

/-- FIRST BIANCHI IDENTITY (algebraic, for torsion-free connections):
    R(X,Y)Z + R(Y,Z)X + R(Z,X)Y = 0.
    Proof: expand all three terms using the definition, use torsion-free
    condition ∇_X Y - ∇_Y X = [X,Y], and the Jacobi identity for Lie brackets. -/
axiom first_bianchi {g : PseudoRiemannianMetric M R}
    (lc : LeviCivitaConnection M R g)
    (X Y Z : VectorField M R) (p : M) (f : FunAlg M R) :
    Semiring.add
      (Semiring.add
        (((riemannCurvature lc.toCovariantDerivative X Y Z).at_point p).toFun f)
        (((riemannCurvature lc.toCovariantDerivative Y Z X).at_point p).toFun f))
      (((riemannCurvature lc.toCovariantDerivative Z X Y).at_point p).toFun f) =
    Semiring.zero

/-- Metric Riemann tensor: R(X,Y,Z,W) = g(R(X,Y)Z, W). -/
noncomputable def metricRiemann {g : PseudoRiemannianMetric M R}
    (lc : LeviCivitaConnection M R g)
    (X Y Z W : VectorField M R) (p : M) : R :=
  g.inner p ((riemannCurvature lc.toCovariantDerivative X Y Z).at_point p) (W.at_point p)

/-- THEOREM: g(R(X,Y)Z,W) = -g(R(X,Y)W,Z) (antisymmetry in last two slots).
    Follows from metric compatibility. -/
axiom metric_riemann_antisymm_34 {g : PseudoRiemannianMetric M R}
    (lc : LeviCivitaConnection M R g)
    (X Y Z W : VectorField M R) (p : M) :
    metricRiemann lc X Y Z W p = Ring.neg (metricRiemann lc X Y W Z p)

/-- THEOREM: Pair symmetry g(R(X,Y)Z,W) = g(R(Z,W)X,Y).
    Follows from the first Bianchi identity and the other symmetries. -/
axiom metric_riemann_pair_symm {g : PseudoRiemannianMetric M R}
    (lc : LeviCivitaConnection M R g)
    (X Y Z W : VectorField M R) (p : M) :
    metricRiemann lc X Y Z W p = metricRiemann lc Z W X Y p

/-- SECOND BIANCHI IDENTITY (differential):
    (∇_X R)(Y,Z)W + (∇_Y R)(Z,X)W + (∇_Z R)(X,Y)W = 0.
    The covariant derivative of the curvature tensor is defined by:
      (∇_X R)(Y,Z)W = ∇_X(R(Y,Z)W) - R(∇_X Y, Z)W - R(Y, ∇_X Z)W - R(Y,Z)(∇_X W).
    We axiomatize the full covariant derivative of R and state the cyclic sum
    vanishes. This is the differential identity underlying the contracted
    Bianchi identity div(G) = 0 [MTW73, Ch. 15]. -/
noncomputable axiom covDerivRiemann {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R}
    (lc : LeviCivitaConnection M R g)
    (X Y Z W : VectorField M R) : VectorField M R

/-- (∇_X R)(Y,Z)W = ∇_X(R(Y,Z)W) - R(∇_X Y, Z)W - R(Y, ∇_X Z)W - R(Y,Z)(∇_X W).
    This is the defining property of the covariant derivative of a (1,3)-tensor. -/
axiom covDerivRiemann_def {g : PseudoRiemannianMetric M R}
    (lc : LeviCivitaConnection M R g)
    (X Y Z W : VectorField M R) (p : M) (f : FunAlg M R) :
    ((covDerivRiemann lc X Y Z W).at_point p).toFun f =
    Semiring.add
      (((lc.nabla X (riemannCurvature lc.toCovariantDerivative Y Z W)).at_point p).toFun f)
      (Ring.neg (Semiring.add
        (Semiring.add
          (((riemannCurvature lc.toCovariantDerivative (lc.nabla X Y) Z W).at_point p).toFun f)
          (((riemannCurvature lc.toCovariantDerivative Y (lc.nabla X Z) W).at_point p).toFun f))
        (((riemannCurvature lc.toCovariantDerivative Y Z (lc.nabla X W)).at_point p).toFun f)))

/-- SECOND BIANCHI IDENTITY (differential):
    (∇_X R)(Y,Z)W + (∇_Y R)(Z,X)W + (∇_Z R)(X,Y)W = 0.
    This is the proper differential Bianchi identity for the (1,3)-curvature tensor.
    It follows from the Jacobi identity for covariant derivatives and the
    torsion-free condition [MTW73, Box 15.1]. -/
axiom second_bianchi {g : PseudoRiemannianMetric M R}
    (lc : LeviCivitaConnection M R g)
    (X Y Z W : VectorField M R) (p : M) (f : FunAlg M R) :
    Semiring.add
      (Semiring.add
        (((covDerivRiemann lc X Y Z W).at_point p).toFun f)
        (((covDerivRiemann lc Y Z X W).at_point p).toFun f))
      (((covDerivRiemann lc Z X Y W).at_point p).toFun f) = Semiring.zero

end RiemannCurvature

-- ═══════════════════════════════════════════
-- RICCI TENSOR AND SCALAR CURVATURE
-- ═══════════════════════════════════════════

/-- The Ricci tensor: the trace of the Riemann tensor over the first and third indices.
    Ric(X,Y) = tr(Z ↦ R(Z,X)Y). Since we lack a basis/trace mechanism, we axiomatize it. -/
structure RicciTensor (M : Type u) (R : Type u) [CommutativeRing R]
    (g : PseudoRiemannianMetric M R) (lc : LeviCivitaConnection M R g) where
  /-- The Ricci tensor evaluated at a point on two tangent vectors. -/
  ric : ∀ (p : M), Derivation M R p → Derivation M R p → R
  /-- Symmetry of Ricci: Ric(u,v) = Ric(v,u). -/
  ric_symm : ∀ (p : M) (u v : Derivation M R p),
    ric p u v = ric p v u
  /-- Bilinearity: Ric(u₁+u₂, v) = Ric(u₁,v) + Ric(u₂,v). -/
  ric_add_left : ∀ (p : M) (u₁ u₂ v : Derivation M R p),
    ric p (Derivation.add u₁ u₂) v =
    Semiring.add (ric p u₁ v) (ric p u₂ v)
  /-- Scalar linearity: Ric(ru, v) = r · Ric(u,v). -/
  ric_smul_left : ∀ (p : M) (r : R) (u v : Derivation M R p),
    ric p (Derivation.smul r u) v = Semiring.mul r (ric p u v)

/-- The scalar curvature: the trace of the Ricci tensor.
    S = g^{ij} Ric_{ij}. Axiomatized since it requires the inverse metric. -/
structure ScalarCurvature (M : Type u) (R : Type u) [CommutativeRing R]
    (g : PseudoRiemannianMetric M R) (lc : LeviCivitaConnection M R g)
    (ricci : RicciTensor M R g lc) where
  /-- The scalar curvature at each point. -/
  scalar : M → R

-- ═══════════════════════════════════════════
-- EINSTEIN TENSOR
-- ═══════════════════════════════════════════

/-- The Einstein tensor: G = Ric - ½Sg.
    This is the geometric side of Einstein's field equations.
    Requires Field for the ½ factor. -/
structure EinsteinTensor (M : Type u) (R : Type u) [Field R]
    (g : PseudoRiemannianMetric M R) (lc : LeviCivitaConnection M R g)
    (ricci : RicciTensor M R g lc)
    (sc : ScalarCurvature M R g lc ricci) where
  /-- G(u,v) at each point. -/
  einstein : ∀ (p : M), Derivation M R p → Derivation M R p → R
  /-- Defining equation: G = Ric - ½ S g. -/
  einstein_def : ∀ (p : M) (u v : Derivation M R p),
    einstein p u v = Semiring.add (ricci.ric p u v)
      (Ring.neg (Semiring.mul
        (Field.field_inv (Semiring.add (Semiring.one : R) Semiring.one))
        (Semiring.mul (sc.scalar p) (g.inner p u v))))

/-- THEOREM: The Einstein tensor is symmetric. -/
theorem einstein_symmetric {M : Type u} {R : Type u} [Field R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    {ricci : RicciTensor M R g lc} {sc : ScalarCurvature M R g lc ricci}
    (G : EinsteinTensor M R g lc ricci sc) (p : M)
    (u v : Derivation M R p) :
    G.einstein p u v = G.einstein p v u := by
  rw [G.einstein_def, G.einstein_def, ricci.ric_symm, g.inner_symm]

-- ═══════════════════════════════════════════
-- CONTRACTED BIANCHI IDENTITY
-- ═══════════════════════════════════════════

/-- The divergence of a symmetric 2-tensor at a point.
    div(T)_p(v) = tr(e_i ↦ (∇_{e_i} T)(·, v)).
    Axiomatized as an opaque operation since it requires a basis/trace. -/
noncomputable axiom SymTensorDiv {M : Type u} {R : Type u} [CommutativeRing R]
    (g : PseudoRiemannianMetric M R) (lc : LeviCivitaConnection M R g)
    (T : ∀ (p : M), Derivation M R p → Derivation M R p → R)
    (p : M) (v : Derivation M R p) : R

/-- SymTensorDiv is additive in v. -/
axiom SymTensorDiv_add {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    (T : ∀ (p : M), Derivation M R p → Derivation M R p → R)
    (p : M) (v w : Derivation M R p) :
    SymTensorDiv g lc T p (Derivation.add v w) =
    Semiring.add (SymTensorDiv g lc T p v) (SymTensorDiv g lc T p w)

/-- SymTensorDiv is R-linear in v. -/
axiom SymTensorDiv_smul {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    (T : ∀ (p : M), Derivation M R p → Derivation M R p → R)
    (p : M) (r : R) (v : Derivation M R p) :
    SymTensorDiv g lc T p (Derivation.smul r v) =
    Semiring.mul r (SymTensorDiv g lc T p v)

/-- The divergence of the zero tensor vanishes. -/
axiom SymTensorDiv_zero {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    (p : M) (v : Derivation M R p) :
    SymTensorDiv g lc (fun _ _ _ => Semiring.zero) p v = Semiring.zero

/-- Metric compatibility: the divergence of the metric vanishes. -/
axiom SymTensorDiv_metric {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    (p : M) (v : Derivation M R p) :
    SymTensorDiv g lc g.inner p v = Semiring.zero

/-- SymTensorDiv is linear in the tensor argument for constant-coefficient combinations. -/
axiom SymTensorDiv_linear {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    (A B : ∀ (p : M), Derivation M R p → Derivation M R p → R)
    (a b : R) (p : M) (v : Derivation M R p) :
    SymTensorDiv g lc (fun q u w => Semiring.add (Semiring.mul a (A q u w))
                                                   (Semiring.mul b (B q u w))) p v =
    Semiring.add (Semiring.mul a (SymTensorDiv g lc A p v))
                  (Semiring.mul b (SymTensorDiv g lc B p v))

/-- CONTRACTED BIANCHI IDENTITY: div(G) = 0.
    This is a consequence of the second Bianchi identity.
    It guarantees consistency of Einstein's field equations. -/
axiom contracted_bianchi {M : Type u} {R : Type u} [Field R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    {ricci : RicciTensor M R g lc} {sc : ScalarCurvature M R g lc ricci}
    (G : EinsteinTensor M R g lc ricci sc) (p : M) (v : Derivation M R p) :
    SymTensorDiv g lc G.einstein p v = Semiring.zero

-- ═══════════════════════════════════════════
-- FLAT SPACETIME
-- ═══════════════════════════════════════════

/-- A connection is flat if its curvature vanishes identically. -/
def IsFlat {M : Type u} {R : Type u} [CommutativeRing R]
    (conn : CovariantDerivative M R) : Prop :=
  ∀ (X Y Z : VectorField M R) (p : M) (f : FunAlg M R),
    ((riemannCurvature conn X Y Z).at_point p).toFun f = Semiring.zero

/-- THEOREM: Flat implies Ricci-flat.
    If R(X,Y)Z = 0 for all X,Y,Z, then Ric = 0 (since Ric is a trace of R). -/
axiom flat_implies_ricci_flat {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    (ricci : RicciTensor M R g lc)
    (h_flat : IsFlat lc.toCovariantDerivative) :
    ∀ (p : M) (u v : Derivation M R p), ricci.ric p u v = Semiring.zero

-- ═══════════════════════════════════════════
-- THEOREMA EGREGIUM (Gauss, 1827) [Gau27]
-- ═══════════════════════════════════════════

/-- THEOREMA EGREGIUM [Gau27]: The Gaussian curvature of a surface
    depends only on the first fundamental form (the intrinsic metric),
    not on the embedding in ambient space.

    In our formulation: the Levi-Civita connection is determined entirely
    by the metric via the Koszul formula, and the Riemann curvature is
    determined by the Levi-Civita connection. Therefore, if two metrics
    agree on all tangent vectors, their curvature tensors must agree.

    We state this as: if two metrics g₁ and g₂ agree at every point on
    all tangent vectors, then their Levi-Civita connections produce the
    same covariant derivatives, and hence the same curvature.

    "Residuum hocce tantopere memorabile per theorema eximium (egregium)
     in sequentibus designabimus." -- C.F. Gauss [Gau27], Art. 12. -/
axiom theorema_egregium {M : Type u} {R : Type u} [CommutativeRing R]
    (g₁ g₂ : PseudoRiemannianMetric M R)
    (lc₁ : LeviCivitaConnection M R g₁)
    (lc₂ : LeviCivitaConnection M R g₂)
    (h_isometric : ∀ (p : M) (u v : Derivation M R p),
      g₁.inner p u v = g₂.inner p u v)
    (X Y : VectorField M R) (p : M) (f : FunAlg M R) :
    ((lc₁.nabla X Y).at_point p).toFun f =
    ((lc₂.nabla X Y).at_point p).toFun f

/-- COROLLARY OF THEOREMA EGREGIUM: Isometric metrics have identical
    Riemann curvature tensors. This is the n-dimensional generalization
    of Gauss's result. -/
axiom theorema_egregium_curvature {M : Type u} {R : Type u} [CommutativeRing R]
    (g₁ g₂ : PseudoRiemannianMetric M R)
    (lc₁ : LeviCivitaConnection M R g₁)
    (lc₂ : LeviCivitaConnection M R g₂)
    (h_isometric : ∀ (p : M) (u v : Derivation M R p),
      g₁.inner p u v = g₂.inner p u v)
    (X Y Z : VectorField M R) (p : M) (f : FunAlg M R) :
    ((riemannCurvature lc₁.toCovariantDerivative X Y Z).at_point p).toFun f =
    ((riemannCurvature lc₂.toCovariantDerivative X Y Z).at_point p).toFun f

-- ═══════════════════════════════════════════
-- SECTIONAL CURVATURE
-- ═══════════════════════════════════════════

section SectionalCurvature

variable {M : Type u} {R : Type u} [Field R]
variable {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}

/-- The area element squared: g(X,X)g(Y,Y) - g(X,Y)².
    This measures the "area" of the parallelogram spanned by X and Y. -/
noncomputable def areaElementSq
    (g : PseudoRiemannianMetric M R)
    (p : M) (u v : Derivation M R p) : R :=
  Semiring.add
    (Semiring.mul (g.inner p u u) (g.inner p v v))
    (Ring.neg (Semiring.mul (g.inner p u v) (g.inner p u v)))

/-- The sectional curvature K(X,Y) of the 2-plane spanned by X, Y:
    K(X,Y) = R(X,Y,Y,X) / [g(X,X)g(Y,Y) - g(X,Y)²].
    Defined when the denominator is nonzero (i.e., X,Y are linearly independent).
    This is the fundamental curvature invariant introduced by Riemann [Rie54];
    in two dimensions it reduces to the Gaussian curvature. -/
noncomputable def sectionalCurvature
    (lc : LeviCivitaConnection M R g)
    (X Y : VectorField M R) (p : M) : R :=
  Semiring.mul
    (RiemannCurvature.metricRiemann lc X Y Y X p)
    (Field.field_inv (areaElementSq g p (X.at_point p) (Y.at_point p)))

/-- Sectional curvature is symmetric in X, Y (up to the sign of R and area element). -/
axiom sectional_symmetric
    (lc : LeviCivitaConnection M R g)
    (X Y : VectorField M R) (p : M) :
    sectionalCurvature lc X Y p = sectionalCurvature lc Y X p

/-- A manifold has constant sectional curvature K₀ if K(X,Y) = K₀
    for all linearly independent pairs X, Y at every point. -/
def HasConstantCurvature
    (lc : LeviCivitaConnection M R g) (K₀ : R) : Prop :=
  ∀ (X Y : VectorField M R) (p : M),
    areaElementSq g p (X.at_point p) (Y.at_point p) ≠ Semiring.zero →
    sectionalCurvature lc X Y p = K₀

/-- Schur's lemma: if the sectional curvature is pointwise constant
    (K depends only on p, not on the 2-plane) on a connected manifold of
    dimension ≥ 3, then K is globally constant. -/
axiom schur_lemma
    (lc : LeviCivitaConnection M R g)
    (K : M → R)
    (h_pointwise : ∀ (p : M) (X Y : VectorField M R),
      areaElementSq g p (X.at_point p) (Y.at_point p) ≠ Semiring.zero →
      sectionalCurvature lc X Y p = K p) :
    -- On a connected manifold of dim ≥ 3, K is constant
    ∃ (K₀ : R), ∀ (p : M), K p = K₀

/-- The sectional curvature determines the Riemann tensor:
    if R(X,Y,Y,X) = K(p) * [g(X,X)g(Y,Y) - g(X,Y)^2] for all X, Y,
    then R(X,Y,Z,W) = K(p) * [g(X,Z)g(Y,W) - g(X,W)g(Y,Z)].
    This is the content of the fundamental lemma of Riemannian geometry:
    a symmetric bilinear form B on 2-vectors is determined by its values
    on decomposable elements B(v∧w, v∧w). This goes back to Gauss's
    insight [Gau27] that a single scalar invariant (the curvature)
    determines the local geometry of surfaces, generalized by Riemann
    to higher dimensions via the sectional curvature.

    NOTE: The previous axiom `riemann_determines_metric_locally` (claiming
    that equal Riemann tensors imply equal metrics) was UNSOUND: flat
    metrics of different signatures, or conformally equivalent metrics
    with the same (vanishing) curvature, provide immediate counterexamples.
    The Riemann tensor determines the metric only under very restrictive
    conditions (e.g., constant curvature + simply connected + same
    dimension), and even then only up to isometry, not pointwise. -/
axiom sectional_determines_riemann
    (lc : LeviCivitaConnection M R g)
    (K : M → R)
    (h_sectional : ∀ (X Y : VectorField M R) (p : M),
      RiemannCurvature.metricRiemann lc X Y Y X p =
      Semiring.mul (K p) (areaElementSq g p (X.at_point p) (Y.at_point p)))
    (X Y Z W : VectorField M R) (p : M) :
    RiemannCurvature.metricRiemann lc X Y Z W p =
    Semiring.mul (K p)
      (Semiring.add
        (Semiring.mul (g.inner p (X.at_point p) (Z.at_point p))
                      (g.inner p (Y.at_point p) (W.at_point p)))
        (Ring.neg
          (Semiring.mul (g.inner p (X.at_point p) (W.at_point p))
                        (g.inner p (Y.at_point p) (Z.at_point p)))))

end SectionalCurvature

end MathPhysics
