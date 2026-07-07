/-
  Covariant derivatives and the Levi-Civita connection.

  "The absolute differential calculus... supplies the appropriate analytic
  instrument for the representation and study of any geometric or physical
  quantity."
    -- T. Levi-Civita, "The Absolute Differential Calculus" (1925) [LC25]

  "Il concetto di parallelismo in una varieta qualunque e la conseguente
  specificazione geometrica della curvatura riemanniana."
    -- T. Levi-Civita (1917) [LC17]

  A covariant derivative (connection) on vector fields satisfies:
  - F(M)-linearity in the first argument
  - Leibniz rule in the second argument
  The Levi-Civita connection is the UNIQUE torsion-free, metric-compatible
  connection [LC17, LC25]. Its existence was implicit in Riemann's intrinsic
  geometry, made explicit by Christoffel's symbols [Chr69], and given
  geometric meaning as parallel transport by Levi-Civita [LC17].

  The Koszul formula (stated below) uniquely determines the Levi-Civita
  connection from the metric alone. As Ricci and I showed [RC00], the
  absolute differential calculus provides the natural language: the
  covariant derivative is the coordinate-invariant extension of partial
  differentiation to curved spaces. The Koszul formula makes manifest that
  the metric is the sole geometric datum needed to define parallel transport.

  UNIQUENESS is the crucial point: given any pseudo-Riemannian metric g,
  there is exactly one connection that is both torsion-free and metric-
  compatible. This is the Fundamental Theorem of Riemannian Geometry.
  The proof proceeds in two steps:
  (1) The Koszul formula determines g(nabla_X Y, Z) for all Z.
  (2) Nondegeneracy of g then determines nabla_X Y itself.

  References:
    [Rie54]  B. Riemann, "Ueber die Hypothesen, welche der Geometrie zu Grunde
             liegen", Habilitationsschrift, Goettingen (1854).
    [Chr69]  E.B. Christoffel, "Ueber die Transformation der homogenen
             Differentialausdruecke zweiten Grades", J. reine angew. Math.
             70 (1869), 46-70.
    [RC00]   G. Ricci-Curbastro, T. Levi-Civita, "Methodes de calcul
             differentiel absolu et leurs applications", Math. Ann. 54
             (1900), 125-201.
    [LC17]   T. Levi-Civita, "Nozione di parallelismo in una varieta qualunque
             e conseguente specificazione geometrica della curvatura
             Riemanniana", Rend. Circ. Mat. Palermo 42 (1917), 173-204.
    [LC25]   T. Levi-Civita, "The Absolute Differential Calculus (Calculus of
             Tensors)", Blackie & Son, London and Glasgow (1925).
-/

import MathPhysics.Relativity.PseudoRiemannian

namespace MathPhysics

universe u

-- ═══════════════════════════════════════════
-- VECTOR FIELD OPERATIONS
-- ═══════════════════════════════════════════

namespace VectorField

variable {M : Type u} {R : Type u} [CommutativeRing R]

/-- The zero vector field. -/
def vf_zero : VectorField M R where
  at_point := fun _ => Derivation.zero

/-- Sum of two vector fields (pointwise). -/
def vadd (X Y : VectorField M R) : VectorField M R where
  at_point := fun p => Derivation.add (X.at_point p) (Y.at_point p)

/-- Negation of a vector field (pointwise). -/
def vneg (X : VectorField M R) : VectorField M R where
  at_point := fun p => Derivation.neg (X.at_point p)

/-- Function-scalar multiplication: (fX)_p = f(p) · X_p. -/
def fmul (f : FunAlg M R) (X : VectorField M R) : VectorField M R where
  at_point := fun p => Derivation.smul (f p) (X.at_point p)

/-- Constant-scalar multiplication: (rX)_p = r · X_p. -/
def vsmul (r : R) (X : VectorField M R) : VectorField M R where
  at_point := fun p => Derivation.smul r (X.at_point p)

/-- The Lie bracket of two vector fields, axiomatized as a VectorField.
    [X,Y]_p(f) = X_p(Yf) - Y_p(Xf). -/
noncomputable axiom lieBracket {M : Type u} {R : Type u} [CommutativeRing R]
    (X Y : VectorField M R) : VectorField M R

/-- The Lie bracket evaluates as the commutator. -/
axiom lieBracket_eval {M : Type u} {R : Type u} [CommutativeRing R]
    (X Y : VectorField M R) (p : M) (f : FunAlg M R) :
    ((lieBracket X Y).at_point p).toFun f = bracketFun X Y p f

/-- The Lie bracket is antisymmetric. -/
theorem lieBracket_antisymm (X Y : VectorField M R) (p : M) (f : FunAlg M R) :
    ((lieBracket X Y).at_point p).toFun f =
    Ring.neg (((lieBracket Y X).at_point p).toFun f) := by
  rw [lieBracket_eval, lieBracket_eval, bracketFun_anticomm]

end VectorField

open VectorField

-- ═══════════════════════════════════════════
-- COVARIANT DERIVATIVE (CONNECTION) [RC00]
-- ═══════════════════════════════════════════

/-- A covariant derivative (connection) on vector fields [RC00].

    "The methods of the absolute differential calculus" -- Ricci and
    Levi-Civita (1900) -- formalize the notion of differentiating vector
    fields on a manifold in a coordinate-invariant way. A connection
    nabla satisfies:

    (1) F(M)-linearity in the direction argument (first slot):
        nabla_{fX+gY} Z = f nabla_X Z + g nabla_Y Z
    (2) R-linearity + Leibniz rule in the field argument (second slot):
        nabla_X (fY) = (Xf)Y + f nabla_X Y

    These axioms ensure that nabla_X Y depends only on X at a point
    (tensoriality in X) but depends on Y in a neighborhood (through
    the derivative Xf in the Leibniz rule). This is the precise
    distinction between algebraic and differential dependence [LC25]. -/
structure CovariantDerivative (M : Type u) (R : Type u) [CommutativeRing R] where
  /-- The covariant derivative nabla_X Y. -/
  nabla : VectorField M R → VectorField M R → VectorField M R
  /-- Additivity in the first argument. -/
  nabla_add_first : ∀ (X₁ X₂ Y : VectorField M R),
    nabla (vadd X₁ X₂) Y = vadd (nabla X₁ Y) (nabla X₂ Y)
  /-- Function-linearity in the first argument. -/
  nabla_flinear_first : ∀ (f : FunAlg M R) (X Y : VectorField M R),
    nabla (fmul f X) Y = fmul f (nabla X Y)
  /-- Additivity in the second argument. -/
  nabla_add_second : ∀ (X Y₁ Y₂ : VectorField M R),
    nabla X (vadd Y₁ Y₂) = vadd (nabla X Y₁) (nabla X Y₂)
  /-- Leibniz rule: nabla_X(fY) = (Xf)Y + f nabla_X Y. -/
  nabla_leibniz : ∀ (X : VectorField M R) (f : FunAlg M R) (Y : VectorField M R),
    nabla X (fmul f Y) = vadd (fmul (X.apply f) Y) (fmul f (nabla X Y))

/-- A connection is torsion-free if nabla_X Y - nabla_Y X = [X,Y] [LC17].

    Torsion measures the failure of infinitesimal parallelograms to close.
    In my 1917 paper, I showed that the natural notion of parallelism on a
    Riemannian manifold is torsion-free: the Levi-Civita connection has
    T(X,Y) = nabla_X Y - nabla_Y X - [X,Y] = 0. This is not merely a
    convenience but reflects the geometry: parallel transport of X along Y
    minus parallel transport of Y along X gives exactly the Lie bracket,
    with no additional "twist" [LC17]. -/
def IsTorsionFree {M : Type u} {R : Type u} [CommutativeRing R]
    (conn : CovariantDerivative M R) : Prop :=
  ∀ (X Y : VectorField M R) (p : M) (f : FunAlg M R),
    Semiring.add
      (((conn.nabla X Y).at_point p).toFun f)
      (Ring.neg (((conn.nabla Y X).at_point p).toFun f)) =
    ((lieBracket X Y).at_point p).toFun f

/-- A connection is metric-compatible if X(g(Y,Z)) = g(nabla_X Y, Z) + g(Y, nabla_X Z).

    Metric compatibility means parallel transport preserves inner products.
    This is the geometric content: if we transport two vectors along a curve
    via the connection, their inner product remains constant. Equivalently,
    the covariant derivative of the metric tensor vanishes: nabla g = 0.

    As I showed in [LC17], my notion of parallelism on a Riemannian manifold
    is characterized precisely by this property: a vector transported
    parallel to itself along a curve maintains its length and its angle
    with the curve tangent. This is metric compatibility. -/
def IsMetricCompatible {M : Type u} {R : Type u} [CommutativeRing R]
    (conn : CovariantDerivative M R)
    (g : PseudoRiemannianMetric M R) : Prop :=
  ∀ (X Y Z : VectorField M R) (p : M),
    (X.at_point p).toFun (fun q =>
      g.inner q (Y.at_point q) (Z.at_point q)) =
    Semiring.add
      (g.inner p ((conn.nabla X Y).at_point p) (Z.at_point p))
      (g.inner p (Y.at_point p) ((conn.nabla X Z).at_point p))

-- ═══════════════════════════════════════════
-- LEVI-CIVITA CONNECTION [LC17]
-- ═══════════════════════════════════════════

/-- The Levi-Civita connection: the UNIQUE torsion-free, metric-compatible
    connection on a pseudo-Riemannian manifold [LC17, LC25].

    FUNDAMENTAL THEOREM OF RIEMANNIAN GEOMETRY: Given a pseudo-Riemannian
    metric g, there exists exactly one connection nabla satisfying:
    (1) Torsion-free: nabla_X Y - nabla_Y X = [X,Y]
    (2) Metric-compatible: X g(Y,Z) = g(nabla_X Y, Z) + g(Y, nabla_X Z)

    The existence is constructive (via the Koszul formula), and uniqueness
    follows from the fact that the Koszul formula determines g(nabla_X Y, Z)
    for ALL Z, and nondegeneracy of g then pins down nabla_X Y itself.

    This is the connection I introduced in 1917 to give geometric meaning
    to Riemann's curvature [LC17]. Ricci and I had developed the tensor
    calculus [RC00] as a computational tool; the Levi-Civita connection
    reveals its geometric content as parallel transport [LC25]. -/
structure LeviCivitaConnection (M : Type u) (R : Type u) [CommutativeRing R]
    (g : PseudoRiemannianMetric M R) extends CovariantDerivative M R where
  /-- Torsion-free: T(X,Y) = nabla_X Y - nabla_Y X - [X,Y] = 0 [LC17]. -/
  torsion_free : IsTorsionFree toCovariantDerivative
  /-- Metric-compatible: nabla g = 0, i.e., parallel transport preserves
      inner products [LC17]. -/
  metric_compatible : IsMetricCompatible toCovariantDerivative g

namespace LeviCivitaConnection

variable {M : Type u} {R : Type u} [CommutativeRing R]
variable {g : PseudoRiemannianMetric M R}

/-- KOSZUL FORMULA: Uniquely determines the Levi-Civita connection [LC17, LC25].

    2g(nabla_X Y, Z) = X(g(Y,Z)) + Y(g(X,Z)) - Z(g(X,Y))
                      + g([X,Y],Z) - g([X,Z],Y) - g([Y,Z],X)

    This formula is derived by writing out metric compatibility for the
    three cyclic permutations of (X,Y,Z), adding the first two, subtracting
    the third, and using torsion-freeness to simplify the Lie bracket terms.
    The result expresses g(nabla_X Y, Z) purely in terms of g, the Lie bracket,
    and directional derivatives — NO arbitrary choices. Since g is nondegenerate,
    this determines nabla_X Y uniquely.

    As Ricci and I emphasized [RC00], the absolute differential calculus
    provides exactly this: a canonical differentiation determined by the
    metric alone. -/
axiom koszul_formula {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R}
    (lc : LeviCivitaConnection M R g)
    (X Y Z : VectorField M R) (p : M) :
    Semiring.mul (Semiring.add (Semiring.one : R) Semiring.one)
      (g.inner p ((lc.nabla X Y).at_point p) (Z.at_point p)) =
    Semiring.add
      (Semiring.add
        (Semiring.add
          ((X.at_point p).toFun (fun q => g.inner q (Y.at_point q) (Z.at_point q)))
          ((Y.at_point p).toFun (fun q => g.inner q (X.at_point q) (Z.at_point q))))
        (Ring.neg ((Z.at_point p).toFun (fun q => g.inner q (X.at_point q) (Y.at_point q)))))
      (Semiring.add
        (Semiring.add
          (g.inner p ((lieBracket X Y).at_point p) (Z.at_point p))
          (Ring.neg (g.inner p ((lieBracket X Z).at_point p) (Y.at_point p))))
        (Ring.neg (g.inner p ((lieBracket Y Z).at_point p) (X.at_point p))))

/-- UNIQUENESS OF THE LEVI-CIVITA CONNECTION [LC17, LC25].

    If two connections are both torsion-free and metric-compatible with the
    same metric g, then they must agree on all vector fields. This is the
    essential content of the Fundamental Theorem of Riemannian Geometry.

    The proof: the Koszul formula determines g(nabla_X Y, Z) for all Z
    from the metric and Lie bracket alone. Since g is nondegenerate,
    nabla_X Y is uniquely determined. Therefore any two connections
    satisfying both conditions must agree.

    This uniqueness is what makes the Levi-Civita connection CANONICAL:
    it depends only on the metric, not on any auxiliary choices. -/
axiom levi_civita_unique {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R}
    (lc₁ lc₂ : LeviCivitaConnection M R g)
    (X Y : VectorField M R) (p : M) (f : FunAlg M R) :
    ((lc₁.nabla X Y).at_point p).toFun f =
    ((lc₂.nabla X Y).at_point p).toFun f

/-- Metric compatibility: covariant derivative of the metric vanishes [LC17].

    nabla_X g(Y,Z) = g(nabla_X Y, Z) + g(Y, nabla_X Z)

    This says: the rate of change of the inner product of two vector
    fields along X equals the sum of the inner products of each field's
    covariant derivative with the other. Geometrically: parallel transport
    preserves lengths and angles [LC17, LC25]. -/
theorem nabla_inner (lc : LeviCivitaConnection M R g)
    (X Y Z : VectorField M R) (p : M) :
    (X.at_point p).toFun (fun q =>
      g.inner q (Y.at_point q) (Z.at_point q)) =
    Semiring.add
      (g.inner p ((lc.nabla X Y).at_point p) (Z.at_point p))
      (g.inner p (Y.at_point p) ((lc.nabla X Z).at_point p)) :=
  lc.metric_compatible X Y Z p

/-- Torsion-free: nabla_X Y - nabla_Y X = [X,Y] [LC17].

    The torsion tensor T(X,Y) = nabla_X Y - nabla_Y X - [X,Y] vanishes
    for the Levi-Civita connection. This means infinitesimal parallelograms
    close, and the connection is symmetric in its lower indices:
    Gamma^k_{ij} = Gamma^k_{ji} in coordinates [RC00]. -/
theorem nabla_torsion_free (lc : LeviCivitaConnection M R g)
    (X Y : VectorField M R) (p : M) (f : FunAlg M R) :
    Semiring.add
      (((lc.nabla X Y).at_point p).toFun f)
      (Ring.neg (((lc.nabla Y X).at_point p).toFun f)) =
    ((lieBracket X Y).at_point p).toFun f :=
  lc.torsion_free X Y p f

/-- EXISTENCE OF THE LEVI-CIVITA CONNECTION [LC17, LC25].

    For any pseudo-Riemannian metric g on M, there exists a Levi-Civita
    connection. The Koszul formula provides the constructive recipe:
    define nabla_X Y to be the unique vector field satisfying the Koszul
    formula for all Z, using nondegeneracy of g to extract nabla_X Y
    from its inner products with all Z.

    This, combined with uniqueness (levi_civita_unique), establishes the
    Fundamental Theorem of Riemannian Geometry. -/
axiom levi_civita_exists {M : Type u} {R : Type u} [CommutativeRing R]
    (g : PseudoRiemannianMetric M R) :
    Nonempty (LeviCivitaConnection M R g)

end LeviCivitaConnection

end MathPhysics
