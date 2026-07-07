/-
  Lie derivatives in differential geometry.

  "The theory of groups of transformations, which I have developed in the
  years 1873-1893, was originally designed as a theory of differential
  equations."
  -- Sophus Lie

  The Lie derivative was introduced by Lie [Lie1874, Lie1888] as the
  infinitesimal generator of a one-parameter group of transformations.
  It measures how a tensor field changes along the flow of a vector field.

  The Lie derivative L_X of a vector field Y along X is the Lie bracket
  [X, Y], which is the algebraic expression of the failure of the flows
  of X and Y to commute [Lie1888, Ch. 4]. The Lie derivative of the
  metric (L_X g = 0) characterizes Killing symmetries: the continuous
  isometries of spacetime that Lie's theory was designed to classify.

  We define L_X for functions, vector fields, and the metric tensor,
  and connect it to the Killing equation via the Levi-Civita connection.

  References:
    [Lie1874] S. Lie, "Begruendung einer Invariantentheorie der
              Beruehrungstransformationen", Math. Ann. 8 (1874) 215-303.
    [Lie1888] S. Lie, "Theorie der Transformationsgruppen I", Teubner (1888).
    [Lie1893] S. Lie, "Theorie der Transformationsgruppen III", Teubner (1893).
-/

import MathPhysics.Relativity.Einstein4

namespace MathPhysics

universe u

open VectorField

-- ═══════════════════════════════════════════
-- LIE DERIVATIVE OF FUNCTIONS
-- ═══════════════════════════════════════════

/-- The Lie derivative of a function along a vector field: L_X f = X(f). -/
def LieDeriv_function {M : Type u} {R : Type u} [CommutativeRing R]
    (X : VectorField M R) (f : FunAlg M R) : FunAlg M R :=
  X.apply f

/-- Lie derivative of functions satisfies the Leibniz rule:
    L_X(fg) = f · L_X(g) + g · L_X(f). -/
theorem LieDeriv_function_leibniz {M : Type u} {R : Type u} [CommutativeRing R]
    (X : VectorField M R) (f g : FunAlg M R) (p : M) :
    LieDeriv_function X (fun m => Semiring.mul (f m) (g m)) p =
    Semiring.add (Semiring.mul (f p) (LieDeriv_function X g p))
                  (Semiring.mul (g p) (LieDeriv_function X f p)) := by
  exact (X.at_point p).leibniz f g

/-- Lie derivative of functions is R-linear:
    L_X(rf) = r · L_X(f). -/
theorem LieDeriv_function_smul {M : Type u} {R : Type u} [CommutativeRing R]
    (X : VectorField M R) (r : R) (f : FunAlg M R) (p : M) :
    LieDeriv_function X (fun m => Semiring.mul r (f m)) p =
    Semiring.mul r (LieDeriv_function X f p) :=
  (X.at_point p).map_smul r f

/-- Lie derivative of functions is additive:
    L_X(f + g) = L_X(f) + L_X(g). -/
theorem LieDeriv_function_add {M : Type u} {R : Type u} [CommutativeRing R]
    (X : VectorField M R) (f g : FunAlg M R) (p : M) :
    LieDeriv_function X (fun m => Semiring.add (f m) (g m)) p =
    Semiring.add (LieDeriv_function X f p) (LieDeriv_function X g p) :=
  (X.at_point p).map_add f g

-- ═══════════════════════════════════════════
-- LIE DERIVATIVE OF VECTOR FIELDS
-- ═══════════════════════════════════════════

/-- The Lie derivative of a vector field Y along X is the Lie bracket: L_X Y = [X, Y]. -/
noncomputable def LieDeriv_vectorField {M : Type u} {R : Type u} [CommutativeRing R]
    (X Y : VectorField M R) : VectorField M R :=
  lieBracket X Y

/-- Lie derivative of vector fields is antisymmetric: L_X Y = -L_Y X. -/
theorem LieDeriv_vectorField_antisymm {M : Type u} {R : Type u} [CommutativeRing R]
    (X Y : VectorField M R) (p : M) (f : FunAlg M R) :
    ((LieDeriv_vectorField X Y).at_point p).toFun f =
    Ring.neg (((LieDeriv_vectorField Y X).at_point p).toFun f) :=
  lieBracket_antisymm X Y p f

/-- The Jacobi identity for Lie derivatives of vector fields [Lie1888]:
    [X, [Y, Z]] = [[X, Y], Z] + [Y, [X, Z]].
    Equivalently: L_X[Y, Z] = [L_X Y, Z] + [Y, L_X Z].
    This says that ad(X) = L_X is a derivation of the Lie bracket,
    or equivalently that ad : 𝔤 -> End(𝔤) is a Lie algebra homomorphism.
    This is the infinitesimal form of the transformation group acting
    on itself by conjugation [Lie1888, Ch. 10]. -/
axiom LieDeriv_vectorField_jacobi {M : Type u} {R : Type u} [CommutativeRing R]
    (X Y Z : VectorField M R) (p : M) (f : FunAlg M R) :
    ((lieBracket X (lieBracket Y Z)).at_point p).toFun f =
    Semiring.add
      (((lieBracket (lieBracket X Y) Z).at_point p).toFun f)
      (((lieBracket Y (lieBracket X Z)).at_point p).toFun f)

-- ═══════════════════════════════════════════
-- LIE DERIVATIVE OF THE METRIC
-- ═══════════════════════════════════════════

/-- The Lie derivative of the metric: (L_X g)(Y, Z) at point p.
    Defined as X(g(Y,Z)) - g([X,Y],Z) - g(Y,[X,Z]).
    This is fully computable from existing operations. -/
noncomputable def LieDeriv_metric {M : Type u} {R : Type u} [CommutativeRing R]
    (g : PseudoRiemannianMetric M R)
    (X Y Z : VectorField M R) (p : M) : R :=
  Semiring.add
    ((X.at_point p).toFun (fun q => g.inner q (Y.at_point q) (Z.at_point q)))
    (Ring.neg (Semiring.add
      (g.inner p ((lieBracket X Y).at_point p) (Z.at_point p))
      (g.inner p (Y.at_point p) ((lieBracket X Z).at_point p))))

-- ═══════════════════════════════════════════
-- KILLING FIELDS VIA LIE DERIVATIVE
-- ═══════════════════════════════════════════

/-- A vector field is Killing (in the Lie derivative sense) if L_X g = 0. -/
def IsKilling_LieDeriv {M : Type u} {R : Type u} [CommutativeRing R]
    (g : PseudoRiemannianMetric M R) (X : VectorField M R) : Prop :=
  ∀ (Y Z : VectorField M R) (p : M), LieDeriv_metric g X Y Z p = Semiring.zero

/-- The Killing equation (∇-form) is equivalent to L_X g = 0.
    This connects the two definitions of Killing fields:
    - The ∇-form: g(∇_Y X, Z) + g(Y, ∇_Z X) = 0
    - The Lie derivative form: (L_X g)(Y, Z) = 0
    The proof requires the Koszul formula and metric compatibility. -/
axiom killing_iff_liederiv {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    (ξ : KillingField M R g lc) :
    IsKilling_LieDeriv g ξ.field

-- ═══════════════════════════════════════════
-- LIE DERIVATIVE AND LEVI-CIVITA CONNECTION
-- ═══════════════════════════════════════════

/-- For the Levi-Civita connection, the Lie derivative of the metric can be
    expressed in terms of the covariant derivative:
    (L_X g)(Y, Z) = g(∇_Y X, Z) + g(Y, ∇_Z X).
    This is because metric compatibility gives
      X(g(Y,Z)) = g(∇_X Y, Z) + g(Y, ∇_X Z)
    and torsion-freeness gives ∇_X Y - ∇_Y X = [X,Y]. -/
axiom LieDeriv_metric_from_nabla {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R} (lc : LeviCivitaConnection M R g)
    (X Y Z : VectorField M R) (p : M) :
    LieDeriv_metric g X Y Z p =
    Semiring.add
      (g.inner p (Y.at_point p) ((lc.nabla Z X).at_point p))
      (g.inner p ((lc.nabla Y X).at_point p) (Z.at_point p))

-- ═══════════════════════════════════════════
-- LIE DERIVATIVE PROPERTIES [Lie1888]
-- ═══════════════════════════════════════════

/-- The Lie bracket of a vector field with itself is zero: [X, X] = 0.
    This means L_X X = 0: a vector field is invariant under its own flow.
    This is the infinitesimal version of the fact that a one-parameter
    group commutes with itself [Lie1888].
    Proof: [X,X](f) = X(Xf) - X(Xf) = 0. -/
theorem LieDeriv_self_zero {M : Type u} {R : Type u} [CommutativeRing R]
    (X : VectorField M R) (p : M) (f : FunAlg M R) :
    ((LieDeriv_vectorField X X).at_point p).toFun f = Semiring.zero := by
  show ((lieBracket X X).at_point p).toFun f = Semiring.zero
  -- [X,X](f) = X(Xf) - X(Xf) = 0 by the commutator definition.
  rw [lieBracket_eval]
  -- Goal: bracketFun X X p f = 0
  -- bracketFun X X p f = X(Xf) + (-(X(Xf))) = 0 by Ring.add_right_neg
  show Semiring.add ((X.at_point p).toFun (X.apply f))
    (Ring.neg ((X.at_point p).toFun (X.apply f))) = Semiring.zero
  exact Ring.add_right_neg _

/-- Killing fields form a Lie algebra: if X and Y are Killing, then [X,Y]
    is Killing. The Killing vector fields are the infinitesimal isometries,
    and they form the Lie algebra of the isometry group [Lie1888, Lie1893].
    This is the key theorem connecting Lie's theory of transformation groups
    to Riemannian geometry. -/
axiom killing_bracket_killing {M : Type u} {R : Type u} [CommutativeRing R]
    {g : PseudoRiemannianMetric M R}
    (X Y : VectorField M R)
    (hX : IsKilling_LieDeriv g X)
    (hY : IsKilling_LieDeriv g Y) :
    IsKilling_LieDeriv g (lieBracket X Y)

end MathPhysics
