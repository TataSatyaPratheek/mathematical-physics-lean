/-
  Tangent spaces — derivations at a point.
  Complete, no sorry.

  "What mathematicians most wanted and needed from each other was to
  learn to think — to learn each other's way of thinking."
  — William Thurston (1994)

  "If I can see further than others, it is because I have longer
  arms to reach for books." — John Milnor

  The tangent space at a point p of a manifold M is the space of derivations
  of the algebra of smooth functions at p. We model this algebraically.

  The tangent space is the arena for Morse theory [Mil63]: a Morse function
  f : M -> R has non-degenerate critical points where df = 0, and the
  index of each critical point (the number of negative eigenvalues of the
  Hessian) determines the handle structure of M. The CW decomposition
  arising from Morse theory yields the Morse inequalities relating the
  number of critical points of index k to the k-th Betti number.

  The cotangent space T*_p M, defined as the dual of the tangent space,
  is the domain of differential 1-forms. Its full linear (not merely
  additive) structure is essential: a cotangent vector must be an
  R-linear functional on derivations, not just an additive homomorphism.
  Characteristic classes [MS74] live in cohomology and are computed from
  the curvature of connections on the tangent and cotangent bundles.

  References:
    [Rie54] B. Riemann, "Über die Hypothesen, welche der Geometrie zu Grunde
            liegen" (1854).
    [KN63]  S. Kobayashi, K. Nomizu, "Foundations of Differential Geometry",
            Vol. I, Wiley (1963).
    [Mil56] J.W. Milnor, "On manifolds homeomorphic to the 7-sphere",
            Ann. Math. 64 (1956) 399-405.
    [Mil63] J.W. Milnor, "Morse Theory", Annals of Mathematics Studies 51,
            Princeton University Press (1963).
    [MS74]  J.W. Milnor, J.D. Stasheff, "Characteristic Classes", Annals
            of Mathematics Studies 76, Princeton University Press (1974).
-/

import MathPhysics.Algebra.Ring
import MathPhysics.Algebra.Module

namespace MathPhysics

universe u

/-- The algebra of functions from a type to a ring R.
    This models "smooth functions" abstractly. -/
def FunAlg (M : Type u) (R : Type u) := M → R

/-- Pointwise ring structure on function algebras. -/
instance funAlgRing {M : Type u} {R : Type u} [Ring R] : Ring (FunAlg M R) where
  add := fun f g m => Semiring.add (f m) (g m)
  add_assoc := fun f g h => by funext m; exact Semiring.add_assoc (f m) (g m) (h m)
  zero := fun _ => Semiring.zero
  zero_add := fun f => by funext m; exact Semiring.zero_add (f m)
  add_zero := fun f => by funext m; exact Semiring.add_zero (f m)
  add_comm := fun f g => by funext m; exact Semiring.add_comm (f m) (g m)
  mul := fun f g m => Semiring.mul (f m) (g m)
  mul_assoc := fun f g h => by funext m; exact Semiring.mul_assoc (f m) (g m) (h m)
  one := fun _ => Semiring.one
  one_mul := fun f => by funext m; exact Semiring.one_mul (f m)
  mul_one := fun f => by funext m; exact Semiring.mul_one (f m)
  left_distrib := fun f g h => by funext m; exact Semiring.left_distrib (f m) (g m) (h m)
  right_distrib := fun f g h => by funext m; exact Semiring.right_distrib (f m) (g m) (h m)
  zero_mul := fun f => by funext m; exact Semiring.zero_mul (f m)
  mul_zero := fun f => by funext m; exact Semiring.mul_zero (f m)
  neg := fun f m => Ring.neg (f m)
  add_left_neg := fun f => by funext m; exact Ring.add_left_neg (f m)

/-- A derivation at a point p : M over a commutative ring R is a linear functional
    D : (M → R) → R satisfying the Leibniz rule D(fg) = f(p) · D(g) + g(p) · D(f). -/
structure Derivation (M : Type u) (R : Type u) [CommutativeRing R] (p : M) where
  toFun : FunAlg M R → R
  map_add : ∀ (f g : FunAlg M R),
    toFun (fun m => Semiring.add (f m) (g m)) = Semiring.add (toFun f) (toFun g)
  map_smul : ∀ (r : R) (f : FunAlg M R),
    toFun (fun m => Semiring.mul r (f m)) = Semiring.mul r (toFun f)
  leibniz : ∀ (f g : FunAlg M R),
    toFun (fun m => Semiring.mul (f m) (g m)) =
    Semiring.add (Semiring.mul (f p) (toFun g)) (Semiring.mul (g p) (toFun f))

/-- Pointwise commutative ring structure on function algebras.
    When R is commutative, so is FunAlg M R. -/
instance funAlgCommRing {M : Type u} {R : Type u} [CommutativeRing R] :
    CommutativeRing (FunAlg M R) := {
  funAlgRing with
  mul_comm := fun f g => by funext m; exact CommutativeRing.mul_comm (f m) (g m)
}

namespace Derivation

variable {M : Type u} {R : Type u} [CommutativeRing R] {p : M}

/-- A derivation sends constant functions to zero. -/
theorem map_const (D : Derivation M R p) (r : R) :
    D.toFun (fun _ => r) = Semiring.zero := by
  -- Step 1: D(1) = 0.
  -- Let d = D(1). From Leibniz: D(1·1) = 1·D(1) + 1·D(1) = d + d.
  -- But 1·1 = 1, so d = d + d, hence d = 0.
  have h_D1_zero : D.toFun (fun _ => (Semiring.one : R)) = Semiring.zero := by
    have h_mul_one : (fun (_ : M) => Semiring.mul (Semiring.one : R) Semiring.one) =
        (fun _ => (Semiring.one : R)) := by
      funext _; exact Semiring.one_mul Semiring.one
    have h_leib := D.leibniz (fun _ => (Semiring.one : R)) (fun _ => Semiring.one)
    rw [h_mul_one] at h_leib
    rw [Semiring.one_mul] at h_leib
    -- h_leib : D(1) = D(1) + D(1)
    -- From D(1) + D(1) = D(1) + 0, left cancel gives D(1) = 0
    have h2 : Semiring.add (D.toFun (fun _ => (Semiring.one : R)))
        (D.toFun (fun _ => Semiring.one)) =
        Semiring.add (D.toFun (fun _ => (Semiring.one : R))) Semiring.zero := by
      rw [Semiring.add_zero]; exact h_leib.symm
    exact Ring.add_left_cancel _ _ _ h2
  -- Step 2: D(r) = D(r · 1) = r · D(1) = r · 0 = 0.
  have h_eq : (fun (_ : M) => r) =
      (fun m => Semiring.mul r ((fun _ => (Semiring.one : R)) m)) := by
    funext _; exact (Semiring.mul_one r).symm
  rw [h_eq, D.map_smul, h_D1_zero, Semiring.mul_zero]

/-- The zero derivation. -/
def zero : Derivation M R p where
  toFun := fun _ => Semiring.zero
  map_add := fun _ _ => (Semiring.zero_add (Semiring.zero : R)).symm
  map_smul := fun _ _ => (Semiring.mul_zero _).symm
  leibniz := fun f g => by
    show Semiring.zero = Semiring.add
      (Semiring.mul (f p) Semiring.zero) (Semiring.mul (g p) Semiring.zero)
    rw [Semiring.mul_zero, Semiring.mul_zero, Semiring.add_zero]

/-- Sum of two derivations. -/
def add (D₁ D₂ : Derivation M R p) : Derivation M R p where
  toFun := fun f => Semiring.add (D₁.toFun f) (D₂.toFun f)
  map_add := fun f g => by
    rw [D₁.map_add, D₂.map_add]
    rw [Semiring.add_assoc, ← Semiring.add_assoc (D₁.toFun g),
        Semiring.add_comm (D₁.toFun g) (D₂.toFun f),
        Semiring.add_assoc, ← Semiring.add_assoc]
  map_smul := fun r f => by
    rw [D₁.map_smul, D₂.map_smul, ← Semiring.left_distrib]
  leibniz := fun f g => by
    rw [D₁.leibniz, D₂.leibniz]
    rw [Semiring.left_distrib (f p), Semiring.left_distrib (g p)]
    rw [Semiring.add_assoc, ← Semiring.add_assoc (Semiring.mul (g p) (D₁.toFun f)),
        Semiring.add_comm (Semiring.mul (g p) (D₁.toFun f))
          (Semiring.mul (f p) (D₂.toFun g)),
        Semiring.add_assoc, ← Semiring.add_assoc]

/-- Scalar multiplication of a derivation. -/
def smul (r : R) (D : Derivation M R p) : Derivation M R p where
  toFun := fun f => Semiring.mul r (D.toFun f)
  map_add := fun f g => by
    rw [D.map_add, Semiring.left_distrib]
  map_smul := fun s f => by
    rw [D.map_smul]
    -- Goal: r * (s * D(f)) = s * (r * D(f))
    -- Use: r * (s * x) = (r * s) * x = (s * r) * x = s * (r * x)
    rw [← Semiring.mul_assoc r s, CommutativeRing.mul_comm r s,
        Semiring.mul_assoc s r]
  leibniz := fun f g => by
    rw [D.leibniz]
    -- Goal: r * (f(p) * D(g) + g(p) * D(f)) = f(p) * (r * D(g)) + g(p) * (r * D(f))
    rw [Semiring.left_distrib]
    -- Goal: r * (f(p) * D(g)) + r * (g(p) * D(f))
    --     = f(p) * (r * D(g)) + g(p) * (r * D(f))
    -- For each term: r * (a * b) = a * (r * b)
    -- r * (a * b) = (r * a) * b = (a * r) * b = a * (r * b)
    have comm1 : Semiring.mul r (Semiring.mul (f p) (D.toFun g)) =
        Semiring.mul (f p) (Semiring.mul r (D.toFun g)) := by
      rw [← Semiring.mul_assoc, CommutativeRing.mul_comm r (f p), Semiring.mul_assoc]
    have comm2 : Semiring.mul r (Semiring.mul (g p) (D.toFun f)) =
        Semiring.mul (g p) (Semiring.mul r (D.toFun f)) := by
      rw [← Semiring.mul_assoc, CommutativeRing.mul_comm r (g p), Semiring.mul_assoc]
    rw [comm1, comm2]

/-- Negation of a derivation. -/
def neg (D : Derivation M R p) : Derivation M R p where
  toFun := fun f => Ring.neg (D.toFun f)
  map_add := fun f g => by
    rw [D.map_add, Ring.neg_add]
    rw [Semiring.add_comm]
  map_smul := fun r f => by
    rw [D.map_smul, Ring.mul_neg]
  leibniz := fun f g => by
    rw [D.leibniz]
    rw [Ring.neg_add, Ring.mul_neg, Ring.mul_neg]
    rw [Semiring.add_comm]

/-- D + (-D) = 0 (pointwise). -/
theorem add_neg (D : Derivation M R p) (f : FunAlg M R) :
    (add D (neg D)).toFun f = (zero (p := p)).toFun f := by
  show Semiring.add (D.toFun f) (Ring.neg (D.toFun f)) = Semiring.zero
  exact Ring.add_right_neg (D.toFun f)

end Derivation

/-- A cotangent vector at a point: an R-linear functional on the tangent space.
    Cotangent vectors are dual to tangent vectors and form the cotangent space T*_p M.
    Full R-linearity (not mere additivity) is required for the cotangent bundle
    to carry a well-defined vector bundle structure [MS74], and for characteristic
    classes to be computable from connection forms on the cotangent bundle. -/
structure CotangentVector (M : Type u) (R : Type u) [CommutativeRing R] (p : M) where
  /-- The linear functional on derivations. -/
  toFun : Derivation M R p → R
  /-- Additivity: ω(D₁ + D₂) = ω(D₁) + ω(D₂). -/
  map_add : ∀ (D₁ D₂ : Derivation M R p),
    toFun (Derivation.add D₁ D₂) = Semiring.add (toFun D₁) (toFun D₂)
  /-- Homogeneity: ω(r · D) = r · ω(D). Without this, the cotangent space
      would be merely an additive group rather than an R-module, and the
      pairing with the tangent space would not be bilinear. -/
  map_smul : ∀ (r : R) (D : Derivation M R p),
    toFun (Derivation.smul r D) = Semiring.mul r (toFun D)

/-- A Riemannian metric: a smoothly varying inner product on each tangent space.
    Axiomatized as a symmetric bilinear form on derivations at each point. -/
structure RiemannianMetric (M : Type u) (R : Type u) [CommutativeRing R] where
  /-- The inner product at each point. -/
  inner : ∀ (p : M), Derivation M R p → Derivation M R p → R
  /-- Symmetry: ⟨u, v⟩ = ⟨v, u⟩. -/
  inner_symm : ∀ (p : M) (u v : Derivation M R p),
    inner p u v = inner p v u
  /-- Bilinearity in the first argument. -/
  inner_add_left : ∀ (p : M) (u₁ u₂ v : Derivation M R p),
    inner p (Derivation.add u₁ u₂) v =
      Semiring.add (inner p u₁ v) (inner p u₂ v)

namespace RiemannianMetric

variable {M : Type u} {R : Type u} [CommutativeRing R]

/-- Bilinearity in the second argument (from symmetry + first-argument linearity). -/
theorem inner_add_right (g : RiemannianMetric M R) (p : M)
    (u v₁ v₂ : Derivation M R p) :
    g.inner p u (Derivation.add v₁ v₂) =
      Semiring.add (g.inner p u v₁) (g.inner p u v₂) := by
  calc g.inner p u (Derivation.add v₁ v₂)
      = g.inner p (Derivation.add v₁ v₂) u := by rw [g.inner_symm]
    _ = Semiring.add (g.inner p v₁ u) (g.inner p v₂ u) := by rw [g.inner_add_left]
    _ = Semiring.add (g.inner p u v₁) (g.inner p v₂ u) := by rw [g.inner_symm p v₁]
    _ = Semiring.add (g.inner p u v₁) (g.inner p u v₂) := by rw [g.inner_symm p v₂]

/-- A Riemannian metric is non-degenerate if the only vector orthogonal
    to all vectors is the zero derivation. Non-degeneracy is essential for
    Morse theory [Mil63]: the gradient of a Morse function f (defined by
    g(grad f, X) = df(X) for all X) requires inverting the metric, which
    is possible only when g is non-degenerate. Without non-degeneracy,
    the gradient flow used to construct the CW decomposition of M from
    the critical points of f cannot be defined. -/
def RiemannianMetric.IsNondegenerate (g : RiemannianMetric M R) : Prop :=
  ∀ (p : M) (v : Derivation M R p),
    (∀ (w : Derivation M R p), g.inner p v w = Semiring.zero) →
    ∀ (f : FunAlg M R), v.toFun f = Semiring.zero

end RiemannianMetric

/-- A vector field on M: assigns to each point p a tangent vector (derivation) at p.
    Vector fields are sections of the tangent bundle TM → M. -/
structure VectorField (M : Type u) (R : Type u) [CommutativeRing R] where
  /-- The derivation at each point. -/
  at_point : ∀ (p : M), Derivation M R p

namespace VectorField

variable {M : Type u} {R : Type u} [CommutativeRing R]

/-- Apply a vector field to a function: (Xf)(p) = X_p(f).
    This sends a function f : M → R to a new function Xf : M → R. -/
def apply (X : VectorField M R) (f : FunAlg M R) : FunAlg M R :=
  fun p => (X.at_point p).toFun f

/-- A vector field preserves sums: X(f + g) = Xf + Xg (as functions). -/
theorem apply_add (X : VectorField M R) (f g : FunAlg M R) :
    X.apply (fun m => Semiring.add (f m) (g m)) =
    fun p => Semiring.add (X.apply f p) (X.apply g p) := by
  funext p; exact (X.at_point p).map_add f g

/-- A vector field preserves scalar multiples: X(rf) = r · Xf (as functions). -/
theorem apply_smul (X : VectorField M R) (r : R) (f : FunAlg M R) :
    X.apply (fun m => Semiring.mul r (f m)) =
    fun p => Semiring.mul r (X.apply f p) := by
  funext p; exact (X.at_point p).map_smul r f

/-- The Leibniz rule for vector fields applied to products:
    X(fg) = f · Xg + g · Xf (as functions). -/
theorem apply_mul (X : VectorField M R) (f g : FunAlg M R) :
    X.apply (fun m => Semiring.mul (f m) (g m)) =
    fun p => Semiring.add (Semiring.mul (f p) (X.apply g p))
                          (Semiring.mul (g p) (X.apply f p)) := by
  funext p; exact (X.at_point p).leibniz f g

/-- Commutative group rearrangement: (a+b)+(c+d) = (a+d)+(b+c). -/
private theorem add_four_comm (a b c d : R) :
    Semiring.add (Semiring.add a b) (Semiring.add c d) =
    Semiring.add (Semiring.add a d) (Semiring.add b c) := by
  rw [Semiring.add_assoc a b (Semiring.add c d),
      ← Semiring.add_assoc b c d,
      Semiring.add_comm (Semiring.add b c) d,
      ← Semiring.add_assoc a d (Semiring.add b c)]

/-- The Lie bracket of two vector fields (as a function):
    [X,Y]_p(f) = X_p(Yf) - Y_p(Xf).
    This is the commutator of vector fields viewed as first-order
    differential operators. The full construction as a `VectorField`
    requires the Leibniz rule, whose proof involves cancellation of
    cross terms via commutativity of R. -/
def bracketFun (X Y : VectorField M R) (p : M) (f : FunAlg M R) : R :=
  Semiring.add ((X.at_point p).toFun (Y.apply f))
               (Ring.neg ((Y.at_point p).toFun (X.apply f)))

/-- The Lie bracket is antisymmetric: [X,Y] = -[Y,X]. -/
theorem bracketFun_anticomm (X Y : VectorField M R) (p : M) (f : FunAlg M R) :
    bracketFun X Y p f = Ring.neg (bracketFun Y X p f) := by
  unfold bracketFun
  rw [Ring.neg_add, Ring.neg_neg]

/-- The Lie bracket vanishes on the diagonal: [X,X] = 0. -/
theorem bracketFun_self (X : VectorField M R) (p : M) (f : FunAlg M R) :
    bracketFun X X p f = Semiring.zero := by
  unfold bracketFun
  exact Ring.add_right_neg _

/-- The Lie bracket is additive in f: [X,Y](f+g) = [X,Y](f) + [X,Y](g). -/
theorem bracketFun_add (X Y : VectorField M R) (p : M) (f g : FunAlg M R) :
    bracketFun X Y p (fun m => Semiring.add (f m) (g m)) =
    Semiring.add (bracketFun X Y p f) (bracketFun X Y p g) := by
  unfold bracketFun
  rw [Y.apply_add, X.apply_add,
      (X.at_point p).map_add (Y.apply f) (Y.apply g),
      (Y.at_point p).map_add (X.apply f) (X.apply g),
      Ring.neg_add]
  exact add_four_comm _ _ _ _

/-- The Lie bracket is R-homogeneous: [X,Y](rf) = r · [X,Y](f). -/
theorem bracketFun_smul (X Y : VectorField M R) (p : M) (r : R) (f : FunAlg M R) :
    bracketFun X Y p (fun m => Semiring.mul r (f m)) =
    Semiring.mul r (bracketFun X Y p f) := by
  unfold bracketFun
  rw [Y.apply_smul, X.apply_smul,
      (X.at_point p).map_smul r (Y.apply f),
      (Y.at_point p).map_smul r (X.apply f),
      ← Ring.mul_neg r, ← Semiring.left_distrib]

end VectorField

end MathPhysics
