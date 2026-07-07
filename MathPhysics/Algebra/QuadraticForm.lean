/-
  Symmetric bilinear forms and quadratic forms.

  "The theory of quadratic forms is one of the most beautiful chapters
  of algebra, and its connections with number theory, geometry, and
  analysis run deep." -- adapted from Weil [Wei67]

  Used to define the Minkowski metric eta(v,w) = -v0*w0 + v1*w1 + v2*w2 + v3*w3
  and the general pseudo-Riemannian inner product.

  Bourbaki [Bou39], Algebre IX: the relationship between symmetric bilinear
  forms and quadratic forms is mediated by the POLARIZATION IDENTITY:
    B(u, v) = (1/2)(Q(u + v) - Q(u) - Q(v))
  which recovers the bilinear form from the quadratic form when 2 is
  invertible. In characteristic 2, this correspondence breaks down and
  one must treat quadratic forms as primitive objects.

  Weil's work on the Weil conjectures [Wei49] used quadratic forms over
  finite fields, where the characteristic is often 2 and the polarization
  identity fails. The formalization here handles the general case.

  References:
    [Wei46]  A. Weil, "Foundations of Algebraic Geometry",
             AMS Colloquium Publications 29 (1946).
    [Wei49]  A. Weil, "Numbers of solutions of equations in finite fields",
             Bull. Amer. Math. Soc. 55 (1949) 497-508.
    [Wei67]  A. Weil, "Basic Number Theory", Springer Grundlehren 144 (1967).
    [Bou39]  N. Bourbaki, "Elements de mathematique: Algebre",
             Hermann, Paris (1939-).
-/

import MathPhysics.Algebra.Module
import MathPhysics.Algebra.FinVec
import MathPhysics.Algebra.OrderedField

namespace MathPhysics

universe u v

/-- A symmetric bilinear form on a module M over a ring R. -/
structure SymBilinearForm (R : Type u) (M : Type v) [Ring R] [Module R M] where
  toFun : M → M → R
  symmetric : ∀ (u v : M), toFun u v = toFun v u
  bilinear_add_left : ∀ (u₁ u₂ v : M),
    toFun (Module.add (R := R) u₁ u₂) v = Semiring.add (toFun u₁ v) (toFun u₂ v)
  bilinear_smul_left : ∀ (r : R) (u v : M),
    toFun (Module.smul r u) v = Semiring.mul r (toFun u v)

namespace SymBilinearForm

variable {R : Type u} {M : Type v} [Ring R] [Module R M]

/-- Bilinearity in the second argument: B(u, v₁ + v₂) = B(u,v₁) + B(u,v₂). -/
theorem bilinear_add_right (B : SymBilinearForm R M) (u v₁ v₂ : M) :
    B.toFun u (Module.add (R := R) v₁ v₂) =
    Semiring.add (B.toFun u v₁) (B.toFun u v₂) := by
  rw [B.symmetric, B.bilinear_add_left, B.symmetric v₁, B.symmetric v₂]

/-- Scalar multiplication in the second argument: B(u, rv) = r · B(u,v). -/
theorem bilinear_smul_right (B : SymBilinearForm R M) (r : R) (u v : M) :
    B.toFun u (Module.smul r v) = Semiring.mul r (B.toFun u v) := by
  rw [B.symmetric, B.bilinear_smul_left, B.symmetric v]

/-- B(0, v) = 0. -/
theorem map_zero_left (B : SymBilinearForm R M) (v : M) :
    B.toFun (Module.zero (R := R)) v = Semiring.zero := by
  have h := B.bilinear_smul_left Semiring.zero v v
  rw [Module.zero_smul (R := R), Semiring.zero_mul] at h
  exact h

/-- B(v, 0) = 0. -/
theorem map_zero_right (B : SymBilinearForm R M) (v : M) :
    B.toFun v (Module.zero (R := R)) = Semiring.zero := by
  rw [B.symmetric]; exact B.map_zero_left v

/-- B(-u, v) = -B(u, v). -/
theorem map_neg_left (B : SymBilinearForm R M) (u v : M) :
    B.toFun (Module.neg (R := R) u) v = Ring.neg (B.toFun u v) := by
  rw [← Module.neg_one_smul (R := R), B.bilinear_smul_left, Ring.neg_mul,
      Semiring.one_mul]

/-- B(u, -v) = -B(u, v). -/
theorem map_neg_right (B : SymBilinearForm R M) (u v : M) :
    B.toFun u (Module.neg (R := R) v) = Ring.neg (B.toFun u v) := by
  rw [B.symmetric, B.map_neg_left, B.symmetric v]

end SymBilinearForm

/-- A bilinear form is nondegenerate if the only element orthogonal to
    everything is zero. -/
def IsNondegenerate {R : Type u} {M : Type v} [Ring R] [Module R M]
    (B : SymBilinearForm R M) : Prop :=
  ∀ (v : M), (∀ (w : M), B.toFun v w = Semiring.zero) → v = Module.zero (R := R)

/-- The quadratic form associated to a bilinear form: Q(v) = B(v,v). -/
def quadraticForm {R : Type u} {M : Type v} [Ring R] [Module R M]
    (B : SymBilinearForm R M) (v : M) : R :=
  B.toFun v v

/-- Q(rv) = r² · Q(v). -/
theorem quadratic_smul {R : Type u} {M : Type v} [Ring R] [Module R M]
    (B : SymBilinearForm R M) (r : R) (v : M) :
    quadraticForm B (Module.smul r v) =
    Semiring.mul (Semiring.mul r r) (quadraticForm B v) := by
  unfold quadraticForm
  rw [B.bilinear_smul_left, B.bilinear_smul_right, ← Semiring.mul_assoc]

/-- Q(0) = 0. -/
theorem quadratic_zero {R : Type u} {M : Type v} [Ring R] [Module R M]
    (B : SymBilinearForm R M) :
    quadraticForm B (Module.zero (R := R)) = Semiring.zero := by
  unfold quadraticForm; exact B.map_zero_left _

/-- Q(-v) = Q(v): the quadratic form is even.
    This follows from (-v)(-v) = v*v in any ring. -- Bourbaki [Bou39] -/
theorem quadratic_neg {R : Type u} {M : Type v} [Ring R] [Module R M]
    (B : SymBilinearForm R M) (v : M) :
    quadraticForm B (Module.neg (R := R) v) = quadraticForm B v := by
  unfold quadraticForm
  rw [B.map_neg_left, B.map_neg_right, Ring.neg_neg]

/-- The polarization identity (pre-factor form):
    Q(u + v) = Q(u) + Q(v) + B(u, v) + B(v, u)
             = Q(u) + Q(v) + 2 * B(u, v)  (by symmetry)

    Since we work over a general ring (possibly of characteristic 2),
    we state this without dividing by 2:
      Q(u + v) - Q(u) - Q(v) = B(u, v) + B(v, u)

    Bourbaki [Bou39], Algebre IX.3: this identity is the fundamental
    relationship between quadratic and bilinear forms. When 2 is
    invertible, B(u,v) = (1/2)(Q(u+v) - Q(u) - Q(v)), recovering the
    bilinear form from the quadratic form. In characteristic 2, this
    fails, and the bilinear form and quadratic form carry genuinely
    different information.

    Weil [Wei49] exploited this distinction when counting points on
    varieties over finite fields of characteristic 2. -- A. Weil -/
theorem polarization_identity {R : Type u} {M : Type v} [Ring R] [Module R M]
    (B : SymBilinearForm R M) (u v : M) :
    quadraticForm B (Module.add (R := R) u v) =
    Semiring.add (Semiring.add (quadraticForm B u) (quadraticForm B v))
                  (Semiring.add (B.toFun u v) (B.toFun v u)) := by
  unfold quadraticForm
  rw [B.bilinear_add_left, B.bilinear_add_right, B.bilinear_add_right]
  -- Goal: (B(u,u) + B(u,v)) + (B(v,u) + B(v,v)) = (B(u,u) + B(v,v)) + (B(u,v) + B(v,u))
  -- Step 1: flatten left: a + (b + (c + d))
  rw [Semiring.add_assoc (B.toFun u u) (B.toFun u v)
        (Semiring.add (B.toFun v u) (B.toFun v v))]
  -- Step 2: reassociate inner: b + (c + d) -> (b + c) + d
  rw [← Semiring.add_assoc (B.toFun u v) (B.toFun v u) (B.toFun v v)]
  -- Now: a + ((b + c) + d)
  -- Step 3: swap (b+c) and d
  rw [Semiring.add_comm
        (Semiring.add (B.toFun u v) (B.toFun v u)) (B.toFun v v)]
  -- Now: a + (d + (b + c))
  -- Step 4: re-associate: a + (d + (b + c)) -> (a + d) + (b + c)
  rw [← Semiring.add_assoc (B.toFun u u) (B.toFun v v)
        (Semiring.add (B.toFun u v) (B.toFun v u))]

/-- Simplified polarization in a commutative ring with symmetric bilinear form:
    Q(u + v) = Q(u) + Q(v) + 2 * B(u, v)
    where "2 * B(u,v)" means B(u,v) + B(u,v). -/
theorem polarization_symmetric {R : Type u} {M : Type v} [Ring R] [Module R M]
    (B : SymBilinearForm R M) (u v : M) :
    quadraticForm B (Module.add (R := R) u v) =
    Semiring.add (Semiring.add (quadraticForm B u) (quadraticForm B v))
                  (Semiring.add (B.toFun u v) (B.toFun u v)) := by
  rw [polarization_identity, B.symmetric v u]

/-- B(u, v) = (1/2)(Q(u+v) - Q(u) - Q(v)) when expressed in terms of
    the polarization identity. More precisely:
    B(u,v) + B(v,u) = Q(u+v) - Q(u) - Q(v).
    This is the content-bearing direction of the polarization identity,
    stated without division. -- Bourbaki [Bou39], Algebre IX -/
theorem bilinear_from_quadratic {R : Type u} {M : Type v} [Ring R] [Module R M]
    (B : SymBilinearForm R M) (u v : M) :
    Semiring.add (B.toFun u v) (B.toFun v u) =
    Ring.sub (Ring.sub (quadraticForm B (Module.add (R := R) u v))
                       (quadraticForm B u))
             (quadraticForm B v) := by
  rw [polarization_identity]
  show Semiring.add (B.toFun u v) (B.toFun v u) =
    Semiring.add
      (Semiring.add
        (Semiring.add (Semiring.add (quadraticForm B u) (quadraticForm B v))
                      (Semiring.add (B.toFun u v) (B.toFun v u)))
        (Ring.neg (quadraticForm B u)))
      (Ring.neg (quadraticForm B v))
  rw [Semiring.add_assoc
        (Semiring.add (quadraticForm B u) (quadraticForm B v))
        (Semiring.add (B.toFun u v) (B.toFun v u))
        (Ring.neg (quadraticForm B u)),
      Semiring.add_comm
        (Semiring.add (B.toFun u v) (B.toFun v u))
        (Ring.neg (quadraticForm B u)),
      ← Semiring.add_assoc
        (Semiring.add (quadraticForm B u) (quadraticForm B v))
        (Ring.neg (quadraticForm B u))
        (Semiring.add (B.toFun u v) (B.toFun v u)),
      Semiring.add_assoc (quadraticForm B u) (quadraticForm B v)
        (Ring.neg (quadraticForm B u)),
      Semiring.add_comm (quadraticForm B v) (Ring.neg (quadraticForm B u)),
      ← Semiring.add_assoc (quadraticForm B u) (Ring.neg (quadraticForm B u))
        (quadraticForm B v),
      Ring.add_right_neg, Semiring.zero_add,
      Semiring.add_assoc (quadraticForm B v)
        (Semiring.add (B.toFun u v) (B.toFun v u))
        (Ring.neg (quadraticForm B v)),
      Semiring.add_comm
        (Semiring.add (B.toFun u v) (B.toFun v u))
        (Ring.neg (quadraticForm B v)),
      ← Semiring.add_assoc (quadraticForm B v)
        (Ring.neg (quadraticForm B v))
        (Semiring.add (B.toFun u v) (B.toFun v u)),
      Ring.add_right_neg, Semiring.zero_add]

/-- A diagonal bilinear form on FinVec n R defined by a sign vector:
    B(v,w) = Σᵢ signs(i) * v(i) * w(i). -/
noncomputable def diagonalForm {n : Nat} {R : Type u} [CommutativeRing R]
    (signs : Fin n → R) : SymBilinearForm R (FinVec n R) where
  toFun := fun v w => finSum n (fun i => Semiring.mul (signs i) (Semiring.mul (v i) (w i)))
  symmetric := fun v w => by
    apply finSum_congr; intro i
    rw [CommutativeRing.mul_comm (v i) (w i)]
  bilinear_add_left := fun u₁ u₂ v => by
    show finSum n (fun i => Semiring.mul (signs i)
      (Semiring.mul (Semiring.add (u₁ i) (u₂ i)) (v i))) =
      Semiring.add
        (finSum n (fun i => Semiring.mul (signs i) (Semiring.mul (u₁ i) (v i))))
        (finSum n (fun i => Semiring.mul (signs i) (Semiring.mul (u₂ i) (v i))))
    have h : ∀ i, Semiring.mul (signs i)
        (Semiring.mul (Semiring.add (u₁ i) (u₂ i)) (v i)) =
      Semiring.add (Semiring.mul (signs i) (Semiring.mul (u₁ i) (v i)))
                    (Semiring.mul (signs i) (Semiring.mul (u₂ i) (v i))) := fun i => by
      rw [Semiring.right_distrib, Semiring.left_distrib]
    rw [finSum_congr n _ _ h, finSum_add]
  bilinear_smul_left := fun r u v => by
    show finSum n (fun i => Semiring.mul (signs i)
      (Semiring.mul (Semiring.mul r (u i)) (v i))) =
      Semiring.mul r (finSum n (fun i => Semiring.mul (signs i) (Semiring.mul (u i) (v i))))
    have h : ∀ i, Semiring.mul (signs i)
        (Semiring.mul (Semiring.mul r (u i)) (v i)) =
      Semiring.mul r (Semiring.mul (signs i) (Semiring.mul (u i) (v i))) := fun i => by
      rw [Semiring.mul_assoc r (u i), ← Semiring.mul_assoc (signs i),
          ← Semiring.mul_assoc r (signs i),
          CommutativeRing.mul_comm r (signs i),
          Semiring.mul_assoc]
    rw [finSum_congr n _ _ h, finSum_smul_left]

end MathPhysics
