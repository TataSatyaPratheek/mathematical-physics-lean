/-
  Finite-dimensional vectors and matrices.

  "Rien n'est beau que le vrai." ("Nothing is beautiful but the truth.")
  -- a motto Bourbaki might have adopted for finite-dimensional algebra.

  FinVec n R = Fin n -> R with pointwise module structure.
  Matrix m n R with multiplication and action on FinVec.

  We axiomatize `finSum` (sum over Fin n -> R) to avoid building Finset theory.

  Bourbaki [Bou39], Algebre II.7: a finite-dimensional free module over R is
  isomorphic to R^n for some n. The type `FinVec n R` realizes this concretely
  as `Fin n -> R`. The `finSum` axioms capture the algebraic properties of
  finite summation without constructing the full Finset apparatus.

  Weil [Wei46] observes that matrices are the coordinate representation of
  linear maps between finite-dimensional free modules. Matrix multiplication
  is composition; the identity matrix is the identity map; and the transpose
  is the adjoint. Every theorem about matrices is, at bottom, a theorem
  about linear maps expressed in coordinates.

  References:
    [Wei46]  A. Weil, "Foundations of Algebraic Geometry",
             AMS Colloquium Publications 29 (1946).
    [Bou39]  N. Bourbaki, "Elements de mathematique: Algebre",
             Hermann, Paris (1939-).
-/

import MathPhysics.Algebra.Module
import MathPhysics.Algebra.Ring

namespace MathPhysics

universe u

/-- Sum of a function over Fin n. Axiomatized with its algebraic properties. -/
axiom finSum {R : Type u} [Ring R] (n : Nat) (f : Fin n → R) : R

section FinSumAxioms

variable {R : Type u} [Ring R]

/-- finSum of zero function is zero. -/
axiom finSum_zero (n : Nat) :
    finSum n (fun (_ : Fin n) => (Semiring.zero : R)) = Semiring.zero

/-- finSum distributes over pointwise addition. -/
axiom finSum_add (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => Semiring.add (f i) (g i)) =
    Semiring.add (finSum n f) (finSum n g)

/-- Scalar factors out of finSum on the left. -/
axiom finSum_smul_left (n : Nat) (r : R) (f : Fin n → R) :
    finSum n (fun i => Semiring.mul r (f i)) = Semiring.mul r (finSum n f)

/-- Right multiplication distributes: (Σ f_i) * b = Σ (f_i * b). -/
axiom finSum_mul_right (n : Nat) (f : Fin n → R) (b : R) :
    Semiring.mul (finSum n f) b = finSum n (fun i => Semiring.mul (f i) b)

/-- finSum respects pointwise equality. -/
axiom finSum_congr (n : Nat) (f g : Fin n → R) (h : ∀ i, f i = g i) :
    finSum n f = finSum n g

/-- Interchange of summation order. -/
axiom finSum_comm (m n : Nat) (f : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j))

/-- Kronecker sum: Σ_j δ_{ij} * x_j = x_i. -/
axiom finSum_ite (n : Nat) (i : Fin n) (x : Fin n → R) :
    finSum n (fun j =>
      Semiring.mul (if i = j then Semiring.one else (Semiring.zero : R)) (x j)) = x i

/-- finSum of negation. -/
axiom finSum_neg (n : Nat) (f : Fin n → R) :
    finSum n (fun i => Ring.neg (f i)) = Ring.neg (finSum n f)

-- Recursion axioms for finSum: these enable expanding finite sums concretely.

/-- finSum over an empty index set is zero. -/
axiom finSum_empty (f : Fin 0 → R) : finSum 0 f = Semiring.zero

/-- finSum over Fin (n+1) splits off the last element. -/
axiom finSum_succ (n : Nat) (f : Fin (n + 1) → R) :
    finSum (n + 1) f = Semiring.add (finSum n (fun i => f ⟨i.val, by omega⟩)) (f ⟨n, by omega⟩)

/-- finSum over a single element. -/
theorem finSum_one (f : Fin 1 → R) : finSum 1 f = f ⟨0, by omega⟩ := by
  rw [finSum_succ 0 f, finSum_empty, Semiring.zero_add]

/-- finSum over two elements. -/
theorem finSum_two (f : Fin 2 → R) :
    finSum 2 f = Semiring.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
  rw [finSum_succ 1 f, finSum_one]

/-- finSum over four elements. -/
theorem finSum_four (f : Fin 4 → R) :
    finSum 4 f = Semiring.add
      (Semiring.add (Semiring.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩))
                     (f ⟨2, by omega⟩))
      (f ⟨3, by omega⟩) := by
  rw [finSum_succ 3 f, finSum_succ 2, finSum_two]

end FinSumAxioms

/-- A finite-dimensional vector: a function from Fin n to R. -/
def FinVec (n : Nat) (R : Type u) := Fin n → R

namespace FinVec

/-- Component access. -/
def component {n : Nat} {R : Type u} (v : FinVec n R) (i : Fin n) : R := v i

/-- Two FinVecs are equal iff all components agree. -/
theorem ext {n : Nat} {R : Type u} (v w : FinVec n R) (h : ∀ i, v i = w i) : v = w :=
  funext h

section ModuleInstance

variable {n : Nat} {R : Type u} [inst : Ring R]

/-- FinVec n R is an R-module with pointwise operations. -/
instance finVecModule : @Module R (FinVec n R) inst where
  add := fun v w i => Semiring.add (v i) (w i)
  add_assoc := fun a b c => funext fun i => Semiring.add_assoc (a i) (b i) (c i)
  zero := fun _ => Semiring.zero
  zero_add := fun a => funext fun i => Semiring.zero_add (a i)
  add_zero := fun a => funext fun i => Semiring.add_zero (a i)
  add_comm := fun a b => funext fun i => Semiring.add_comm (a i) (b i)
  neg := fun v i => Ring.neg (v i)
  add_left_neg := fun a => funext fun i => Ring.add_left_neg (a i)
  smul := fun r v i => Semiring.mul r (v i)
  smul_assoc := fun r s v => funext fun i => Semiring.mul_assoc r s (v i)
  one_smul := fun v => funext fun i => Semiring.one_mul (v i)
  smul_add := fun r v w => funext fun i => Semiring.left_distrib r (v i) (w i)
  add_smul := fun r s v => funext fun i => Semiring.right_distrib r s (v i)

/-- Standard basis vector: 1 at position i, 0 elsewhere.
    Bourbaki [Bou39], Algebre II.7.1: the canonical basis of R^n
    consists of the vectors e_i with a 1 in position i and 0 elsewhere. -/
def standardBasis (i : Fin n) : FinVec n R :=
  fun j => if i = j then Semiring.one else Semiring.zero

/-- The dot product (standard inner product). -/
noncomputable def dot (v w : FinVec n R) : R :=
  finSum n (fun i => Semiring.mul (v i) (w i))

/-- The j-th component of the i-th standard basis vector is delta_{ij}.
    This is the defining property of the Kronecker delta. -/
theorem standardBasis_apply (i j : Fin n) :
    standardBasis (R := R) i j =
    if i = j then Semiring.one else Semiring.zero := rfl

/-- Standard basis expansion: the i-th component of any vector v equals
    the dot product of v with the i-th basis vector, computed via
    the Kronecker sum. Weil [Wei46]: this is the coordinate representation
    of a vector in the standard basis, the foundation of all matrix
    computations. -/
theorem standardBasis_dot (v : FinVec n R) (i : Fin n) :
    dot (standardBasis i) v = v i := by
  unfold dot standardBasis
  exact finSum_ite n i v

end ModuleInstance

end FinVec

/-- An m x n matrix with entries in R.
    Weil [Wei46]: a matrix is the coordinate representation of a linear
    map between free modules of finite rank. The entry A_{ij} is the i-th
    component of the image of the j-th basis vector. -/
structure Matrix (m n : Nat) (R : Type u) where
  entries : Fin m → Fin n → R

namespace Matrix

variable {m n p : Nat} {R : Type u} [Ring R]

/-- Matrix-vector multiplication. -/
noncomputable def matVecMul (A : Matrix m n R) (v : FinVec n R) : FinVec m R :=
  fun i => finSum n (fun j => Semiring.mul (A.entries i j) (v j))

/-- Matrix multiplication. -/
noncomputable def matMul (A : Matrix m p R) (B : Matrix p n R) : Matrix m n R where
  entries := fun i j =>
    finSum p (fun k => Semiring.mul (A.entries i k) (B.entries k j))

/-- Matrix transpose. -/
def transpose (A : Matrix m n R) : Matrix n m R where
  entries := fun i j => A.entries j i

/-- The identity matrix. -/
def identity : Matrix n n R where
  entries := fun i j => if i = j then Semiring.one else Semiring.zero

set_option linter.unusedSectionVars false in
/-- Two matrices are equal iff all entries agree. -/
theorem ext (A B : Matrix m n R) (h : ∀ i j, A.entries i j = B.entries i j) : A = B := by
  cases A; cases B; congr; funext i j; exact h i j

/-- Identity matrix times vector = vector. -/
theorem matVecMul_id (v : FinVec n R) :
    matVecMul identity v = v := by
  show (fun i => finSum n (fun j =>
    Semiring.mul (if i = j then Semiring.one else Semiring.zero) (v j))) = v
  funext i
  exact finSum_ite n i v

/-- matVecMul is additive in the vector argument. -/
theorem matVecMul_add (A : Matrix m n R) (v w : FinVec n R) :
    matVecMul A (fun i => Semiring.add (v i) (w i)) =
    fun i => Semiring.add (matVecMul A v i) (matVecMul A w i) := by
  funext i
  show finSum n (fun j => Semiring.mul (A.entries i j) (Semiring.add (v j) (w j))) =
    Semiring.add (finSum n (fun j => Semiring.mul (A.entries i j) (v j)))
                  (finSum n (fun j => Semiring.mul (A.entries i j) (w j)))
  rw [finSum_congr n _ _ (fun j => Semiring.left_distrib (A.entries i j) (v j) (w j))]
  exact finSum_add n _ _

/-- matVecMul sends zero to zero. -/
theorem matVecMul_zero (A : Matrix m n R) :
    matVecMul A (fun _ => Semiring.zero) = fun _ => Semiring.zero := by
  funext i
  show finSum n (fun j => Semiring.mul (A.entries i j) Semiring.zero) = Semiring.zero
  rw [finSum_congr n _ _ (fun j => Semiring.mul_zero (A.entries i j))]
  exact finSum_zero n

/-- Left identity for matrix multiplication: I * A = A.
    This is the matrix-level statement of the fact that the identity
    linear map composes trivially. Bourbaki [Bou39], Algebre II.10. -/
theorem matMul_identity_left (A : Matrix n p R) :
    matMul identity A = A := by
  apply ext; intro i j
  show finSum n (fun k =>
    Semiring.mul (if i = k then Semiring.one else Semiring.zero) (A.entries k j)) =
    A.entries i j
  exact finSum_ite n i (fun k => A.entries k j)

/-- Right identity for matrix multiplication: A * I = A.
    The symmetric companion to `matMul_identity_left`. -/
theorem matMul_identity_right (A : Matrix m n R) :
    matMul A identity = A := by
  apply ext; intro i j
  show finSum n (fun k =>
    Semiring.mul (A.entries i k) (if k = j then Semiring.one else Semiring.zero)) =
    A.entries i j
  have h : ∀ k, Semiring.mul (A.entries i k)
      (if k = j then Semiring.one else Semiring.zero) =
      Semiring.mul (if j = k then Semiring.one else Semiring.zero)
      (A.entries i k) := fun k => by
    split
    · case isTrue h => rw [h, if_pos rfl, Semiring.mul_one, Semiring.one_mul]
    · case isFalse h =>
      rw [Semiring.mul_zero]
      have : ¬(j = k) := fun hj => h (hj.symm)
      rw [if_neg this, Semiring.zero_mul]
  rw [finSum_congr n _ _ h]
  exact finSum_ite n j (fun k => A.entries i k)

end Matrix

section MatrixCompComm

variable {m n p : Nat} {R : Type u} [CommutativeRing R]

/-- matVecMul is compatible with scalar multiplication. -/
theorem Matrix.matVecMul_smul (A : Matrix m n R) (r : R) (v : FinVec n R) :
    A.matVecMul (fun i => Semiring.mul r (v i)) =
    fun i => Semiring.mul r (A.matVecMul v i) := by
  funext i
  show finSum n (fun j => Semiring.mul (A.entries i j) (Semiring.mul r (v j))) =
    Semiring.mul r (finSum n (fun j => Semiring.mul (A.entries i j) (v j)))
  have h : ∀ j, Semiring.mul (A.entries i j) (Semiring.mul r (v j)) =
      Semiring.mul r (Semiring.mul (A.entries i j) (v j)) := fun j => by
    rw [← Semiring.mul_assoc, ← Semiring.mul_assoc r,
        CommutativeRing.mul_comm (A.entries i j) r]
  rw [finSum_congr n _ _ h, finSum_smul_left]

/-- matVecMul composition: A(Bv) = (AB)v. -/
theorem Matrix.matVecMul_comp (A : Matrix m p R) (B : Matrix p n R) (v : FinVec n R) :
    A.matVecMul (B.matVecMul v) = (A.matMul B).matVecMul v := by
  funext i
  show finSum p (fun k => Semiring.mul (A.entries i k)
    (finSum n (fun j => Semiring.mul (B.entries k j) (v j)))) =
    finSum n (fun j => Semiring.mul
      (finSum p (fun k => Semiring.mul (A.entries i k) (B.entries k j))) (v j))
  -- Step 1: distribute A_ik into the inner sum
  have step1 : finSum p (fun k => Semiring.mul (A.entries i k)
      (finSum n (fun j => Semiring.mul (B.entries k j) (v j)))) =
    finSum p (fun k => finSum n (fun j =>
      Semiring.mul (A.entries i k) (Semiring.mul (B.entries k j) (v j)))) :=
    finSum_congr p _ _ (fun k =>
      (finSum_smul_left n (A.entries i k) (fun j => Semiring.mul (B.entries k j) (v j))).symm)
  -- Step 2: swap summation order
  have step2 : finSum p (fun k => finSum n (fun j =>
      Semiring.mul (A.entries i k) (Semiring.mul (B.entries k j) (v j)))) =
    finSum n (fun j => finSum p (fun k =>
      Semiring.mul (A.entries i k) (Semiring.mul (B.entries k j) (v j)))) :=
    finSum_comm p n _
  -- Step 3: use associativity to get A_ik * B_kj * v_j
  have step3 : ∀ j, finSum p (fun k =>
      Semiring.mul (A.entries i k) (Semiring.mul (B.entries k j) (v j))) =
    finSum p (fun k =>
      Semiring.mul (Semiring.mul (A.entries i k) (B.entries k j)) (v j)) :=
    fun j => finSum_congr p _ _ (fun k =>
      (Semiring.mul_assoc (A.entries i k) (B.entries k j) (v j)).symm)
  -- Step 4: factor out v_j: Σ_k (A_ik * B_kj) * v_j = (Σ_k A_ik * B_kj) * v_j
  have step4 : ∀ j, finSum p (fun k =>
      Semiring.mul (Semiring.mul (A.entries i k) (B.entries k j)) (v j)) =
    Semiring.mul (finSum p (fun k =>
      Semiring.mul (A.entries i k) (B.entries k j))) (v j) :=
    fun j => (finSum_mul_right p _ (v j)).symm
  rw [step1, step2]
  exact finSum_congr n _ _ (fun j => by rw [step3 j, step4 j])

end MatrixCompComm

end MathPhysics
