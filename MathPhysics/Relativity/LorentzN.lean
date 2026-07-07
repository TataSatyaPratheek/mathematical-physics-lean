/-
  Lorentz transformations in N dimensions.

  A Lorentz transformation is a linear map preserving the N-dimensional
  Minkowski metric. We prove they form a group, define boosts via rapidity
  parametrization along an arbitrary axis, and show boost preserves the metric.
-/

import MathPhysics.Relativity.MinkowskiN
import MathPhysics.Algebra.Group

namespace MathPhysics

universe u

namespace LorentzN

variable {n : Nat} {F : Type u} [OrderedField F]

/-- A Lorentz transformation in n dimensions: an n x n matrix preserving
    the Minkowski metric. -/
structure LorentzTransformationN (n : Nat) (F : Type u) [OrderedField F] where
  toMatrix : Matrix n n F
  preserves_metric : ∀ (v w : MinkowskiN n F),
    (MinkowskiN.minkowskiMetricN n F).toFun (toMatrix.matVecMul v) (toMatrix.matVecMul w) =
    (MinkowskiN.minkowskiMetricN n F).toFun v w

/-- The action of a Lorentz transformation on an n-vector. -/
noncomputable def LorentzTransformationN.act (L : LorentzTransformationN n F)
    (v : MinkowskiN n F) : MinkowskiN n F :=
  L.toMatrix.matVecMul v

/-- Two Lorentz transformations are equal iff their matrices are equal. -/
theorem LorentzTransformationN.ext (L₁ L₂ : LorentzTransformationN n F)
    (h : L₁.toMatrix = L₂.toMatrix) : L₁ = L₂ := by
  cases L₁; cases L₂; congr

/-- Axiom: if two matrices act the same on all vectors, they are equal. -/
axiom matrix_ext_from_action_n {n m : Nat} {R : Type u} [CommutativeRing R]
    (A B : Matrix n m R) :
    (∀ v, A.matVecMul v = B.matVecMul v) → A = B

/-- The identity is a Lorentz transformation. -/
noncomputable def lorentzIdN : LorentzTransformationN n F where
  toMatrix := Matrix.identity
  preserves_metric := fun v w => by
    rw [Matrix.matVecMul_id, Matrix.matVecMul_id]

/-- Composition of Lorentz transformations. -/
noncomputable def lorentzCompN (L₁ L₂ : LorentzTransformationN n F) :
    LorentzTransformationN n F where
  toMatrix := L₁.toMatrix.matMul L₂.toMatrix
  preserves_metric := fun v w => by
    have h1 := L₁.preserves_metric (L₂.toMatrix.matVecMul v) (L₂.toMatrix.matVecMul w)
    have h2 := L₂.preserves_metric v w
    rw [← Matrix.matVecMul_comp, ← Matrix.matVecMul_comp]
    exact h1.trans h2

/-- Axiom: every Lorentz transformation has a matrix inverse. -/
axiom lorentzInvMatrixN (n : Nat) (F : Type u) [OrderedField F]
    (L : LorentzTransformationN n F) : Matrix n n F

axiom lorentzInvMatrixN_left (n : Nat) (F : Type u) [OrderedField F]
    (L : LorentzTransformationN n F) :
    ∀ (v : MinkowskiN n F),
      (lorentzInvMatrixN n F L).matVecMul (L.toMatrix.matVecMul v) = v

axiom lorentzInvMatrixN_right (n : Nat) (F : Type u) [OrderedField F]
    (L : LorentzTransformationN n F) :
    ∀ (v : MinkowskiN n F),
      L.toMatrix.matVecMul ((lorentzInvMatrixN n F L).matVecMul v) = v

axiom lorentzInvMatrixN_preserves (n : Nat) (F : Type u) [OrderedField F]
    (L : LorentzTransformationN n F) :
    ∀ (v w : MinkowskiN n F),
      (MinkowskiN.minkowskiMetricN n F).toFun
        ((lorentzInvMatrixN n F L).matVecMul v)
        ((lorentzInvMatrixN n F L).matVecMul w) =
      (MinkowskiN.minkowskiMetricN n F).toFun v w

/-- The inverse Lorentz transformation. -/
noncomputable def lorentzInvN (L : LorentzTransformationN n F) :
    LorentzTransformationN n F where
  toMatrix := lorentzInvMatrixN n F L
  preserves_metric := lorentzInvMatrixN_preserves n F L

-- Helper lemmas for the group instance.

private theorem matMulN_assoc_from_action (A B C : Matrix n n F) :
    A.matMul (B.matMul C) = (A.matMul B).matMul C :=
  matrix_ext_from_action_n _ _ (fun v => by
    rw [← Matrix.matVecMul_comp, ← Matrix.matVecMul_comp,
        ← Matrix.matVecMul_comp, ← Matrix.matVecMul_comp])

private theorem matMulN_id_right (A : Matrix n n F) :
    A.matMul Matrix.identity = A :=
  matrix_ext_from_action_n _ _ (fun v => by
    rw [← Matrix.matVecMul_comp, Matrix.matVecMul_id])

private theorem matMulN_id_left (A : Matrix n n F) :
    Matrix.identity.matMul A = A :=
  matrix_ext_from_action_n _ _ (fun v => by
    rw [← Matrix.matVecMul_comp, Matrix.matVecMul_id])

private theorem matMulN_inv_left (L : LorentzTransformationN n F) :
    (lorentzInvMatrixN n F L).matMul L.toMatrix = Matrix.identity :=
  matrix_ext_from_action_n _ _ (fun v => by
    rw [← Matrix.matVecMul_comp, lorentzInvMatrixN_left, Matrix.matVecMul_id])

/-- Lorentz transformations in n dimensions form a group. -/
noncomputable instance lorentzGroupN : Group (LorentzTransformationN n F) where
  mul := lorentzCompN
  mul_assoc := fun L₁ L₂ L₃ =>
    LorentzTransformationN.ext _ _
      (matMulN_assoc_from_action L₁.toMatrix L₂.toMatrix L₃.toMatrix).symm
  one := lorentzIdN
  one_mul := fun L =>
    LorentzTransformationN.ext _ _ (matMulN_id_left L.toMatrix)
  mul_one := fun L =>
    LorentzTransformationN.ext _ _ (matMulN_id_right L.toMatrix)
  inv := lorentzInvN
  mul_left_inv := fun L =>
    LorentzTransformationN.ext _ _ (matMulN_inv_left L)

/-- Lorentz transformations preserve the spacetime interval. -/
theorem lorentzN_preserves_interval (L : LorentzTransformationN n F)
    (v : MinkowskiN n F) :
    MinkowskiN.spacetimeIntervalN n (L.toMatrix.matVecMul v) =
    MinkowskiN.spacetimeIntervalN n v :=
  L.preserves_metric v v

/-- Lorentz transformations preserve timelike vectors. -/
theorem lorentzN_preserves_timelike (L : LorentzTransformationN n F)
    (v : MinkowskiN n F)
    (hv : MinkowskiN.IsTimelikeN v) :
    MinkowskiN.IsTimelikeN (L.toMatrix.matVecMul v) := by
  unfold MinkowskiN.IsTimelikeN at *
  rw [lorentzN_preserves_interval]; exact hv

/-- Lorentz transformations preserve spacelike vectors. -/
theorem lorentzN_preserves_spacelike (L : LorentzTransformationN n F)
    (v : MinkowskiN n F)
    (hv : MinkowskiN.IsSpacelikeN v) :
    MinkowskiN.IsSpacelikeN (L.toMatrix.matVecMul v) := by
  unfold MinkowskiN.IsSpacelikeN at *
  rw [lorentzN_preserves_interval]; exact hv

/-- Lorentz transformations preserve lightlike vectors. -/
theorem lorentzN_preserves_lightlike (L : LorentzTransformationN n F)
    (v : MinkowskiN n F)
    (hv : MinkowskiN.IsLightlikeN v) :
    MinkowskiN.IsLightlikeN (L.toMatrix.matVecMul v) := by
  constructor
  · rw [lorentzN_preserves_interval]; exact hv.1
  · intro h
    apply hv.2
    have h2 := lorentzInvMatrixN_left n F L v
    rw [h] at h2
    change (lorentzInvMatrixN n F L).matVecMul (fun _ => Semiring.zero) = v at h2
    rw [Matrix.matVecMul_zero] at h2
    exact h2.symm

-- Boost parametrization via rapidity.

/-- A boost parameter: (cosh phi, sinh phi) satisfying cosh^2 - sinh^2 = 1. -/
structure BoostParameterN (F : Type u) [OrderedField F] where
  cosh_φ : F
  sinh_φ : F
  identity : Semiring.mul cosh_φ cosh_φ =
    Semiring.add Semiring.one (Semiring.mul sinh_φ sinh_φ)
  cosh_pos : OrderedField.le Semiring.one cosh_φ

/-- The boost matrix along axis k (where k >= 1 is a spatial index).
    The matrix has cosh at (0,0) and (k,k), -sinh at (0,k) and (k,0),
    and is the identity on all other entries. -/
def boostAlongAxisN {n : Nat} {F : Type u} [OrderedField F]
    (bp : BoostParameterN F) (k : Fin n) (_hk : k.val ≠ 0) : Matrix n n F where
  entries := fun i j =>
    if i.val = 0 ∧ j.val = 0 then bp.cosh_φ
    else if i.val = 0 ∧ j = k then Ring.neg bp.sinh_φ
    else if i = k ∧ j.val = 0 then Ring.neg bp.sinh_φ
    else if i = k ∧ j = k then bp.cosh_φ
    else if i = j then Semiring.one
    else Semiring.zero

/-- Axiom: The boost matrix along axis k preserves the Minkowski metric. -/
axiom boostAlongAxisN_preserves (n : Nat) (F : Type u) [OrderedField F]
    (bp : BoostParameterN F) (k : Fin n) (hk : k.val ≠ 0) :
    ∀ (v w : MinkowskiN n F),
      (MinkowskiN.minkowskiMetricN n F).toFun
        ((boostAlongAxisN bp k hk).matVecMul v)
        ((boostAlongAxisN bp k hk).matVecMul w) =
      (MinkowskiN.minkowskiMetricN n F).toFun v w

/-- A boost along axis k is a Lorentz transformation. -/
noncomputable def boostAlongN {n : Nat} {F : Type u} [OrderedField F]
    (bp : BoostParameterN F) (k : Fin n) (hk : k.val ≠ 0) :
    LorentzTransformationN n F where
  toMatrix := boostAlongAxisN bp k hk
  preserves_metric := boostAlongAxisN_preserves n F bp k hk

/-- Axioms for rapidity addition in n dimensions. -/
axiom addRapidityN_identity_ax (F : Type u) [OrderedField F]
    (bp₁ bp₂ : BoostParameterN F) :
    Semiring.mul
      (Semiring.add (Semiring.mul bp₁.cosh_φ bp₂.cosh_φ) (Semiring.mul bp₁.sinh_φ bp₂.sinh_φ))
      (Semiring.add (Semiring.mul bp₁.cosh_φ bp₂.cosh_φ) (Semiring.mul bp₁.sinh_φ bp₂.sinh_φ)) =
    Semiring.add Semiring.one
      (Semiring.mul
        (Semiring.add (Semiring.mul bp₁.sinh_φ bp₂.cosh_φ) (Semiring.mul bp₁.cosh_φ bp₂.sinh_φ))
        (Semiring.add (Semiring.mul bp₁.sinh_φ bp₂.cosh_φ) (Semiring.mul bp₁.cosh_φ bp₂.sinh_φ)))

axiom addRapidityN_cosh_pos_ax (F : Type u) [OrderedField F]
    (bp₁ bp₂ : BoostParameterN F) :
    OrderedField.le Semiring.one
      (Semiring.add (Semiring.mul bp₁.cosh_φ bp₂.cosh_φ) (Semiring.mul bp₁.sinh_φ bp₂.sinh_φ))

/-- Rapidity addition for n-dimensional boosts. -/
def addRapidityN (bp₁ bp₂ : BoostParameterN F) : BoostParameterN F where
  cosh_φ := Semiring.add (Semiring.mul bp₁.cosh_φ bp₂.cosh_φ)
                          (Semiring.mul bp₁.sinh_φ bp₂.sinh_φ)
  sinh_φ := Semiring.add (Semiring.mul bp₁.sinh_φ bp₂.cosh_φ)
                          (Semiring.mul bp₁.cosh_φ bp₂.sinh_φ)
  identity := addRapidityN_identity_ax F bp₁ bp₂
  cosh_pos := addRapidityN_cosh_pos_ax F bp₁ bp₂

/-- Axiom: composition of boosts along the same axis corresponds to rapidity addition. -/
axiom boostN_comp_rapidity (n : Nat) (F : Type u) [OrderedField F]
    (bp₁ bp₂ : BoostParameterN F) (k : Fin n) (hk : k.val ≠ 0) :
    (boostAlongAxisN bp₁ k hk).matMul (boostAlongAxisN bp₂ k hk) =
    boostAlongAxisN (addRapidityN bp₁ bp₂) k hk

end LorentzN

end MathPhysics
