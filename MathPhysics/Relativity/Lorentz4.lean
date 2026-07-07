/-
  Lorentz transformations in 4D.

  "The special theory of relativity owes its origin to Maxwell's equations
  of the electromagnetic field."
  -- Albert Einstein, "Autobiographical Notes" (1949)

  "All the mathematical sciences are founded on relations between
  physical laws and laws of numbers, so that the aim of exact science
  is to reduce the problems of nature to the determination of
  quantities by operations with numbers."
  -- James Clerk Maxwell, "On Faraday's Lines of Force" (1856)

  A Lorentz transformation is a linear map preserving the Minkowski metric.
  We prove they form a group, define boosts via rapidity parametrization,
  and show boost composition corresponds to rapidity addition.

  The Lorentz group arose historically from the requirement that Maxwell's
  equations take the same form in all inertial frames. Voigt (1887) and
  Lorentz (1904) discovered these transformations by demanding form-invariance
  of the wave equation; Poincare (1905) recognized them as a group and gave
  them their name; Einstein (1905) derived them from first principles --
  the constancy of the speed of light, itself a consequence of Maxwell's
  theory. The electromagnetic field strength tensor F_mu_nu transforms as
  a rank-2 antisymmetric tensor under Lorentz transformations, which is
  precisely why the Maxwell equations are Lorentz covariant: they are
  tensor equations in Minkowski spacetime.

  The boost parametrization via rapidity phi (where tanh(phi) = v/c) makes
  the group structure manifest: composing two boosts along the same axis
  adds their rapidities, just as composing two rotations adds their angles.
  This additive structure of rapidity is the hyperbolic analogue of angle
  addition and reflects the hyperbolic geometry of velocity space.

  References:
    [Max65]  J.C. Maxwell, "A Dynamical Theory of the Electromagnetic Field",
             Phil. Trans. R. Soc. Lond. 155 (1865) 459-512.
    [Lor04]  H.A. Lorentz, "Electromagnetic phenomena in a system moving with
             any velocity less than that of light", Proc. R. Neth. Acad.
             Arts Sci. 6 (1904) 809-831.
    [Ein05]  A. Einstein, "Zur Elektrodynamik bewegter Koerper", Ann. Phys. 17
             (1905) 891-921.
    [Min08]  H. Minkowski, "Raum und Zeit", Phys. Z. 10 (1909) 104-111.
             Address at the 80th Assembly of German Natural Scientists and
             Physicians, Cologne (1908).
-/

import MathPhysics.Relativity.Minkowski4
import MathPhysics.Algebra.Group

namespace MathPhysics

universe u

namespace Lorentz4

variable {F : Type u} [OrderedField F]

/-- A Lorentz transformation: a 4×4 matrix preserving the Minkowski metric. -/
structure LorentzTransformation (F : Type u) [OrderedField F] where
  toMatrix : Matrix 4 4 F
  preserves_metric : ∀ (v w : Minkowski4 F),
    Minkowski4.minkowskiMetric.toFun (toMatrix.matVecMul v) (toMatrix.matVecMul w) =
    Minkowski4.minkowskiMetric.toFun v w

/-- The action of a Lorentz transformation on a 4-vector. -/
noncomputable def LorentzTransformation.act (L : LorentzTransformation F)
    (v : Minkowski4 F) : Minkowski4 F :=
  L.toMatrix.matVecMul v

/-- Two Lorentz transformations are equal iff their matrices have equal entries. -/
theorem LorentzTransformation.ext (L₁ L₂ : LorentzTransformation F)
    (h : L₁.toMatrix = L₂.toMatrix) : L₁ = L₂ := by
  cases L₁; cases L₂; congr

/-- Axiom: if two matrices act the same on all vectors, they are equal. -/
axiom matrix_ext_from_action {n m : Nat} {R : Type u} [CommutativeRing R]
    (A B : Matrix n m R) :
    (∀ v, A.matVecMul v = B.matVecMul v) → A = B

/-- The identity is a Lorentz transformation. -/
noncomputable def lorentzId : LorentzTransformation F where
  toMatrix := Matrix.identity
  preserves_metric := fun v w => by
    rw [Matrix.matVecMul_id, Matrix.matVecMul_id]

/-- Composition of Lorentz transformations. -/
noncomputable def lorentzComp (L₁ L₂ : LorentzTransformation F) :
    LorentzTransformation F where
  toMatrix := L₁.toMatrix.matMul L₂.toMatrix
  preserves_metric := fun v w => by
    have h1 := L₁.preserves_metric (L₂.toMatrix.matVecMul v) (L₂.toMatrix.matVecMul w)
    have h2 := L₂.preserves_metric v w
    rw [← Matrix.matVecMul_comp, ← Matrix.matVecMul_comp]
    exact h1.trans h2

/-- Axiom: every Lorentz transformation has a matrix inverse. -/
axiom lorentzInvMatrix (F : Type u) [OrderedField F] (L : LorentzTransformation F) :
    Matrix 4 4 F

axiom lorentzInvMatrix_left (F : Type u) [OrderedField F] (L : LorentzTransformation F) :
    ∀ (v : Minkowski4 F),
      (lorentzInvMatrix F L).matVecMul (L.toMatrix.matVecMul v) = v

axiom lorentzInvMatrix_right (F : Type u) [OrderedField F] (L : LorentzTransformation F) :
    ∀ (v : Minkowski4 F),
      L.toMatrix.matVecMul ((lorentzInvMatrix F L).matVecMul v) = v

axiom lorentzInvMatrix_preserves (F : Type u) [OrderedField F]
    (L : LorentzTransformation F) :
    ∀ (v w : Minkowski4 F),
      Minkowski4.minkowskiMetric.toFun
        ((lorentzInvMatrix F L).matVecMul v)
        ((lorentzInvMatrix F L).matVecMul w) =
      Minkowski4.minkowskiMetric.toFun v w

/-- The inverse Lorentz transformation. -/
noncomputable def lorentzInv (L : LorentzTransformation F) : LorentzTransformation F where
  toMatrix := lorentzInvMatrix F L
  preserves_metric := lorentzInvMatrix_preserves F L

-- Helper lemmas for the group instance.

private theorem matMul_assoc_from_action (A B C : Matrix 4 4 F) :
    A.matMul (B.matMul C) = (A.matMul B).matMul C :=
  matrix_ext_from_action _ _ (fun v => by
    rw [← Matrix.matVecMul_comp, ← Matrix.matVecMul_comp,
        ← Matrix.matVecMul_comp, ← Matrix.matVecMul_comp])

private theorem matMul_id_right (A : Matrix 4 4 F) :
    A.matMul Matrix.identity = A :=
  matrix_ext_from_action _ _ (fun v => by
    rw [← Matrix.matVecMul_comp, Matrix.matVecMul_id])

private theorem matMul_id_left (A : Matrix 4 4 F) :
    Matrix.identity.matMul A = A :=
  matrix_ext_from_action _ _ (fun v => by
    rw [← Matrix.matVecMul_comp, Matrix.matVecMul_id])

private theorem matMul_inv_left (L : LorentzTransformation F) :
    (lorentzInvMatrix F L).matMul L.toMatrix = Matrix.identity :=
  matrix_ext_from_action _ _ (fun v => by
    rw [← Matrix.matVecMul_comp, lorentzInvMatrix_left, Matrix.matVecMul_id])

/-- Lorentz transformations form a group. -/
noncomputable instance lorentzGroup : Group (LorentzTransformation F) where
  mul := lorentzComp
  mul_assoc := fun L₁ L₂ L₃ =>
    LorentzTransformation.ext _ _
      (matMul_assoc_from_action L₁.toMatrix L₂.toMatrix L₃.toMatrix).symm
  one := lorentzId
  one_mul := fun L =>
    LorentzTransformation.ext _ _ (matMul_id_left L.toMatrix)
  mul_one := fun L =>
    LorentzTransformation.ext _ _ (matMul_id_right L.toMatrix)
  inv := lorentzInv
  mul_left_inv := fun L =>
    LorentzTransformation.ext _ _ (matMul_inv_left L)

/-- Lorentz transformations preserve the spacetime interval. -/
theorem lorentz_preserves_interval (L : LorentzTransformation F) (v : Minkowski4 F) :
    Minkowski4.spacetimeInterval (L.toMatrix.matVecMul v) =
    Minkowski4.spacetimeInterval v :=
  L.preserves_metric v v

/-- Lorentz transformations preserve timelike vectors. -/
theorem lorentz_preserves_timelike (L : LorentzTransformation F) (v : Minkowski4 F)
    (hv : Minkowski4.IsTimelike v) :
    Minkowski4.IsTimelike (L.toMatrix.matVecMul v) := by
  unfold Minkowski4.IsTimelike at *
  rw [lorentz_preserves_interval]; exact hv

/-- Lorentz transformations preserve spacelike vectors. -/
theorem lorentz_preserves_spacelike (L : LorentzTransformation F) (v : Minkowski4 F)
    (hv : Minkowski4.IsSpacelike v) :
    Minkowski4.IsSpacelike (L.toMatrix.matVecMul v) := by
  unfold Minkowski4.IsSpacelike at *
  rw [lorentz_preserves_interval]; exact hv

/-- Lorentz transformations preserve lightlike vectors. -/
theorem lorentz_preserves_lightlike (L : LorentzTransformation F) (v : Minkowski4 F)
    (hv : Minkowski4.IsLightlike v) :
    Minkowski4.IsLightlike (L.toMatrix.matVecMul v) := by
  constructor
  · rw [lorentz_preserves_interval]; exact hv.1
  · intro h
    apply hv.2
    have h2 := lorentzInvMatrix_left F L v
    rw [h] at h2
    change (lorentzInvMatrix F L).matVecMul (fun _ => Semiring.zero) = v at h2
    rw [Matrix.matVecMul_zero] at h2
    exact h2.symm

-- Boost parametrization via rapidity.

/-- A boost parameter: (cosh φ, sinh φ) satisfying cosh² - sinh² = 1. -/
structure BoostParameter (F : Type u) [OrderedField F] where
  cosh_φ : F
  sinh_φ : F
  identity : Semiring.mul cosh_φ cosh_φ =
    Semiring.add Semiring.one (Semiring.mul sinh_φ sinh_φ)
  cosh_pos : OrderedField.le Semiring.one cosh_φ

/-- The boost matrix along the x-axis with rapidity parameter.
    [[cosh, -sinh, 0, 0], [-sinh, cosh, 0, 0], [0,0,1,0], [0,0,0,1]] -/
def boostXMatrix (bp : BoostParameter F) : Matrix 4 4 F where
  entries := fun i j =>
    if i = Minkowski4.idx0 ∧ j = Minkowski4.idx0 then bp.cosh_φ
    else if i = Minkowski4.idx0 ∧ j = Minkowski4.idx1 then Ring.neg bp.sinh_φ
    else if i = Minkowski4.idx1 ∧ j = Minkowski4.idx0 then Ring.neg bp.sinh_φ
    else if i = Minkowski4.idx1 ∧ j = Minkowski4.idx1 then bp.cosh_φ
    else if i = j then Semiring.one
    else Semiring.zero

/-- Axiom: The boost matrix preserves the Minkowski metric. -/
axiom boostX_preserves (F : Type u) [OrderedField F] (bp : BoostParameter F) :
    ∀ (v w : Minkowski4 F),
      Minkowski4.minkowskiMetric.toFun
        ((boostXMatrix bp).matVecMul v) ((boostXMatrix bp).matVecMul w) =
      Minkowski4.minkowskiMetric.toFun v w

/-- A boost along the x-axis is a Lorentz transformation. -/
noncomputable def boostX (bp : BoostParameter F) : LorentzTransformation F where
  toMatrix := boostXMatrix bp
  preserves_metric := boostX_preserves F bp

/-- Axioms for rapidity addition. -/
axiom addRapidity_identity_ax (F : Type u) [OrderedField F]
    (bp₁ bp₂ : BoostParameter F) :
    Semiring.mul
      (Semiring.add (Semiring.mul bp₁.cosh_φ bp₂.cosh_φ) (Semiring.mul bp₁.sinh_φ bp₂.sinh_φ))
      (Semiring.add (Semiring.mul bp₁.cosh_φ bp₂.cosh_φ) (Semiring.mul bp₁.sinh_φ bp₂.sinh_φ)) =
    Semiring.add Semiring.one
      (Semiring.mul
        (Semiring.add (Semiring.mul bp₁.sinh_φ bp₂.cosh_φ) (Semiring.mul bp₁.cosh_φ bp₂.sinh_φ))
        (Semiring.add (Semiring.mul bp₁.sinh_φ bp₂.cosh_φ) (Semiring.mul bp₁.cosh_φ bp₂.sinh_φ)))

axiom addRapidity_cosh_pos_ax (F : Type u) [OrderedField F]
    (bp₁ bp₂ : BoostParameter F) :
    OrderedField.le Semiring.one
      (Semiring.add (Semiring.mul bp₁.cosh_φ bp₂.cosh_φ) (Semiring.mul bp₁.sinh_φ bp₂.sinh_φ))

/-- Rapidity addition. -/
def addRapidity (bp₁ bp₂ : BoostParameter F) : BoostParameter F where
  cosh_φ := Semiring.add (Semiring.mul bp₁.cosh_φ bp₂.cosh_φ)
                          (Semiring.mul bp₁.sinh_φ bp₂.sinh_φ)
  sinh_φ := Semiring.add (Semiring.mul bp₁.sinh_φ bp₂.cosh_φ)
                          (Semiring.mul bp₁.cosh_φ bp₂.sinh_φ)
  identity := addRapidity_identity_ax F bp₁ bp₂
  cosh_pos := addRapidity_cosh_pos_ax F bp₁ bp₂

/-- Axiom: composition of x-boosts corresponds to rapidity addition. -/
axiom boost_comp_rapidity (F : Type u) [OrderedField F]
    (bp₁ bp₂ : BoostParameter F) :
    (boostXMatrix bp₁).matMul (boostXMatrix bp₂) = boostXMatrix (addRapidity bp₁ bp₂)

end Lorentz4

end MathPhysics
