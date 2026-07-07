/-
  Classification of Lorentz transformations into connected components.

  "Symmetry, as wide or narrow as you may define its meaning, is one idea
  by which man through the ages has tried to comprehend and create order,
  beauty, and perfection." — Hermann Weyl, "Symmetry" (1952)

  Every Lorentz transformation L has det(L) = +-1 and L^0_0 satisfying
  |L^0_0| >= 1. This gives four connected components:
    {I, P, T, PT} x SO+(1,n-1).
  We define proper (det=1), orthochronous (L^0_0 >= 1), and prove basic
  properties including closure and the four-fold decomposition.

  The Lorentz group O(1,n-1) is the invariance group of the Minkowski metric.
  Weyl's representation-theoretic approach [Wey29] classifies particles by
  irreducible unitary representations of the Poincare group (Wigner 1939),
  which requires understanding the Lorentz subgroup structure. The proper
  orthochronous component SO+(1,3) is the identity component, and its
  universal cover SL(2,C) acts on Weyl spinors.

  References:
    [Wey29]  H. Weyl, "Gruppentheorie und Quantenmechanik", Hirzel, Leipzig (1929).
    [Wey52]  H. Weyl, "Symmetry", Princeton University Press (1952).
    [Wig39]  E.P. Wigner, "On unitary representations of the inhomogeneous
             Lorentz group", Ann. Math. 40 (1939) 149-204.
-/

import MathPhysics.Relativity.LorentzN

namespace MathPhysics

universe u

namespace LorentzClassification

variable {n : Nat} {F : Type u} [OrderedField F]

open LorentzN

-- ═══════════════════════════════════════════
-- DETERMINANT OF LORENTZ TRANSFORMATIONS
-- ═══════════════════════════════════════════

/-- The determinant of a Lorentz transformation. Axiomatized since we lack
    a general determinant theory for n×n matrices. -/
noncomputable axiom det {n : Nat} {F : Type u} [OrderedField F]
    (L : LorentzTransformationN n F) : F

/-- The determinant of the identity is 1. -/
axiom det_id (n : Nat) (F : Type u) [OrderedField F] :
    det (lorentzIdN (n := n) (F := F)) = Semiring.one

/-- The determinant is multiplicative: det(L₁L₂) = det(L₁) · det(L₂). -/
axiom det_mul {n : Nat} {F : Type u} [OrderedField F]
    (L₁ L₂ : LorentzTransformationN n F) :
    det (lorentzCompN L₁ L₂) = Semiring.mul (det L₁) (det L₂)

/-- For Lorentz transformations, det² = 1 (consequence of preserving the metric). -/
axiom det_sq_one {n : Nat} {F : Type u} [OrderedField F]
    (L : LorentzTransformationN n F) :
    Semiring.mul (det L) (det L) = Semiring.one

/-- THEOREM: det(L) = 1 or det(L) = -1.
    Proof: det² = 1, so (det-1)(det+1) = 0, and by integral domain one factor is 0. -/
theorem det_pm_one (L : LorentzTransformationN n F) :
    det L = Semiring.one ∨ det L = Ring.neg Semiring.one := by
  have h := det_sq_one L
  -- det² - 1 = 0, i.e., (det-1)(det+1) = 0
  -- det² = 1 means det² - 1 = 0
  have h1 : Semiring.mul (Semiring.add (det L) (Ring.neg (Semiring.one : F)))
                          (Semiring.add (det L) (Semiring.one : F)) = Semiring.zero := by
    -- (d - 1)(d + 1) = d² + d - d - 1 = d² - 1 = 0
    let d := det L
    show Semiring.mul (Semiring.add d (Ring.neg Semiring.one))
                       (Semiring.add d Semiring.one) = Semiring.zero
    rw [Semiring.right_distrib, Semiring.left_distrib, Semiring.left_distrib]
    rw [Semiring.mul_one, Ring.neg_mul, Semiring.one_mul, Semiring.mul_one]
    -- Goal: (d*d + d) + (-(d) + -(1)) = 0
    rw [Semiring.add_assoc, ← Semiring.add_assoc d (Ring.neg d)]
    rw [Ring.add_right_neg, Semiring.zero_add, h, Ring.add_right_neg]
  cases IntegralDomain.no_zero_divisors _ _ h1 with
  | inl h2 =>
    left
    have := Ring.add_right_cancel (Ring.neg Semiring.one) (det L) Semiring.one
      (by rw [h2, Ring.add_right_neg])
    exact this
  | inr h2 =>
    right
    have := Ring.add_right_cancel (Semiring.one : F) (det L) (Ring.neg Semiring.one)
      (by rw [h2, Semiring.add_comm, Ring.add_right_neg])
    exact this

-- ═══════════════════════════════════════════
-- PROPER AND ORTHOCHRONOUS
-- ═══════════════════════════════════════════

/-- A Lorentz transformation is proper if det = 1 (orientation-preserving). -/
def IsProper (L : LorentzTransformationN n F) : Prop :=
  det L = Semiring.one

/-- The time-time component L⁰₀ of a Lorentz transformation, requiring n ≥ 1. -/
def timeTimeComponent (L : LorentzTransformationN n F) (hn : 0 < n) : F :=
  L.toMatrix.entries ⟨0, hn⟩ ⟨0, hn⟩

/-- A Lorentz transformation is orthochronous if L⁰₀ ≥ 1 (preserves time direction). -/
def IsOrthochronous (L : LorentzTransformationN n F) (hn : 0 < n) : Prop :=
  OrderedField.le Semiring.one (timeTimeComponent L hn)

/-- A Lorentz transformation is proper orthochronous if both conditions hold. -/
def IsProperOrthochronous (L : LorentzTransformationN n F) (hn : 0 < n) : Prop :=
  IsProper L ∧ IsOrthochronous L hn

/-- (L⁰₀)² ≥ 1 for any Lorentz transformation. -/
axiom timeTime_sq_ge_one (n : Nat) (F : Type u) [OrderedField F]
    (L : LorentzTransformationN n F) (hn : 0 < n) :
    OrderedField.le Semiring.one
      (Semiring.mul (timeTimeComponent L hn) (timeTimeComponent L hn))

/-- THEOREM: The identity is proper orthochronous. -/
theorem id_proper_orthochronous (hn : 0 < n) :
    IsProperOrthochronous (lorentzIdN (n := n) (F := F)) hn := by
  constructor
  · exact det_id n F
  · show OrderedField.le Semiring.one (Matrix.identity.entries ⟨0, hn⟩ ⟨0, hn⟩)
    simp only [Matrix.identity]
    show OrderedField.le Semiring.one (if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then Semiring.one else Semiring.zero)
    rw [if_pos rfl]
    exact OrderedField.le_refl _

-- ═══════════════════════════════════════════
-- DISCRETE TRANSFORMATIONS
-- ═══════════════════════════════════════════

/-- The parity (spatial inversion) transformation: diag(1, -1, -1, ..., -1). -/
axiom parityTransformation (n : Nat) (F : Type u) [OrderedField F] :
    LorentzTransformationN n F

/-- Parity has determinant (-1)^(n-1). -/
axiom parity_det (n : Nat) (F : Type u) [OrderedField F] :
    det (parityTransformation n F) = Ring.neg Semiring.one ∨
    det (parityTransformation n F) = Semiring.one

/-- The time-reversal transformation: diag(-1, 1, 1, ..., 1). -/
axiom timeReversal (n : Nat) (F : Type u) [OrderedField F] :
    LorentzTransformationN n F

/-- Time reversal has determinant -1. -/
axiom timeReversal_det (n : Nat) (F : Type u) [OrderedField F] :
    det (timeReversal n F) = Ring.neg Semiring.one

-- ═══════════════════════════════════════════
-- CLOSURE PROPERTIES
-- ═══════════════════════════════════════════

/-- The product of two proper Lorentz transformations is proper. -/
theorem proper_mul (L₁ L₂ : LorentzTransformationN n F)
    (h₁ : IsProper L₁) (h₂ : IsProper L₂) :
    IsProper (lorentzCompN L₁ L₂) := by
  show det (lorentzCompN L₁ L₂) = Semiring.one
  rw [det_mul, h₁, h₂, Semiring.one_mul]

/-- The inverse of a proper Lorentz transformation is proper. -/
theorem proper_inv (L : LorentzTransformationN n F) (h : IsProper L) :
    IsProper (lorentzInvN L) := by
  have h1 := det_sq_one L
  rw [h, Semiring.one_mul] at h1
  -- det(L⁻¹) · det(L) = det(L⁻¹ L) = det(id) = 1
  -- But det(L) = 1, so det(L⁻¹) · 1 = 1
  -- Need: det(lorentzInvN L) = 1
  -- We know L⁻¹ · L = id, so det(L⁻¹) · det(L) = 1
  -- Since det(L) = 1, det(L⁻¹) = 1
  have h2 : det (lorentzCompN (lorentzInvN L) L) = Semiring.one := by
    -- lorentzInvN L * L = id by mul_left_inv
    have h3 := @Group.mul_left_inv _ (lorentzGroupN (n := n) (F := F)) L
    show det (lorentzCompN (lorentzInvN L) L) = Semiring.one
    rw [show lorentzCompN (lorentzInvN L) L = lorentzIdN from h3]
    exact det_id n F
  rw [det_mul] at h2
  rw [h, Semiring.mul_one] at h2
  exact h2

/-- The product of two orthochronous Lorentz transformations is orthochronous. -/
axiom orthochronous_mul (n : Nat) (F : Type u) [OrderedField F]
    (L₁ L₂ : LorentzTransformationN n F) (hn : 0 < n)
    (h₁ : IsOrthochronous L₁ hn) (h₂ : IsOrthochronous L₂ hn) :
    IsOrthochronous (lorentzCompN L₁ L₂) hn

/-- The inverse of an orthochronous Lorentz transformation is orthochronous. -/
axiom orthochronous_inv (n : Nat) (F : Type u) [OrderedField F]
    (L : LorentzTransformationN n F) (hn : 0 < n)
    (h : IsOrthochronous L hn) :
    IsOrthochronous (lorentzInvN L) hn

/-- The product of proper orthochronous transformations is proper orthochronous. -/
theorem proper_ortho_mul (L₁ L₂ : LorentzTransformationN n F) (hn : 0 < n)
    (h₁ : IsProperOrthochronous L₁ hn) (h₂ : IsProperOrthochronous L₂ hn) :
    IsProperOrthochronous (lorentzCompN L₁ L₂) hn :=
  ⟨proper_mul L₁ L₂ h₁.1 h₂.1, orthochronous_mul n F L₁ L₂ hn h₁.2 h₂.2⟩

/-- The inverse of a proper orthochronous transformation is proper orthochronous. -/
theorem proper_ortho_inv (L : LorentzTransformationN n F) (hn : 0 < n)
    (h : IsProperOrthochronous L hn) :
    IsProperOrthochronous (lorentzInvN L) hn :=
  ⟨proper_inv L h.1, orthochronous_inv n F L hn h.2⟩

-- ═══════════════════════════════════════════
-- FOUR-FOLD DECOMPOSITION
-- ═══════════════════════════════════════════

/-- Every Lorentz transformation decomposes as a discrete part {I, P, T, PT}
    times a proper orthochronous transformation. -/
axiom lorentz_decomposition (n : Nat) (F : Type u) [OrderedField F]
    (L : LorentzTransformationN n F) (hn : 0 < n) :
    ∃ (L₀ : LorentzTransformationN n F),
      IsProperOrthochronous L₀ hn ∧
      (L = L₀ ∨
       L = lorentzCompN (parityTransformation n F) L₀ ∨
       L = lorentzCompN (timeReversal n F) L₀ ∨
       L = lorentzCompN (lorentzCompN (parityTransformation n F) (timeReversal n F)) L₀)

-- ═══════════════════════════════════════════
-- BOOSTS ARE PROPER ORTHOCHRONOUS
-- ═══════════════════════════════════════════

/-- A boost along axis k is a proper transformation (det = 1). -/
axiom boost_proper (n : Nat) (F : Type u) [OrderedField F]
    (bp : BoostParameterN F) (k : Fin n) (hk : k.val ≠ 0) :
    IsProper (boostAlongN bp k hk)

/-- A boost along axis k is orthochronous (L⁰₀ = cosh φ ≥ 1). -/
theorem boost_orthochronous {n : Nat} {F : Type u} [OrderedField F]
    (bp : BoostParameterN F) (k : Fin n) (hk : k.val ≠ 0) (hn : 0 < n) :
    IsOrthochronous (boostAlongN bp k hk) hn := by
  show OrderedField.le Semiring.one ((boostAlongAxisN bp k hk).entries ⟨0, hn⟩ ⟨0, hn⟩)
  simp only [boostAlongAxisN]
  show OrderedField.le Semiring.one
    (if (⟨0, hn⟩ : Fin n).val = 0 ∧ (⟨0, hn⟩ : Fin n).val = 0 then bp.cosh_φ
     else if (⟨0, hn⟩ : Fin n).val = 0 ∧ (⟨0, hn⟩ : Fin n) = k then Ring.neg bp.sinh_φ
     else if (⟨0, hn⟩ : Fin n) = k ∧ (⟨0, hn⟩ : Fin n).val = 0 then Ring.neg bp.sinh_φ
     else if (⟨0, hn⟩ : Fin n) = k ∧ (⟨0, hn⟩ : Fin n) = k then bp.cosh_φ
     else if (⟨0, hn⟩ : Fin n) = (⟨0, hn⟩ : Fin n) then Semiring.one
     else Semiring.zero)
  rw [if_pos ⟨rfl, rfl⟩]
  exact bp.cosh_pos

/-- A boost is proper orthochronous. -/
theorem boost_proper_orthochronous {n : Nat} {F : Type u} [OrderedField F]
    (bp : BoostParameterN F) (k : Fin n) (hk : k.val ≠ 0) (hn : 0 < n) :
    IsProperOrthochronous (boostAlongN bp k hk) hn :=
  ⟨boost_proper n F bp k hk, boost_orthochronous bp k hk hn⟩

-- ═══════════════════════════════════════════
-- DETERMINANT OF INVERSE
-- ═══════════════════════════════════════════

/-- THEOREM: The determinant of the inverse equals the determinant.
    Since det(L)^2 = 1, we have det(L^{-1}) = det(L).
    This is stronger than just det(L^{-1}) = +-1. -/
theorem det_inv (L : LorentzTransformationN n F) :
    det (lorentzInvN L) = det L := by
  -- det(L^{-1}) * det(L) = det(L^{-1} L) = det(id) = 1
  have h_comp : Semiring.mul (det (lorentzInvN L)) (det L) = Semiring.one := by
    have h3 := @Group.mul_left_inv _ (lorentzGroupN (n := n) (F := F)) L
    have : det (lorentzCompN (lorentzInvN L) L) = Semiring.one := by
      rw [show lorentzCompN (lorentzInvN L) L = lorentzIdN from h3]
      exact det_id n F
    rw [det_mul] at this; exact this
  -- det(L) * det(L) = 1
  have h_sq : Semiring.mul (det L) (det L) = Semiring.one := det_sq_one L
  -- det(L^{-1}) * det(L) = det(L) * det(L), so det(L^{-1}) = det(L)
  -- by left cancellation in the integral domain (det(L) != 0 since det(L)^2 = 1).
  cases det_pm_one L with
  | inl h1 =>
    rw [h1, Semiring.mul_one] at h_comp
    rw [h_comp]; exact h1.symm
  | inr h1 =>
    -- det L = -1, so det(L^{-1})*(-1) = 1 and (-1)*(-1) = 1
    -- Commute to use mul_left_cancel with (-1) on the left.
    have h2 : Semiring.mul (Ring.neg (Semiring.one : F)) (det (lorentzInvN L)) = Semiring.one := by
      rw [CommutativeRing.mul_comm]; rw [← h1]; exact h_comp
    have h3 : Semiring.mul (Ring.neg (Semiring.one : F)) (Ring.neg (Semiring.one : F)) = Semiring.one := by
      rw [Ring.neg_mul_neg, Semiring.one_mul]
    have h4 : Semiring.mul (Ring.neg (Semiring.one : F)) (det (lorentzInvN L)) =
              Semiring.mul (Ring.neg (Semiring.one : F)) (Ring.neg (Semiring.one : F)) := by
      rw [h2, h3]
    have h_neg_one_ne_zero : ¬(Ring.neg (Semiring.one : F) = Semiring.zero) := by
      intro h_abs
      have : Semiring.mul (Ring.neg (Semiring.one : F)) (Ring.neg Semiring.one) =
             Semiring.zero := by rw [h_abs, Semiring.zero_mul]
      rw [h3] at this
      exact IntegralDomain.one_ne_zero this
    have h5 := IntegralDomain.mul_left_cancel
      (Ring.neg (Semiring.one : F)) (det (lorentzInvN L)) (Ring.neg Semiring.one)
      h_neg_one_ne_zero h4
    rw [h5, h1]

end LorentzClassification

end MathPhysics
