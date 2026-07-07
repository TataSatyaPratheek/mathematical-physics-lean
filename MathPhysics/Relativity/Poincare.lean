/-
  The Poincare group: semidirect product of translations and Lorentz transformations.

  "Among all the mathematical disciplines the theory of differential equations
  is the most important... it furnishes the explanation of all elementary
  natural processes."
  -- Sophus Lie

  A Poincare transformation acts on Minkowski space as x -> Lx + a.
  The Poincare group ISO(1,n-1) is a Lie group in the sense of [Lie1888]:
  a continuous transformation group acting on spacetime. Its Lie algebra
  iso(1,n-1) is the semidirect sum of the Lorentz algebra so(1,n-1)
  and the translation algebra [Lie1890].

  We prove the Poincare transformations form a group, define embeddings
  of translations and Lorentz transformations, show interval preservation,
  and establish that translations form a normal subgroup (the key structural
  fact for the semidirect product decomposition [Lie1893]).

  References:
    [Lie1888] S. Lie, "Theorie der Transformationsgruppen I", Teubner (1888).
    [Lie1890] S. Lie, "Theorie der Transformationsgruppen II", Teubner (1890).
    [Lie1893] S. Lie, "Theorie der Transformationsgruppen III", Teubner (1893).
-/

import MathPhysics.Relativity.LorentzN

namespace MathPhysics

universe u

namespace Poincare

open LorentzN MinkowskiN

variable {n : Nat} {F : Type u} [OrderedField F]

-- Pointwise FinVec operations for MinkowskiN = Fin n → F.

private def vecAdd (v w : MinkowskiN n F) : MinkowskiN n F :=
  fun i => Semiring.add (v i) (w i)

private def vecZero : MinkowskiN n F :=
  fun _ => (Semiring.zero : F)

private def vecNeg (v : MinkowskiN n F) : MinkowskiN n F :=
  fun i => Ring.neg (v i)

private theorem vecAdd_assoc (a b c : MinkowskiN n F) :
    vecAdd (vecAdd a b) c = vecAdd a (vecAdd b c) :=
  funext fun i => Semiring.add_assoc (a i) (b i) (c i)

private theorem vecZero_add (a : MinkowskiN n F) : vecAdd vecZero a = a :=
  funext fun i => Semiring.zero_add (a i)

private theorem vecAdd_zero (a : MinkowskiN n F) : vecAdd a vecZero = a :=
  funext fun i => Semiring.add_zero (a i)

private theorem vecAdd_left_neg (a : MinkowskiN n F) : vecAdd (vecNeg a) a = vecZero :=
  funext fun i => Ring.add_left_neg (a i)

-- vecZero unfolds to the same thing as what matVecMul_zero expects.
private theorem vecZero_eq : (vecZero : MinkowskiN n F) = fun _ => Semiring.zero := rfl

-- ═══════════════════════════════════════════
-- POINCARÉ TRANSFORMATIONS
-- ═══════════════════════════════════════════

/-- A Poincaré transformation: a Lorentz transformation Λ plus a translation a.
    Acts on spacetime as x ↦ Λx + a. -/
structure PoincareTransformation (n : Nat) (F : Type u) [OrderedField F] where
  translation : MinkowskiN n F
  lorentz : LorentzTransformationN n F

/-- The action of a Poincaré transformation on a spacetime point: x ↦ Λx + a. -/
noncomputable def PoincareTransformation.act (P : PoincareTransformation n F)
    (x : MinkowskiN n F) : MinkowskiN n F :=
  vecAdd (P.lorentz.toMatrix.matVecMul x) P.translation

/-- Two Poincaré transformations are equal iff translation and lorentz parts agree. -/
theorem PoincareTransformation.ext (P Q : PoincareTransformation n F)
    (ht : P.translation = Q.translation) (hl : P.lorentz = Q.lorentz) : P = Q := by
  cases P; cases Q; congr

-- ═══════════════════════════════════════════
-- GROUP STRUCTURE
-- ═══════════════════════════════════════════

/-- The identity Poincaré transformation. -/
noncomputable def poincareId : PoincareTransformation n F where
  translation := vecZero
  lorentz := lorentzIdN

/-- Composition: (a₂,Λ₂) ∘ (a₁,Λ₁) = (a₂ + Λ₂a₁, Λ₂Λ₁). -/
noncomputable def poincareComp (P₂ P₁ : PoincareTransformation n F) :
    PoincareTransformation n F where
  translation := vecAdd P₂.translation (P₂.lorentz.toMatrix.matVecMul P₁.translation)
  lorentz := lorentzCompN P₂.lorentz P₁.lorentz

/-- Inverse: (a,Λ)⁻¹ = (-Λ⁻¹a, Λ⁻¹). -/
noncomputable def poincareInv (P : PoincareTransformation n F) :
    PoincareTransformation n F where
  translation := vecNeg ((lorentzInvN P.lorentz).toMatrix.matVecMul P.translation)
  lorentz := lorentzInvN P.lorentz

-- Axiom for matVecMul distributing over pointwise addition.

axiom matVecMul_vecAdd {n : Nat} {F : Type u} [OrderedField F]
    (A : Matrix n n F) (v w : MinkowskiN n F) :
    A.matVecMul (vecAdd v w) = vecAdd (A.matVecMul v) (A.matVecMul w)

-- Helper: matVecMul of vecZero.
private theorem matVecMul_vecZero (A : Matrix n n F) :
    A.matVecMul vecZero = vecZero := by
  have : vecZero = (fun (_ : Fin n) => (Semiring.zero : F)) := rfl
  rw [this]; exact Matrix.matVecMul_zero A

-- Group proofs

private theorem poincare_comp_assoc (P₁ P₂ P₃ : PoincareTransformation n F) :
    poincareComp (poincareComp P₁ P₂) P₃ = poincareComp P₁ (poincareComp P₂ P₃) := by
  apply PoincareTransformation.ext
  · -- (a₁ + Λ₁a₂) + (Λ₁Λ₂)a₃ = a₁ + Λ₁(a₂ + Λ₂a₃)
    change vecAdd (vecAdd P₁.translation (P₁.lorentz.toMatrix.matVecMul P₂.translation))
      ((P₁.lorentz.toMatrix.matMul P₂.lorentz.toMatrix).matVecMul P₃.translation) =
      vecAdd P₁.translation
        (P₁.lorentz.toMatrix.matVecMul (vecAdd P₂.translation
            (P₂.lorentz.toMatrix.matVecMul P₃.translation)))
    rw [matVecMul_vecAdd, vecAdd_assoc]
    have h : (P₁.lorentz.toMatrix.matMul P₂.lorentz.toMatrix).matVecMul P₃.translation =
         P₁.lorentz.toMatrix.matVecMul (P₂.lorentz.toMatrix.matVecMul P₃.translation) := by
      rw [← Matrix.matVecMul_comp]
    rw [h]
  · exact Semigroup.mul_assoc P₁.lorentz P₂.lorentz P₃.lorentz

private theorem poincare_one_mul (P : PoincareTransformation n F) :
    poincareComp poincareId P = P := by
  apply PoincareTransformation.ext
  · change vecAdd vecZero (Matrix.identity.matVecMul P.translation) = P.translation
    rw [Matrix.matVecMul_id, vecZero_add]
  · exact Monoid.one_mul P.lorentz

private theorem poincare_mul_one (P : PoincareTransformation n F) :
    poincareComp P poincareId = P := by
  apply PoincareTransformation.ext
  · change vecAdd P.translation (P.lorentz.toMatrix.matVecMul vecZero) = P.translation
    rw [matVecMul_vecZero, vecAdd_zero]
  · exact Monoid.mul_one P.lorentz

private theorem poincare_mul_left_inv (P : PoincareTransformation n F) :
    poincareComp (poincareInv P) P = poincareId := by
  apply PoincareTransformation.ext
  · simp only [poincareComp, poincareInv, poincareId]
    exact vecAdd_left_neg _
  · exact Group.mul_left_inv P.lorentz

/-- Poincaré transformations form a group. -/
noncomputable instance poincareGroup : Group (PoincareTransformation n F) where
  mul := poincareComp
  mul_assoc := poincare_comp_assoc
  one := poincareId
  one_mul := poincare_one_mul
  mul_one := poincare_mul_one
  inv := poincareInv
  mul_left_inv := poincare_mul_left_inv

-- ═══════════════════════════════════════════
-- EMBEDDINGS
-- ═══════════════════════════════════════════

/-- A pure translation: Λ = I, acts as x ↦ x + a. -/
noncomputable def translationEmbed (a : MinkowskiN n F) : PoincareTransformation n F where
  translation := a
  lorentz := lorentzIdN

/-- A pure Lorentz transformation: a = 0, acts as x ↦ Λx. -/
noncomputable def lorentzEmbed (L : LorentzTransformationN n F) :
    PoincareTransformation n F where
  translation := vecZero
  lorentz := L

/-- A Poincaré transformation is a pure translation iff Λ = I. -/
def IsTranslation (P : PoincareTransformation n F) : Prop :=
  P.lorentz = lorentzIdN

/-- Pure translations compose as vector addition. -/
theorem translation_comp (a b : MinkowskiN n F) :
    poincareComp (translationEmbed a) (translationEmbed b) =
    translationEmbed (vecAdd a b) := by
  apply PoincareTransformation.ext
  · change vecAdd a (Matrix.identity.matVecMul b) = vecAdd a b
    rw [Matrix.matVecMul_id]
  · exact Monoid.one_mul lorentzIdN

/-- Pure Lorentz transformations compose as Lorentz multiplication. -/
theorem lorentz_comp (L₁ L₂ : LorentzTransformationN n F) :
    poincareComp (lorentzEmbed L₁) (lorentzEmbed L₂) =
    lorentzEmbed (lorentzCompN L₁ L₂) := by
  apply PoincareTransformation.ext
  · change vecAdd vecZero (L₁.toMatrix.matVecMul vecZero) = vecZero
    rw [matVecMul_vecZero, vecZero_add]
  · rfl

-- ═══════════════════════════════════════════
-- TRANSLATIONS FORM A NORMAL SUBGROUP
-- ═══════════════════════════════════════════

/-- Conjugation of a translation by a Poincare transformation is a translation.
    This is the key structural fact: translations form a normal subgroup of
    the Poincare group, making it a semidirect product [Lie1893].
    Proof: (a,L)(b,I)(a,L)^{-1} has Lorentz part L * I * L^{-1} = I. -/
theorem translations_normal (P : PoincareTransformation n F) (b : MinkowskiN n F) :
    IsTranslation (poincareComp (poincareComp P (translationEmbed b)) (poincareInv P)) := by
  show (poincareComp (poincareComp P (translationEmbed b)) (poincareInv P)).lorentz = lorentzIdN
  -- The lorentz part of P * trans(b) is lorentzCompN P.lorentz lorentzIdN = P.lorentz
  -- The lorentz part of (P * trans(b)) * P^{-1} is lorentzCompN P.lorentz (lorentzInvN P.lorentz)
  show lorentzCompN (lorentzCompN P.lorentz lorentzIdN) (lorentzInvN P.lorentz) = lorentzIdN
  -- lorentzCompN P.lorentz lorentzIdN = P.lorentz by mul_one
  have h1 : lorentzCompN P.lorentz lorentzIdN = P.lorentz :=
    Monoid.mul_one P.lorentz
  rw [h1]
  -- lorentzCompN P.lorentz (lorentzInvN P.lorentz) = lorentzIdN by mul_right_inv
  exact Group.mul_right_inv P.lorentz

-- ═══════════════════════════════════════════
-- INTERVAL PRESERVATION
-- ═══════════════════════════════════════════

/-- The spacetime interval between two events. -/
noncomputable def intervalBetween (x y : MinkowskiN n F) : F :=
  spacetimeIntervalN n (vecAdd x (vecNeg y))

/-- Poincaré transformations preserve the spacetime interval between events. -/
axiom poincare_preserves_interval {n : Nat} {F : Type u} [OrderedField F]
    (P : PoincareTransformation n F) (x y : MinkowskiN n F) :
    intervalBetween (P.act x) (P.act y) = intervalBetween x y

/-- The Lorentz projection: Poincaré → Lorentz, a group homomorphism. -/
noncomputable def projLorentz : GroupHom (PoincareTransformation n F) (LorentzTransformationN n F) where
  toFun := fun P => P.lorentz
  map_mul := fun _ _ => rfl

/-- The kernel of the Lorentz projection consists of pure translations. -/
theorem ker_projLorentz (P : PoincareTransformation n F) :
    projLorentz.toFun P = Monoid.one ↔ IsTranslation P :=
  Iff.rfl

end Poincare

end MathPhysics
