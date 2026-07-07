/-
  The Poincaré algebra: Lie algebra of the Poincaré group.

  The Poincaré algebra iso(1,n-1) is the semidirect sum of the Lorentz
  algebra so(1,n-1) (rotations and boosts) and the translation algebra t
  (translations in n-dimensional Minkowski space).
-/

import MathPhysics.Algebra.LieGroup
import MathPhysics.Relativity.Poincare

namespace MathPhysics

universe u

-- ═══════════════════════════════════════════
-- LORENTZ ALGEBRA
-- ═══════════════════════════════════════════

/-- An element of the Lorentz algebra so(1,n-1): a matrix that generates
    infinitesimal Lorentz transformations.
    Represented as (Fin n → Fin n → F). -/
structure LorentzAlgebraElement (n : Nat) (F : Type u) [OrderedField F] where
  /-- Matrix entries of the algebra element. -/
  matrix : Fin n → Fin n → F

/-- The Lorentz algebra so(1,n-1) forms a Lie algebra with the commutator bracket
    [A,B] = AB - BA as the Lie bracket. -/
axiom lorentzAlgebra_lieAlgebra (n : Nat) (F : Type u) [OrderedField F] :
    LieAlgebra F (LorentzAlgebraElement n F)

-- ═══════════════════════════════════════════
-- POINCARÉ ALGEBRA
-- ═══════════════════════════════════════════

/-- An element of the Poincaré algebra iso(1,n-1):
    a pair (A, a) where A ∈ so(1,n-1) is a Lorentz algebra element
    and a ∈ Fⁿ is a translation generator. -/
structure PoincareAlgebraElement (n : Nat) (F : Type u) [OrderedField F] where
  /-- The Lorentz (rotation/boost) part. -/
  lorentzPart : LorentzAlgebraElement n F
  /-- The translation part. -/
  translationPart : Fin n → F

/-- The Poincaré algebra is a Lie algebra with the semidirect sum bracket:
    [(A₁,a₁), (A₂,a₂)] = ([A₁,A₂], A₁·a₂ - A₂·a₁).
    The translations form an abelian ideal, and the Lorentz algebra acts on
    translations by matrix multiplication. -/
axiom poincareAlgebra_lieAlgebra (n : Nat) (F : Type u) [OrderedField F] :
    LieAlgebra F (PoincareAlgebraElement n F)

-- ═══════════════════════════════════════════
-- GENERATORS
-- ═══════════════════════════════════════════

/-- A boost generator: an element of the Lorentz algebra that generates
    boosts in the i-th spatial direction (mixing time and space). -/
def boostGenerator (n : Nat) (F : Type u) [OrderedField F]
    (i : Fin n) : LorentzAlgebraElement n F where
  matrix := fun a b =>
    if a.val = 0 ∧ b = i then Semiring.one
    else if a = i ∧ b.val = 0 then Semiring.one
    else Semiring.zero

/-- A rotation generator: an element of the Lorentz algebra that generates
    rotations in the (i,j) spatial plane. -/
def rotationGenerator (n : Nat) (F : Type u) [OrderedField F]
    (i j : Fin n) : LorentzAlgebraElement n F where
  matrix := fun a b =>
    if a = i ∧ b = j then Semiring.one
    else if a = j ∧ b = i then Ring.neg Semiring.one
    else Semiring.zero

/-- A translation generator: a Poincaré algebra element with zero Lorentz part. -/
def translationGenerator (n : Nat) (F : Type u) [OrderedField F]
    (i : Fin n) : PoincareAlgebraElement n F where
  lorentzPart := ⟨fun _ _ => Semiring.zero⟩
  translationPart := fun j => if j = i then Semiring.one else Semiring.zero

-- ═══════════════════════════════════════════
-- LIE GROUP ↔ LIE ALGEBRA CONNECTION
-- ═══════════════════════════════════════════

/-- The exponential map from the Lorentz algebra to the Lorentz group.
    exp : so(1,n-1) → SO(1,n-1). -/
axiom exp_lorentz_algebra (n : Nat) (F : Type u) [OrderedField F]
    [LieAlgebra F (LorentzAlgebraElement n F)] :
    LieGroupData F (LorentzN.LorentzTransformationN n F) (LorentzAlgebraElement n F)

/-- The exponential map from the Poincaré algebra to the Poincaré group.
    exp : iso(1,n-1) → ISO(1,n-1). -/
axiom exp_poincare_algebra (n : Nat) (F : Type u) [OrderedField F]
    [LieAlgebra F (PoincareAlgebraElement n F)] :
    LieGroupData F (Poincare.PoincareTransformation n F) (PoincareAlgebraElement n F)

/-- The Lorentz algebra is a subalgebra of the Poincaré algebra
    via the embedding A ↦ (A, 0). -/
theorem lorentz_subalgebra (n : Nat) (F : Type u) [OrderedField F]
    (A : LorentzAlgebraElement n F) :
    ∃ (p : PoincareAlgebraElement n F),
      p.lorentzPart = A ∧ p.translationPart = fun _ => Semiring.zero :=
  ⟨⟨A, fun _ => Semiring.zero⟩, rfl, rfl⟩

/-- The translation algebra is an ideal of the Poincaré algebra:
    translations commute among themselves. -/
axiom translations_abelian (n : Nat) (F : Type u) [OrderedField F]
    [la : LieAlgebra F (PoincareAlgebraElement n F)]
    (a b : Fin n → F) :
    la.bracket
      (⟨⟨fun _ _ => Semiring.zero⟩, a⟩ : PoincareAlgebraElement n F)
      (⟨⟨fun _ _ => Semiring.zero⟩, b⟩ : PoincareAlgebraElement n F) =
    la.zero

end MathPhysics
