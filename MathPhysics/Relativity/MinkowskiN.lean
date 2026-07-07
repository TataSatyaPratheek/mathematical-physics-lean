/-
  N-dimensional Minkowski spacetime.

  "What we observe is not nature itself, but nature exposed to our method
  of questioning." — Werner Heisenberg [Hei58]

  Generalizes Minkowski4 to arbitrary dimension n.
  Defines the Minkowski metric eta(v,w) = -v_0 w_0 + v_1 w_1 + ... + v_{n-1} w_{n-1},
  the spacetime interval, and causal classification of vectors
  (timelike, spacelike, lightlike).

  The signature (-,+,+,...,+) is the unique signature (up to overall sign)
  that makes the light cone a proper cone and gives time a distinguished role.
  The causal classification into timelike, spacelike, and lightlike is the
  observable content of the metric — it determines which events can influence
  which [Hei30].

  HEISENBERG CRITIQUE (iteration 43):
  Added interval_zero_n (zero vector has zero interval) and
  lightlike_nonzero_n (lightlike vectors are nonzero). These are basic
  physical facts that were missing from the formalization.

  References:
    [Hei25]  W. Heisenberg, "Uber quantentheoretische Umdeutung kinematischer
             und mechanischer Beziehungen", Z. Phys. 33 (1925) 879-893.
    [Hei30]  W. Heisenberg, "The Physical Principles of the Quantum Theory",
             University of Chicago Press (1930).
    [Hei58]  W. Heisenberg, "Physics and Philosophy: The Revolution in Modern
             Science", Harper & Row (1958).
    [BHJ26]  M. Born, W. Heisenberg, P. Jordan, "Zur Quantenmechanik II",
             Z. Phys. 35 (1926) 557-615.
-/

import MathPhysics.Algebra.FinVec
import MathPhysics.Algebra.QuadraticForm
import MathPhysics.Algebra.OrderedField

namespace MathPhysics

universe u

/-- N-dimensional Minkowski space over a field F. -/
abbrev MinkowskiN (n : Nat) (F : Type u) := FinVec n F

namespace MinkowskiN

variable {n : Nat} {F : Type u} [OrderedField F]

/-- The Minkowski sign vector: (-1, +1, +1, ..., +1).
    The 0th component has sign -1, all others have sign +1. -/
def minkowskiSignsN (n : Nat) (F : Type u) [OrderedField F] : Fin n → F :=
  fun i => if i.val = 0 then Ring.neg Semiring.one else Semiring.one

/-- The Minkowski metric as a diagonal symmetric bilinear form.
    eta(v,w) = -v_0 w_0 + v_1 w_1 + ... + v_{n-1} w_{n-1} -/
noncomputable def minkowskiMetricN (n : Nat) (F : Type u) [OrderedField F] :
    SymBilinearForm F (MinkowskiN n F) :=
  diagonalForm (minkowskiSignsN n F)

/-- The spacetime interval: eta(v,v) = -v_0^2 + v_1^2 + ... + v_{n-1}^2. -/
noncomputable def spacetimeIntervalN (n : Nat) {F : Type u} [OrderedField F]
    (v : MinkowskiN n F) : F :=
  (minkowskiMetricN n F).toFun v v

/-- The time component of an n-vector, requiring n >= 1. -/
def timeComponentN {n : Nat} {F : Type u} [OrderedField F]
    (v : MinkowskiN n F) (hn : 0 < n) : F :=
  v ⟨0, hn⟩

/-- The spatial part: components 1 through n-1 as a FinVec (n-1) F. -/
def spatialPartN {n : Nat} {F : Type u} [OrderedField F]
    (v : MinkowskiN (n + 1) F) : FinVec n F :=
  fun i => v ⟨i.val + 1, by omega⟩

/-- Construct a pure time vector (t, 0, 0, ..., 0). -/
def pureTimeN {n : Nat} {F : Type u} [OrderedField F]
    (t : F) (_ : 0 < n) : MinkowskiN n F :=
  fun i => if i.val = 0 then t else Semiring.zero

-- Causal classification of n-vectors.

/-- A vector is timelike if its interval is negative. -/
def IsTimelikeN {n : Nat} {F : Type u} [OrderedField F] (v : MinkowskiN n F) : Prop :=
  OrderedField.lt (spacetimeIntervalN n v) Semiring.zero

/-- A vector is spacelike if its interval is positive. -/
def IsSpacelikeN {n : Nat} {F : Type u} [OrderedField F] (v : MinkowskiN n F) : Prop :=
  OrderedField.lt Semiring.zero (spacetimeIntervalN n v)

/-- A vector is lightlike (null) if its interval is zero and v is nonzero. -/
def IsLightlikeN {n : Nat} {F : Type u} [OrderedField F] (v : MinkowskiN n F) : Prop :=
  spacetimeIntervalN n v = Semiring.zero ∧
  v ≠ Module.zero (R := F) (M := MinkowskiN n F)

/-- Timelike and spacelike are mutually exclusive. -/
theorem timelikeN_not_spacelikeN (v : MinkowskiN n F) :
    IsTimelikeN v → ¬IsSpacelikeN v := by
  intro ⟨h_le, h_ne⟩ ⟨h_le', h_ne'⟩
  exact h_ne' (OrderedField.le_antisymm _ _ h_le' h_le)

/-- Spacelike and timelike are mutually exclusive. -/
theorem spacelikeN_not_timelikeN (v : MinkowskiN n F) :
    IsSpacelikeN v → ¬IsTimelikeN v := by
  intro h1 h2; exact timelikeN_not_spacelikeN v h2 h1

/-- Timelike and lightlike are mutually exclusive. -/
theorem timelikeN_not_lightlikeN (v : MinkowskiN n F) :
    IsTimelikeN v → ¬IsLightlikeN v :=
  fun ht hl => ht.2 hl.1

/-- Spacelike and lightlike are mutually exclusive. -/
theorem spacelikeN_not_lightlikeN (v : MinkowskiN n F) :
    IsSpacelikeN v → ¬IsLightlikeN v :=
  fun hs hl => hs.2 hl.1.symm

/-- Trichotomy: every vector is timelike, spacelike, lightlike, or zero. -/
theorem classifyN_trichotomy (v : MinkowskiN n F) :
    IsTimelikeN v ∨ IsSpacelikeN v ∨ IsLightlikeN v ∨
    v = (fun _ => Semiring.zero : MinkowskiN n F) := by
  by_cases hv : v = (fun _ => Semiring.zero : MinkowskiN n F)
  · exact Or.inr (Or.inr (Or.inr hv))
  · cases OrderedField.le_total Semiring.zero (spacetimeIntervalN n v) with
    | inl h =>
      by_cases heq : (spacetimeIntervalN n v) = Semiring.zero
      · exact Or.inr (Or.inr (Or.inl ⟨heq, hv⟩))
      · exact Or.inr (Or.inl ⟨h, fun h' => heq h'.symm⟩)
    | inr h =>
      by_cases heq : (spacetimeIntervalN n v) = Semiring.zero
      · exact Or.inr (Or.inr (Or.inl ⟨heq, hv⟩))
      · exact Or.inl ⟨h, heq⟩

/-- The Minkowski metric is symmetric: eta(v,w) = eta(w,v). -/
theorem minkowskiN_symmetric (v w : MinkowskiN n F) :
    (minkowskiMetricN n F).toFun v w = (minkowskiMetricN n F).toFun w v :=
  (minkowskiMetricN n F).symmetric v w

/-- THE ZERO VECTOR HAS ZERO INTERVAL: eta(0,0) = 0 in n dimensions.
    Physically: no displacement means no spacetime separation.
    [Hei30]: The interval is a measure of physical separation;
    the trivial separation is trivially zero. -/
theorem intervalN_zero :
    spacetimeIntervalN n (fun (_ : Fin n) => (Semiring.zero : F)) = Semiring.zero := by
  unfold spacetimeIntervalN
  exact (minkowskiMetricN n F).map_zero_left _

/-- LIGHTLIKE VECTORS ARE NONZERO in n dimensions: The definition of
    lightlike requires v != 0. A photon is not nothing — it carries
    energy and momentum [Hei30, BHJ26]. -/
theorem lightlikeN_nonzero (v : MinkowskiN n F) (hv : IsLightlikeN v) :
    v ≠ fun _ => Semiring.zero :=
  hv.2

/-- THE INTERVAL OF THE NEGATIVE VECTOR: eta(-v,-v) = eta(v,v).
    Reversing a displacement does not change its causal character.
    This is physically obvious: a timelike displacement is timelike
    regardless of direction [Hei30]. -/
theorem intervalN_neg (v : MinkowskiN n F) :
    spacetimeIntervalN n (fun i => Ring.neg (v i)) =
    spacetimeIntervalN n v := by
  unfold spacetimeIntervalN minkowskiMetricN
  -- The diagonal form is a sum of signs(i) * v(i) * w(i)
  -- For -v: signs(i) * (-v(i)) * (-v(i)) = signs(i) * v(i) * v(i)
  -- by (-a)(-b) = ab
  apply finSum_congr
  intro i
  show Semiring.mul (minkowskiSignsN n F i)
      (Semiring.mul (Ring.neg (v i)) (Ring.neg (v i))) =
    Semiring.mul (minkowskiSignsN n F i)
      (Semiring.mul (v i) (v i))
  rw [Ring.neg_mul_neg]

end MinkowskiN

end MathPhysics
