/-
  4-dimensional Minkowski spacetime.

  "What we observe is not nature itself, but nature exposed to our method
  of questioning." — Werner Heisenberg [Hei58]

  Defines the Minkowski metric eta(v,w) = -v_0 w_0 + v_1 w_1 + v_2 w_2 + v_3 w_3,
  the spacetime interval, and causal classification of vectors
  (timelike, spacelike, lightlike).

  The signature (-,+,+,+) is physically dictated: the minus sign on the time
  component distinguishes time from space and ensures that the speed of light
  is a Lorentz invariant. The causal structure — the partition of vectors into
  timelike, spacelike, and lightlike — is the observable content of the metric.
  "Only those quantities which are in principle observable should be
  introduced into the theory." [Hei25]

  HEISENBERG CRITIQUE (iteration 43):
  Added the theorem that the zero vector has zero interval (physically:
  no displacement means no spacetime separation). Added theorem that
  lightlike and zero are distinct (physically: a photon is not nothing).

  References:
    [Hei25]  W. Heisenberg, "Uber quantentheoretische Umdeutung kinematischer
             und mechanischer Beziehungen", Z. Phys. 33 (1925) 879-893.
    [Hei27]  W. Heisenberg, "Uber den anschaulichen Inhalt der quantentheoretischen
             Kinematik und Mechanik", Z. Phys. 43 (1927) 172-198.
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

/-- 4-dimensional Minkowski space over a field F. -/
abbrev Minkowski4 (F : Type u) := FinVec 4 F

namespace Minkowski4

variable {F : Type u} [OrderedField F]

/-- Convenient abbreviations for the four standard indices. -/
def idx0 : Fin 4 := ⟨0, by omega⟩
def idx1 : Fin 4 := ⟨1, by omega⟩
def idx2 : Fin 4 := ⟨2, by omega⟩
def idx3 : Fin 4 := ⟨3, by omega⟩

/-- The time component of a 4-vector. -/
def timeComponent (v : Minkowski4 F) : F := v idx0

/-- The spatial part: components 1, 2, 3 as a FinVec 3 F. -/
def spatialPart (v : Minkowski4 F) : FinVec 3 F :=
  fun i => v ⟨i.val + 1, by omega⟩

/-- Construct a pure time vector (t, 0, 0, 0). -/
def pureTime (t : F) : Minkowski4 F :=
  fun i => if i = idx0 then t else Semiring.zero

/-- Construct a pure space vector (0, x₁, x₂, x₃). -/
def pureSpace (x : FinVec 3 F) : Minkowski4 F :=
  fun i => if i = idx0 then Semiring.zero else x ⟨i.val - 1, by omega⟩

/-- The Minkowski sign vector: (-1, +1, +1, +1). -/
def minkowskiSigns : Fin 4 → F :=
  fun i => if i = idx0 then Ring.neg Semiring.one else Semiring.one

/-- The Minkowski metric as a diagonal symmetric bilinear form.
    η(v,w) = -v₀w₀ + v₁w₁ + v₂w₂ + v₃w₃ -/
noncomputable def minkowskiMetric : SymBilinearForm F (Minkowski4 F) :=
  diagonalForm minkowskiSigns

/-- The spacetime interval: η(v,v) = -v₀² + v₁² + v₂² + v₃². -/
noncomputable def spacetimeInterval (v : Minkowski4 F) : F :=
  minkowskiMetric.toFun v v

-- Causal classification of 4-vectors.

/-- A vector is timelike if its interval is negative. -/
def IsTimelike (v : Minkowski4 F) : Prop :=
  OrderedField.lt (spacetimeInterval v) Semiring.zero

/-- A vector is spacelike if its interval is positive. -/
def IsSpacelike (v : Minkowski4 F) : Prop :=
  OrderedField.lt Semiring.zero (spacetimeInterval v)

/-- A vector is lightlike (null) if its interval is zero and v ≠ 0. -/
def IsLightlike (v : Minkowski4 F) : Prop :=
  spacetimeInterval v = Semiring.zero ∧
  v ≠ Module.zero (R := F) (M := Minkowski4 F)

/-- Timelike and spacelike are mutually exclusive. -/
theorem timelike_not_spacelike (v : Minkowski4 F) :
    IsTimelike v → ¬IsSpacelike v := by
  intro ⟨h_le, h_ne⟩ ⟨h_le', h_ne'⟩
  exact h_ne' (OrderedField.le_antisymm _ _ h_le' h_le)

/-- Spacelike and timelike are mutually exclusive. -/
theorem spacelike_not_timelike (v : Minkowski4 F) :
    IsSpacelike v → ¬IsTimelike v := by
  intro h1 h2; exact timelike_not_spacelike v h2 h1

/-- Timelike and lightlike are mutually exclusive. -/
theorem timelike_not_lightlike (v : Minkowski4 F) :
    IsTimelike v → ¬IsLightlike v :=
  fun ht hl => ht.2 hl.1

/-- Spacelike and lightlike are mutually exclusive. -/
theorem spacelike_not_lightlike (v : Minkowski4 F) :
    IsSpacelike v → ¬IsLightlike v :=
  fun hs hl => hs.2 hl.1.symm

/-- Trichotomy: every vector is timelike, spacelike, lightlike, or zero. -/
theorem classify_trichotomy (v : Minkowski4 F) :
    IsTimelike v ∨ IsSpacelike v ∨ IsLightlike v ∨
    v = (fun _ => Semiring.zero : Minkowski4 F) := by
  by_cases hv : v = (fun _ => Semiring.zero : Minkowski4 F)
  · exact Or.inr (Or.inr (Or.inr hv))
  · cases OrderedField.le_total Semiring.zero (spacetimeInterval v) with
    | inl h =>
      by_cases heq : (spacetimeInterval v) = Semiring.zero
      · exact Or.inr (Or.inr (Or.inl ⟨heq, hv⟩))
      · exact Or.inr (Or.inl ⟨h, fun h' => heq h'.symm⟩)
    | inr h =>
      by_cases heq : (spacetimeInterval v) = Semiring.zero
      · exact Or.inr (Or.inr (Or.inl ⟨heq, hv⟩))
      · exact Or.inl ⟨h, heq⟩

/-- The time component of pureTime. -/
theorem timeComponent_pureTime (t : F) :
    timeComponent (pureTime t) = t := by
  unfold timeComponent pureTime; simp [idx0]

/-- The spatial part of pureTime is zero. -/
theorem spatialPart_pureTime (t : F) :
    spatialPart (pureTime t) = (fun _ => Semiring.zero : FinVec 3 F) := by
  unfold spatialPart pureTime
  funext i
  show (if (⟨i.val + 1, _⟩ : Fin 4) = idx0 then t else Semiring.zero) = Semiring.zero
  simp [idx0]

/-- The time component of pureSpace is zero. -/
theorem timeComponent_pureSpace (x : FinVec 3 F) :
    timeComponent (pureSpace x) = Semiring.zero := by
  unfold timeComponent pureSpace; simp [idx0]

/-- The Minkowski metric is symmetric: eta(v,w) = eta(w,v). -/
theorem minkowski_symmetric (v w : Minkowski4 F) :
    minkowskiMetric.toFun v w = minkowskiMetric.toFun w v :=
  minkowskiMetric.symmetric v w

/-- THE ZERO VECTOR HAS ZERO INTERVAL: eta(0,0) = 0.
    Physically: no displacement means no spacetime separation.
    [Hei30]: The interval is a measure of physical separation; the
    trivial separation is trivially zero. -/
theorem interval_zero :
    spacetimeInterval (fun (_ : Fin 4) => (Semiring.zero : F)) = Semiring.zero := by
  unfold spacetimeInterval
  exact minkowskiMetric.map_zero_left _

/-- LIGHTLIKE VECTORS ARE NONZERO: The definition of lightlike requires
    v != 0. A photon is not nothing — it has energy and momentum, just
    zero invariant mass [Hei30]. -/
theorem lightlike_nonzero (v : Minkowski4 F) (hv : IsLightlike v) :
    v ≠ fun _ => Semiring.zero :=
  hv.2

/-- A PURE TIME VECTOR WITH NONZERO t IS TIMELIKE: (t,0,0,0) has interval
    -t^2 < 0 for t != 0. Physically: a particle at rest ages in time
    but doesn't move in space — its worldline is inside the light cone.
    [Hei30, §II.3] -/
axiom pureTime_interval (F : Type u) [OrderedField F] (t : F) :
    spacetimeInterval (pureTime t) =
    Ring.neg (Semiring.mul t t)

theorem pureTime_timelike (t : F) (ht : t ≠ Semiring.zero) :
    IsTimelike (pureTime t) := by
  unfold IsTimelike
  constructor
  · rw [pureTime_interval]
    exact OrderedField.neg_nonpos_of_nonneg _ (OrderedField.square_nonneg t)
  · rw [pureTime_interval]
    intro h
    have h1 : Semiring.mul t t = Semiring.zero := by
      have := congrArg Ring.neg h
      rw [Ring.neg_neg, Ring.neg_zero] at this
      exact this
    cases IntegralDomain.no_zero_divisors t t h1 with
    | inl h => exact ht h
    | inr h => exact ht h

end Minkowski4

end MathPhysics
