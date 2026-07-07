/-
  Ordered fields.

  An ordered field is a field with a compatible total order.
  Provides the order-theoretic infrastructure needed for Minkowski metrics,
  causal classification, and positivity arguments in relativity.
-/

import MathPhysics.Algebra.Ring

namespace MathPhysics

universe u

/-- An ordered field: a field with a compatible total order. -/
class OrderedField (F : Type u) extends Field F where
  le : F → F → Prop
  le_refl : ∀ (a : F), le a a
  le_trans : ∀ (a b c : F), le a b → le b c → le a c
  le_antisymm : ∀ (a b : F), le a b → le b a → a = b
  le_total : ∀ (a b : F), le a b ∨ le b a
  add_le_add_left : ∀ (a b c : F), le a b →
    le (add c a) (add c b)
  mul_nonneg : ∀ (a b : F), le zero a → le zero b →
    le zero (mul a b)

namespace OrderedField

variable {F : Type u} [OrderedField F]

/-- Strict inequality. -/
def lt (a b : F) : Prop := le a b ∧ ¬(a = b)

theorem add_le_add_right (a b c : F) (h : le a b) :
    le (Semiring.add a c) (Semiring.add b c) := by
  rw [Semiring.add_comm a c, Semiring.add_comm b c]
  exact add_le_add_left a b c h

/-- 0 ≤ a or a ≤ 0. -/
theorem nonneg_or_nonpos (a : F) :
    le Semiring.zero a ∨ le a Semiring.zero :=
  le_total Semiring.zero a

/-- a ≤ 0 implies 0 ≤ -a. -/
theorem neg_nonneg_of_nonpos (a : F) (h : le a Semiring.zero) :
    le Semiring.zero (Ring.neg a) := by
  have h1 := add_le_add_right a Semiring.zero (Ring.neg a) h
  rw [Ring.add_right_neg, Semiring.zero_add] at h1
  exact h1

/-- 0 ≤ a implies -a ≤ 0. -/
theorem neg_nonpos_of_nonneg (a : F) (h : le Semiring.zero a) :
    le (Ring.neg a) Semiring.zero := by
  have h1 := add_le_add_right Semiring.zero a (Ring.neg a) h
  rw [Ring.add_right_neg, Semiring.zero_add] at h1
  exact h1

/-- If a ≤ b, then -b ≤ -a. -/
theorem neg_le_neg (a b : F) (h : le a b) :
    le (Ring.neg b) (Ring.neg a) := by
  have h1 := add_le_add_right a b (Ring.neg b) h
  rw [Ring.add_right_neg] at h1
  -- h1 : le (a + (-b)) 0
  have h2 := add_le_add_right (Semiring.add a (Ring.neg b)) Semiring.zero (Ring.neg a) h1
  rw [Semiring.add_assoc, Semiring.add_comm (Ring.neg b) (Ring.neg a),
      ← Semiring.add_assoc, Ring.add_right_neg, Semiring.zero_add,
      Semiring.zero_add] at h2
  exact h2

/-- a² ≥ 0 for any element a. -/
theorem square_nonneg (a : F) : le Semiring.zero (Semiring.mul a a) := by
  cases nonneg_or_nonpos a with
  | inl h => exact mul_nonneg a a h h
  | inr h =>
    rw [← Ring.neg_mul_neg a a]
    exact mul_nonneg (Ring.neg a) (Ring.neg a)
      (neg_nonneg_of_nonpos a h) (neg_nonneg_of_nonpos a h)

/-- 0 ≤ 1. -/
theorem zero_le_one : le (Semiring.zero : F) (Semiring.one : F) := by
  have := square_nonneg (Semiring.one : F)
  rw [Semiring.one_mul] at this
  exact this

/-- 0 < 1 in an ordered field. -/
theorem one_pos : lt Semiring.zero (Semiring.one : F) :=
  ⟨zero_le_one, fun h => IntegralDomain.one_ne_zero h.symm⟩

/-- The inverse of a positive element is nonneg. -/
theorem inv_pos (a : F) (ha_ne : ¬(a = Semiring.zero)) (ha : le Semiring.zero a) :
    le Semiring.zero (Field.field_inv a) := by
  cases nonneg_or_nonpos (Field.field_inv a) with
  | inl h => exact h
  | inr h =>
    have h1 := neg_nonneg_of_nonpos _ h
    have h2 := mul_nonneg a (Ring.neg (Field.field_inv a)) ha h1
    rw [Ring.mul_neg, Field.mul_inv_cancel a ha_ne] at h2
    -- h2 : le 0 (-1)
    have h3 := neg_le_neg _ _ h2
    rw [Ring.neg_neg, Ring.neg_zero] at h3
    -- h3 : le 1 0
    exact absurd (le_antisymm _ _ h3 zero_le_one) IntegralDomain.one_ne_zero

/-- 0 ≤ a → 0 ≤ b → 0 ≤ a + b. -/
theorem add_nonneg (a b : F) (ha : le Semiring.zero a) (hb : le Semiring.zero b) :
    le Semiring.zero (Semiring.add a b) := by
  have h := add_le_add_right Semiring.zero a b ha
  rw [Semiring.zero_add] at h
  exact le_trans _ _ _ hb h

/-- 0 < a → 0 < b → 0 < a * b. -/
theorem mul_pos (a b : F) (ha : lt Semiring.zero a) (hb : lt Semiring.zero b) :
    lt Semiring.zero (Semiring.mul a b) := by
  constructor
  · exact mul_nonneg a b ha.1 hb.1
  · intro h
    cases IntegralDomain.no_zero_divisors a b h.symm with
    | inl h => exact ha.2 h.symm
    | inr h => exact hb.2 h.symm

/-- a ≠ 0 → 0 < a * a. -/
theorem sq_pos (a : F) (ha : ¬(a = Semiring.zero)) :
    lt Semiring.zero (Semiring.mul a a) :=
  ⟨square_nonneg a, fun h => by
    cases IntegralDomain.no_zero_divisors a a h.symm with
    | inl h => exact ha h
    | inr h => exact ha h⟩

/-- lt is irreflexive. -/
theorem lt_irrefl (a : F) : ¬lt a a :=
  fun ⟨_, h⟩ => h rfl

/-- lt is transitive. -/
theorem lt_trans (a b c : F) (hab : lt a b) (hbc : lt b c) : lt a c :=
  ⟨le_trans a b c hab.1 hbc.1,
   fun h => by rw [h] at hab; exact hbc.2 (le_antisymm _ _ hbc.1 hab.1)⟩

/-- 1 ≤ a → 0 < a. -/
theorem pos_of_one_le (a : F) (h : le Semiring.one a) : lt Semiring.zero a :=
  ⟨le_trans _ _ _ zero_le_one h,
   fun h0 => by
    have h' : le Semiring.one (Semiring.zero : F) := by
      have := h; rw [← h0] at this; exact this
    exact IntegralDomain.one_ne_zero (le_antisymm _ _ h' zero_le_one)⟩

end OrderedField

end MathPhysics
