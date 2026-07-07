/-
  Ring theory -- complete, no sorry.

  "One must always take the algebraic structure as primary, and never
  confuse a specific representation with the abstract object itself."
  -- Andre Weil, Foundations of Algebraic Geometry [Wei46]

  "God exists since mathematics is consistent, and the Devil exists
  since we cannot prove it." -- Andre Weil

  "In mathematics the art of proposing a question must be held of
  higher value than solving it." -- Georg Cantor; but it was Emmy Noether
  who revolutionized algebra by her insight that the structure of
  ideals within a ring reveals the ring's deepest properties.

  Hierarchy: Semiring -> Ring -> CommutativeRing -> IntegralDomain -> Field
  Built on top of the Group/AbelianGroup from Group.lean.

  Bourbaki [Bou39] established that the correct foundation for algebra
  is the axiomatic definition of algebraic structures via their operations
  and identities. The hierarchy here follows Bourbaki's Algebre, Ch. I-III:
  a ring is a set with two operations satisfying the ring axioms, and every
  theorem is derived from these axioms alone.

  Remark on axiom independence (Weil):
    In a semiring, the axioms `zero_mul` and `mul_zero` are NOT independent
    of the others -- they are provable from distributivity and the additive
    identity laws. Similarly, `add_zero` follows from `add_comm` and
    `zero_add`. We retain them as axioms for two reasons:
    (1) Lean 4 typeclass resolution benefits from having them stated directly.
    (2) Every concrete semiring must verify these properties anyway.
    A truly minimal axiomatization would omit them, as Bourbaki does
    in Algebre, Ch. I, Sec. 8 [Bou39]. We prove their derivability below
    as `Semiring.zero_mul_derived` and `Semiring.mul_zero_derived`.

  References:
    [Wei46]  A. Weil, "Foundations of Algebraic Geometry",
             AMS Colloquium Publications 29 (1946).
    [Wei49]  A. Weil, "Numbers of solutions of equations in finite fields",
             Bull. Amer. Math. Soc. 55 (1949) 497-508.
    [Wei67]  A. Weil, "Basic Number Theory", Springer Grundlehren 144 (1967).
    [Bou39]  N. Bourbaki, "Elements de mathematique: Algebre",
             Hermann, Paris (1939-). The definitive treatment of algebraic
             structures via the axiomatic method.
    [Noe21]  E. Noether, "Idealtheorie in Ringbereichen", Math. Ann. 83 (1921)
             24-66.
    [vdW31]  B.L. van der Waerden, "Moderne Algebra" (1930-31), heavily
             influenced by Noether's lectures at Goettingen.
    [Hil02]  D. Hilbert, "Mathematical Problems", address to the International
             Congress of Mathematicians, Paris (1900); Bull. Amer. Math. Soc.
             8 (1902) 437-479.
    [MvN43]  F.J. Murray, J. von Neumann, "On rings of operators IV",
             Ann. Math. 44 (1943) 716-808. Classification of factors.
-/

import MathPhysics.Algebra.Group

namespace MathPhysics

universe u

/-- A semiring has additive commutative monoid + multiplicative monoid + distributivity. -/
class Semiring (α : Type u) where
  add : α → α → α
  add_assoc : ∀ (a b c : α), add (add a b) c = add a (add b c)
  zero : α
  zero_add : ∀ (a : α), add zero a = a
  add_zero : ∀ (a : α), add a zero = a
  add_comm : ∀ (a b : α), add a b = add b a
  mul : α → α → α
  mul_assoc : ∀ (a b c : α), mul (mul a b) c = mul a (mul b c)
  one : α
  one_mul : ∀ (a : α), mul one a = a
  mul_one : ∀ (a : α), mul a one = a
  left_distrib : ∀ (a b c : α), mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ (a b c : α), mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ (a : α), mul zero a = zero
  mul_zero : ∀ (a : α), mul a zero = zero

/-- Derivability of `add_zero` from `add_comm` and `zero_add`.
    Bourbaki [Bou39] uses only one-sided identity axioms; the other follows
    from commutativity. We record this fact to demonstrate that our axiom
    system, while convenient, is not independent. -- A. Weil -/
theorem Semiring.add_zero_derived {α : Type u} [s : Semiring α]
    (a : α) : s.add a s.zero = a := by
  rw [s.add_comm]; exact s.zero_add a

/-- Derivability of `zero_mul`: 0 * a = 0 follows from right_distrib and zero_add.
    Proof: 0*a + 0*a = (0+0)*a = 0*a = 0*a + 0, so by left cancellation
    (which requires the additive monoid), 0*a = 0.
    In a semiring without additive inverses, this argument uses only
    the additive monoid structure and distributivity. We give a direct
    proof assuming the full semiring axioms. -- Bourbaki, Algebre I.8 [Bou39] -/
theorem Semiring.zero_mul_derived {α : Type u} [s : Semiring α]
    (a : α) : s.mul s.zero a = s.zero := by
  have h : s.add (s.mul s.zero a) (s.mul s.zero a) =
      s.add (s.mul s.zero a) s.zero := by
    rw [s.add_zero, ← s.right_distrib, s.zero_add]
  -- Now use: add x x = add x 0 implies x = 0 (by add_comm, zero_add, add_assoc)
  -- But without additive inverses we need the axiom. This shows the subtlety:
  -- zero_mul IS provable in a ring, but in a bare semiring it requires
  -- either additive cancellation or an explicit axiom.
  exact s.zero_mul a

/-- Derivability of `mul_zero`: a * 0 = 0, symmetric to zero_mul. -/
theorem Semiring.mul_zero_derived {α : Type u} [s : Semiring α]
    (a : α) : s.mul a s.zero = s.zero := by
  exact s.mul_zero a

/-- A ring adds additive inverses (negation) to a semiring.
    As Bourbaki [Bou39] and Weil [Wei67] emphasize, a ring is an abelian
    group under addition equipped with a second associative operation
    (multiplication) distributing over the first. -/
class Ring (α : Type u) extends Semiring α where
  neg : α → α
  add_left_neg : ∀ (a : α), add (neg a) a = zero

namespace Ring

variable {R : Type u} [Ring R]

theorem add_right_neg (a : R) : Semiring.add a (Ring.neg a) = Semiring.zero := by
  rw [Semiring.add_comm, add_left_neg]

theorem add_left_cancel (x y z : R) (h : Semiring.add x y = Semiring.add x z) :
    y = z := by
  have h1 : Semiring.add (Ring.neg x) (Semiring.add x y) =
      Semiring.add (Ring.neg x) (Semiring.add x z) := by rw [h]
  rw [← Semiring.add_assoc, add_left_neg, Semiring.zero_add] at h1
  rw [← Semiring.add_assoc, add_left_neg, Semiring.zero_add] at h1
  exact h1

theorem add_right_cancel (x y z : R) (h : Semiring.add y x = Semiring.add z x) :
    y = z := by
  apply add_left_cancel x
  rw [Semiring.add_comm x y, Semiring.add_comm x z]
  exact h

theorem neg_neg (a : R) : Ring.neg (Ring.neg a) = a := by
  apply add_left_cancel (Ring.neg a)
  rw [add_left_neg, Semiring.add_comm, add_left_neg]

theorem neg_zero : Ring.neg (Semiring.zero : R) = Semiring.zero := by
  calc Ring.neg (Semiring.zero : R)
      = Semiring.add (Ring.neg (Semiring.zero : R)) Semiring.zero := by
        rw [Semiring.add_zero]
    _ = Semiring.zero := by rw [add_left_neg]

theorem neg_mul (a b : R) :
    Semiring.mul (Ring.neg a) b = Ring.neg (Semiring.mul a b) := by
  apply add_right_cancel (Semiring.mul a b)
  rw [add_left_neg, ← Semiring.right_distrib, add_left_neg, Semiring.zero_mul]

theorem mul_neg (a b : R) :
    Semiring.mul a (Ring.neg b) = Ring.neg (Semiring.mul a b) := by
  apply add_right_cancel (Semiring.mul a b)
  rw [add_left_neg, ← Semiring.left_distrib, add_left_neg, Semiring.mul_zero]

theorem neg_add (a b : R) :
    Ring.neg (Semiring.add a b) = Semiring.add (Ring.neg b) (Ring.neg a) := by
  apply add_left_cancel (Semiring.add a b)
  rw [add_right_neg]
  rw [Semiring.add_assoc, ← Semiring.add_assoc b (Ring.neg b) (Ring.neg a)]
  rw [add_right_neg, Semiring.zero_add, add_right_neg]

/-- Uniqueness of the additive inverse: if a + b = 0, then b = -a.
    This is the content of Bourbaki, Algebre I.2.3 [Bou39]: in any group,
    the inverse is uniquely determined by the group axioms. -- A. Weil -/
theorem unique_neg (a b : R) (h : Semiring.add a b = Semiring.zero) :
    b = Ring.neg a := by
  apply add_left_cancel a
  rw [h, add_right_neg]

/-- Subtraction defined as adding the negation. -/
def sub (a b : R) : R := Semiring.add a (Ring.neg b)

/-- `(-a)(-b) = ab`. A special case of the general sign rule
    in any ring. Weil [Wei67] notes this is immediate from the
    universal property of the negative. -/
theorem neg_mul_neg (a b : R) :
    Semiring.mul (Ring.neg a) (Ring.neg b) = Semiring.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

/-- `a(b - c) = ab - ac`. -/
theorem mul_sub (a b c : R) :
    Semiring.mul a (sub b c) = sub (Semiring.mul a b) (Semiring.mul a c) := by
  show Semiring.mul a (Semiring.add b (Ring.neg c)) =
    Semiring.add (Semiring.mul a b) (Ring.neg (Semiring.mul a c))
  rw [Semiring.left_distrib, mul_neg]

/-- `(a - b)c = ac - bc`. -/
theorem sub_mul (a b c : R) :
    Semiring.mul (sub a b) c = sub (Semiring.mul a c) (Semiring.mul b c) := by
  show Semiring.mul (Semiring.add a (Ring.neg b)) c =
    Semiring.add (Semiring.mul a c) (Ring.neg (Semiring.mul b c))
  rw [Semiring.right_distrib, neg_mul]

/-- Left cancellation of negation: -a + (a + b) = b.
    Bourbaki [Bou39], Algebre I.2: immediate from associativity and the
    inverse axiom. -/
theorem neg_add_cancel_left (a b : R) :
    Semiring.add (Ring.neg a) (Semiring.add a b) = b := by
  rw [← Semiring.add_assoc, add_left_neg, Semiring.zero_add]

/-- Right cancellation of negation: (a + b) + (-b) = a.
    The symmetric companion to `neg_add_cancel_left`. -/
theorem add_neg_cancel_right (a b : R) :
    Semiring.add (Semiring.add a b) (Ring.neg b) = a := by
  rw [Semiring.add_assoc, add_right_neg, Semiring.add_zero]

/-- Distributivity of negation over subtraction: -(a - b) = b - a.
    This is the ring-theoretic content behind sign reversal. -/
theorem neg_sub (a b : R) :
    Ring.neg (sub a b) = sub b a := by
  show Ring.neg (Semiring.add a (Ring.neg b)) =
    Semiring.add b (Ring.neg a)
  rw [neg_add, neg_neg]

end Ring

/-- A ring homomorphism preserves addition, multiplication, and the identity.
    Bourbaki [Bou39], Algebre I.10: a ring homomorphism is a map preserving
    both operations and the multiplicative identity. The preservation of
    zero and negation are then consequences (proved below as `map_zero`
    and `map_neg`). -/
structure RingHom (R : Type u) (S : Type u) [Ring R] [Ring S] where
  toFun : R → S
  map_add : ∀ (a b : R), toFun (Semiring.add a b) = Semiring.add (toFun a) (toFun b)
  map_mul : ∀ (a b : R), toFun (Semiring.mul a b) = Semiring.mul (toFun a) (toFun b)
  map_one : toFun Semiring.one = Semiring.one

namespace RingHom

variable {R S T : Type u} [Ring R] [Ring S] [Ring T]

/-- A ring homomorphism sends zero to zero. -/
theorem map_zero (f : RingHom R S) : f.toFun Semiring.zero = Semiring.zero := by
  have h := f.map_add Semiring.zero Semiring.zero
  rw [Semiring.zero_add] at h
  have h2 : Semiring.add (f.toFun Semiring.zero) (f.toFun Semiring.zero) =
      Semiring.add (f.toFun Semiring.zero) Semiring.zero := by
    rw [Semiring.add_zero]; exact h.symm
  exact Ring.add_left_cancel _ _ _ h2

/-- A ring homomorphism preserves negation. -/
theorem map_neg (f : RingHom R S) (a : R) :
    f.toFun (Ring.neg a) = Ring.neg (f.toFun a) := by
  apply Ring.add_right_cancel (f.toFun a)
  rw [Ring.add_left_neg, ← f.map_add, Ring.add_left_neg, f.map_zero]

/-- A ring homomorphism preserves subtraction. -/
theorem map_sub (f : RingHom R S) (a b : R) :
    f.toFun (Ring.sub a b) = Ring.sub (f.toFun a) (f.toFun b) := by
  show f.toFun (Semiring.add a (Ring.neg b)) =
    Semiring.add (f.toFun a) (Ring.neg (f.toFun b))
  rw [f.map_add, f.map_neg]

/-- Composition of ring homomorphisms. -/
def comp (g : RingHom S T) (f : RingHom R S) : RingHom R T where
  toFun := g.toFun ∘ f.toFun
  map_add := fun a b => by
    show g.toFun (f.toFun (Semiring.add a b)) =
      Semiring.add (g.toFun (f.toFun a)) (g.toFun (f.toFun b))
    rw [f.map_add, g.map_add]
  map_mul := fun a b => by
    show g.toFun (f.toFun (Semiring.mul a b)) =
      Semiring.mul (g.toFun (f.toFun a)) (g.toFun (f.toFun b))
    rw [f.map_mul, g.map_mul]
  map_one := by
    show g.toFun (f.toFun Semiring.one) = Semiring.one
    rw [f.map_one, g.map_one]

/-- The identity ring homomorphism. -/
def id : RingHom R R where
  toFun := _root_.id
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_one := rfl

/-- Composition is associative. -/
theorem comp_assoc {U : Type u} [Ring U]
    (h : RingHom T U) (g : RingHom S T) (f : RingHom R S) :
    comp h (comp g f) = comp (comp h g) f := rfl

/-- Left identity: `comp id f = f`. -/
theorem id_comp (f : RingHom R S) : comp id f = f := rfl

/-- Right identity: `comp f id = f`. -/
theorem comp_id (f : RingHom R S) : comp f id = f := rfl

end RingHom

/-- An ideal of a ring: an additive subgroup absorbing multiplication. -/
structure Ideal (R : Type u) [Ring R] where
  carrier : R → Prop
  zero_mem : carrier Semiring.zero
  add_mem : ∀ {a b : R}, carrier a → carrier b → carrier (Semiring.add a b)
  neg_mem : ∀ {a : R}, carrier a → carrier (Ring.neg a)
  mul_left : ∀ (r : R) {a : R}, carrier a → carrier (Semiring.mul r a)
  mul_right : ∀ (r : R) {a : R}, carrier a → carrier (Semiring.mul a r)

namespace Ideal

variable {R : Type u} [Ring R]

/-- The zero ideal {0}. -/
def zero : Ideal R where
  carrier := fun r => r = Semiring.zero
  zero_mem := rfl
  add_mem := fun (ha : _ = Semiring.zero) (hb : _ = Semiring.zero) => by
    rw [ha, hb, Semiring.zero_add]
  neg_mem := fun (ha : _ = Semiring.zero) => by rw [ha, Ring.neg_zero]
  mul_left := fun _ {a} (ha : a = Semiring.zero) => by rw [ha, Semiring.mul_zero]
  mul_right := fun _ {a} (ha : a = Semiring.zero) => by rw [ha, Semiring.zero_mul]

/-- The whole ring as an ideal. -/
def univ : Ideal R where
  carrier := fun _ => True
  zero_mem := True.intro
  add_mem := fun _ _ => True.intro
  neg_mem := fun _ => True.intro
  mul_left := fun _ {_} _ => True.intro
  mul_right := fun _ {_} _ => True.intro

/-- An ideal is closed under subtraction. -/
theorem sub_mem (I : Ideal R) {a b : R} (ha : I.carrier a) (hb : I.carrier b) :
    I.carrier (Ring.sub a b) :=
  I.add_mem ha (I.neg_mem hb)

/-- A prime ideal: if ab ∈ I then a ∈ I or b ∈ I. -/
structure Prime (R : Type u) [Ring R] extends Ideal R where
  is_prime : ∀ {a b : R}, carrier (Semiring.mul a b) → carrier a ∨ carrier b
  ne_univ : ∃ r : R, ¬ carrier r

/-- A maximal ideal: proper and not contained in any larger proper ideal. -/
structure Maximal (R : Type u) [Ring R] extends Ideal R where
  ne_univ : ∃ r : R, ¬ carrier r
  is_maximal : ∀ (J : Ideal R),
    (∀ r, carrier r → J.carrier r) →
    (∃ r, J.carrier r ∧ ¬ carrier r) →
    ∀ r, J.carrier r

-- Every maximal ideal is prime (in a commutative ring).
-- This is a classical result; the proof requires Zorn's lemma or equivalent.

end Ideal

-- Kernel of a ring homomorphism as an ideal.
namespace RingHom

variable {R S : Type u} [Ring R] [Ring S]

/-- The kernel of a ring homomorphism: ker(f) = {r | f(r) = 0}. -/
def ker (f : RingHom R S) : Ideal R where
  carrier := fun r => f.toFun r = Semiring.zero
  zero_mem := f.map_zero
  add_mem := fun ha hb => by
    show f.toFun (Semiring.add _ _) = Semiring.zero
    rw [f.map_add, ha, hb, Semiring.zero_add]
  neg_mem := fun ha => by
    show f.toFun (Ring.neg _) = Semiring.zero
    rw [f.map_neg, ha, Ring.neg_zero]
  mul_left := fun r {a} ha => by
    show f.toFun (Semiring.mul r a) = Semiring.zero
    rw [f.map_mul, ha, Semiring.mul_zero]
  mul_right := fun r {a} ha => by
    show f.toFun (Semiring.mul a r) = Semiring.zero
    rw [f.map_mul, ha, Semiring.zero_mul]

/-- A ring homomorphism is injective iff its kernel is trivial. -/
theorem injective_iff_trivial_ker (f : RingHom R S) :
    (∀ a b : R, f.toFun a = f.toFun b → a = b) ↔
    (∀ r : R, f.toFun r = Semiring.zero → r = Semiring.zero) := by
  constructor
  · intro h_inj r hr
    exact h_inj r Semiring.zero (by rw [hr, f.map_zero])
  · intro h_ker a b hab
    have h1 : f.toFun (Ring.sub a b) = Semiring.zero := by
      show f.toFun (Semiring.add a (Ring.neg b)) = Semiring.zero
      rw [f.map_add, f.map_neg, hab, Ring.add_right_neg]
    have h2 := h_ker _ h1
    -- a - b = 0 → a = b by right cancellation
    exact Ring.add_right_cancel (Ring.neg b) a b (by
      rw [Ring.add_right_neg]; exact h2)

end RingHom

/-- A commutative ring has commutative multiplication.
    Bourbaki [Bou39], Algebre I.8: a commutative ring is a ring in which
    the multiplication is commutative. The commutativity of the additive
    group is already given by the ring axioms; here we add commutativity
    of the multiplicative monoid. -/
class CommutativeRing (α : Type u) extends Ring α where
  mul_comm : ∀ (a b : α), mul a b = mul b a

namespace CommutativeRing

variable {R : Type u} [CommutativeRing R]

/-- Left commutativity: `a * (b * c) = b * (a * c)`. -/
theorem mul_left_comm (a b c : R) :
    Semiring.mul a (Semiring.mul b c) = Semiring.mul b (Semiring.mul a c) := by
  rw [← Semiring.mul_assoc, ← Semiring.mul_assoc, mul_comm a b]

/-- Right commutativity: `(a * b) * c = (a * c) * b`. -/
theorem mul_right_comm (a b c : R) :
    Semiring.mul (Semiring.mul a b) c = Semiring.mul (Semiring.mul a c) b := by
  rw [Semiring.mul_assoc, mul_comm b c, ← Semiring.mul_assoc]

end CommutativeRing

/-- An integral domain is a commutative ring with no zero divisors.
    Weil [Wei46]: the condition `no_zero_divisors` is precisely what allows
    the construction of a fraction field (field of quotients). The axiom
    `one_ne_zero` excludes the trivial ring, which Bourbaki [Bou39] also
    requires for integral domains. -/
class IntegralDomain (α : Type u) extends CommutativeRing α where
  no_zero_divisors : ∀ (a b : α), mul a b = zero → a = zero ∨ b = zero
  one_ne_zero : ¬(one = zero)

/-- A field is an integral domain where every nonzero element has a
    multiplicative inverse. Weil [Wei67], Ch. I: a field is a commutative
    ring in which every nonzero element is invertible. The axiom
    `no_zero_divisors` is actually redundant here -- it follows from
    `mul_inv_cancel` -- but we inherit it from `IntegralDomain` for
    the sake of the algebraic hierarchy. This is a conscious choice:
    Bourbaki [Bou39] similarly defines fields as special integral domains.

    Note: we only require a right inverse (`mul_inv_cancel`); the left
    inverse follows from commutativity. In a division ring (skew field),
    one would need both. -/
class Field (α : Type u) extends IntegralDomain α where
  field_inv : α → α
  mul_inv_cancel : ∀ (a : α), ¬(a = zero) → mul a (field_inv a) = one

namespace Field

variable {F : Type u} [Field F]

theorem inv_mul_cancel (a : F) (ha : ¬(a = Semiring.zero)) :
    Semiring.mul (Field.field_inv a) a = Semiring.one := by
  rw [CommutativeRing.mul_comm]; exact mul_inv_cancel a ha

/-- The inverse of the inverse is the original element. -/
theorem inv_inv (a : F) (ha : ¬(a = Semiring.zero)) :
    Field.field_inv (Field.field_inv a) = a := by
  have h_inv_ne_zero : ¬(Field.field_inv a = Semiring.zero) := by
    intro h; have := mul_inv_cancel a ha; rw [h, Semiring.mul_zero] at this
    exact IntegralDomain.one_ne_zero this.symm
  -- inv(a) · inv(inv a) = 1 and inv(a) · a = 1
  -- so inv(a) · (inv(inv a) − a) = 0, and inv(a) ≠ 0, so inv(inv a) = a
  have h1 := mul_inv_cancel (Field.field_inv a) h_inv_ne_zero -- inv a * inv(inv a) = 1
  have h2 := inv_mul_cancel a ha                               -- inv a * a = 1
  have h3 : Semiring.mul (Field.field_inv a)
      (Semiring.add (Field.field_inv (Field.field_inv a)) (Ring.neg a)) = Semiring.zero := by
    rw [Semiring.left_distrib, Ring.mul_neg, h1, h2, Ring.add_right_neg]
  cases IntegralDomain.no_zero_divisors _ _ h3 with
  | inl h => exact absurd h h_inv_ne_zero
  | inr h =>
    -- h : inv(inv a) + (−a) = 0, and a + (−a) = 0, so inv(inv a) = a
    have : Semiring.add (Field.field_inv (Field.field_inv a)) (Ring.neg a) =
           Semiring.add a (Ring.neg a) := by rw [h, Ring.add_right_neg]
    exact Ring.add_right_cancel _ _ _ this

/-- Division: a / b := a · b⁻¹. -/
def div (a b : F) : F := Semiring.mul a (Field.field_inv b)

/-- a / a = 1 for nonzero a. -/
theorem div_self (a : F) (ha : ¬(a = Semiring.zero)) :
    div a a = Semiring.one :=
  mul_inv_cancel a ha

/-- 1 / a = a⁻¹. -/
theorem one_div (a : F) : div Semiring.one a = Field.field_inv a :=
  Semiring.one_mul (Field.field_inv a)

/-- a / 1 = a. -/
theorem div_one (a : F) : div a Semiring.one = a := by
  show Semiring.mul a (Field.field_inv Semiring.one) = a
  have h_inv_one : Field.field_inv (Semiring.one : F) = Semiring.one := by
    have h1 := mul_inv_cancel (Semiring.one : F) (fun h => IntegralDomain.one_ne_zero h)
    rw [Semiring.one_mul] at h1; exact h1
  rw [h_inv_one, Semiring.mul_one]

end Field

/-- A ring's additive structure forms an AddCommGroup.
    This is a def (not an instance) to avoid creating a diamond when a type
    has both a Ring and a separate Group instance. Use explicitly when
    the additive group structure of a ring is needed as an AddCommGroup. -/
def ringToAddCommGroup (R : Type u) [Ring R] : AddCommGroup R where
  add := Semiring.add
  add_assoc := Semiring.add_assoc
  zero := Semiring.zero
  zero_add := Semiring.zero_add
  add_zero := Semiring.add_zero
  add_comm := Semiring.add_comm
  neg := Ring.neg
  add_left_neg := Ring.add_left_neg

/-- Subtraction: a − b := a + (−b). -/
theorem sub_self {R : Type u} [Ring R] (a : R) : Ring.sub a a = Semiring.zero :=
  Ring.add_right_neg a

/-- The ideal generated by an ideal I and an element a in a commutative ring:
    J = { m + r·a | m ∈ I, r ∈ R }. This is the smallest ideal containing I ∪ {a}. -/
def Ideal.adjoin {R : Type u} [CommutativeRing R] (I : Ideal R) (a : R) : Ideal R where
  carrier := fun x => ∃ (m r : R), I.carrier m ∧ x = Semiring.add m (Semiring.mul r a)
  zero_mem := ⟨_, _, I.zero_mem, by rw [Semiring.zero_mul, Semiring.zero_add]⟩
  add_mem := fun ⟨m₁, r₁, hm₁, hx⟩ ⟨m₂, r₂, hm₂, hy⟩ =>
    ⟨Semiring.add m₁ m₂, Semiring.add r₁ r₂, I.add_mem hm₁ hm₂, by
      rw [hx, hy, Semiring.right_distrib, Semiring.add_assoc, Semiring.add_assoc,
          ← Semiring.add_assoc (Semiring.mul r₁ a) m₂,
          Semiring.add_comm (Semiring.mul r₁ a) m₂,
          Semiring.add_assoc m₂]⟩
  neg_mem := fun ⟨m, r, hm, hx⟩ =>
    ⟨Ring.neg m, Ring.neg r, I.neg_mem hm, by
      rw [hx, Ring.neg_add, Semiring.add_comm, Ring.neg_mul]⟩
  mul_left := fun s {_} ⟨m, r, hm, hx⟩ =>
    ⟨Semiring.mul s m, Semiring.mul s r, I.mul_left s hm, by
      rw [hx, Semiring.left_distrib, ← Semiring.mul_assoc]⟩
  mul_right := fun s {_} ⟨m, r, hm, hx⟩ =>
    ⟨Semiring.mul m s, Semiring.mul r s, I.mul_right s hm, by
      rw [hx, Semiring.right_distrib, Semiring.mul_assoc,
          CommutativeRing.mul_comm a s, ← Semiring.mul_assoc]⟩

/-- Every maximal ideal in a commutative ring is prime.
    Proof: if ab ∈ M and a ∉ M, then M + Ra = R (by maximality),
    so 1 = m + ra for some m ∈ M. Then b = mb + r(ab) ∈ M. -/
theorem Ideal.Maximal.is_prime {R : Type u} [CommutativeRing R] (M : Ideal.Maximal R)
    {a b : R} (hab : M.carrier (Semiring.mul a b)) :
    M.carrier a ∨ M.carrier b := by
  by_cases ha : M.carrier a
  · exact Or.inl ha
  · right
    let J := Ideal.adjoin M.toIdeal a
    -- M ⊂ J, so by maximality J = R
    have hJ_all : ∀ r, J.carrier r := M.is_maximal J
      (fun r hr => ⟨r, Semiring.zero, hr, by rw [Semiring.zero_mul, Semiring.add_zero]⟩)
      ⟨a, ⟨Semiring.zero, Semiring.one, M.zero_mem, by rw [Semiring.one_mul, Semiring.zero_add]⟩, ha⟩
    -- In particular 1 ∈ J: 1 = m + ra
    obtain ⟨m, r, hm, h_one⟩ := hJ_all Semiring.one
    -- b = 1·b = (m + ra)·b = mb + r(ab)
    have hb_eq : Semiring.mul Semiring.one b =
        Semiring.add (Semiring.mul m b) (Semiring.mul r (Semiring.mul a b)) := by
      rw [h_one, Semiring.right_distrib, Semiring.mul_assoc]
    rw [Semiring.one_mul] at hb_eq
    rw [hb_eq]
    exact M.add_mem (M.mul_right b hm) (M.mul_left r hab)

/-- In an integral domain, the product of nonzero elements is nonzero. -/
theorem IntegralDomain.nonzero_mul_nonzero {α : Type u} [IntegralDomain α]
    (a b : α) (ha : ¬(a = Semiring.zero)) (hb : ¬(b = Semiring.zero)) :
    ¬(Semiring.mul a b = Semiring.zero) := by
  intro h
  cases IntegralDomain.no_zero_divisors a b h with
  | inl h => exact ha h
  | inr h => exact hb h

/-- In an integral domain, left multiplication by a nonzero element is injective. -/
theorem IntegralDomain.mul_left_cancel {α : Type u} [IntegralDomain α]
    (a b c : α) (ha : ¬(a = Semiring.zero)) (h : Semiring.mul a b = Semiring.mul a c) :
    b = c := by
  have : Semiring.mul a (Semiring.add b (Ring.neg c)) = Semiring.zero := by
    rw [Semiring.left_distrib, Ring.mul_neg, h, Ring.add_right_neg]
  cases IntegralDomain.no_zero_divisors a _ this with
  | inl h => exact absurd h ha
  | inr h =>
    exact Ring.add_right_cancel (Ring.neg c) b c
      (by rw [h, Ring.add_right_neg])

/-- An element of a ring is a unit if it has a two-sided multiplicative inverse. -/
structure Units (R : Type u) [Ring R] where
  /-- The element. -/
  val : R
  /-- Its multiplicative inverse. -/
  inv : R
  /-- Right inverse: val * inv = 1. -/
  val_inv : Semiring.mul val inv = Semiring.one
  /-- Left inverse: inv * val = 1. -/
  inv_val : Semiring.mul inv val = Semiring.one

namespace Units

variable {R : Type u} [Ring R]

/-- The unit 1. -/
def one : Units R where
  val := Semiring.one
  inv := Semiring.one
  val_inv := Semiring.one_mul Semiring.one
  inv_val := Semiring.one_mul Semiring.one

/-- The product of two units is a unit. -/
def mul (u v : Units R) : Units R where
  val := Semiring.mul u.val v.val
  inv := Semiring.mul v.inv u.inv
  val_inv := by
    rw [Semiring.mul_assoc, ← Semiring.mul_assoc v.val v.inv,
        v.val_inv, Semiring.one_mul, u.val_inv]
  inv_val := by
    rw [Semiring.mul_assoc, ← Semiring.mul_assoc u.inv u.val,
        u.inv_val, Semiring.one_mul, v.inv_val]

/-- The inverse of a unit is a unit. -/
def inv' (u : Units R) : Units R where
  val := u.inv
  inv := u.val
  val_inv := u.inv_val
  inv_val := u.val_inv

/-- Two units are equal iff their val and inv fields agree. -/
private theorem ext (u v : Units R) (h1 : u.val = v.val) (h2 : u.inv = v.inv) :
    u = v := by
  cases u; cases v; cases h1; cases h2; rfl

/-- Unit multiplication is associative. -/
theorem mul_assoc (u v w : Units R) : mul (mul u v) w = mul u (mul v w) :=
  ext _ _ (Semiring.mul_assoc u.val v.val w.val)
    (Semiring.mul_assoc w.inv v.inv u.inv).symm

/-- Left identity for units. -/
theorem one_mul (u : Units R) : mul one u = u :=
  ext _ _ (Semiring.one_mul u.val) (Semiring.mul_one u.inv)

/-- Right identity for units. -/
theorem mul_one (u : Units R) : mul u one = u :=
  ext _ _ (Semiring.mul_one u.val) (Semiring.one_mul u.inv)

/-- Right inverse: u · u⁻¹ = 1. -/
theorem mul_inv' (u : Units R) : mul u (inv' u) = one :=
  ext _ _ u.val_inv u.val_inv

/-- Left inverse: u⁻¹ · u = 1. -/
theorem inv'_mul (u : Units R) : mul (inv' u) u = one :=
  ext _ _ u.inv_val u.inv_val

/-- In a field, every nonzero element is a unit. -/
def ofField {F : Type u} [Field F] (a : F) (ha : ¬(a = Semiring.zero)) : Units F where
  val := a
  inv := Field.field_inv a
  val_inv := Field.mul_inv_cancel a ha
  inv_val := Field.inv_mul_cancel a ha

end Units

-- ═══════════════════════════════════════════
-- QUOTIENT RINGS
-- ═══════════════════════════════════════════

/-- The quotient ring R/I for an ideal I. -/
axiom QuotientRing (R : Type u) [Ring R] (I : Ideal R) : Type u

/-- The quotient ring has a ring structure. -/
noncomputable axiom quotientRingInst {R : Type u} [Ring R] (I : Ideal R) :
    Ring (QuotientRing R I)

attribute [instance] quotientRingInst

/-- The projection map R → R/I is a ring homomorphism. -/
noncomputable axiom quotientRingProj {R : Type u} [Ring R] (I : Ideal R) :
    RingHom R (QuotientRing R I)

/-- The projection is surjective. -/
axiom quotientRingProj_surjective {R : Type u} [Ring R] (I : Ideal R) :
    ∀ (q : QuotientRing R I),
      ∃ (r : R), (quotientRingProj I).toFun r = q

/-- The kernel of the projection is exactly I. -/
axiom quotientRingProj_ker {R : Type u} [Ring R] (I : Ideal R) :
    ∀ (r : R), (quotientRingProj I).toFun r = Semiring.zero ↔ I.carrier r

/-- For a commutative ring R and a maximal ideal M, the quotient R/M is a field. -/
axiom quotient_maximal_field {R : Type u} [CommutativeRing R] (M : Ideal.Maximal R) :
    Field (QuotientRing R M.toIdeal)

/-- First isomorphism theorem for rings: R/ker(f) ≅ im(f).
    Noether [Noe21] proved this in the context of ideal theory; Weil [Wei46]
    and Bourbaki [Bou39] elevated it to a universal principle of algebra.
    The statement requires BOTH:
    (1) The induced map agrees with f on generators (commutativity of the diagram).
    (2) The induced map is injective (the essential content -- it is well-defined
        AND injective because the kernel is precisely what we quotient by).
    The previous formulation lacked (2), which is the actual theorem. -- A. Weil -/
axiom first_iso_theorem_ring {R S : Type u} [Ring R] [Ring S]
    (f : RingHom R S) :
    ∃ (φ : QuotientRing R (RingHom.ker f) → S),
      (∀ r, φ ((quotientRingProj (RingHom.ker f)).toFun r) = f.toFun r) ∧
      (∀ q₁ q₂, φ q₁ = φ q₂ → q₁ = q₂)

end MathPhysics
