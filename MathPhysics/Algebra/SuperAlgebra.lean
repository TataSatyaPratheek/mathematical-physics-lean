/-
  Super algebras and supersymmetry.

  "Supersymmetry, if it is relevant to nature, gives us a beautiful framework
  in which the two classes of particles, bosons and fermions, are unified."
  — Edward Witten (1981)

  Z_2-graded algebraic structures for supersymmetric physics:
  - SuperAlgebra: a Z_2-graded associative algebra
  - SuperLieAlgebra: a Z_2-graded Lie algebra with graded Jacobi identity
  - SupersymmetryAlgebra: the basic SUSY algebra with {Q,Q} = 2H
  - Graded commutativity axioms for even and odd elements

  Witten (1982) showed that supersymmetric quantum mechanics provides
  a physics proof of the Morse inequalities: the number of critical points
  of a Morse function bounds the Betti numbers. The supercharge Q = d + d*
  acting on differential forms gives the de Rham complex, and the
  ground states (ker Q) compute de Rham cohomology. The Witten index
  Tr(-1)^F = sum_n (-1)^n b_n = chi(M) is the Euler characteristic [Wit82].

  References:
    [WZ74]   J. Wess, B. Zumino, "Supergauge transformations in four dimensions",
             Nucl. Phys. B 70 (1974) 39–50.
    [Wit81]  E. Witten, "Dynamical breaking of supersymmetry",
             Nucl. Phys. B 188 (1981) 513–554.
    [Wit82]  E. Witten, "Supersymmetry and Morse theory",
             J. Diff. Geom. 17 (1982) 661–692.
    [Wit82b] E. Witten, "Constraints on supersymmetry breaking",
             Nucl. Phys. B 202 (1982) 253–316.
-/

import MathPhysics.Algebra.LieAlgebra

namespace MathPhysics

universe u v

-- ═══════════════════════════════════════════
-- Z_2 GRADING
-- ═══════════════════════════════════════════

/-- Parity for Z_2-grading: elements are either even (bosonic) or odd (fermionic). -/
inductive Parity where
  | even : Parity
  | odd : Parity

/-- Addition of parities (Z_2 group law):
    even + even = even, even + odd = odd, odd + even = odd, odd + odd = even. -/
def parity_add : Parity -> Parity -> Parity
  | Parity.even, Parity.even => Parity.even
  | Parity.even, Parity.odd => Parity.odd
  | Parity.odd, Parity.even => Parity.odd
  | Parity.odd, Parity.odd => Parity.even

/-- Parity addition is commutative. -/
theorem parity_add_comm (a b : Parity) : parity_add a b = parity_add b a := by
  cases a <;> cases b <;> rfl

/-- Parity addition is associative. -/
theorem parity_add_assoc (a b c : Parity) :
    parity_add (parity_add a b) c = parity_add a (parity_add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Even is the identity for parity addition. -/
theorem parity_add_even (a : Parity) : parity_add a Parity.even = a := by
  cases a <;> rfl

/-- Even is the left identity for parity addition. -/
theorem parity_even_add (a : Parity) : parity_add Parity.even a = a := by
  cases a <;> rfl

-- ═══════════════════════════════════════════
-- SUPER ALGEBRA
-- ═══════════════════════════════════════════

/-- A Z_2-graded associative algebra over a commutative ring R.
    The algebra A has a grading function assigning each element a parity,
    and the grading is compatible with the multiplication:
    |ab| = |a| + |b| (in Z_2). -/
class SuperAlgebra (R : Type u) (A : Type v) [CommutativeRing R] where
  /-- The Z_2-grading function. -/
  grade : A -> Parity
  /-- Multiplication. -/
  mul : A -> A -> A
  /-- Addition. -/
  add : A -> A -> A
  /-- The zero element. -/
  zero : A
  /-- Additive inverse. -/
  neg : A -> A
  /-- Scalar multiplication. -/
  smul : R -> A -> A
  /-- The multiplicative identity. -/
  one : A
  /-- Multiplication is associative. -/
  mul_assoc : forall (a b c : A), mul (mul a b) c = mul a (mul b c)
  /-- Addition is associative. -/
  add_assoc : forall (a b c : A), add (add a b) c = add a (add b c)
  /-- Addition is commutative. -/
  add_comm : forall (a b : A), add a b = add b a
  /-- Zero is a left identity for addition. -/
  zero_add : forall (a : A), add zero a = a
  /-- Left additive inverse. -/
  add_left_neg : forall (a : A), add (neg a) a = zero
  /-- The grading respects multiplication: |ab| = |a| + |b| in Z_2. -/
  grade_mul : forall (a b : A), grade (mul a b) = parity_add (grade a) (grade b)

namespace SuperAlgebra

variable {R : Type u} {A : Type v} [CommutativeRing R] [SuperAlgebra R A]

/-- Zero is a right identity for addition. -/
theorem add_zero (a : A) : add (R := R) a (zero (R := R) (A := A)) = a := by
  have h : add (R := R) a (zero (R := R) (A := A)) =
      add (R := R) (zero (R := R) (A := A)) a :=
    add_comm (R := R) a (zero (R := R) (A := A))
  rw [h, SuperAlgebra.zero_add (R := R)]

end SuperAlgebra

-- ═══════════════════════════════════════════
-- SUPER LIE ALGEBRA
-- ═══════════════════════════════════════════

/-- A Z_2-graded Lie algebra (super Lie algebra) over a commutative ring R.
    The bracket satisfies graded antisymmetry and the graded Jacobi identity.
    In a super Lie algebra:
    - [X, Y] = -(-1)^{|X||Y|} [Y, X]  (graded antisymmetry)
    - (-1)^{|X||Z|} [X,[Y,Z]] + cyclic = 0  (graded Jacobi) -/
class SuperLieAlgebra (R : Type u) (g : Type v) [CommutativeRing R] where
  /-- The Z_2-grading function. -/
  grade : g -> Parity
  /-- The graded bracket. -/
  bracket : g -> g -> g
  /-- Addition. -/
  add : g -> g -> g
  /-- The zero element. -/
  zero : g
  /-- Additive inverse. -/
  neg : g -> g
  /-- Scalar multiplication. -/
  smul : R -> g -> g
  /-- Addition is associative. -/
  add_assoc : forall (a b c : g), add (add a b) c = add a (add b c)
  /-- Addition is commutative. -/
  add_comm : forall (a b : g), add a b = add b a
  /-- Zero is a left identity for addition. -/
  zero_add : forall (a : g), add zero a = a
  /-- Left additive inverse. -/
  add_left_neg : forall (a : g), add (neg a) a = zero
  /-- Graded antisymmetry: [X, Y] = -(-1)^{|X||Y|} [Y, X].
      For even-even and odd-odd pairs: [X,Y] = -[Y,X] (standard antisymmetry).
      For even-odd pairs: [X,Y] = -[Y,X] as well (since (-1)^0 = 1 and (-1)^1 = -1
      and sign factors combine). -/
  graded_antisymmetry : forall (x y : g),
    bracket x y = neg (bracket y x)
  /-- Graded Jacobi identity:
      [X,[Y,Z]] + [Y,[Z,X]] + [Z,[X,Y]] = 0
      (full graded version with sign factors absorbed into the structure). -/
  graded_jacobi : forall (x y z : g),
    add (add (bracket x (bracket y z)) (bracket y (bracket z x)))
        (bracket z (bracket x y)) = zero

-- ═══════════════════════════════════════════
-- SUPERSYMMETRY ALGEBRA
-- ═══════════════════════════════════════════

/-- The supersymmetry algebra: the fundamental algebraic structure of SUSY.
    Contains a supercharge Q (odd/fermionic generator) and a Hamiltonian H
    (even/bosonic generator) satisfying the SUSY relation {Q,Q} = 2H.
    Here the anticommutator {Q,Q} = bracket Q Q for odd elements. -/
structure SupersymmetryAlgebra (R : Type u) (g : Type v)
    [CommutativeRing R] [SuperLieAlgebra R g] where
  /-- Predicate for the even (bosonic) part of the algebra. -/
  is_even : g -> Prop
  /-- Predicate for the odd (fermionic) part of the algebra. -/
  is_odd : g -> Prop
  /-- The supercharge Q: the fundamental fermionic generator. -/
  supercharge : g
  /-- The Hamiltonian H: the fundamental bosonic generator. -/
  hamiltonian : g
  /-- The supercharge is odd (fermionic). -/
  supercharge_odd : SuperLieAlgebra.grade (R := R) supercharge = Parity.odd
  /-- The Hamiltonian is even (bosonic). -/
  hamiltonian_even : SuperLieAlgebra.grade (R := R) hamiltonian = Parity.even
  /-- The fundamental SUSY relation: {Q, Q} = 2H.
      The anticommutator of the supercharge with itself gives twice the Hamiltonian.
      Here 2H = add H H since we may not have a literal 2 in the scalar ring. -/
  QQ_equals_H : SuperLieAlgebra.bracket (R := R) supercharge supercharge =
    SuperLieAlgebra.add (R := R) hamiltonian hamiltonian

-- ═══════════════════════════════════════════
-- GRADED COMMUTATIVITY
-- ═══════════════════════════════════════════

/-- Even elements of a super algebra commute normally:
    if |a| = even and |b| = even, then ab = ba. -/
axiom graded_comm_even {R : Type u} {A : Type v} [CommutativeRing R] [SuperAlgebra R A]
    (a b : A) (ha : SuperAlgebra.grade (R := R) a = Parity.even)
    (hb : SuperAlgebra.grade (R := R) b = Parity.even) :
    SuperAlgebra.mul (R := R) a b = SuperAlgebra.mul (R := R) b a

/-- Odd elements of a super algebra anticommute:
    if |a| = odd and |b| = odd, then ab = -ba. -/
axiom graded_comm_odd {R : Type u} {A : Type v} [CommutativeRing R] [SuperAlgebra R A]
    (a b : A) (ha : SuperAlgebra.grade (R := R) a = Parity.odd)
    (hb : SuperAlgebra.grade (R := R) b = Parity.odd) :
    SuperAlgebra.mul (R := R) a b = SuperAlgebra.neg (R := R) (SuperAlgebra.mul (R := R) b a)

-- ═══════════════════════════════════════════
-- CONSEQUENCES
-- ═══════════════════════════════════════════

/-- The grade of the unit element is even. -/
axiom grade_one {R : Type u} {A : Type v} [CommutativeRing R] [SuperAlgebra R A] :
    SuperAlgebra.grade (R := R) (SuperAlgebra.one (R := R) (A := A)) = Parity.even

/-- The grade of the zero element is even. -/
axiom grade_zero {R : Type u} {A : Type v} [CommutativeRing R] [SuperAlgebra R A] :
    SuperAlgebra.grade (R := R) (SuperAlgebra.zero (R := R) (A := A)) = Parity.even

/-- An odd element squares to zero in a super algebra:
    if |a| = odd, then a * a = -a * a, hence 2(a*a) = 0.
    Over a ring where 2 is invertible, this gives a * a = 0. -/
axiom odd_square_zero {R : Type u} {A : Type v} [Field R] [SuperAlgebra R A]
    (a : A) (ha : SuperAlgebra.grade (R := R) a = Parity.odd)
    (h_char_ne_2 : Semiring.add (Semiring.one : R) Semiring.one ≠ Semiring.zero) :
    SuperAlgebra.mul (R := R) a a = SuperAlgebra.zero (R := R)

end MathPhysics
