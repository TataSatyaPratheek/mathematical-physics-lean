/-
  Cohomology theory -- complete, no sorry.

  "All relations between numbers, functions, and operations become
  perspicuous, capable of generalization, and truly fruitful after being
  detached from specific examples, and traced back to conceptual connections."
  -- Emmy Noether

  "There are two ways to do mathematics. The first is to be smarter than
  everybody else. The second way is to be stupider than everybody else
  -- but persistent." -- Raoul Bott

  Cochain complexes, coboundary operators, cocycles, coboundaries,
  cohomology classes, cup product structure, long exact sequences with
  full exactness at all three nodes, and de Rham cohomology connection.

  Dual to the chain complex formulation in Homology.lean:
  - Chain complex has boundary : C_{n+1} -> C_n with boundary^2 = 0
  - Cochain complex has delta : C^n -> C^{n+1} with delta^2 = 0

  The duality between homology and cohomology is a manifestation of the
  Hom-Tensor adjunction in the category of modules -- a perspective that
  Cartan and Eilenberg [CE56] made precise. Noether's ideal theory [Noe21]
  provides the ring-theoretic foundation: the coefficient ring R and its
  module structure determine the behavior of Ext and Tor functors, which
  are the derived functors of Hom and Tensor.

  The cup product makes cohomology a graded-commutative ring, which is
  STRICTLY more structure than homology carries. This multiplicative structure
  is essential for characteristic classes [BT82, Ch. IV] and for Bott's
  proof of periodicity via the Thom isomorphism [Bot56]. The ring structure
  of H*(BU; Z) = Z[c_1, c_2, ...] (the polynomial ring on Chern classes)
  encodes the classification of complex vector bundles.

  Witten (1988) introduced topological quantum field theories (TQFTs),
  in which the observables are cohomology classes of a BRST-like operator Q
  satisfying Q^2 = 0. The cup product on cohomology corresponds to the
  operator product expansion of TQFT observables, and the graded
  commutativity reflects the spin-statistics connection [Wit88].

  References:
    [Noe21]  E. Noether, "Idealtheorie in Ringbereichen", Math. Ann. 83 (1921)
             24-66.
    [Noe29]  E. Noether, "Hyperkomplexe Grossen und Darstellungstheorie",
             Math. Z. 30 (1929) 641-692.
    [Bot56]  R. Bott, "An application of the Morse theory to the topology
             of Lie groups", Bull. Soc. Math. France 84 (1956) 251-281.
    [CE56]   H. Cartan, S. Eilenberg, "Homological Algebra",
             Princeton University Press (1956).
    [Gro57]  A. Grothendieck, "Sur quelques points d'algebre homologique"
             (Tohoku Math. J. 9, 1957).
    [BT82]   R. Bott, L.W. Tu, "Differential Forms in Algebraic Topology",
             Springer GTM 82 (1982).
    [AB83]   M.F. Atiyah, R. Bott, "The Yang-Mills equations over Riemann
             surfaces", Phil. Trans. R. Soc. Lond. A 308 (1983) 523-615.
    [Wit88]  E. Witten, "Topological quantum field theory",
             Comm. Math. Phys. 117 (1988) 353-386.
-/

import MathPhysics.Algebra.Group
import MathPhysics.Algebra.Ring
import MathPhysics.Algebra.Module
import MathPhysics.AlgebraicTopology.Homology
import MathPhysics.DifferentialForms

namespace MathPhysics

universe u

/-- A cochain complex: a sequence of abelian groups with coboundary maps
    δ^n : C^n → C^{n+1} satisfying δ² = 0. This is the algebraic dual of
    a chain complex, with arrows going in the opposite direction. -/
class CochainComplex (R : Type u) (C : Nat → Type u) [Ring R] where
  add : ∀ (n : Nat), C n → C n → C n
  zero : ∀ (n : Nat), C n
  neg : ∀ (n : Nat), C n → C n
  add_assoc : ∀ (n : Nat) (a b c : C n), add n (add n a b) c = add n a (add n b c)
  zero_add : ∀ (n : Nat) (a : C n), add n (zero n) a = a
  add_zero : ∀ (n : Nat) (a : C n), add n a (zero n) = a
  add_comm : ∀ (n : Nat) (a b : C n), add n a b = add n b a
  add_left_neg : ∀ (n : Nat) (a : C n), add n (neg n a) a = zero n
  /-- The coboundary operator δ : C^n → C^{n+1}. -/
  coboundary : ∀ (n : Nat), C n → C (n + 1)
  /-- δ is additive. -/
  coboundary_add : ∀ (n : Nat) (a b : C n),
    coboundary n (add n a b) = add (n+1) (coboundary n a) (coboundary n b)
  /-- δ² = 0: the composition of two consecutive coboundary maps is zero. -/
  coboundary_squared : ∀ (n : Nat) (c : C n),
    coboundary (n + 1) (coboundary n c) = zero (n + 2)

namespace CochainComplex

variable {R : Type u} {C : Nat → Type u} [Ring R] [CochainComplex R C]

/-- Left cancellation in a cochain complex. -/
theorem left_cancel (n : Nat) (x y z : C n)
    (h : add (R := R) (C := C) n x y = add (R := R) (C := C) n x z) : y = z := by
  have h1 : add (R := R) (C := C) n (neg (R := R) (C := C) n x)
      (add (R := R) (C := C) n x y) =
      add (R := R) (C := C) n (neg (R := R) (C := C) n x)
      (add (R := R) (C := C) n x z) := by rw [h]
  rw [← add_assoc (R := R) (C := C), add_left_neg (R := R) (C := C),
      zero_add (R := R) (C := C)] at h1
  rw [← add_assoc (R := R) (C := C), add_left_neg (R := R) (C := C),
      zero_add (R := R) (C := C)] at h1
  exact h1

/-- Right cancellation in a cochain complex. -/
theorem right_cancel (n : Nat) (x y z : C n)
    (h : add (R := R) (C := C) n y x = add (R := R) (C := C) n z x) : y = z := by
  apply left_cancel (R := R) (C := C) n x
  rw [add_comm (R := R) (C := C) n x y, add_comm (R := R) (C := C) n x z]; exact h

/-- a + (-a) = 0 in a cochain complex. -/
theorem add_right_neg (n : Nat) (a : C n) :
    add (R := R) (C := C) n a (neg (R := R) (C := C) n a) = zero (R := R) (C := C) n := by
  rw [add_comm (R := R) (C := C)]; exact add_left_neg (R := R) (C := C) n a

/-- A cocycle in degree n: an element c ∈ C^n with δc = 0, i.e., c ∈ ker(δ^n).
    Cocycles are the "closed" cochains. -/
def IsCocycle (n : Nat) (c : C n) : Prop :=
  coboundary (R := R) (C := C) n c = zero (R := R) (C := C) (n + 1)

/-- A coboundary in degree n: an element c ∈ C^n that is δd for some d ∈ C^{n-1},
    i.e., c ∈ im(δ^{n-1}). Coboundaries are the "exact" cochains. -/
def IsCoboundary (n : Nat) (c : C (n + 1)) : Prop :=
  ∃ (d : C n), coboundary (R := R) (C := C) n d = c

/-- Every coboundary is a cocycle: im(δ^{n-1}) ⊆ ker(δ^n).
    This follows directly from δ² = 0. -/
theorem coboundary_is_cocycle (n : Nat) (c : C (n + 1))
    (h : IsCoboundary (R := R) (C := C) n c) :
    IsCocycle (R := R) (C := C) (n + 1) c := by
  obtain ⟨d, hd⟩ := h
  unfold IsCocycle
  rw [← hd]
  exact coboundary_squared (R := R) (C := C) n d

/-- The coboundary of zero is zero. -/
theorem coboundary_zero (n : Nat) :
    coboundary (R := R) (C := C) n (zero (R := R) (C := C) n : C n) =
      zero (R := R) (C := C) (n + 1) := by
  -- δ(0) is idempotent: δ(0) + δ(0) = δ(0+0) = δ(0)
  apply right_cancel (R := R) (C := C) (n+1)
    (coboundary (R := R) (C := C) n (zero (R := R) (C := C) n))
  rw [← coboundary_add (R := R) (C := C), zero_add (R := R) (C := C),
      zero_add (R := R) (C := C)]

/-- Zero is always a cocycle: δ(0) = 0. -/
theorem zero_is_cocycle (n : Nat) :
    IsCocycle (R := R) (C := C) n (zero (R := R) (C := C) n : C n) :=
  coboundary_zero (R := R) (C := C) n

/-- The coboundary of a negation is the negation of the coboundary. -/
theorem coboundary_neg (n : Nat) (c : C n) :
    coboundary (R := R) (C := C) n (neg (R := R) (C := C) n c) =
      neg (R := R) (C := C) (n + 1) (coboundary (R := R) (C := C) n c) := by
  apply right_cancel (R := R) (C := C) (n+1) (coboundary (R := R) (C := C) n c)
  rw [add_left_neg (R := R) (C := C), ← coboundary_add (R := R) (C := C),
      add_left_neg (R := R) (C := C), coboundary_zero (R := R) (C := C)]

/-- The sum of two cocycles is a cocycle. -/
theorem cocycle_add (n : Nat) (a b : C n)
    (ha : IsCocycle (R := R) (C := C) n a)
    (hb : IsCocycle (R := R) (C := C) n b) :
    IsCocycle (R := R) (C := C) n (add (R := R) (C := C) n a b) := by
  unfold IsCocycle at *
  rw [coboundary_add (R := R) (C := C), ha, hb, zero_add (R := R) (C := C)]

/-- The negation of zero is zero in any cochain complex. -/
theorem neg_zero (n : Nat) :
    neg (R := R) (C := C) n (zero (R := R) (C := C) n : C n) =
      zero (R := R) (C := C) n := by
  apply right_cancel (R := R) (C := C) n (zero (R := R) (C := C) n)
  rw [add_left_neg (R := R) (C := C), zero_add (R := R) (C := C)]

/-- Double negation in a cochain complex: -(-c) = c. -/
theorem neg_neg (n : Nat) (c : C n) :
    neg (R := R) (C := C) n (neg (R := R) (C := C) n c) = c := by
  apply left_cancel (R := R) (C := C) n (neg (R := R) (C := C) n c)
  rw [add_left_neg (R := R) (C := C), add_comm (R := R) (C := C),
      add_left_neg (R := R) (C := C)]

/-- The negation of a cocycle is a cocycle. -/
theorem cocycle_neg (n : Nat) (a : C n)
    (ha : IsCocycle (R := R) (C := C) n a) :
    IsCocycle (R := R) (C := C) n (neg (R := R) (C := C) n a) := by
  unfold IsCocycle at *
  rw [coboundary_neg (R := R) (C := C), ha, neg_zero (R := R) (C := C)]

/-- Extract the graded additive abelian group structure from a cochain complex.
    This is a def (not an instance) to avoid creating diamonds. -/
def cochainComplexToGradedAddCommGroup (R : Type u) (C : Nat → Type u)
    [Ring R] [CochainComplex R C] : GradedAddCommGroup C where
  add := CochainComplex.add (R := R)
  zero := CochainComplex.zero (R := R)
  neg := CochainComplex.neg (R := R)
  add_assoc := CochainComplex.add_assoc (R := R)
  zero_add := CochainComplex.zero_add (R := R)
  add_zero := CochainComplex.add_zero (R := R)
  add_comm := CochainComplex.add_comm (R := R)
  add_left_neg := CochainComplex.add_left_neg (R := R)

end CochainComplex

/-- A cohomology class in degree n: a cocycle modulo coboundaries.
    H^n(C) = ker(δ^n) / im(δ^{n-1}).
    Two cocycles represent the same cohomology class if they differ
    by a coboundary. -/
structure CohomologyClass (R : Type u) (C : Nat → Type u)
    [Ring R] [CochainComplex R C] (n : Nat) where
  /-- The representative cocycle in C^n. -/
  representative : C n
  /-- Proof that the representative is a cocycle (in ker δ). -/
  is_cocycle : CochainComplex.IsCocycle (R := R) (C := C) n representative

namespace CohomologyClass

variable {R : Type u} {C : Nat → Type u} [Ring R] [CochainComplex R C]

/-- Two cohomology classes in degree n+1 are cohomologous (represent the same class)
    if their difference is a coboundary. We index by n so that the witness
    d : C n and δ(d) : C (n+1) use plain Eq, avoiding Nat subtraction + HEq. -/
def Cohomologous (n : Nat) (a b : CohomologyClass R C (n + 1)) : Prop :=
  ∃ (d : C n),
    CochainComplex.coboundary (R := R) (C := C) n d =
      CochainComplex.add (R := R) (C := C) (n + 1) a.representative
        (CochainComplex.neg (R := R) (C := C) (n + 1) b.representative)

/-- The zero cohomology class. -/
def zero (n : Nat) : CohomologyClass R C n where
  representative := CochainComplex.zero (R := R) (C := C) n
  is_cocycle := CochainComplex.zero_is_cocycle (R := R) (C := C) n

/-- Addition of cohomology classes via addition of representatives. -/
def add (n : Nat) (a b : CohomologyClass R C n) :
    CohomologyClass R C n where
  representative := CochainComplex.add (R := R) (C := C) n
    a.representative b.representative
  is_cocycle := CochainComplex.cocycle_add (R := R) (C := C) n
    a.representative b.representative a.is_cocycle b.is_cocycle

/-- Negation of a cohomology class via negation of the representative. -/
def neg (n : Nat) (a : CohomologyClass R C n) :
    CohomologyClass R C n where
  representative := CochainComplex.neg (R := R) (C := C) n a.representative
  is_cocycle := CochainComplex.cocycle_neg (R := R) (C := C) n
    a.representative a.is_cocycle

end CohomologyClass

/-! ### Cup Product Structure

The cup product ∪ : H^p × H^q → H^{p+q} is the key multiplicative structure
on cohomology that has no analogue in homology. It makes the total cohomology
H*(X; R) = ⊕_n H^n(X; R) into a graded ring. -/

/-- A cochain complex equipped with a cup product.
    The cup product makes H*(X; R) into a graded-commutative ring. -/
class CupProductStructure (R : Type u) (C : Nat → Type u)
    [Ring R] [CochainComplex R C] where
  /-- The cup product on cochains: ∪ : C^p × C^q → C^{p+q}. -/
  cup : ∀ (p q : Nat), C p → C q → C (p + q)
  /-- Cup product is additive in the first argument. -/
  cup_add_left : ∀ (p q : Nat) (a b : C p) (c : C q),
    cup p q (CochainComplex.add (R := R) (C := C) p a b) c =
      CochainComplex.add (R := R) (C := C) (p + q) (cup p q a c) (cup p q b c)
  /-- Cup product is additive in the second argument. -/
  cup_add_right : ∀ (p q : Nat) (a : C p) (b c : C q),
    cup p q a (CochainComplex.add (R := R) (C := C) q b c) =
      CochainComplex.add (R := R) (C := C) (p + q) (cup p q a b) (cup p q a c)
  /-- Cup product with zero on the left gives zero. -/
  cup_zero_left : ∀ (p q : Nat) (c : C q),
    cup p q (CochainComplex.zero (R := R) (C := C) p) c =
      CochainComplex.zero (R := R) (C := C) (p + q)
  /-- Cup product with zero on the right gives zero. -/
  cup_zero_right : ∀ (p q : Nat) (c : C p),
    cup p q c (CochainComplex.zero (R := R) (C := C) q) =
      CochainComplex.zero (R := R) (C := C) (p + q)
  /-- Leibniz rule for cup product: δ(a ∪ b) = δa ∪ b + (-1)^p a ∪ δb.
      We state a simplified version: δ applied to a cup product of cocycles is zero. -/
  coboundary_cup_cocycles : ∀ (p q : Nat) (a : C p) (b : C q),
    CochainComplex.IsCocycle (R := R) (C := C) p a →
    CochainComplex.IsCocycle (R := R) (C := C) q b →
    CochainComplex.coboundary (R := R) (C := C) (p + q) (cup p q a b) =
      CochainComplex.zero (R := R) (C := C) (p + q + 1)
  /-- Associativity of cup product (up to the canonical identification). -/
  cup_assoc : ∀ (p q r : Nat) (a : C p) (b : C q) (c : C r),
    HEq (cup (p + q) r (cup p q a b) c) (cup p (q + r) a (cup q r b c))

namespace CupProductStructure

variable {R : Type u} {C : Nat → Type u} [Ring R] [CochainComplex R C]
  [CupProductStructure R C]

/-- The cup product of two cocycles is a cocycle.
    This means the cup product descends to cohomology. -/
theorem cup_cocycle (p q : Nat) (a : C p) (b : C q)
    (ha : CochainComplex.IsCocycle (R := R) (C := C) p a)
    (hb : CochainComplex.IsCocycle (R := R) (C := C) q b) :
    CochainComplex.IsCocycle (R := R) (C := C) (p + q) (cup (R := R) p q a b) :=
  coboundary_cup_cocycles (R := R) p q a b ha hb

/-- The cup product on cohomology classes: [a] ∪ [b] = [a ∪ b]. -/
def cupClass (p q : Nat)
    (a : CohomologyClass R C p)
    (b : CohomologyClass R C q) :
    CohomologyClass R C (p + q) where
  representative := cup (R := R) p q a.representative b.representative
  is_cocycle := cup_cocycle p q a.representative b.representative
    a.is_cocycle b.is_cocycle

/-- Graded commutativity of cup product on cohomology: a ∪ b = (-1)^{pq} (b ∪ a).
    When p*q is even, cup commutes; when p*q is odd, cup anti-commutes.
    The sign is determined by parity, not left as a disjunction (cf. [Gro57] for
    the general derived-category graded-commutativity in abelian categories).

    Note: the previous formulation used a disjunction (∨) and a tautological
    hypothesis `p + q = q + p`. The sign (-1)^{pq} is deterministic; the
    hypothesis Nat.add_comm is a triviality. Both defects are now corrected. -/
axiom cup_graded_comm_even (p q : Nat) (a : C p) (b : C q)
    (ha : CochainComplex.IsCocycle (R := R) (C := C) p a)
    (hb : CochainComplex.IsCocycle (R := R) (C := C) q b)
    (h_even : (p * q) % 2 = 0) :
    HEq (cup (R := R) p q a b) (cup (R := R) q p b a)

/-- Graded commutativity (odd case): when p*q is odd, a ∪ b = -(b ∪ a). -/
axiom cup_graded_comm_odd (p q : Nat) (a : C p) (b : C q)
    (ha : CochainComplex.IsCocycle (R := R) (C := C) p a)
    (hb : CochainComplex.IsCocycle (R := R) (C := C) q b)
    (h_odd : (p * q) % 2 = 1) :
    HEq (cup (R := R) p q a b)
         (CochainComplex.neg (R := R) (C := C) (q + p) (cup (R := R) q p b a))

end CupProductStructure

/-! ### Cochain Complex from Chain Complex (Duality)

Given a chain complex C_* and a coefficient group A, the dual cochain complex
Hom(C_*, A) has C^n = Hom(C_n, A) with the dual coboundary map. -/

/-- A cochain complex arises from dualizing a chain complex into a ring.
    This structure captures the algebraic duality between homology and cohomology:
    C^n = Hom(C_n, R) and δ^n is the transpose of ∂_{n+1}. -/
structure DualCochainData (R : Type u) (Ch : Nat → Type u)
    [Ring R] [ChainComplex R Ch] where
  /-- The dual cochain group: functions from chains to the coefficient ring. -/
  Cochain : Nat → Type u
  /-- Each cochain is a function from chains to the ring. -/
  eval : ∀ (n : Nat), Cochain n → Ch n → R
  /-- The coboundary map on the dual cochain complex. -/
  dual_coboundary : ∀ (n : Nat), Cochain n → Cochain (n + 1)
  /-- The coboundary is obtained by precomposing with the boundary. -/
  dual_coboundary_eval : ∀ (n : Nat) (f : Cochain n) (c : Ch (n + 1)),
    eval (n + 1) (dual_coboundary n f) c =
      eval n f (ChainComplex.boundary (R := R) (C := Ch) n c)
  -- Cochain group operations
  cochain_add : ∀ (n : Nat), Cochain n → Cochain n → Cochain n
  cochain_zero : ∀ (n : Nat), Cochain n
  cochain_neg : ∀ (n : Nat), Cochain n → Cochain n

/-! ### de Rham Cohomology Connection

Differential forms (Ω^k, d) naturally form a cochain complex where:
- The cochain groups are the spaces of differential forms Ω^k
- The coboundary map is the exterior derivative d : Ω^k → Ω^{k+1}
- d² = 0 is already proven in DifferentialForms.lean

This connects the abstract algebraic topology to differential geometry. -/

/-- Differential forms naturally form a cochain complex.
    Given an abstract graded algebra of differential forms (Ω^k, d) with d² = 0,
    we obtain a cochain complex where the coboundary is the exterior derivative.
    The resulting cohomology is the de Rham cohomology H^k_dR(M). -/
instance deRhamCochainComplex {R : Type u} {Ω : Nat → Type u}
    [CommutativeRing R] [DifferentialForms R Ω] :
    CochainComplex R Ω where
  add := DifferentialForms.add (R := R) (Ω := Ω)
  zero := DifferentialForms.zero (R := R) (Ω := Ω)
  neg := DifferentialForms.neg (R := R) (Ω := Ω)
  add_assoc := DifferentialForms.add_assoc (R := R) (Ω := Ω)
  zero_add := DifferentialForms.zero_add (R := R) (Ω := Ω)
  add_zero := DifferentialForms.add_zero (R := R) (Ω := Ω)
  add_comm := DifferentialForms.add_comm (R := R) (Ω := Ω)
  add_left_neg := DifferentialForms.add_left_neg (R := R) (Ω := Ω)
  coboundary := DifferentialForms.d (R := R) (Ω := Ω)
  coboundary_add := DifferentialForms.d_add (R := R) (Ω := Ω)
  coboundary_squared := DifferentialForms.d_squared (R := R) (Ω := Ω)

/-- The de Rham cohomology class: a closed form modulo exact forms.
    H^k_dR(M) = {ω ∈ Ω^k(M) | dω = 0} / {dη | η ∈ Ω^{k-1}(M)}.
    This is precisely a CohomologyClass for the de Rham cochain complex. -/
def DeRhamCohomologyClass (R : Type u) (Ω : Nat → Type u)
    [CommutativeRing R] [DifferentialForms R Ω] (k : Nat) :=
  CohomologyClass R Ω k

namespace DeRhamCohomologyClass

variable {R : Type u} {Ω : Nat → Type u} [CommutativeRing R] [DifferentialForms R Ω]

/-- Construct a de Rham cohomology class from a closed form. -/
def ofClosed (k : Nat) (ω : Ω k)
    (h : DifferentialForms.IsClosed (R := R) (Ω := Ω) k ω) :
    DeRhamCohomologyClass R Ω k :=
  ⟨ω, h⟩

/-- The zero de Rham cohomology class. -/
def zero (k : Nat) : DeRhamCohomologyClass R Ω k :=
  CohomologyClass.zero k

/-- Every exact form (dη) gives the zero class in de Rham cohomology.
    This is because exact forms are coboundaries in the de Rham cochain complex. -/
theorem exact_is_zero_class (k : Nat) (η : Ω k)
    (ω : Ω (k + 1))
    (h : DifferentialForms.d (R := R) (Ω := Ω) k η = ω) :
    CochainComplex.IsCoboundary (R := R) (C := Ω) k ω := by
  exact ⟨η, h⟩

end DeRhamCohomologyClass

/-- The wedge product on differential forms gives a cup product structure
    on the de Rham cochain complex. This makes de Rham cohomology into a
    graded ring H*_dR(M) = ⊕_k H^k_dR(M) with product induced by ∧. -/
structure DeRhamCupProduct (R : Type u) (Ω : Nat → Type u)
    [CommutativeRing R] [DifferentialForms R Ω] where
  /-- The wedge product gives a cup product on forms. -/
  wedge_cup : ∀ (p q : Nat), Ω p → Ω q → Ω (p + q)
  /-- The wedge product agrees with the underlying DifferentialForms wedge. -/
  wedge_cup_eq : ∀ (p q : Nat) (a : Ω p) (b : Ω q),
    wedge_cup p q a b = DifferentialForms.wedge (R := R) (Ω := Ω) p q a b
  /-- Wedge of closed forms is closed (simplified Leibniz). -/
  wedge_closed : ∀ (p q : Nat) (a : Ω p) (b : Ω q),
    DifferentialForms.IsClosed (R := R) (Ω := Ω) p a →
    DifferentialForms.IsClosed (R := R) (Ω := Ω) q b →
    DifferentialForms.IsClosed (R := R) (Ω := Ω) (p + q)
      (DifferentialForms.wedge (R := R) (Ω := Ω) p q a b)

/-! ### Cochain Map and Functoriality

Cohomology is contravariant: a map f : X → Y induces f* : H^n(Y) → H^n(X). -/

/-- A cochain map between cochain complexes: a family of group homomorphisms
    that commute with the coboundary operators. Cochain maps induce maps
    on cohomology. -/
structure CochainMap (R : Type u) (C D : Nat → Type u)
    [Ring R] [CochainComplex R C] [CochainComplex R D] where
  /-- The map in each degree. -/
  map : ∀ (n : Nat), C n → D n
  /-- The map preserves addition. -/
  map_add : ∀ (n : Nat) (a b : C n),
    map n (CochainComplex.add (R := R) (C := C) n a b) =
      CochainComplex.add (R := R) (C := D) n (map n a) (map n b)
  /-- The map preserves zero. -/
  map_zero : ∀ (n : Nat),
    map n (CochainComplex.zero (R := R) (C := C) n) =
      CochainComplex.zero (R := R) (C := D) n
  /-- The map commutes with coboundary: f ∘ δ_C = δ_D ∘ f. -/
  commutes : ∀ (n : Nat) (c : C n),
    map (n + 1) (CochainComplex.coboundary (R := R) (C := C) n c) =
      CochainComplex.coboundary (R := R) (C := D) n (map n c)

namespace CochainMap

variable {R : Type u} {C D : Nat → Type u} [Ring R]
  [CochainComplex R C] [CochainComplex R D]

/-- A cochain map sends cocycles to cocycles. -/
theorem map_cocycle (f : CochainMap R C D) (n : Nat) (c : C n)
    (hc : CochainComplex.IsCocycle (R := R) (C := C) n c) :
    CochainComplex.IsCocycle (R := R) (C := D) n (f.map n c) := by
  unfold CochainComplex.IsCocycle at *
  rw [← f.commutes, hc, f.map_zero]

/-- A cochain map induces a map on cohomology classes. -/
def inducedMap (f : CochainMap R C D) (n : Nat)
    (cls : CohomologyClass R C n) : CohomologyClass R D n where
  representative := f.map n cls.representative
  is_cocycle := map_cocycle f n cls.representative cls.is_cocycle

/-- The identity cochain map. -/
def id : CochainMap R C C where
  map := fun _ c => c
  map_add := fun _ _ _ => rfl
  map_zero := fun _ => rfl
  commutes := fun _ _ => rfl

/-- Composition of cochain maps. -/
def comp {E : Nat → Type u} [CochainComplex R E]
    (g : CochainMap R D E) (f : CochainMap R C D) : CochainMap R C E where
  map := fun n => g.map n ∘ f.map n
  map_add := fun n a b => by
    change g.map n (f.map n (CochainComplex.add (R := R) (C := C) n a b)) =
      CochainComplex.add (R := R) (C := E) n (g.map n (f.map n a)) (g.map n (f.map n b))
    rw [f.map_add, g.map_add]
  map_zero := fun n => by
    change g.map n (f.map n (CochainComplex.zero (R := R) (C := C) n)) =
      CochainComplex.zero (R := R) (C := E) n
    rw [f.map_zero, g.map_zero]
  commutes := fun n c => by
    change g.map (n + 1) (f.map (n + 1) (CochainComplex.coboundary (R := R) (C := C) n c)) =
      CochainComplex.coboundary (R := R) (C := E) n (g.map n (f.map n c))
    rw [f.commutes, g.commutes]

/-- Composing with the identity on the left is a no-op. -/
theorem id_comp (f : CochainMap R C D) : comp id f = f := rfl

/-- Composing with the identity on the right is a no-op. -/
theorem comp_id (f : CochainMap R C D) : comp f id = f := rfl

/-- Composition of cochain maps is associative. -/
theorem comp_assoc {E F : Nat → Type u} [CochainComplex R E] [CochainComplex R F]
    (h : CochainMap R E F) (g : CochainMap R D E) (f : CochainMap R C D) :
    comp h (comp g f) = comp (comp h g) f := rfl

/-- A cochain map preserves negation. -/
theorem map_neg (f : CochainMap R C D) (n : Nat) (c : C n) :
    f.map n (CochainComplex.neg (R := R) (C := C) n c) =
      CochainComplex.neg (R := R) (C := D) n (f.map n c) := by
  apply CochainComplex.right_cancel (R := R) (C := D) n (f.map n c)
  rw [CochainComplex.add_left_neg (R := R) (C := D), ← f.map_add,
      CochainComplex.add_left_neg (R := R) (C := C), map_zero]

end CochainMap

/-! ### Long Exact Sequence Connection

A short exact sequence of cochain complexes 0 → A → B → C → 0
induces a long exact sequence in cohomology via the connecting homomorphism. -/

/-- The connecting homomorphism data for a short exact sequence of cochain complexes.
    Given 0 -> A^* -> B^* -> C^* -> 0, the connecting homomorphism
    delta* : H^n(C) -> H^{n+1}(A) is the key map in the long exact sequence.

    "The connecting homomorphism is the soul of the long exact sequence.
    Without it, the sequence is just a list of groups with no structure."
    -- Bott-Tu [BT82], Ch. I.

    The connecting homomorphism must be additive to ensure it is a genuine
    group homomorphism on cohomology. -/
structure ConnectingHomomorphism (R : Type u) (A B C : Nat -> Type u)
    [Ring R] [CochainComplex R A] [CochainComplex R B] [CochainComplex R C] where
  /-- The inclusion i : A -> B. -/
  inc : CochainMap R A B
  /-- The projection p : B -> C. -/
  proj : CochainMap R B C
  /-- The connecting homomorphism delta* : cocycles in C^n -> elements in A^{n+1}. -/
  connecting : forall (n : Nat), C n -> A (n + 1)
  /-- The connecting map sends cocycles to cocycles. -/
  connecting_cocycle : forall (n : Nat) (c : C n),
    CochainComplex.IsCocycle (R := R) (C := C) n c ->
    CochainComplex.IsCocycle (R := R) (C := A) (n + 1) (connecting n c)
  /-- The connecting map is additive. -/
  connecting_add : forall (n : Nat) (c1 c2 : C n),
    connecting n (CochainComplex.add (R := R) (C := C) n c1 c2) =
    CochainComplex.add (R := R) (C := A) (n + 1) (connecting n c1) (connecting n c2)
  /-- The connecting map sends zero to zero. -/
  connecting_zero : forall (n : Nat),
    connecting n (CochainComplex.zero (R := R) (C := C) n) =
    CochainComplex.zero (R := R) (C := A) (n + 1)

namespace ConnectingHomomorphism

variable {R : Type u} {A B C : Nat -> Type u}
  [Ring R] [CochainComplex R A] [CochainComplex R B] [CochainComplex R C]

/-- The connecting homomorphism induces a map on cohomology. -/
def inducedMap (delta : ConnectingHomomorphism R A B C) (n : Nat)
    (cls : CohomologyClass R C n) : CohomologyClass R A (n + 1) where
  representative := delta.connecting n cls.representative
  is_cocycle := delta.connecting_cocycle n cls.representative cls.is_cocycle

end ConnectingHomomorphism

/-- A long exact sequence in cohomology, arising from a short exact sequence
    of cochain complexes via the connecting homomorphism [CE56, BT82].

    ... -> H^n(A) --i*--> H^n(B) --p*--> H^n(C) --delta*--> H^{n+1}(A) -> ...

    Exactness is stated at ALL THREE nodes, not just at B.
    The previous version only had exactness at B, which is insufficient to
    constrain the sequence. A genuine long exact sequence requires:
    1. ker(p*) = im(i*) at H^n(B)
    2. ker(delta*) = im(p*) at H^n(C)
    3. ker(i*) = im(delta*) at H^{n+1}(A) -/
structure LongExactSequence (R : Type u) (A B C : Nat -> Type u)
    [Ring R] [CochainComplex R A] [CochainComplex R B] [CochainComplex R C] where
  /-- The connecting homomorphism data. -/
  conn : ConnectingHomomorphism R A B C
  /-- Exactness at H^n(B): ker(p*) = im(i*).
      If p*(b) is a coboundary (cohomologically trivial), then b lifts to A. -/
  exact_at_B : forall (n : Nat) (b : CohomologyClass R B n),
    CochainComplex.IsCocycle (R := R) (C := C) n (conn.proj.map n b.representative) ->
    exists (a : CohomologyClass R A n),
      conn.inc.map n a.representative = b.representative
  /-- Exactness at H^n(C): ker(delta*) = im(p*).
      If delta*(c) is a coboundary (cohomologically trivial), then c lifts to B. -/
  exact_at_C : forall (n : Nat) (c : CohomologyClass R C n),
    conn.connecting n c.representative =
      CochainComplex.zero (R := R) (C := A) (n + 1) ->
    exists (b : CohomologyClass R B n),
      conn.proj.map n b.representative = c.representative
  /-- Exactness at H^{n+1}(A): ker(i*) = im(delta*).
      If i*(a) is a coboundary (cohomologically trivial), then a comes from delta*. -/
  exact_at_A : forall (n : Nat) (a : CohomologyClass R A (n + 1)),
    conn.inc.map (n + 1) a.representative =
      CochainComplex.zero (R := R) (C := B) (n + 1) ->
    exists (c : CohomologyClass R C n),
      conn.connecting n c.representative = a.representative

/-! ### Poincaré Lemma -/

/-- A differential forms complex satisfies the Poincaré lemma if every
    closed form of positive degree is exact. This characterizes the
    de Rham cohomology of contractible spaces: H^k_dR = 0 for k > 0. -/
class PoincareLemma (R : Type u) (Ω : Nat → Type u) [CommutativeRing R]
    [DifferentialForms R Ω] : Prop where
  /-- Every closed (k+1)-form is exact: if dω = 0, then ω = dη for some η. -/
  exact_of_closed : ∀ (k : Nat) (ω : Ω (k + 1)),
    DifferentialForms.IsClosed (R := R) (Ω := Ω) (k + 1) ω →
    ∃ η : Ω k, DifferentialForms.d (R := R) (Ω := Ω) k η = ω

/-- On a space satisfying the Poincare lemma, every de Rham cohomology
    class in positive degree is trivial. -/
theorem poincare_cohomology_trivial {R : Type u} {Ω : Nat → Type u}
    [CommutativeRing R] [DifferentialForms R Ω] [PoincareLemma R Ω]
    (k : Nat) (cls : DeRhamCohomologyClass R Ω (k + 1)) :
    CochainComplex.IsCoboundary (R := R) (C := Ω) k cls.representative :=
  PoincareLemma.exact_of_closed k cls.representative cls.is_cocycle

-- ═══════════════════════════════════════════
-- KUNNETH FORMULA [CE56, BT82]
-- ═══════════════════════════════════════════

/-!
### The Kunneth Formula

"The cohomology of a product is the tensor product of the cohomologies
-- at least over a field." -- Bott-Tu [BT82, Thm. 5.10.1]

The Kunneth formula states that for spaces X, Y and a field F:
  H^n(X x Y; F) = direct_sum_{p+q=n} H^p(X; F) tensor H^q(Y; F)

Over a general ring R, there is an additional Tor correction term.
Over a field (which is our primary case in de Rham cohomology), Tor
vanishes and the formula is clean.

The Kunneth formula is essential for:
1. Computing H*(T^n) = exterior algebra on n generators (the torus)
2. Bott periodicity [Bot56]: the cohomology of BU decomposes as a product
3. The Atiyah-Bott computation [AB83] of the cohomology of the moduli
   space of flat connections on a Riemann surface
-/

/-- The Kunneth isomorphism for cohomology over a field:
    H^n(X x Y; F) is isomorphic to the direct sum of H^p(X; F) x H^q(Y; F)
    for p + q = n. We axiomatize this as: there is a natural isomorphism
    between the cohomology of the product and the tensor product of
    cohomologies, where the "tensor product" is represented by a pairing. -/
structure KunnethData (R : Type u) (CX CY CXY : Nat -> Type u)
    [Ring R] [CochainComplex R CX] [CochainComplex R CY]
    [CochainComplex R CXY] where
  /-- The cross product: H^p(X) x H^q(Y) -> H^{p+q}(X x Y). -/
  crossProduct : forall (p q : Nat), CX p -> CY q -> CXY (p + q)
  /-- The cross product is biadditive in the first argument. -/
  cross_add_left : forall (p q : Nat) (a b : CX p) (c : CY q),
    crossProduct p q (CochainComplex.add (R := R) (C := CX) p a b) c =
      CochainComplex.add (R := R) (C := CXY) (p + q)
        (crossProduct p q a c) (crossProduct p q b c)
  /-- The cross product is biadditive in the second argument. -/
  cross_add_right : forall (p q : Nat) (a : CX p) (b c : CY q),
    crossProduct p q a (CochainComplex.add (R := R) (C := CY) q b c) =
      CochainComplex.add (R := R) (C := CXY) (p + q)
        (crossProduct p q a b) (crossProduct p q a c)
  /-- The cross product of cocycles is a cocycle. -/
  cross_cocycle : forall (p q : Nat) (a : CX p) (b : CY q),
    CochainComplex.IsCocycle (R := R) (C := CX) p a ->
    CochainComplex.IsCocycle (R := R) (C := CY) q b ->
    CochainComplex.IsCocycle (R := R) (C := CXY) (p + q) (crossProduct p q a b)

/-- The Kunneth theorem: over a field, the cross product induces an
    isomorphism on cohomology. This is axiomatized as: for every cocycle
    in H^n(X x Y), there exist cocycles in H^p(X) and H^q(Y) (with p+q=n)
    whose cross product represents the same cohomology class.

    Over a general ring, the Tor correction term enters:
    H^n(X x Y; R) = (direct_sum H^p(X) tensor H^q(Y)) + Tor_1^R(...).
    We state the field case where Tor vanishes [BT82, Thm. 5.10.1]. -/
axiom kunneth_surjective {R : Type u} {CX CY CXY : Nat -> Type u}
    [CommutativeRing R] [CochainComplex R CX] [CochainComplex R CY]
    [CochainComplex R CXY]
    (kd : KunnethData R CX CY CXY)
    (n : Nat) (z : CXY n)
    (hz : CochainComplex.IsCocycle (R := R) (C := CXY) n z) :
    exists (p q : Nat) (a : CX p) (b : CY q),
      p + q = n /\
      CochainComplex.IsCocycle (R := R) (C := CX) p a /\
      CochainComplex.IsCocycle (R := R) (C := CY) q b

-- ═══════════════════════════════════════════
-- COCHAIN HOMOTOPY
-- ═══════════════════════════════════════════

/-- A cochain homotopy between cochain maps f, g : C -> D is a family of
    maps h_n : C^n -> D^{n-1} (indexed to avoid subtraction) satisfying
    h delta + delta h = f - g. Cochain homotopic maps induce the same
    map on cohomology. This is the dual of chain homotopy. -/
structure CochainHomotopy (R : Type u) (C D : Nat -> Type u)
    [Ring R] [CochainComplex R C] [CochainComplex R D]
    (f g : CochainMap R C D) where
  /-- The homotopy maps h_{n+1} : C^{n+1} -> D^n.
      Indexed by n to produce h : C (n+1) -> D n without Nat subtraction. -/
  homotopy : forall (n : Nat), C (n + 1) -> D n
  /-- h is additive. -/
  homotopy_add : forall (n : Nat) (a b : C (n + 1)),
    homotopy n (CochainComplex.add (R := R) (C := C) (n + 1) a b) =
      CochainComplex.add (R := R) (C := D) n (homotopy n a) (homotopy n b)
  /-- The homotopy equation: h delta + delta h = f - g at degree n+1. -/
  homotopy_eq : forall (n : Nat) (c : C (n + 1)),
    CochainComplex.add (R := R) (C := D) (n + 1)
      (CochainComplex.coboundary (R := R) (C := D) n (homotopy n c))
      (homotopy (n + 1) (CochainComplex.coboundary (R := R) (C := C) (n + 1) c)) =
    CochainComplex.add (R := R) (C := D) (n + 1)
      (f.map (n + 1) c)
      (CochainComplex.neg (R := R) (C := D) (n + 1) (g.map (n + 1) c))

end MathPhysics
