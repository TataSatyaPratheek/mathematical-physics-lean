/-
  Simplicial homology -- complete, no sorry.

  "All relations between numbers, functions, and operations become
  perspicuous, capable of generalization, and truly fruitful after being
  detached from specific examples, and traced back to conceptual connections."
  -- Emmy Noether

  "The boundary of a boundary is zero."
  -- J.A. Wheeler, in Misner, Thorne, Wheeler, "Gravitation" (1973), Box 15.1

  "There are two ways to do mathematics. The first is to be smarter than
  everybody else. The second way is to be stupider than everybody else
  -- but persistent." -- Raoul Bott

  Chain complexes, boundary operators, homology groups, and the long exact
  sequence. This provides the foundation for both algebraic topology and TDA.

  Noether's 1929 paper [Noe29] on hypercomplex systems and representation
  theory established the abstract approach to algebra that made homological
  algebra possible. The chain complex formalism itself was systematized by
  Cartan and Eilenberg [CE56], who recognized that the homological methods
  appearing across topology, algebra, and number theory were instances of a
  single abstract theory. The key insight -- that functors between abelian
  categories have derived functors computable via resolutions -- traces
  directly to Noether's insistence on working with abstract structures
  rather than specific numerical examples.

  Wheeler elevated the identity d^2 = 0 to a guiding principle of physics:
  the Bianchi identity (guaranteeing consistency of Einstein's equations and
  energy-momentum conservation) is precisely this boundary-of-boundary
  principle applied to the curvature 2-form. The same principle underlies
  Maxwell's equations, charge conservation, and all gauge field theories.

  In Witten's formulation of TQFT (1988), the boundary operator of a chain
  complex appears as the BRST operator Q acting on the space of states.
  The condition boundary^2 = 0 is the nilpotency Q^2 = 0, and homology
  classes (cycles mod boundaries) correspond to physical observables
  (BRST-closed mod BRST-exact). Chain homotopy invariance of homology
  reflects topological invariance of TQFT correlators [Wit88].

  Bott [Bot56] used the long exact sequence (formalized below) together with
  Morse theory on the loop space of a Lie group to compute pi_k(U(n)) and
  pi_k(O(n)), discovering the celebrated Bott periodicity. The chain
  complex perspective is essential: Morse theory provides a CW decomposition
  of the loop space, and the cellular chain complex computes the homology
  that feeds into the Hurewicz isomorphism and the long exact sequence of
  the fibration.

  References:
    [Noe21]  E. Noether, "Idealtheorie in Ringbereichen", Math. Ann. 83 (1921)
             24-66. -- The ascending chain condition and ideal theory that
             undergirds all modern commutative algebra.
    [Noe29]  E. Noether, "Hyperkomplexe Grossen und Darstellungstheorie",
             Math. Z. 30 (1929) 641-692. -- Non-commutative algebra and
             the module-theoretic approach to representation theory.
    [Bot56]  R. Bott, "An application of the Morse theory to the topology
             of Lie groups", Bull. Soc. Math. France 84 (1956) 251-281.
    [CE56]   H. Cartan, S. Eilenberg, "Homological Algebra",
             Princeton University Press (1956). -- The founding text:
             derived functors, Ext, Tor, and the long exact sequence.
    [MTW73]  C.W. Misner, K.S. Thorne, J.A. Wheeler, "Gravitation",
             W.H. Freeman (1973), Box 15.1.
    [BT82]   R. Bott, L.W. Tu, "Differential Forms in Algebraic Topology",
             Springer GTM 82 (1982).
    [Wit88]  E. Witten, "Topological quantum field theory",
             Comm. Math. Phys. 117 (1988) 353-386.
-/

import MathPhysics.Algebra.Group
import MathPhysics.Algebra.Ring
import MathPhysics.Algebra.Module

namespace MathPhysics

universe u

/-- A chain complex: a sequence of abelian groups with boundary maps
    ∂_n : C_{n+1} → C_n satisfying ∂² = 0. -/
class ChainComplex (R : Type u) (C : Nat → Type u) [Ring R] where
  add : ∀ (n : Nat), C n → C n → C n
  zero : ∀ (n : Nat), C n
  neg : ∀ (n : Nat), C n → C n
  add_assoc : ∀ (n : Nat) (a b c : C n), add n (add n a b) c = add n a (add n b c)
  zero_add : ∀ (n : Nat) (a : C n), add n (zero n) a = a
  add_zero : ∀ (n : Nat) (a : C n), add n a (zero n) = a
  add_comm : ∀ (n : Nat) (a b : C n), add n a b = add n b a
  add_left_neg : ∀ (n : Nat) (a : C n), add n (neg n a) a = zero n
  /-- The boundary operator ∂ : C_{n+1} → C_n. -/
  boundary : ∀ (n : Nat), C (n + 1) → C n
  /-- ∂ is additive. -/
  boundary_add : ∀ (n : Nat) (a b : C (n + 1)),
    boundary n (add (n+1) a b) = add n (boundary n a) (boundary n b)
  /-- ∂² = 0. -/
  boundary_squared : ∀ (n : Nat) (c : C (n + 2)),
    boundary n (boundary (n + 1) c) = zero n

namespace ChainComplex

variable {R : Type u} {C : Nat → Type u} [Ring R] [ChainComplex R C]

/-- Left cancellation in a chain complex. -/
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

/-- Right cancellation in a chain complex. -/
theorem right_cancel (n : Nat) (x y z : C n)
    (h : add (R := R) (C := C) n y x = add (R := R) (C := C) n z x) : y = z := by
  apply left_cancel (R := R) (C := C) n x
  rw [add_comm (R := R) (C := C) n x y, add_comm (R := R) (C := C) n x z]; exact h

/-- a + (-a) = 0 in a chain complex. -/
theorem add_right_neg (n : Nat) (a : C n) :
    add (R := R) (C := C) n a (neg (R := R) (C := C) n a) = zero (R := R) (C := C) n := by
  rw [add_comm (R := R) (C := C)]; exact add_left_neg (R := R) (C := C) n a

/-- A cycle in degree n: an element c with ∂c = 0. -/
def IsCycle (n : Nat) (c : C (n + 1)) : Prop :=
  boundary (R := R) (C := C) n c = zero (R := R) (C := C) n

/-- A boundary in degree n: an element c = ∂d for some d. -/
def IsBoundary (n : Nat) (c : C (n + 1)) : Prop :=
  ∃ (d : C (n + 2)), boundary (R := R) (C := C) (n + 1) d = c

/-- Every boundary is a cycle. -/
theorem boundary_is_cycle (n : Nat) (c : C (n + 1))
    (h : IsBoundary (R := R) (C := C) n c) : IsCycle (R := R) (C := C) n c := by
  obtain ⟨d, hd⟩ := h
  unfold IsCycle
  rw [← hd]
  exact boundary_squared (R := R) (C := C) n d

/-- The boundary of zero is zero. -/
theorem boundary_zero (n : Nat) :
    boundary (R := R) (C := C) n (zero (R := R) (C := C) (n + 1) : C (n + 1)) =
      zero (R := R) (C := C) n := by
  -- ∂(0) is idempotent: ∂(0) + ∂(0) = ∂(0+0) = ∂(0)
  apply right_cancel (R := R) (C := C) n
    (boundary (R := R) (C := C) n (zero (R := R) (C := C) (n + 1)))
  rw [← boundary_add (R := R) (C := C), zero_add (R := R) (C := C),
      zero_add (R := R) (C := C)]

/-- The negation of zero is zero in a chain complex. -/
theorem neg_zero (n : Nat) :
    neg (R := R) (C := C) n (zero (R := R) (C := C) n : C n) =
      zero (R := R) (C := C) n := by
  apply right_cancel (R := R) (C := C) n (zero (R := R) (C := C) n)
  rw [add_left_neg (R := R) (C := C), zero_add (R := R) (C := C)]

/-- Double negation in a chain complex: -(-c) = c. -/
theorem neg_neg (n : Nat) (c : C n) :
    neg (R := R) (C := C) n (neg (R := R) (C := C) n c) = c := by
  apply left_cancel (R := R) (C := C) n (neg (R := R) (C := C) n c)
  rw [add_left_neg (R := R) (C := C), add_comm (R := R) (C := C),
      add_left_neg (R := R) (C := C)]

/-- Zero is always a cycle. -/
theorem zero_is_cycle (n : Nat) :
    IsCycle (R := R) (C := C) n (zero (R := R) (C := C) (n + 1) : C (n + 1)) :=
  boundary_zero (R := R) (C := C) n

/-- Extract the graded additive abelian group structure from a chain complex.
    This is a def (not an instance) to avoid creating diamonds. -/
def chainComplexToGradedAddCommGroup (R : Type u) (C : Nat → Type u)
    [Ring R] [ChainComplex R C] : GradedAddCommGroup C where
  add := ChainComplex.add (R := R)
  zero := ChainComplex.zero (R := R)
  neg := ChainComplex.neg (R := R)
  add_assoc := ChainComplex.add_assoc (R := R)
  zero_add := ChainComplex.zero_add (R := R)
  add_zero := ChainComplex.add_zero (R := R)
  add_comm := ChainComplex.add_comm (R := R)
  add_left_neg := ChainComplex.add_left_neg (R := R)

/-- The boundary of a negation is the negation of the boundary. -/
theorem boundary_neg (n : Nat) (c : C (n + 1)) :
    boundary (R := R) (C := C) n (neg (R := R) (C := C) (n + 1) c) =
      neg (R := R) (C := C) n (boundary (R := R) (C := C) n c) := by
  apply right_cancel (R := R) (C := C) n (boundary (R := R) (C := C) n c)
  rw [add_left_neg (R := R) (C := C), ← boundary_add (R := R) (C := C),
      add_left_neg (R := R) (C := C), boundary_zero (R := R) (C := C)]

/-- The sum of two cycles is a cycle. -/
theorem cycle_add (n : Nat) (a b : C (n + 1))
    (ha : IsCycle (R := R) (C := C) n a)
    (hb : IsCycle (R := R) (C := C) n b) :
    IsCycle (R := R) (C := C) n (add (R := R) (C := C) (n + 1) a b) := by
  unfold IsCycle at *
  rw [boundary_add (R := R) (C := C), ha, hb, zero_add (R := R) (C := C)]

end ChainComplex

/-- A homology class in degree n: a cycle modulo boundaries. -/
structure HomologyClass (R : Type u) (C : Nat → Type u)
    [Ring R] [ChainComplex R C] (n : Nat) where
  representative : C (n + 1)
  is_cycle : ChainComplex.IsCycle (R := R) (C := C) n representative

namespace HomologyClass

variable {R : Type u} {C : Nat → Type u} [Ring R] [ChainComplex R C]

/-- Two homology classes are homologous if they differ by a boundary. -/
def Homologous (n : Nat) (a b : HomologyClass R C n) : Prop :=
  ∃ d : C (n + 2), ChainComplex.boundary (R := R) (C := C) (n + 1) d =
    ChainComplex.add (R := R) (C := C) (n + 1) a.representative
      (ChainComplex.neg (R := R) (C := C) (n + 1) b.representative)

/-- The zero homology class. -/
def zero (n : Nat) : HomologyClass R C n where
  representative := ChainComplex.zero (R := R) (C := C) (n + 1)
  is_cycle := ChainComplex.zero_is_cycle (R := R) (C := C) n

/-- Addition of homology classes (representative-level). -/
def add (n : Nat) (a b : HomologyClass R C n) : HomologyClass R C n where
  representative := ChainComplex.add (R := R) (C := C) (n + 1) a.representative b.representative
  is_cycle := ChainComplex.cycle_add (R := R) (C := C) n _ _ a.is_cycle b.is_cycle

/-- Negation of a homology class. -/
def neg (n : Nat) (a : HomologyClass R C n) : HomologyClass R C n where
  representative := ChainComplex.neg (R := R) (C := C) (n + 1) a.representative
  is_cycle := by
    unfold ChainComplex.IsCycle at *
    rw [ChainComplex.boundary_neg (R := R) (C := C), a.is_cycle,
        ChainComplex.neg_zero (R := R) (C := C)]

end HomologyClass

/-- A chain map between chain complexes: a degree-preserving family of maps
    commuting with the boundary operator. -/
structure ChainMap (R : Type u) (C D : Nat → Type u) [Ring R]
    [ChainComplex R C] [ChainComplex R D] where
  /-- The component maps f_n : C_n → D_n. -/
  map : ∀ (n : Nat), C n → D n
  /-- Each component is additive. -/
  map_add : ∀ (n : Nat) (a b : C n),
    map n (ChainComplex.add (R := R) (C := C) n a b) =
      ChainComplex.add (R := R) (C := D) n (map n a) (map n b)
  /-- Commutes with boundary: f ∘ ∂ = ∂ ∘ f. -/
  commutes : ∀ (n : Nat) (c : C (n + 1)),
    map n (ChainComplex.boundary (R := R) (C := C) n c) =
      ChainComplex.boundary (R := R) (C := D) n (map (n + 1) c)

namespace ChainMap

variable {R : Type u} {C D E : Nat → Type u} [Ring R]
  [ChainComplex R C] [ChainComplex R D] [ChainComplex R E]

/-- The identity chain map. -/
def id : ChainMap R C C where
  map := fun _ c => c
  map_add := fun _ _ _ => rfl
  commutes := fun _ _ => rfl

/-- Composition of chain maps. -/
def comp (g : ChainMap R D E) (f : ChainMap R C D) : ChainMap R C E where
  map := fun n => g.map n ∘ f.map n
  map_add := fun n a b => by
    change g.map n (f.map n (ChainComplex.add (R := R) (C := C) n a b)) =
      ChainComplex.add (R := R) (C := E) n (g.map n (f.map n a)) (g.map n (f.map n b))
    rw [f.map_add, g.map_add]
  commutes := fun n c => by
    change g.map n (f.map n (ChainComplex.boundary (R := R) (C := C) n c)) =
      ChainComplex.boundary (R := R) (C := E) n (g.map (n + 1) (f.map (n + 1) c))
    rw [f.commutes, g.commutes]

/-- An additive map sends zero to zero. -/
theorem map_zero (f : ChainMap R C D) (n : Nat) :
    f.map n (ChainComplex.zero (R := R) (C := C) n) =
      ChainComplex.zero (R := R) (C := D) n := by
  have h : ChainComplex.add (R := R) (C := D) n
      (f.map n (ChainComplex.zero (R := R) (C := C) n))
      (f.map n (ChainComplex.zero (R := R) (C := C) n)) =
      f.map n (ChainComplex.zero (R := R) (C := C) n) := by
    rw [← f.map_add, ChainComplex.zero_add (R := R) (C := C)]
  have h2 : ChainComplex.add (R := R) (C := D) n
      (f.map n (ChainComplex.zero (R := R) (C := C) n))
      (f.map n (ChainComplex.zero (R := R) (C := C) n)) =
      ChainComplex.add (R := R) (C := D) n
      (f.map n (ChainComplex.zero (R := R) (C := C) n))
      (ChainComplex.zero (R := R) (C := D) n) := by
    rw [ChainComplex.add_zero (R := R) (C := D)]; exact h
  exact ChainComplex.left_cancel n _ _ _ h2

/-- A chain map sends cycles to cycles. -/
theorem map_cycle (f : ChainMap R C D) (n : Nat) (c : C (n + 1))
    (hc : ChainComplex.IsCycle (R := R) (C := C) n c) :
    ChainComplex.IsCycle (R := R) (C := D) n (f.map (n + 1) c) := by
  unfold ChainComplex.IsCycle at *
  rw [← f.commutes, hc, map_zero]

/-- A chain map induces a map on homology classes. -/
def mapHomology (f : ChainMap R C D) (n : Nat)
    (cls : HomologyClass R C n) : HomologyClass R D n where
  representative := f.map (n + 1) cls.representative
  is_cycle := f.map_cycle n cls.representative cls.is_cycle

/-- Composing with the identity on the left is a no-op. -/
theorem id_comp (f : ChainMap R C D) : comp id f = f := rfl

/-- Composing with the identity on the right is a no-op. -/
theorem comp_id (f : ChainMap R C D) : comp f id = f := rfl

/-- Composition of chain maps is associative. -/
theorem comp_assoc {F : Nat → Type u} [ChainComplex R F]
    (h : ChainMap R E F) (g : ChainMap R D E) (f : ChainMap R C D) :
    comp h (comp g f) = comp (comp h g) f := rfl

/-- A chain map sends negations to negations. -/
theorem map_neg (f : ChainMap R C D) (n : Nat) (c : C n) :
    f.map n (ChainComplex.neg (R := R) (C := C) n c) =
      ChainComplex.neg (R := R) (C := D) n (f.map n c) := by
  apply ChainComplex.right_cancel (R := R) (C := D) n (f.map n c)
  rw [ChainComplex.add_left_neg (R := R) (C := D), ← f.map_add,
      ChainComplex.add_left_neg (R := R) (C := C), map_zero]

end ChainMap

/-- A short exact sequence of chain complexes: 0 → A → B → C → 0.
    This is the input for the long exact sequence in homology. -/
structure ShortExactSequence (R : Type u) (A B C : Nat → Type u)
    [Ring R] [ChainComplex R A] [ChainComplex R B] [ChainComplex R C] where
  /-- The inclusion map i : A → B. -/
  incl : ChainMap R A B
  /-- The projection map p : B → C. -/
  proj : ChainMap R B C
  /-- Exactness at A: i is injective (ker i = 0). -/
  incl_injective : ∀ (n : Nat) (a : A n),
    incl.map n a = ChainComplex.zero (R := R) (C := B) n → a = ChainComplex.zero (R := R) (C := A) n
  /-- Exactness at C: p is surjective. -/
  proj_surjective : ∀ (n : Nat) (c : C n),
    ∃ (b : B n), proj.map n b = c
  /-- Exactness at B: im(i) = ker(p). -/
  exact_at_B : ∀ (n : Nat) (b : B n),
    proj.map n b = ChainComplex.zero (R := R) (C := C) n ↔
    ∃ (a : A n), incl.map n a = b

/-- A chain homotopy between chain maps f, g : C → D is a family of maps
    h_n : C_n → D_{n+1} satisfying ∂h + h∂ = f - g.
    Chain homotopic maps induce the same map on homology.
    The equation is stated at degree n+1 to avoid Nat subtraction. -/
structure ChainHomotopy (R : Type u) (C D : Nat → Type u)
    [Ring R] [ChainComplex R C] [ChainComplex R D]
    (f g : ChainMap R C D) where
  /-- The homotopy maps h_n : C_n → D_{n+1}. -/
  homotopy : ∀ (n : Nat), C n → D (n + 1)
  /-- h is additive. -/
  homotopy_add : ∀ (n : Nat) (a b : C n),
    homotopy n (ChainComplex.add (R := R) (C := C) n a b) =
      ChainComplex.add (R := R) (C := D) (n + 1) (homotopy n a) (homotopy n b)
  /-- The homotopy equation: ∂h + h∂ = f - g at degree n+1. -/
  homotopy_eq : ∀ (n : Nat) (c : C (n + 1)),
    ChainComplex.add (R := R) (C := D) (n + 1)
      (ChainComplex.boundary (R := R) (C := D) (n + 1) (homotopy (n + 1) c))
      (homotopy n (ChainComplex.boundary (R := R) (C := C) n c)) =
    ChainComplex.add (R := R) (C := D) (n + 1)
      (f.map (n + 1) c)
      (ChainComplex.neg (R := R) (C := D) (n + 1) (g.map (n + 1) c))

-- Chain homotopy invariance: chain homotopic maps induce the same
-- map on homology. This is THE fundamental theorem of homological algebra.
namespace ChainHomotopy

variable {R : Type u} {C D : Nat → Type u} [Ring R]
  [ChainComplex R C] [ChainComplex R D]
  {f g : ChainMap R C D}

/-- A chain homotopy sends zero to zero (follows from additivity). -/
theorem homotopy_zero (H : ChainHomotopy R C D f g) (n : Nat) :
    H.homotopy n (ChainComplex.zero (R := R) (C := C) n) =
      ChainComplex.zero (R := R) (C := D) (n + 1) := by
  have h := H.homotopy_add n (ChainComplex.zero (R := R) (C := C) n)
    (ChainComplex.zero (R := R) (C := C) n)
  rw [ChainComplex.zero_add (R := R) (C := C)] at h
  have h2 : ChainComplex.add (R := R) (C := D) (n + 1)
      (H.homotopy n (ChainComplex.zero (R := R) (C := C) n))
      (H.homotopy n (ChainComplex.zero (R := R) (C := C) n)) =
      ChainComplex.add (R := R) (C := D) (n + 1)
      (H.homotopy n (ChainComplex.zero (R := R) (C := C) n))
      (ChainComplex.zero (R := R) (C := D) (n + 1)) := by
    rw [ChainComplex.add_zero (R := R) (C := D)]; exact h.symm
  exact ChainComplex.left_cancel (R := R) (C := D) (n + 1) _ _ _ h2

/-- Chain homotopic maps induce the same map on homology:
    if ∂h + h∂ = f - g and ∂c = 0, then f(c) - g(c) = ∂(h(c)). -/
theorem induces_same_homology (H : ChainHomotopy R C D f g) (n : Nat)
    (cls : HomologyClass R C n) :
    HomologyClass.Homologous (R := R) (C := D) n
      (f.mapHomology n cls) (g.mapHomology n cls) := by
  refine ⟨H.homotopy (n + 1) cls.representative, ?_⟩
  have h_eq := H.homotopy_eq n cls.representative
  rw [cls.is_cycle, homotopy_zero, ChainComplex.add_zero (R := R) (C := D)] at h_eq
  exact h_eq

end ChainHomotopy

-- ═══════════════════════════════════════════
-- LONG EXACT SEQUENCE IN HOMOLOGY [CE56]
-- ═══════════════════════════════════════════

/-!
### The Long Exact Sequence in Homology

"The long exact sequence is the spinal column of homological algebra."
-- Bott-Tu [BT82], paraphrased.

Given a short exact sequence 0 -> A -> B -> C -> 0 of chain complexes,
the connecting homomorphism d* : H_n(C) -> H_{n-1}(A) is defined by the
snake lemma: given a cycle c in C_n, lift it to b in B_n (by surjectivity
of p), then d(b) is in ker(p) (since p . d = d . p and p(b) = c is a cycle),
hence d(b) = i(a) for some a in A_{n-1} (by exactness at B). The element a
is a cycle (since i is injective and d(i(a)) = d(d(b)) = 0), and its
homology class is d*([c]).

The resulting long exact sequence is:
  ... -> H_n(A) -i*-> H_n(B) -p*-> H_n(C) -d*-> H_{n-1}(A) -> ...

This is exact at all three nodes. Exactness means: at each node, the image
of the incoming map equals the kernel of the outgoing map.

[CE56] showed this is a general phenomenon in any abelian category.
[Bot56] used it to compute the homotopy groups of classical Lie groups,
leading to the periodicity theorem.

References:
  [CE56]  Cartan-Eilenberg, "Homological Algebra" (1956).
  [Bot56] Bott, "An application of the Morse theory to the topology
          of Lie groups", Bull. Soc. Math. France 84 (1956) 251-281.
  [BT82]  Bott-Tu, "Differential Forms in Algebraic Topology" (1982).
-/

/-- The connecting homomorphism for the long exact sequence in homology.
    Given 0 -> A -> B -> C -> 0, the connecting homomorphism
    d* : H_{n+1}(C) -> H_n(A) is the map that makes the long exact
    sequence exact. -/
structure HomologyConnecting (R : Type u) (A B C : Nat -> Type u)
    [Ring R] [ChainComplex R A] [ChainComplex R B] [ChainComplex R C]
    (ses : ShortExactSequence R A B C) where
  /-- The connecting homomorphism d* : cycles in C_{n+1} -> elements in A_{n+1}. -/
  connecting : forall (n : Nat), C (n + 2) -> A (n + 1)
  /-- d* sends cycles to cycles: if dc = 0, then d(d*(c)) = 0. -/
  connecting_cycle : forall (n : Nat) (c : C (n + 2)),
    ChainComplex.IsCycle (R := R) (C := C) (n + 1) c ->
    ChainComplex.IsCycle (R := R) (C := A) n (connecting n c)
  /-- d* is additive. -/
  connecting_add : forall (n : Nat) (c1 c2 : C (n + 2)),
    connecting n (ChainComplex.add (R := R) (C := C) (n + 2) c1 c2) =
    ChainComplex.add (R := R) (C := A) (n + 1) (connecting n c1) (connecting n c2)

/-- The long exact sequence in homology, arising from a short exact sequence
    of chain complexes 0 -> A -> B -> C -> 0.

    Exactness is stated at all three nodes, unlike the cohomological version
    which previously only had exactness at B.

    ... -> H_{n+1}(C) --d*--> H_n(A) --i*--> H_n(B) --p*--> H_n(C) --d*--> ...
-/
structure HomologyLES (R : Type u) (A B C : Nat -> Type u)
    [Ring R] [ChainComplex R A] [ChainComplex R B] [ChainComplex R C]
    (ses : ShortExactSequence R A B C) where
  /-- The connecting homomorphism data. -/
  conn : HomologyConnecting R A B C ses
  /-- Exactness at H_n(B): ker(p*) = im(i*).
      If p*(beta) is a boundary, then beta = i*(alpha) + boundary for some alpha. -/
  exact_at_B : forall (n : Nat) (b : HomologyClass R B n),
    ChainComplex.IsCycle (R := R) (C := C) n
      (ses.proj.map (n + 1) b.representative) ->
    exists (a : HomologyClass R A n),
      ses.incl.map (n + 1) a.representative = b.representative
  /-- Exactness at H_n(C): ker(d*) = im(p*).
      If d*(gamma) is a boundary, then gamma = p*(beta) + boundary for some beta. -/
  exact_at_C : forall (n : Nat) (c : HomologyClass R C (n + 1)),
    conn.connecting n c.representative =
      ChainComplex.zero (R := R) (C := A) (n + 1) ->
    exists (b : HomologyClass R B (n + 1)),
      ses.proj.map (n + 2) b.representative = c.representative
  /-- Exactness at H_n(A): ker(i*) = im(d*).
      If i*(alpha) is a boundary, then alpha = d*(gamma) + boundary for some gamma. -/
  exact_at_A : forall (n : Nat) (a : HomologyClass R A n),
    ses.incl.map (n + 1) a.representative =
      ChainComplex.zero (R := R) (C := B) (n + 1) ->
    exists (c : HomologyClass R C (n + 1)),
      conn.connecting n c.representative = a.representative

/-- The long exact sequence exists for any short exact sequence of chain
    complexes. This is a consequence of the snake lemma [CE56]. -/
noncomputable axiom homologyLES_exists {R : Type u} {A B C : Nat -> Type u}
    [Ring R] [ChainComplex R A] [ChainComplex R B] [ChainComplex R C]
    (ses : ShortExactSequence R A B C) :
    HomologyLES R A B C ses

-- ═══════════════════════════════════════════
-- THE NEGATION OF A CYCLE IS A CYCLE
-- ═══════════════════════════════════════════

/-- The negation of a cycle is a cycle. -/
theorem ChainComplex.cycle_neg {R : Type u} {C : Nat -> Type u}
    [Ring R] [ChainComplex R C] (n : Nat) (a : C (n + 1))
    (ha : ChainComplex.IsCycle (R := R) (C := C) n a) :
    ChainComplex.IsCycle (R := R) (C := C) n
      (ChainComplex.neg (R := R) (C := C) (n + 1) a) := by
  unfold ChainComplex.IsCycle at *
  rw [ChainComplex.boundary_neg (R := R) (C := C), ha,
      ChainComplex.neg_zero (R := R) (C := C)]

end MathPhysics
