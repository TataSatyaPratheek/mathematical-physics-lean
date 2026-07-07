/-
  Differential forms and de Rham cohomology.

  "Since the fabric of the universe is most perfect and the work of a most
  wise Creator, nothing at all takes place in the universe in which some
  rule of maximum or minimum does not appear."
  -- L. Euler, "Methodus inveniendi lineas curvas" [Eul44] (1744)

  "The boundary of a boundary is zero."
  -- J.A. Wheeler, in Misner, Thorne, Wheeler, "Gravitation" (1973), Box 15.1

  A k-form on M with values in R is modeled abstractly as an element
  of a graded algebra with an exterior derivative satisfying d^2 = 0.
  This identity d^2 = 0, which Wheeler called the most important identity
  in all of physics, underlies the Bianchi identity, charge conservation,
  and the consistency of Einstein's field equations [MTW73 Box 15.1].

  The exterior calculus provides the natural framework for the calculus
  of variations [Eul44, Eul55]. The Euler-Lagrange equation can be
  expressed as d(partial L / partial(dq)) - (partial L / partial q) dt = 0,
  where the language of forms makes the variational structure transparent.
  The condition d^2 = 0 ensures that the Euler-Lagrange equations are
  compatible with conservation laws (via Noether's theorem).

  From Maxwell's perspective, the exterior calculus is the natural language
  of electrodynamics. The electromagnetic field strength F is a 2-form,
  the gauge potential A is a 1-form, and the two pairs of Maxwell equations
  separate cleanly into geometric and physical halves:

    F = dA              (the field strength is the exterior derivative of
                         the potential -- the gauge-theoretic content)
    dF = 0              (the homogeneous Maxwell equations: no magnetic
                         monopoles and Faraday's law, automatic from d^2 = 0)
    d*F = J             (the inhomogeneous Maxwell equations: Gauss's law
                         and the Ampere-Maxwell law, the dynamical content)

  The identity dF = d(dA) = 0 is not a physical law to be verified but a
  mathematical identity -- the "boundary of a boundary is zero." The true
  physical content resides in d*F = J, relating the field to its sources.

  The graded Leibniz rule d(a ^ b) = da ^ b + (-1)^p a ^ db is
  the fundamental product rule for the exterior derivative. Due to
  dependent type issues with (p+q)+1 vs (p+1)+q vs p+(q+1) in Lean,
  we state it using HEq. This is not a limitation of the mathematics
  but of the type theory -- the computation is what matters [Eul48].

  References:
    [Eul44]  L. Euler, "Methodus inveniendi lineas curvas maximi minimive
             proprietate gaudentes", Lausanne & Geneva (1744).
    [Eul48]  L. Euler, "Introductio in analysin infinitorum", Lausanne (1748).
    [Eul55]  L. Euler, "Institutiones calculi differentialis", St. Petersburg
             Imperial Academy (1755).
    [Max65]  J.C. Maxwell, "A Dynamical Theory of the Electromagnetic Field",
             Phil. Trans. R. Soc. Lond. 155 (1865) 459-512.
    [Car22]  E. Cartan, "Sur les espaces generalises et la theorie de la
             relativite", C. R. Acad. Sci. Paris 174 (1922) 734-737.
    [MTW73]  C.W. Misner, K.S. Thorne, J.A. Wheeler, "Gravitation",
             W.H. Freeman (1973), Box 15.1 and Part IV.
-/

import MathPhysics.Algebra.Ring
import MathPhysics.Algebra.Module

namespace MathPhysics

universe u

/-- Abstract graded algebra of differential forms.
    Omega^k(M, R) is axiomatized with wedge product and exterior derivative.

    The axioms encode the COMPUTABLE content of the exterior calculus:
    d^2 = 0, graded commutativity, the Leibniz rule, and associativity.
    Every identity in the calculus of differential forms must ultimately
    reduce to computations with these axioms [Eul48]. -/
class DifferentialForms (R : Type u) (Ω : Nat → Type u)
    [CommutativeRing R] where
  -- Module structure on each degree
  add : ∀ (k : Nat), Ω k → Ω k → Ω k
  zero : ∀ (k : Nat), Ω k
  neg : ∀ (k : Nat), Ω k → Ω k
  smul : ∀ (k : Nat), R → Ω k → Ω k
  add_assoc : ∀ (k : Nat) (a b c : Ω k), add k (add k a b) c = add k a (add k b c)
  zero_add : ∀ (k : Nat) (a : Ω k), add k (zero k) a = a
  add_zero : ∀ (k : Nat) (a : Ω k), add k a (zero k) = a
  add_comm : ∀ (k : Nat) (a b : Ω k), add k a b = add k b a
  add_left_neg : ∀ (k : Nat) (a : Ω k), add k (neg k a) a = zero k
  -- Wedge product: Ω^p x Ω^q -> Ω^(p+q)
  wedge : ∀ (p q : Nat), Ω p → Ω q → Ω (p + q)
  -- Exterior derivative: d : Ω^k -> Ω^(k+1)
  d : ∀ (k : Nat), Ω k → Ω (k + 1)
  -- d is R-linear
  d_add : ∀ (k : Nat) (a b : Ω k), d k (add k a b) = add (k+1) (d k a) (d k b)
  d_smul : ∀ (k : Nat) (r : R) (a : Ω k), d k (smul k r a) = smul (k+1) r (d k a)
  -- d^2 = 0: THE fundamental identity [MTW73].
  -- "The boundary of a boundary is zero." -- Wheeler
  d_squared : ∀ (k : Nat) (a : Ω k), d (k+1) (d k a) = zero (k+2)
  -- Wedge product distributivity and linearity
  wedge_add_left : ∀ (p q : Nat) (a b : Ω p) (c : Ω q),
    wedge p q (add p a b) c = add (p + q) (wedge p q a c) (wedge p q b c)
  wedge_add_right : ∀ (p q : Nat) (a : Ω p) (b c : Ω q),
    wedge p q a (add q b c) = add (p + q) (wedge p q a b) (wedge p q a c)
  wedge_smul_left : ∀ (p q : Nat) (r : R) (a : Ω p) (b : Ω q),
    wedge p q (smul p r a) b = smul (p + q) r (wedge p q a b)
  wedge_zero_left : ∀ (p q : Nat) (b : Ω q),
    wedge p q (zero p) b = zero (p + q)
  wedge_zero_right : ∀ (p q : Nat) (a : Ω p),
    wedge p q a (zero q) = zero (p + q)
  -- Scalar multiplication distributes over addition and absorbs zero
  smul_add : ∀ (k : Nat) (r : R) (a b : Ω k),
    smul k r (add k a b) = add k (smul k r a) (smul k r b)
  smul_zero : ∀ (k : Nat) (r : R), smul k r (zero k) = zero k
  -- Graded commutativity: alpha ^ beta = (-1)^{pq} beta ^ alpha.
  -- Since p+q = q+p is not definitional in Lean, we use HEq.
  -- The sign (-1)^{pq} is encoded via `neg`: when pq is odd, we negate.
  wedge_anticomm : ∀ (p q : Nat) (a : Ω p) (b : Ω q),
    HEq (wedge p q a b)
      (if p * q % 2 = 0
       then wedge q p b a
       else neg (q + p) (wedge q p b a))
  -- Associativity of wedge product (HEq due to (p+q)+r = p+(q+r))
  -- This is a genuine algebraic identity, not a type-theoretic convenience.
  -- "All operations of analysis should be reduced to calculations." -- Euler [Eul48]
  wedge_assoc : ∀ (p q r : Nat) (a : Ω p) (b : Ω q) (c : Ω r),
    HEq (wedge (p+q) r (wedge p q a b) c) (wedge p (q+r) a (wedge q r b c))
  -- THE GRADED LEIBNIZ RULE: d(alpha ^ beta) = d(alpha) ^ beta + (-1)^p alpha ^ d(beta).
  -- This is stated with HEq because (p+q)+1, (p+1)+q, and p+(q+1) are
  -- propositionally but not definitionally equal as Nat.
  --
  -- This is the product rule for the exterior derivative -- the analogue of
  -- the Leibniz rule d(fg) = (df)g + f(dg) for ordinary derivatives [Eul55].
  -- Without this rule, the exterior calculus has no product structure, and
  -- the Cartan structure equations cannot be derived.
  d_wedge_leibniz : ∀ (p q : Nat) (a : Ω p) (b : Ω q),
    HEq (d (p + q) (wedge p q a b))
      (add ((p + q) + 1)
        (Nat.add_right_comm p q 1 ▸ wedge (p + 1) q (d p a) b)
        (if p % 2 = 0
         then Nat.add_assoc p q 1 ▸ wedge p (q + 1) a (d q b)
         else neg ((p + q) + 1)
           (Nat.add_assoc p q 1 ▸ wedge p (q + 1) a (d q b))))
  -- Consequence: d sends wedge products of closed forms to zero.
  -- This follows from the Leibniz rule when da = 0 and db = 0.
  d_wedge_closed : ∀ (p q : Nat) (a : Ω p) (b : Ω q),
    d p a = zero (p + 1) → d q b = zero (q + 1) →
    d (p + q) (wedge p q a b) = zero ((p + q) + 1)

namespace DifferentialForms

variable {R : Type u} {Ω : Nat → Type u} [CommutativeRing R] [DifferentialForms R Ω]

/-- A closed form: d(omega) = 0.
    "The vanishing of the exterior derivative is the integrability condition
    for the existence of a potential." -- This is Euler's insight [Eul44]
    applied to differential forms: a closed 1-form is locally exact. -/
def IsClosed (k : Nat) (omega : Ω k) : Prop :=
  d (R := R) (Ω := Ω) k omega = zero (R := R) (Ω := Ω) (k + 1)

/-- An exact form in degree k+1: omega = d(eta) for some eta in Omega^k.
    We index by k so that eta : Ω k and d(eta) : Omega (k+1) use plain Eq,
    avoiding the Nat subtraction + HEq anti-pattern. -/
def IsExact (k : Nat) (omega : Ω (k + 1)) : Prop :=
  ∃ (eta : Ω k), d (R := R) (Ω := Ω) k eta = omega

/-- Every exact form is closed: d(d(omega)) = 0 by d^2 = 0.
    This is the de Rham complex property: im(d) subset ker(d).
    The CONVERSE (every closed form is exact) is the Poincare lemma,
    which holds only on contractible domains. -/
theorem exact_is_closed (k : Nat) (omega : Ω (k + 1))
    (eta : Ω k)
    (h : d (R := R) (Ω := Ω) k eta = omega) :
    IsClosed (R := R) (Ω := Ω) (k + 1) omega := by
  unfold IsClosed
  rw [← h]
  exact d_squared (R := R) (Ω := Ω) k eta

/-- Left cancellation for graded forms. -/
private theorem left_cancel (n : Nat) (x y z : Ω n)
    (h : add (R := R) (Ω := Ω) n x y = add (R := R) (Ω := Ω) n x z) : y = z := by
  have : add (R := R) (Ω := Ω) n (neg (R := R) (Ω := Ω) n x)
      (add (R := R) (Ω := Ω) n x y) =
      add (R := R) (Ω := Ω) n (neg (R := R) (Ω := Ω) n x)
      (add (R := R) (Ω := Ω) n x z) := by rw [h]
  rw [← add_assoc (R := R) (Ω := Ω), ← add_assoc (R := R) (Ω := Ω),
      add_left_neg (R := R) (Ω := Ω), zero_add (R := R) (Ω := Ω),
      zero_add (R := R) (Ω := Ω)] at this
  exact this

/-- Right cancellation for graded forms. -/
private theorem right_cancel (n : Nat) (x y z : Ω n)
    (h : add (R := R) (Ω := Ω) n y x = add (R := R) (Ω := Ω) n z x) : y = z := by
  apply left_cancel (R := R) (Ω := Ω) n x
  rw [add_comm (R := R) (Ω := Ω), add_comm (R := R) (Ω := Ω) n x z]; exact h

/-- d sends the zero form to zero: d(0) = 0.
    Proof by the algebraic trick: d(0) + d(0) = d(0+0) = d(0),
    so d(0) = 0 by cancellation. A computation, not a definition! [Eul48] -/
theorem d_zero (k : Nat) :
    d (R := R) (Ω := Ω) k (zero (R := R) (Ω := Ω) k : Ω k) =
      zero (R := R) (Ω := Ω) (k + 1) := by
  apply right_cancel (R := R) (Ω := Ω) (k+1)
    (d (R := R) (Ω := Ω) k (zero (R := R) (Ω := Ω) k))
  rw [← d_add (R := R) (Ω := Ω), zero_add (R := R) (Ω := Ω),
      zero_add (R := R) (Ω := Ω)]

/-- d sends negation to negation: d(-omega) = -d(omega). -/
theorem d_neg (k : Nat) (omega : Ω k) :
    d (R := R) (Ω := Ω) k (neg (R := R) (Ω := Ω) k omega) =
      neg (R := R) (Ω := Ω) (k + 1) (d (R := R) (Ω := Ω) k omega) := by
  apply right_cancel (R := R) (Ω := Ω) (k + 1) (d (R := R) (Ω := Ω) k omega)
  rw [add_left_neg (R := R) (Ω := Ω), ← d_add (R := R) (Ω := Ω),
      add_left_neg (R := R) (Ω := Ω), d_zero (R := R) (Ω := Ω)]

/-- The sum of two closed forms is closed. -/
theorem sum_closed (k : Nat) (omega1 omega2 : Ω k)
    (h1 : IsClosed (R := R) (Ω := Ω) k omega1)
    (h2 : IsClosed (R := R) (Ω := Ω) k omega2) :
    IsClosed (R := R) (Ω := Ω) k (add (R := R) (Ω := Ω) k omega1 omega2) := by
  unfold IsClosed at *
  rw [d_add (R := R) (Ω := Ω), h1, h2, zero_add (R := R) (Ω := Ω)]

/-- The negation of zero is zero in graded forms. -/
theorem neg_zero (k : Nat) :
    neg (R := R) (Ω := Ω) k (zero (R := R) (Ω := Ω) k : Ω k) =
      zero (R := R) (Ω := Ω) k := by
  apply right_cancel (R := R) (Ω := Ω) k (zero (R := R) (Ω := Ω) k)
  rw [add_left_neg (R := R) (Ω := Ω), zero_add (R := R) (Ω := Ω)]

/-- Double negation: -(-omega) = omega. -/
theorem neg_neg (k : Nat) (omega : Ω k) :
    neg (R := R) (Ω := Ω) k (neg (R := R) (Ω := Ω) k omega) = omega := by
  apply left_cancel (R := R) (Ω := Ω) k (neg (R := R) (Ω := Ω) k omega)
  rw [add_left_neg (R := R) (Ω := Ω)]
  rw [add_comm (R := R) (Ω := Ω), add_left_neg (R := R) (Ω := Ω)]

/-- a + (-a) = 0 for graded forms. -/
theorem add_right_neg (k : Nat) (omega : Ω k) :
    add (R := R) (Ω := Ω) k omega (neg (R := R) (Ω := Ω) k omega) =
    zero (R := R) (Ω := Ω) k := by
  rw [add_comm (R := R) (Ω := Ω)]; exact add_left_neg (R := R) (Ω := Ω) k omega

/-- Subtraction of differential forms: omega1 - omega2 := omega1 + (-omega2). -/
def sub (k : Nat) (omega1 omega2 : Ω k) : Ω k :=
  add (R := R) (Ω := Ω) k omega1 (neg (R := R) (Ω := Ω) k omega2)

/-- The exterior derivative respects subtraction: d(omega1 - omega2) = d(omega1) - d(omega2). -/
theorem d_sub (k : Nat) (omega1 omega2 : Ω k) :
    d (R := R) (Ω := Ω) k (sub (R := R) (Ω := Ω) k omega1 omega2) =
    sub (R := R) (Ω := Ω) (k + 1) (d (R := R) (Ω := Ω) k omega1)
      (d (R := R) (Ω := Ω) k omega2) := by
  show d (R := R) k (add (R := R) k omega1 (neg (R := R) k omega2)) =
    add (R := R) (k + 1) (d (R := R) k omega1) (neg (R := R) (k + 1) (d (R := R) k omega2))
  rw [d_add (R := R) (Ω := Ω), d_neg (R := R) (Ω := Ω)]

/-- omega - omega = 0. -/
theorem sub_self (k : Nat) (omega : Ω k) :
    sub (R := R) (Ω := Ω) k omega omega = zero (R := R) (Ω := Ω) k :=
  add_right_neg (R := R) (Ω := Ω) k omega

/-- The negation of a closed form is closed. -/
theorem neg_closed (k : Nat) (omega : Ω k) (h : IsClosed (R := R) (Ω := Ω) k omega) :
    IsClosed (R := R) (Ω := Ω) k (neg (R := R) (Ω := Ω) k omega) := by
  unfold IsClosed at *
  rw [d_neg (R := R) (Ω := Ω), h, neg_zero (R := R) (Ω := Ω)]

/-- The wedge product of a closed p-form and a closed q-form is closed.
    This is a consequence of the Leibniz rule: when da = 0 and db = 0,
    d(a ^ b) = (da) ^ b + (-1)^p a ^ (db) = 0 + 0 = 0.
    Alternatively stated via the d_wedge_closed axiom. -/
theorem wedge_closed (p q : Nat) (a : Ω p) (b : Ω q)
    (ha : IsClosed (R := R) (Ω := Ω) p a)
    (hb : IsClosed (R := R) (Ω := Ω) q b) :
    IsClosed (R := R) (Ω := Ω) (p + q) (wedge (R := R) (Ω := Ω) p q a b) := by
  unfold IsClosed at *
  exact d_wedge_closed (R := R) (Ω := Ω) p q a b ha hb

/-- Extract the graded additive abelian group structure from differential forms.
    This is a def (not an instance) to avoid creating diamonds. -/
def differentialFormsToGradedAddCommGroup (R : Type u) (Ω : Nat → Type u)
    [CommutativeRing R] [DifferentialForms R Ω] : GradedAddCommGroup Ω where
  add := DifferentialForms.add (R := R)
  zero := DifferentialForms.zero (R := R)
  neg := DifferentialForms.neg (R := R)
  add_assoc := DifferentialForms.add_assoc (R := R)
  zero_add := DifferentialForms.zero_add (R := R)
  add_zero := DifferentialForms.add_zero (R := R)
  add_comm := DifferentialForms.add_comm (R := R)
  add_left_neg := DifferentialForms.add_left_neg (R := R)

end DifferentialForms

/-- A closed differential form: a form omega with d(omega) = 0.
    This is NOT a de Rham cohomology class -- it is merely a representative.
    For actual cohomology (closed forms modulo exact forms), see
    `CohomologyClass` in `Cohomology.lean`, which quotients by coboundaries,
    or `DeRhamCohomologyClass` which specializes it to differential forms. -/
structure ClosedForm (R : Type u) (Ω : Nat → Type u)
    [CommutativeRing R] [DifferentialForms R Ω] (k : Nat) where
  representative : Ω k
  is_closed : DifferentialForms.IsClosed (R := R) (Ω := Ω) k representative

namespace ClosedForm

variable {R : Type u} {Ω : Nat → Type u} [CommutativeRing R] [DifferentialForms R Ω]

/-- The zero closed form. -/
def zero (k : Nat) : ClosedForm R Ω k where
  representative := DifferentialForms.zero (R := R) (Ω := Ω) k
  is_closed := DifferentialForms.d_zero (R := R) (Ω := Ω) k

/-- Sum of two closed forms. -/
def add (k : Nat) (omega1 omega2 : ClosedForm R Ω k) : ClosedForm R Ω k where
  representative := DifferentialForms.add (R := R) (Ω := Ω) k omega1.representative omega2.representative
  is_closed := DifferentialForms.sum_closed (R := R) (Ω := Ω) k
    omega1.representative omega2.representative omega1.is_closed omega2.is_closed

/-- Negation of a closed form. -/
def neg (k : Nat) (omega : ClosedForm R Ω k) : ClosedForm R Ω k where
  representative := DifferentialForms.neg (R := R) (Ω := Ω) k omega.representative
  is_closed := DifferentialForms.neg_closed (R := R) (Ω := Ω) k
    omega.representative omega.is_closed

/-- Scalar multiple of a closed form is closed. -/
def smul (k : Nat) (r : R) (omega : ClosedForm R Ω k) : ClosedForm R Ω k where
  representative := DifferentialForms.smul (R := R) (Ω := Ω) k r omega.representative
  is_closed := by
    unfold DifferentialForms.IsClosed
    rw [DifferentialForms.d_smul (R := R) (Ω := Ω) k r omega.representative, omega.is_closed]
    exact DifferentialForms.smul_zero (R := R) (Ω := Ω) (k + 1) r

/-- Wedge product of two closed forms is closed.
    This uses the d_wedge_closed axiom (a consequence of the Leibniz rule). -/
def wedge_prod (p q : Nat) (a : ClosedForm R Ω p) (b : ClosedForm R Ω q) :
    ClosedForm R Ω (p + q) where
  representative := DifferentialForms.wedge (R := R) (Ω := Ω) p q
    a.representative b.representative
  is_closed := DifferentialForms.wedge_closed (R := R) (Ω := Ω) p q
    a.representative b.representative a.is_closed b.is_closed

end ClosedForm

/-- An exact differential form in degree k+1: a form eta = d(omega) for some omega in Omega^k.
    Indexed by k so that eta : Omega (k+1) and omega : Ω k use plain Eq. -/
structure ExactForm (R : Type u) (Ω : Nat → Type u)
    [CommutativeRing R] [DifferentialForms R Ω] (k : Nat) where
  /-- The exact form in degree k+1. -/
  representative : Ω (k + 1)
  /-- A primitive whose exterior derivative equals the representative. -/
  primitive : Ω k
  /-- d(primitive) = representative. -/
  is_exact : DifferentialForms.d (R := R) (Ω := Ω) k primitive = representative

namespace ExactForm

variable {R : Type u} {Ω : Nat → Type u} [CommutativeRing R] [DifferentialForms R Ω]
  {k : Nat}

/-- Every exact form is closed: d(d(omega)) = 0 by d^2 = 0. -/
theorem is_closed (eta : ExactForm R Ω k) :
    DifferentialForms.IsClosed (R := R) (Ω := Ω) (k + 1) eta.representative := by
  unfold DifferentialForms.IsClosed
  rw [← eta.is_exact]
  exact DifferentialForms.d_squared (R := R) (Ω := Ω) k eta.primitive

/-- An exact form gives a closed form (in degree k+1). -/
def toClosedForm (eta : ExactForm R Ω k) : ClosedForm R Ω (k + 1) where
  representative := eta.representative
  is_closed := eta.is_closed

/-- The sum of two exact forms is exact. -/
def add (eta1 eta2 : ExactForm R Ω k) : ExactForm R Ω k where
  representative := DifferentialForms.add (R := R) (Ω := Ω) (k + 1)
    eta1.representative eta2.representative
  primitive := DifferentialForms.add (R := R) (Ω := Ω) k eta1.primitive eta2.primitive
  is_exact := by
    rw [DifferentialForms.d_add (R := R) (Ω := Ω), eta1.is_exact, eta2.is_exact]

end ExactForm

-- =============================================
-- INTERIOR PRODUCT (CONTRACTION)
-- =============================================

/-- The interior product (contraction) of a vector with a differential form.
    iota_X : Omega^k -> Omega^(k-1) for k >= 1.
    We use the indexing convention: iota_X takes Omega^(k+1) to Omega^k,
    avoiding subtraction on Nat.

    The interior product is an antiderivation of degree -1:
    iota_X(alpha ^ beta) = (iota_X alpha) ^ beta + (-1)^p alpha ^ (iota_X beta)

    Together with d and L_X (the Lie derivative), the interior product
    satisfies Cartan's magic formula: L_X = d iota_X + iota_X d.
    This formula expresses the Lie derivative in terms of the two
    fundamental operations d and iota, and is the bridge between
    the exterior calculus and the calculus of variations [Eul44]. -/
class InteriorProduct (R : Type u) (Ω : Nat → Type u)
    [CommutativeRing R] [DifferentialForms R Ω] where
  /-- The interior product: iota_X : Omega^(k+1) -> Omega^k. -/
  iota : ∀ (k : Nat), Ω (k + 1) → Ω k
  /-- Interior product is R-linear in the form argument. -/
  iota_add : ∀ (k : Nat) (a b : Ω (k + 1)),
    iota k (DifferentialForms.add (R := R) (Ω := Ω) (k + 1) a b) =
    DifferentialForms.add (R := R) (Ω := Ω) k (iota k a) (iota k b)
  /-- iota applied twice gives zero: iota_X(iota_X(omega)) = 0.
      This is the contraction analogue of d^2 = 0. -/
  iota_squared : ∀ (k : Nat) (a : Ω (k + 2)),
    iota k (iota (k + 1) a) = DifferentialForms.zero (R := R) (Ω := Ω) k
  /-- iota sends the zero form to zero. -/
  iota_zero : ∀ (k : Nat),
    iota k (DifferentialForms.zero (R := R) (Ω := Ω) (k + 1)) =
    DifferentialForms.zero (R := R) (Ω := Ω) k

-- =============================================
-- CARTAN'S MAGIC FORMULA
-- =============================================

/-- The Lie derivative on forms: L_X : Omega^k -> Omega^k.
    Defined via Cartan's magic formula: L_X = d iota_X + iota_X d.
    This connects the exterior calculus to the infinitesimal symmetries
    that appear in the variational calculus [Eul44, Noe18]. -/
class LieDerivativeOnForms (R : Type u) (Ω : Nat → Type u)
    [CommutativeRing R] [DifferentialForms R Ω] [InteriorProduct R Ω] where
  /-- The Lie derivative L_X on k-forms. -/
  lieD : ∀ (k : Nat), Ω k → Ω k
  /-- Cartan's magic formula: L_X = d o iota_X + iota_X o d.
      This is the fundamental identity connecting the exterior derivative,
      interior product, and Lie derivative. -/
  cartan_formula : ∀ (k : Nat) (omega : Ω (k + 1)),
    lieD (k + 1) omega =
    DifferentialForms.add (R := R) (Ω := Ω) (k + 1)
      (DifferentialForms.d (R := R) (Ω := Ω) k (InteriorProduct.iota (R := R) k omega))
      (InteriorProduct.iota (R := R) (k + 1)
        (DifferentialForms.d (R := R) (Ω := Ω) (k + 1) omega))
  /-- The Lie derivative commutes with d: L_X o d = d o L_X.
      This is a consequence of Cartan's formula and d^2 = 0. -/
  lieD_commutes_d : ∀ (k : Nat) (omega : Ω k),
    DifferentialForms.d (R := R) (Ω := Ω) k (lieD k omega) =
    lieD (k + 1) (DifferentialForms.d (R := R) (Ω := Ω) k omega)

end MathPhysics
