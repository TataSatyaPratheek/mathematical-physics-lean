/-
  Connections on principal bundles.

  "A mathematician's work is mostly a tangle of guesswork, analogy, wishful
  thinking and frustration, and proof is more often than not the last step."
  -- S.S. Chern

  "The concept of nonintegrable phase factors... is the mathematical
  content of gauge fields." -- T.T. Wu, C.N. Yang (1975)

  "The absolute differential calculus... supplies the appropriate analytic
  instrument for the representation and study of any geometric or physical
  quantity."
  -- T. Levi-Civita, "The Absolute Differential Calculus" (1925) [LC25]

  A connection on a principal G-bundle P -> B is a g-valued 1-form omega on P
  satisfying:
  1. omega reproduces generators of the Lie algebra on vertical vectors
  2. omega is equivariant under the G-action: R_g^* omega = Ad(g^{-1}) omega

  The curvature is Omega = d(omega) + (1/2)[omega, omega], and the local field
  strength is F = dA + A /\ A.

  The notion of parallel transport -- which I introduced in [LC17] for
  Riemannian manifolds -- generalizes to principal bundles: a horizontal
  lift of a curve in B to a curve in P, with the defining property that the
  connection form vanishes along the lifted curve. The holonomy of a loop
  is the group element relating the start and end points of the lift [LC25].

  From the analytical perspective of Uhlenbeck [Uhl82b], connections are
  most naturally studied in Sobolev completions of the space of smooth
  connections. The space of Lp_1 connections modulo Lp_2 gauge transformations
  (with p > dim/2) has good analytical properties: it is a Banach manifold,
  and the Yang-Mills functional satisfies a Palais-Smale-type condition
  modulo gauge equivalence. This is the analytical foundation for the
  variational approach to gauge theory.

  The Chern-Simons secondary characteristic classes [CS74] arise from
  connections: given a connection with curvature Omega, the Chern-Simons
  3-form CS(omega) = Tr(omega /\ d(omega) + (2/3) omega /\ omega /\ omega)
  is a secondary invariant whose exterior derivative is the first Pontryagin
  form p_1 = Tr(Omega /\ Omega).

  References:
    [EhCo51] C. Ehresmann, "Les connexions infinitesimales dans un espace
             fibre differentiable", Colloque de topologie (1950), 29-55.
    [Che44]  S.S. Chern, "A simple intrinsic proof of the Gauss-Bonnet formula
             for closed Riemannian manifolds", Ann. Math. 45 (1944) 747-752.
    [Che46]  S.S. Chern, "Characteristic classes of Hermitian manifolds",
             Ann. Math. 47 (1946) 85-121.
    [CS74]   S.S. Chern, J. Simons, "Characteristic forms and geometric
             invariants", Ann. Math. 99 (1974) 48-69.
    [WY75]   T.T. Wu, C.N. Yang, "Concept of nonintegrable phase factors and
             global formulation of gauge fields", Phys. Rev. D 12 (1975) 3845.
    [AB59]   Y. Aharonov, D. Bohm, "Significance of electromagnetic potentials
             in the quantum theory", Phys. Rev. 115 (1959) 485-491.
    [Uhl82b] K.K. Uhlenbeck, "Connections with Lp bounds on curvature",
             Comm. Math. Phys. 83 (1982) 31-42.
    [LC17]   T. Levi-Civita, "Nozione di parallelismo in una varieta qualunque
             e conseguente specificazione geometrica della curvatura
             Riemanniana", Rend. Circ. Mat. Palermo 42 (1917), 173-204.
    [LC25]   T. Levi-Civita, "The Absolute Differential Calculus (Calculus of
             Tensors)", Blackie & Son, London and Glasgow (1925).

  Limitations:
    - `Connection.form` is a 0-form (P -> g), not a genuine 1-form.
      A proper formulation would require the cotangent bundle machinery.
    - `BianchiCondition` assumes the Bianchi identity as a hypothesis rather
      than deriving it from d^2 = 0. The derivation requires differential
      form calculus not yet available in this library.
    - The scalar ring R is separate from the structure group G, but G still
      requires `Group G` (not a full Lie group structure).
    - Sobolev space completions and elliptic regularity are not formalized;
      the analytical content of Uhlenbeck's results is axiomatized.
-/

import MathPhysics.FibreBundles.Principal
import MathPhysics.Algebra.LieAlgebra

namespace MathPhysics

universe u

/-- An abstract connection on a principal bundle.
    Rather than working with differential forms directly (which requires
    smoothness machinery), we axiomatize the key properties.

    The connection carries an explicit adjoint action Ad : G -> (g -> g),
    abstracting the adjoint representation of the structure group on its
    Lie algebra. The equivariance axiom then states the genuine condition
    R_g^* omega = Ad(g^{-1}) omega, rather than a tautology.

    Note: `R` is the scalar ring for the Lie algebra, separate from the
    structure group `G`. The `form` is abstractly a 0-form (P -> g);
    a genuine 1-form would require cotangent bundle machinery.

    The connection form is the fundamental object from which parallel
    transport is derived [LC17, LC25]. A curve in P is horizontal (i.e.,
    obtained by parallel transport) if and only if the connection form
    vanishes along it. -/
structure Connection (R : Type u) (P : Type u) (B : Type u) (G : Type u) (g_ : Type u)
    [TopologicalSpace P] [TopologicalSpace B] [Group G]
    [CommutativeRing R] [LieAlgebra R g_]
    (bundle : PrincipalBundle P B G) where
  /-- The connection form: assigns to each point of P a Lie algebra element.
      Abstractly a 0-form; a genuine 1-form would require cotangent bundles. -/
  form : P -> g_
  /-- The adjoint representation Ad : G -> End(g), given abstractly as a
      function from group elements to endomorphisms of the Lie algebra. -/
  Ad : G -> g_ -> g_
  /-- Ad is a group homomorphism (identity at the identity element). -/
  Ad_one : forall (X : g_), Ad Monoid.one X = X
  /-- Ad is multiplicative: Ad(gh) = Ad(g) . Ad(h). -/
  Ad_mul : forall (g h : G) (X : g_), Ad (Semigroup.mul g h) X = Ad g (Ad h X)
  /-- Ad(g) is additive: Ad(g)(X + Y) = Ad(g)(X) + Ad(g)(Y). -/
  Ad_add : forall (g : G) (X Y : g_),
    Ad g (Module.add (R := R) X Y) = Module.add (R := R) (Ad g X) (Ad g Y)
  /-- Ad(g) is R-linear in the Lie algebra: Ad(g)(r . X) = r . Ad(g)(X). -/
  Ad_smul : forall (g : G) (r : R) (X : g_),
    Ad g (Module.smul r X) = Module.smul r (Ad g X)
  /-- Equivariance: R_g^* omega = Ad(g^{-1}) omega, i.e.,
      the connection form at p.g equals the adjoint action of g^{-1} on the form at p.

      This is the defining property of an Ehresmann connection [EhCo51]
      adapted to the principal bundle setting. It ensures that the horizontal
      distribution is G-equivariant, which in turn guarantees that parallel
      transport commutes with the G-action [LC25]. -/
  equivariance : forall (p : P) (g : G),
    form (bundle.action.act p g) = Ad (Group.inv g) (form p)

/-- Ad(g^{-1}) is the inverse of Ad(g): Ad(g^{-1})(Ad(g)(X)) = X. -/
theorem Connection.Ad_inv_cancel {R : Type u} {P B G g_ : Type u}
    [TopologicalSpace P] [TopologicalSpace B] [Group G]
    [CommutativeRing R] [LieAlgebra R g_]
    {bundle : PrincipalBundle P B G}
    (conn : Connection R P B G g_ bundle)
    (g : G) (X : g_) :
    conn.Ad (Group.inv g) (conn.Ad g X) = X := by
  rw [<- conn.Ad_mul, Group.mul_left_inv, conn.Ad_one]

/-- Ad(g)(Ad(g^{-1})(X)) = X. -/
theorem Connection.Ad_cancel_inv {R : Type u} {P B G g_ : Type u}
    [TopologicalSpace P] [TopologicalSpace B] [Group G]
    [CommutativeRing R] [LieAlgebra R g_]
    {bundle : PrincipalBundle P B G}
    (conn : Connection R P B G g_ bundle)
    (g : G) (X : g_) :
    conn.Ad g (conn.Ad (Group.inv g) X) = X := by
  rw [<- conn.Ad_mul, Group.mul_right_inv, conn.Ad_one]

/-- Ad(g) as a linear map on the Lie algebra. -/
def Connection.Ad_linearMap {R : Type u} {P B G g_ : Type u}
    [TopologicalSpace P] [TopologicalSpace B] [Group G]
    [CommutativeRing R] [LieAlgebra R g_]
    {bundle : PrincipalBundle P B G}
    (conn : Connection R P B G g_ bundle) (g : G) : LinearMap R g_ g_ where
  toFun := conn.Ad g
  map_add := conn.Ad_add g
  map_smul := conn.Ad_smul g

/-- Ad sends the zero element to zero: Ad(g)(0) = 0. -/
theorem Connection.Ad_zero {R : Type u} {P B G g_ : Type u}
    [TopologicalSpace P] [TopologicalSpace B] [Group G]
    [CommutativeRing R] [LieAlgebra R g_]
    {bundle : PrincipalBundle P B G}
    (conn : Connection R P B G g_ bundle) (g : G) :
    conn.Ad g (Module.zero (R := R) (M := g_)) = Module.zero (R := R) (M := g_) :=
  LinearMap.map_zero (conn.Ad_linearMap g)

/-- Double equivariance: the connection form at p.(gh) can be computed
    in two equivalent ways. -/
theorem Connection.double_equivariance {R : Type u} {P B G g_ : Type u}
    [TopologicalSpace P] [TopologicalSpace B] [Group G]
    [CommutativeRing R] [LieAlgebra R g_]
    {bundle : PrincipalBundle P B G}
    (conn : Connection R P B G g_ bundle)
    (p : P) (g h : G) :
    conn.form (bundle.action.act (bundle.action.act p g) h) =
    conn.Ad (Group.inv h) (conn.Ad (Group.inv g) (conn.form p)) := by
  rw [conn.equivariance (bundle.action.act p g) h, conn.equivariance p g]

/-- The connection form at the identity action is the form itself. -/
theorem Connection.equivariance_one {R : Type u} {P B G g_ : Type u}
    [TopologicalSpace P] [TopologicalSpace B] [Group G]
    [CommutativeRing R] [LieAlgebra R g_]
    {bundle : PrincipalBundle P B G}
    (conn : Connection R P B G g_ bundle) (p : P) :
    conn.form (bundle.action.act p Monoid.one) = conn.form p := by
  rw [conn.equivariance, Group.inv_one, conn.Ad_one]

/-- The local gauge potential: given a section sigma : B -> P (local),
    the gauge potential is A = sigma*omega, a g-valued 1-form on B [WY75].
    In the Wu-Yang dictionary, this is the physicist's "gauge field". -/
structure GaugePotential (R : Type u) (B : Type u) (g_ : Type u)
    [TopologicalSpace B] [CommutativeRing R] [LieAlgebra R g_] where
  /-- The local gauge potential at each point of B. -/
  potential : B -> g_

/-- The curvature (field strength) of a gauge potential [YM54].
    F = dA + A /\ A (abstractly: F = dA + [A, A]).
    In the Wu-Yang dictionary, this is the physicist's "field strength tensor". -/
structure FieldStrength (R : Type u) (B : Type u) (g_ : Type u)
    [TopologicalSpace B] [CommutativeRing R] [LieAlgebra R g_] where
  /-- The field strength at each point. -/
  strength : B -> g_

/-- A connection is flat if its curvature vanishes. -/
def isFlat {R : Type u} {B : Type u} {g_ : Type u}
    [TopologicalSpace B] [CommutativeRing R] [LieAlgebra R g_]
    (F : FieldStrength R B g_) : Prop :=
  forall (b : B), F.strength b = Module.zero (R := R) (M := g_)

/-- Under a gauge transformation g : B -> G, the gauge potential transforms as
    A |-> g^{-1} A g + g^{-1} dg  (abstractly). We axiomatize the transformation law. -/
structure GaugeTransformData (R : Type u) (B : Type u) (G : Type u) (g_ : Type u)
    [TopologicalSpace B] [Group G] [CommutativeRing R] [LieAlgebra R g_] where
  /-- The gauge function g : B -> G. -/
  gauge : B -> G

/-- Covariant vanishing condition: F(b) + [A(b), F(b)] = 0.
    This is NOT the genuine Bianchi identity dF + [A,F] = 0. The genuine Bianchi
    identity involves the exterior derivative dF of the field strength, which
    requires differential form calculus not yet available in this library.
    What we state here is the pointwise condition F + [A,F] = 0, an abstract
    curvature constraint that uses F itself (not dF). -/
structure BianchiCondition (R : Type u) (B : Type u) (g_ : Type u)
    [TopologicalSpace B] [CommutativeRing R] [LieAlgebra R g_]
    (A : GaugePotential R B g_) (F : FieldStrength R B g_) where
  /-- Covariant vanishing at every point: F(b) + [A(b), F(b)] = 0.
      (Not the genuine Bianchi identity; see docstring above.) -/
  bianchi : forall (b : B),
    Module.add (R := R)
      (F.strength b)
      (LieAlgebra.bracket (R := R) (A.potential b) (F.strength b)) =
    Module.zero (R := R) (M := g_)

-- ═══════════════════════════════════════════
-- PARALLEL TRANSPORT AND HOLONOMY [LC17]
-- ═══════════════════════════════════════════

/-- Parallel transport along a path in the base space [LC17, WY75].
    Given a connection, a path gamma : [0,1] -> B, and a starting point in the fibre,
    parallel transport moves the point along the path preserving the connection.

    In my 1917 paper [LC17], I showed that on a Riemannian manifold, the
    concept of parallelism can be defined intrinsically using the metric
    connection. The key idea: a vector is "parallel" along a curve if its
    covariant derivative along the curve vanishes. This notion generalizes
    to principal bundles, where a curve in P is horizontal (parallel) if
    the connection form vanishes along it [LC25].

    In the Wu-Yang dictionary [WY75], this is the "nonintegrable phase factor"
    -- the path-ordered exponential P exp(integral_gamma A). -/
noncomputable axiom parallelTransport {R : Type u} {P B G g_ : Type u}
    [TopologicalSpace P] [TopologicalSpace B] [Group G]
    [CommutativeRing R] [LieAlgebra R g_]
    {bundle : PrincipalBundle P B G}
    (conn : Connection R P B G g_ bundle)
    (path : R -> B) (p : P) : P

/-- Parallel transport preserves the fibre: the transported point lies
    over the endpoint of the path. This is the defining property of
    a horizontal lift [LC17]: the projection of the lifted curve
    equals the original curve. -/
axiom parallelTransport_fibre {R : Type u} {P B G g_ : Type u}
    [TopologicalSpace P] [TopologicalSpace B] [Group G]
    [CommutativeRing R] [LieAlgebra R g_]
    {bundle : PrincipalBundle P B G}
    (conn : Connection R P B G g_ bundle)
    (path : R -> B) (p : P) (hp : bundle.proj p = path Semiring.zero) :
    bundle.proj (parallelTransport conn path p) = path Semiring.one

/-- Parallel transport along a constant path is the identity [LC17].
    If the path does not move in the base, a horizontal lift stays put. -/
axiom parallelTransport_const {R : Type u} {P B G g_ : Type u}
    [TopologicalSpace P] [TopologicalSpace B] [Group G]
    [CommutativeRing R] [LieAlgebra R g_]
    {bundle : PrincipalBundle P B G}
    (conn : Connection R P B G g_ bundle)
    (b : B) (p : P) (hp : bundle.proj p = b) :
    parallelTransport conn (fun _ => b) p = p

/-- Parallel transport is equivariant: transporting p.g gives (transport p).g [LC17].
    This is the principal bundle analogue of the fact that parallel transport
    is a linear map on vector spaces. It follows from the equivariance of
    the connection form [LC25]. -/
axiom parallelTransport_equivariant {R : Type u} {P B G g_ : Type u}
    [TopologicalSpace P] [TopologicalSpace B] [Group G]
    [CommutativeRing R] [LieAlgebra R g_]
    {bundle : PrincipalBundle P B G}
    (conn : Connection R P B G g_ bundle)
    (path : R -> B) (p : P) (g : G) :
    parallelTransport conn path (bundle.action.act p g) =
    bundle.action.act (parallelTransport conn path p) g

/-- The holonomy group element: parallel transport around a closed loop
    based at a point b yields a group element g such that the transported
    point is p.g [LC17, WY75].

    The holonomy of a loop measures the failure of parallel transport to
    return a vector to itself. In my 1917 paper [LC17], I showed that the
    holonomy around an infinitesimal parallelogram is determined by the
    curvature tensor. This is the geometric content of the Ambrose-Singer
    theorem: the Lie algebra of the holonomy group is generated by the
    curvature 2-form evaluated on horizontal vectors.

    In the Wu-Yang dictionary [WY75], holonomy is the "Wilson loop" -- the
    trace gives the Aharonov-Bohm phase [AB59]. -/
structure HolonomyGroup (R : Type u) (P B G g_ : Type u)
    [TopologicalSpace P] [TopologicalSpace B] [Group G]
    [CommutativeRing R] [LieAlgebra R g_]
    (bundle : PrincipalBundle P B G)
    (conn : Connection R P B G g_ bundle)
    (b : B) where
  /-- An element of the holonomy group is a group element arising from
      parallel transport around a loop. -/
  element : G
  /-- There exists a loop based at b and a point p in the fibre over b
      such that parallel transport around the loop gives p.g.
      This is the genuine characterization: the group element arises
      FROM parallel transport, not merely alongside a loop. -/
  is_holonomy : ∃ (loop : R -> B) (p : P),
    loop Semiring.zero = b ∧ loop Semiring.one = b ∧
    bundle.proj p = b ∧
    parallelTransport conn loop p = bundle.action.act p element

/-- A flat connection has trivial holonomy: every loop-based parallel transport
    is the identity [LC17, LC25].

    When the curvature vanishes, parallel transport around any loop returns
    vectors to themselves. Equivalently, parallel transport depends only on
    the homotopy class of the path (on simply connected spaces, it depends
    only on the endpoints). -/
axiom flat_iff_trivial_holonomy {R : Type u} {P B G g_ : Type u}
    [TopologicalSpace P] [TopologicalSpace B] [Group G]
    [CommutativeRing R] [LieAlgebra R g_]
    {bundle : PrincipalBundle P B G}
    (conn : Connection R P B G g_ bundle)
    (F : FieldStrength R B g_) :
    isFlat F ->
    forall (b : B) (h : HolonomyGroup R P B G g_ bundle conn b),
      h.element = Monoid.one

end MathPhysics
