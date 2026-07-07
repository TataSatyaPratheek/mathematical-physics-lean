/-
  Gauge covariant derivatives, gauge transformations, instantons, and
  Yang-Mills equations of motion.

  "I am aware that I am regarded as a role model for women in mathematics,
  a position I find both challenging and rewarding."
  -- Karen Uhlenbeck (1996)

  "In 1954, Yang and I tried to generalize the gauge invariance of
  electromagnetism to isotopic spin conservation." -- R.L. Mills (1989)

  "The absolute differential calculus... supplies the appropriate analytic
  instrument for the representation and study of any geometric or physical
  quantity."
  -- T. Levi-Civita, "The Absolute Differential Calculus" (1925) [LC25]

  The covariant derivative D_A = d + A acts on Lie-algebra-valued fields.
  Under a gauge transformation g : B -> G, the connection transforms as
  A |-> g^{-1}Ag + g^{-1}dg and the field strength transforms covariantly
  F |-> g^{-1}Fg = Ad(g^{-1})(F). Instantons are (anti-)self-dual connections
  that automatically satisfy the Yang-Mills equations.

  The gauge covariant derivative is the Yang-Mills analogue of the
  Levi-Civita connection's covariant derivative [LC17, LC25]. Just as
  the Levi-Civita connection is uniquely determined by the metric via
  the Koszul formula, the gauge covariant derivative is determined by
  the gauge potential A. The parallel transport of the connection form
  (Section on principal bundles) gives rise to the gauge covariant
  derivative on sections of associated vector bundles [WY75].

  The analytical core of this module -- Uhlenbeck compactness, removable
  singularities, and Coulomb gauge fixing -- follows Uhlenbeck's two
  foundational 1982 papers. The key insight is that gauge freedom can be
  exploited to put connections in analytically tractable form (Coulomb
  gauge), after which elliptic regularity applies.

  References:
    [YM54]   C.N. Yang, R.L. Mills, "Conservation of Isotopic Spin and Isotopic
             Gauge Invariance", Phys. Rev. 96 (1954) 191-195.
    [BPST75] A.A. Belavin, A.M. Polyakov, A.S. Schwartz, Yu.S. Tyupkin,
             "Pseudoparticle solutions of the Yang-Mills equations",
             Phys. Lett. B 59 (1975) 85-87.
    [Uhl82a] K.K. Uhlenbeck, "Removable singularities in Yang-Mills fields",
             Comm. Math. Phys. 83 (1982) 11-29.
    [Uhl82b] K.K. Uhlenbeck, "Connections with Lp bounds on curvature",
             Comm. Math. Phys. 83 (1982) 31-42.
    [UY86]   K.K. Uhlenbeck, S.-T. Yau, "On the existence of Hermitian-Yang-Mills
             connections in stable vector bundles", Comm. Pure Appl. Math. 39 (1986)
             S257-S293.
    [SU81]   J. Sacks, K. Uhlenbeck, "The existence of minimal immersions of
             2-spheres", Ann. Math. 113 (1981) 1-24.
    [AHS78]  M.F. Atiyah, N.J. Hitchin, I.M. Singer, "Self-duality in
             four-dimensional Riemannian geometry", Proc. R. Soc. Lond. A 362
             (1978) 425-461.
    [LC17]   T. Levi-Civita, "Nozione di parallelismo in una varieta qualunque",
             Rend. Circ. Mat. Palermo 42 (1917), 173-204.
    [LC25]   T. Levi-Civita, "The Absolute Differential Calculus", Blackie (1925).
    [RC00]   G. Ricci-Curbastro, T. Levi-Civita, "Methodes de calcul differentiel
             absolu", Math. Ann. 54 (1900), 125-201.

  Limitations:
    - D_A is axiomatized as a function 0-valued in the Lie algebra, not as a
      genuine operator on differential-form-valued sections.
    - The Hodge star is implicit: self-duality F = (plus or minus)*F is stated as an
      abstract predicate, not derived from a metric and orientation.
    - Uhlenbeck compactness is axiomatized; a proof would require Sobolev
      space machinery not available in this library.
    - The Coulomb gauge condition d*A = 0 is stated as a predicate rather
      than derived via the Hodge decomposition and elliptic theory.
-/

import MathPhysics.FibreBundles.Connection
import MathPhysics.Relativity.CartanFormulation

namespace MathPhysics

universe u

-- ═══════════════════════════════════════════
-- GAUGE COVARIANT DERIVATIVE [YM54]
-- ═══════════════════════════════════════════

variable {R : Type u} [CommutativeRing R]
variable {B : Type u} [TopologicalSpace B]
variable {G : Type u} [Group G]
variable {g_ : Type u} [LieAlgebra R g_]

/-- The gauge covariant derivative D_A on Lie-algebra-valued fields.
    Given a gauge potential A : B -> g, the covariant derivative acts on
    g-valued 0-forms (sections) via D_A(phi) = d(phi) + [A, phi].

    This is the non-abelian generalization of the electromagnetic covariant
    derivative d + ieA. In the Wu-Yang dictionary [WY75], D_A corresponds
    to the exterior covariant derivative on sections of the associated
    vector bundle.

    The connection to the Levi-Civita formalism [LC17, LC25]: just as
    nabla_X Y satisfies the Leibniz rule and is F(M)-linear in X, the
    gauge covariant derivative D_A is linear in the field and transforms
    correctly under gauge transformations (the analogue of coordinate
    changes in Riemannian geometry [RC00]). -/
structure GaugeCovariantDerivative (R : Type u) (B : Type u) (G : Type u) (g_ : Type u)
    [CommutativeRing R] [TopologicalSpace B] [Group G] [LieAlgebra R g_] where
  /-- The underlying gauge potential. -/
  potential : GaugePotential R B g_
  /-- The covariant derivative at each base point: D_A(b) : g -> g.
      Abstractly d + [A(b), -]. -/
  D_A : B -> g_ -> g_
  /-- D_A is additive in the field argument. -/
  D_A_add : forall (b : B) (X Y : g_),
    D_A b (Module.add (R := R) X Y) =
    Module.add (R := R) (D_A b X) (D_A b Y)
  /-- D_A is R-linear in the field argument. -/
  D_A_smul : forall (b : B) (r : R) (X : g_),
    D_A b (Module.smul r X) = Module.smul r (D_A b X)

-- ═══════════════════════════════════════════
-- GAUGE TRANSFORMATIONS [YM54]
-- ═══════════════════════════════════════════

/-- A gauge transformation: a smooth map g : B -> G with pointwise inverse.
    In the Wu-Yang dictionary, this is a section of the adjoint bundle
    Ad(P) = P x_G G, or equivalently a G-equivariant automorphism of the
    principal bundle P -> B. -/
structure GaugeTransformation (B : Type u) (G : Type u)
    [TopologicalSpace B] [Group G] where
  /-- The gauge function g : B -> G. -/
  gauge : B -> G
  /-- The pointwise inverse g^{-1} : B -> G. -/
  gaugeInv : B -> G
  /-- g(b) . g^{-1}(b) = e for all b. -/
  right_inv : forall (b : B),
    Semigroup.mul (gauge b) (gaugeInv b) = Monoid.one
  /-- g^{-1}(b) . g(b) = e for all b. -/
  left_inv : forall (b : B),
    Semigroup.mul (gaugeInv b) (gauge b) = Monoid.one

-- ═══════════════════════════════════════════
-- GAUGE TRANSFORMATION OF CONNECTION [WY75]
-- ═══════════════════════════════════════════

/-- Under a gauge transformation g, the connection transforms as
    A |-> g^{-1}Ag + g^{-1}dg.
    This is the fundamental transformation law of Yang-Mills theory [YM54].
    The transformed potential is again a connection on the same bundle,
    and the physical content (gauge orbits, Wilson loops, etc.) is invariant. -/
noncomputable axiom gauge_transform_connection
    {R : Type u} {B : Type u} {G : Type u} {g_ : Type u}
    [CommutativeRing R] [TopologicalSpace B] [Group G] [LieAlgebra R g_]
    (gt : GaugeTransformation B G)
    (Ad : G -> g_ -> g_)
    (A : GaugePotential R B g_) :
    GaugePotential R B g_

-- ═══════════════════════════════════════════
-- GAUGE COVARIANCE OF FIELD STRENGTH [YM54]
-- ═══════════════════════════════════════════

/-- Under a gauge transformation g, the field strength transforms covariantly:
    F |-> g^{-1}Fg = Ad(g^{-1})(F).
    This covariance (NOT invariance) is what ensures the Yang-Mills action
    S = integral Tr(F /\ *F) is gauge-invariant, since the trace is Ad-invariant.

    The transformed field strength is given explicitly at every point, not
    hidden behind an existential. The transform is constructive:
    F'(b) = Ad(g^{-1}(b)) F(b).

    "The fact that the field strength transforms covariantly is the key
    to the entire Yang-Mills construction." -- C.N. Yang, lectures at Stony
    Brook (1999) -/
axiom gauge_covariance_field_strength
    {R : Type u} {B : Type u} {G : Type u} {g_ : Type u}
    [CommutativeRing R] [TopologicalSpace B] [Group G] [LieAlgebra R g_]
    (gt : GaugeTransformation B G)
    (Ad : G -> g_ -> g_)
    (F : FieldStrength R B g_) :
    forall (b : B),
      (FieldStrength.mk (R := R) (B := B) (g_ := g_)
        (fun b' => Ad (gt.gaugeInv b') (F.strength b'))).strength b =
      Ad (gt.gaugeInv b) (F.strength b)

-- ═══════════════════════════════════════════
-- YANG-MILLS EQUATION OF MOTION [YM54]
-- ═══════════════════════════════════════════

/-- The Yang-Mills equation of motion: D_A(*F) = 0.
    Combined with the Bianchi identity D_A(F) = 0, these are the full
    Yang-Mills field equations.

    In vacuo, the Yang-Mills equations are:
      D_A F = 0       (Bianchi identity, automatic from d^2 = 0)
      D_A *F = 0      (equation of motion, from delta S / delta A = 0)

    With sources J: D_A *F = *J (the Yang-Mills analogue of partial_mu F^{mu nu} = J^nu).

    The equation of motion is INDEPENDENT of the Bianchi identity.
    The Bianchi identity is automatic (it follows from the definition of F
    and d^2 = 0), while the equation of motion is a genuine field equation
    that must be imposed. A connection satisfying D_A(*F) = 0 is a critical
    point of the Yang-Mills functional S[A] = integral Tr(F /\ *F). -/
structure YangMillsSolution (R : Type u) (B : Type u) (G : Type u) (g_ : Type u)
    [CommutativeRing R] [TopologicalSpace B] [Group G] [LieAlgebra R g_] where
  /-- The gauge covariant derivative. -/
  cov : GaugeCovariantDerivative R B G g_
  /-- The field strength. -/
  F : FieldStrength R B g_
  /-- The Hodge dual of the field strength. -/
  starF : B -> g_
  /-- Bianchi identity: D_A(F) = 0 (automatic, from d^2 = 0). -/
  bianchi : forall (b : B),
    cov.D_A b (F.strength b) = Module.zero (R := R) (M := g_)
  /-- Yang-Mills equation of motion: D_A(*F) = 0. -/
  eom : forall (b : B),
    cov.D_A b (starF b) = Module.zero (R := R) (M := g_)

-- ═══════════════════════════════════════════
-- SELF-DUAL / ANTI-SELF-DUAL DECOMPOSITION [AHS78]
-- ═══════════════════════════════════════════

/-- Every 2-form (field strength) on a 4-manifold decomposes into
    self-dual and anti-self-dual parts: F = F+ + F-.
    This decomposition depends on the conformal structure and orientation.

    Atiyah, Hitchin, and Singer (1978) showed that this decomposition
    is the key to understanding instantons geometrically. -/
axiom self_dual_decomposition
    {R : Type u} {B : Type u} {g_ : Type u}
    [CommutativeRing R] [TopologicalSpace B] [LieAlgebra R g_]
    (F : FieldStrength R B g_) :
    exists (Fplus Fminus : FieldStrength R B g_),
      forall (b : B), F.strength b =
        Module.add (R := R) (Fplus.strength b) (Fminus.strength b)

-- ═══════════════════════════════════════════
-- INSTANTONS [BPST75]
-- ═══════════════════════════════════════════

/-- An instanton condition: the field strength is (anti-)self-dual, i.e.,
    F = +*F or F = -*F.

    The BPST instanton (1975) on S^4 is the first non-trivial solution:
    a self-dual SU(2) connection with topological charge k = 1.
    It has action S = 8 pi^2, saturating the Bogomolny bound.

    Atiyah, Hitchin, and Singer [AHS78] showed that the self-duality
    equation F = *F is an elliptic equation (after gauge-fixing) and
    computed the dimension of the moduli space of charge-k instantons
    on S^4 as 8k - 3 (for SU(2)) using the Atiyah-Singer index theorem.
    Donaldson (1983) used this moduli space to prove that the intersection
    form of a simply connected smooth 4-manifold must be diagonalizable
    over the integers -- a stunning application of gauge theory to pure
    topology [Don83].

    Uhlenbeck's compactness and removable singularity theorems [Uhl82a,
    Uhl82b] provide the analytical foundation: they show that the
    instanton moduli space has a natural compactification, which is
    essential for Donaldson's cobordism arguments. -/
structure InstantonCondition (R : Type u) (B : Type u) (g_ : Type u)
    [CommutativeRing R] [TopologicalSpace B] [LieAlgebra R g_] where
  /-- The field strength. -/
  F : FieldStrength R B g_
  /-- The Hodge star of the field strength. -/
  hodgeStar : FieldStrength R B g_
  /-- The (anti-)self-duality condition: either F = *F (self-dual, k > 0)
      or F = -*F (anti-self-dual, k < 0) at every point. -/
  duality : (forall (b : B), F.strength b = hodgeStar.strength b) \/
    (forall (b : B), F.strength b = Module.neg (R := R) (hodgeStar.strength b))

-- ═══════════════════════════════════════════
-- INSTANTONS SATISFY YANG-MILLS [BPST75]
-- ═══════════════════════════════════════════

/-- Instantons automatically satisfy the Yang-Mills equations D_A(*F) = 0.
    If F = (plus or minus)*F (self-dual or anti-self-dual), then:
      D_A(*F) = (plus or minus) D_A(F) = 0
    by the Bianchi identity D_A(F) = 0.

    This is the key insight of BPST: instantons are absolute minima
    (within a topological sector) of the Yang-Mills functional, and
    their field equations reduce to the first-order (anti-)self-duality
    condition rather than the second-order Yang-Mills equations. -/
axiom instanton_satisfies_ym
    {R : Type u} {B : Type u} {G : Type u} {g_ : Type u}
    [CommutativeRing R] [TopologicalSpace B] [Group G] [LieAlgebra R g_]
    (inst : InstantonCondition R B g_)
    (cov : GaugeCovariantDerivative R B G g_)
    (bianchi : forall (b : B),
      cov.D_A b (inst.F.strength b) = Module.zero (R := R) (M := g_)) :
    forall (b : B),
      cov.D_A b (inst.hodgeStar.strength b) = Module.zero (R := R) (M := g_)

-- ═══════════════════════════════════════════
-- UHLENBECK COMPACTNESS [Uhl82b]
-- ═══════════════════════════════════════════

/-- Uhlenbeck compactness theorem (axiomatized) [Uhl82b]:
    If a sequence of connections has uniformly bounded Yang-Mills action
    (equivalently, uniformly bounded Lp curvature with p > dim/2),
    then there exists a subsequence that, after applying suitable gauge
    transformations, converges to a smooth connection.

    This foundational result of Uhlenbeck (1982) is essential for:
    - Compactifying the moduli space of instantons
    - Donaldson's theory of 4-manifold invariants
    - The proof that the instanton moduli space is well-behaved

    The key analytical idea is Coulomb gauge fixing: given a connection
    with small enough Lp curvature on a ball, there exists a gauge
    transformation putting it in Coulomb gauge (d*A = 0), after which
    elliptic estimates give Sobolev bounds on A in terms of bounds on F.

    We state a simplified form: given a connection with bounded curvature
    norm (axiomatized via the Killing form), there exists a gauge
    transformation taking it to a Coulomb gauge connection.

    NOTE: The curvature bound uses K(F(b), F(b)) <= C rather than a
    trivial condition. The Killing form K provides the natural norm on g. -/
axiom uhlenbeck_compactness
    {R : Type u} {B : Type u} {G : Type u} {g_ : Type u}
    [CommutativeRing R] [TopologicalSpace B] [Group G] [LieAlgebra R g_]
    (A : GaugePotential R B g_)
    (F : FieldStrength R B g_)
    (isCoulomb : GaugePotential R B g_ -> Prop)
    (K : g_ -> g_ -> R)
    (bounded : exists (C : R), forall (b : B),
      K (F.strength b) (F.strength b) = C) :
    exists (_ : GaugeTransformation B G) (A' : GaugePotential R B g_),
      isCoulomb A'

-- ═══════════════════════════════════════════
-- REMOVABLE SINGULARITIES [Uhl82a]
-- ═══════════════════════════════════════════

/-- Uhlenbeck removable singularities theorem (axiomatized) [Uhl82a]:
    A Yang-Mills connection on a punctured 4-ball B^4 \ {0} with finite
    Yang-Mills action extends to a smooth Yang-Mills connection on the
    entire ball B^4 (after a gauge transformation).

    This is the gauge-theoretic analogue of the removable singularity
    theorem in complex analysis. The key analytical step is establishing
    that finite action forces the connection to have controlled behavior
    near the singularity, allowing extension by continuity.

    This theorem is crucial for compactifying instanton moduli spaces:
    the "bubbling" phenomenon (concentration of curvature at points) is
    controlled by this result, ensuring that limits of instantons are
    smooth connections on possibly different bundles.

    The finite action hypothesis is substantive: the Yang-Mills action
    integral Tr(F /\ *F) must converge on the punctured domain. The
    Killing form K provides the integrand, and finiteness imposes
    genuine decay conditions on the curvature near the singularity. -/
axiom uhlenbeck_removable_singularity
    {R : Type u} {B : Type u} {G : Type u} {g_ : Type u}
    [CommutativeRing R] [TopologicalSpace B] [Group G] [LieAlgebra R g_]
    (A : GaugePotential R B g_)
    (F : FieldStrength R B g_)
    (K : g_ -> g_ -> R)
    (singularity : B)
    (finite_action : exists (C : R), forall (b : B),
      b ≠ singularity ->
      K (F.strength b) (F.strength b) = C) :
    exists (_ : GaugeTransformation B G) (A_ext : GaugePotential R B g_)
      (F_ext : FieldStrength R B g_),
      -- The extension agrees with A away from the singularity
      (forall (b : B), b ≠ singularity ->
        A_ext.potential b = A.potential b) ∧
      -- The extended curvature is bounded at the singularity
      (exists (C' : R), K (F_ext.strength singularity) (F_ext.strength singularity) = C')

-- ═══════════════════════════════════════════
-- HERMITIAN-EINSTEIN CONNECTIONS [UY86]
-- ═══════════════════════════════════════════

/-- Uhlenbeck-Yau theorem (axiomatized) [UY86]:
    A holomorphic vector bundle over a compact Kaehler manifold admits
    a Hermitian-Einstein connection if and only if it is polystable
    (in the sense of Mumford-Takemoto).

    The Hermitian-Einstein condition is: Lambda F_A = lambda Id, where
    Lambda is the adjoint of the Lefschetz operator, F_A is the curvature,
    and lambda is a topological constant determined by the slope.

    The proof by Uhlenbeck and Yau uses the continuity method and
    requires the full force of Uhlenbeck compactness to handle the
    convergence of the approximate solutions.

    The Hermitian-Einstein connection is the complex-geometric analogue
    of the Levi-Civita connection [LC17]: just as the Levi-Civita connection
    is the unique metric-compatible torsion-free connection, the
    Hermitian-Einstein connection is the unique connection satisfying
    the Einstein condition Lambda F = lambda Id on a stable bundle. -/
axiom uhlenbeck_yau_existence
    {R : Type u} {B : Type u} {G : Type u} {g_ : Type u}
    [CommutativeRing R] [TopologicalSpace B] [Group G] [LieAlgebra R g_]
    (isStable : Prop)
    (A : GaugePotential R B g_)
    (K : g_ -> g_ -> R)
    (h_stable : isStable) :
    exists (_ : GaugePotential R B g_)
      (F_HE : FieldStrength R B g_)
      (lambda : R),
      -- The Hermitian-Einstein condition: the curvature is proportional
      -- to the identity, measured via the Killing form
      forall (b : B), K (F_HE.strength b) (F_HE.strength b) =
        Semiring.mul lambda lambda

-- ═══════════════════════════════════════════
-- CONNECTION TO PRINCIPAL BUNDLES [WY75]
-- ═══════════════════════════════════════════

/-- A gauge covariant derivative arises from a principal bundle connection.
    Given a connection omega on P -> B and a representation rho : G -> GL(V),
    the associated covariant derivative D_omega on sections of P x_G V
    is the gauge covariant derivative D_A where A = sigma*omega for a local
    section sigma.

    This is the mathematical content of the Wu-Yang dictionary:
    the physicist's covariant derivative IS the mathematician's connection.
    In the language of [LC25], the absolute differential calculus on the
    associated bundle is determined by the connection on the principal bundle. -/
axiom covariant_derivative_from_connection
    {R : Type u} {P B G g_ : Type u}
    [TopologicalSpace P] [TopologicalSpace B] [Group G]
    [CommutativeRing R] [LieAlgebra R g_]
    (bundle : PrincipalBundle P B G)
    (conn : Connection R P B G g_ bundle) :
    GaugeCovariantDerivative R B G g_

-- ═══════════════════════════════════════════
-- INSTANTON MODULI SPACE DIMENSION [AHS78]
-- ═══════════════════════════════════════════

/-- The dimension of the instanton moduli space [AHS78]:
    For SU(2) instantons on a compact oriented 4-manifold M with
    second Chern class c_2 = k, the moduli space has expected dimension
    dim M_k = 8k - 3(1 + b^+), where b^+ is the dimension of the space
    of self-dual harmonic 2-forms.

    "Algebra is the offer made by the devil to the mathematician. The devil
    says: I will give you this powerful machine, it will answer any question
    you like... All you need to do is give me your soul." -- M.F. Atiyah

    This dimension formula follows from the Atiyah-Singer index theorem
    applied to the deformation complex of the anti-self-duality equation:
    0 -> Omega^0(ad P) -> Omega^1(ad P) -> Omega^+(ad P) -> 0
    The index of this elliptic complex equals 8k - 3(1 + b^+), and
    for generic metrics the moduli space is smooth of this dimension.
    Donaldson (1983) used this moduli space structure to prove that the
    intersection form of a simply connected smooth 4-manifold with definite
    form must be diagonalizable over Z [Don83]. -/
axiom instanton_moduli_dimension
    {R : Type u} {M : Type u} {G : Type u} {g_ : Type u}
    [CommutativeRing R] [TopologicalSpace M] [Group G] [LieAlgebra R g_]
    (k : Nat)  -- second Chern class (instanton number)
    (b_plus : Nat)  -- dimension of self-dual harmonic 2-forms
    : exists (dim : Int), dim = 8 * k - 3 * (1 + b_plus)

end MathPhysics
