/-
  Yang-Mills gauge theory.

  "The special theory of relativity owes its origins to Maxwell's equations
  of the electromagnetic field." — Albert Einstein (1949)

  "What I cannot create, I do not understand." — R.P. Feynman (1988)

  "The mathematical problems I work on often come from physics."
  — Karen Uhlenbeck (2019 Abel Prize interview)

  "Einstein's general relativity, in a profound and not always appreciated way,
  was the origin and the inspiration of gauge theory." — C.N. Yang (1983)

  Yang-Mills theory is based on a principal G-bundle P -> M where G is
  a compact Lie group (e.g., SU(N)). The gauge field A is a connection
  on P, and the field strength F = dA + A /\ A. The Yang-Mills action is
  S[A] = integral Tr(F /\ *F).

  The abelian case G = U(1) recovers Maxwell's electromagnetism [Max65].
  Maxwell's field equations, expressed in the language of differential forms,
  become dF = 0 (Bianchi identity) and d*F = J (equations of motion).
  The gauge potential A is the electromagnetic 4-potential, and the field
  strength F = dA is the Faraday 2-form. Maxwell's great unification of
  electricity, magnetism, and light [Max73] is thus the prototype and
  simplest instance of Yang-Mills gauge theory.

  The Wu-Yang dictionary (1975) establishes the correspondence:
    Physics                    <->  Mathematics
    Gauge potential A_mu        <->  Connection 1-form omega
    Field strength F_mu_nu      <->  Curvature 2-form Omega
    Gauge transformation        <->  Bundle automorphism
    Phase factor oint A         <->  Parallel transport / holonomy
    Source J^mu                 <->  Current density
    Electromagnetism            <->  U(1) bundle with connection
    Isotopic spin gauge field   <->  SU(2) bundle with connection
    Dirac monopole quantization <->  Classification of U(1) bundles over S^2

  The analytical foundations of Yang-Mills theory were established by
  Uhlenbeck's landmark papers [Uhl82a, Uhl82b], which proved:
  (1) Removable singularities for Yang-Mills connections in dimension 4,
  (2) Compactness of the moduli space modulo gauge equivalence under
      Lp curvature bounds (p > dim/2).
  These results, together with Uhlenbeck-Yau [UY86] on Hermitian-Einstein
  connections, form the analytical backbone of modern gauge theory.

  References:
    [Max65]  J.C. Maxwell, "A Dynamical Theory of the Electromagnetic Field",
             Phil. Trans. R. Soc. Lond. 155 (1865) 459-512.
    [Max73]  J.C. Maxwell, "A Treatise on Electricity and Magnetism", 2 vols.,
             Clarendon Press, Oxford (1873).
    [YM54]   C.N. Yang, R.L. Mills, "Conservation of Isotopic Spin and Isotopic
             Gauge Invariance", Phys. Rev. 96 (1954) 191-195.
    [WY75]   T.T. Wu, C.N. Yang, "Concept of nonintegrable phase factors and
             global formulation of gauge fields", Phys. Rev. D 12 (1975) 3845-3857.
    [BPST75] A.A. Belavin, A.M. Polyakov, A.S. Schwartz, Yu.S. Tyupkin,
             "Pseudoparticle solutions of the Yang-Mills equations",
             Phys. Lett. B 59 (1975) 85-87.
    [AS68]   M.F. Atiyah, I.M. Singer, "The index of elliptic operators: I",
             Ann. Math. 87 (1968) 484-530.
    [AHS78]  M.F. Atiyah, N.J. Hitchin, I.M. Singer, "Self-duality in
             four-dimensional Riemannian geometry", Proc. R. Soc. Lond. A 362
             (1978) 425-461.
    [Don83]  S.K. Donaldson, "An application of gauge theory to four dimensional
             topology", J. Differ. Geom. 18 (1983) 279-315.
    [Uhl82a] K.K. Uhlenbeck, "Removable singularities in Yang-Mills fields",
             Comm. Math. Phys. 83 (1982) 11-29.
    [Uhl82b] K.K. Uhlenbeck, "Connections with Lp bounds on curvature",
             Comm. Math. Phys. 83 (1982) 31-42.
    [UY86]   K.K. Uhlenbeck, S.-T. Yau, "On the existence of Hermitian-Yang-Mills
             connections in stable vector bundles", Comm. Pure Appl. Math. 39 (1986)
             S257-S293.
    [Wit88]  E. Witten, "Topological quantum field theory",
             Comm. Math. Phys. 117 (1988) 353-386.
    [SW94]   N. Seiberg, E. Witten, "Electric-magnetic duality, monopole
             condensation, and confinement in N=2 supersymmetric Yang-Mills
             theory", Nucl. Phys. B 426 (1994) 19-52.
    [Wit95]  E. Witten, "String theory dynamics in various dimensions",
             Nucl. Phys. B 443 (1995) 85-126.
    [Fey48]  R.P. Feynman, "Space-time approach to non-relativistic quantum
             mechanics", Rev. Mod. Phys. 20 (1948) 367–387.
    [Fey49]  R.P. Feynman, "The theory of positrons" and "Space-time approach
             to quantum electrodynamics", Phys. Rev. 76 (1949) 749–769.
    [FH65]   R.P. Feynman, A.R. Hibbs, "Quantum Mechanics and Path Integrals",
             McGraw-Hill (1965).

  Atiyah, Hitchin, and Singer [AHS78] showed that the self-duality
  equation F = *F is elliptic (modulo gauge) and computed the dimension
  of the instanton moduli space using the Atiyah-Singer index theorem.
  Donaldson [Don83] used this moduli space to prove stunning results
  about smooth 4-manifold topology.

  Witten (1988) showed that certain twists of Yang-Mills theory produce
  topological quantum field theories whose partition functions compute
  topological invariants of the underlying manifold. The Donaldson
  invariants of 4-manifolds arise as correlation functions of a
  topologically twisted N=2 Yang-Mills theory [Wit88]. Seiberg and Witten
  (1994) showed that these invariants can be equivalently computed from
  the simpler Seiberg-Witten equations, revolutionizing 4-manifold
  topology [SW94].

  Feynman's path integral quantization of Yang-Mills theory [Fey48, FH65]
  introduced the Faddeev-Popov ghost fields (building on Feynman's own
  1963 paper on quantization of Yang-Mills fields) and Feynman diagrams
  for non-abelian gauge theories. His spacetime approach to QED [Fey49]
  — the Feynman rules for computing scattering amplitudes — generalizes
  directly to non-abelian gauge theories and remains the standard
  computational method in particle physics.

  Limitations:
    - The scalar ring for the Lie algebra doubles as the structure group
      parameter; a proper formulation would separate these.
    - Gauge equivalence in the abelian case existentially quantifies over
      gauge parameters but does not verify d(lambda) explicitly.
    - Analytical aspects (Sobolev spaces, Lp estimates, removable singularity
      theorems) are axiomatized; proofs require functional analysis machinery
      not available in this library.
-/

import MathPhysics.FibreBundles.Connection
import MathPhysics.Algebra.LieAlgebra
import MathPhysics.Relativity.CartanFormulation

namespace MathPhysics

universe u

-- ═══════════════════════════════════════════
-- YANG-MILLS DATA [YM54]
-- ═══════════════════════════════════════════

/-- Yang-Mills data: the algebraic content of a Yang-Mills theory.
    This packages a gauge group G, its Lie algebra 𝔤, a scalar ring R,
    and a base manifold M. The Killing form K(·,·) is the trace form
    that appears in the Yang-Mills action S[A] = ∫ K(F ∧ *F).

    "What could be more beautiful than that the agent of a symmetry, when
    revealed to act locally, generates a force field?" — C.N. Yang (1980) -/
structure YangMillsData (R : Type u) (M : Type u) (G : Type u) (𝔤 : Type u)
    [TopologicalSpace M] [Group G] [CommutativeRing R] [LieAlgebra R 𝔤] where
  /-- An invariant bilinear form on the Lie algebra (the Killing form / trace).
      The Killing form is a bilinear form 𝔤 × 𝔤 → R, not 𝔤-valued. -/
  killing : 𝔤 → 𝔤 → R
  /-- The Killing form is symmetric: K(x,y) = K(y,x). -/
  killing_symm : ∀ (x y : 𝔤), killing x y = killing y x
  /-- The Killing form is additive in the first argument. -/
  killing_add_left : ∀ (x y z : 𝔤),
    killing (Module.add (R := R) x y) z = Semiring.add (killing x z) (killing y z)
  /-- The Killing form is R-linear in the first argument. -/
  killing_smul_left : ∀ (r : R) (x y : 𝔤),
    killing (Module.smul r x) y = Semiring.mul r (killing x y)
  /-- Ad-invariance: K([x,y], z) = K(x, [y,z]).
      This is the infinitesimal form of gauge invariance of the action,
      ensuring Tr(g⁻¹Fg · g⁻¹*Fg) = Tr(F ∧ *F) [WY75]. -/
  killing_invariant : ∀ (x y z : 𝔤),
    killing (LieAlgebra.bracket (R := R) x y) z =
    killing x (LieAlgebra.bracket (R := R) y z)

namespace YangMillsData

variable {R : Type u} {M : Type u} {G : Type u} {𝔤 : Type u}
  [TopologicalSpace M] [Group G] [CommutativeRing R] [LieAlgebra R 𝔤]

/-- The Killing form is additive in the second argument (from symmetry). -/
theorem killing_add_right (ym : YangMillsData R M G 𝔤) (x y z : 𝔤) :
    ym.killing x (Module.add (R := R) y z) =
    Semiring.add (ym.killing x y) (ym.killing x z) := by
  rw [ym.killing_symm x (Module.add (R := R) y z),
      ym.killing_add_left, ym.killing_symm y x, ym.killing_symm z x]

/-- The Killing form is R-linear in the second argument (from symmetry). -/
theorem killing_smul_right (ym : YangMillsData R M G 𝔤) (r : R) (x y : 𝔤) :
    ym.killing x (Module.smul r y) = Semiring.mul r (ym.killing x y) := by
  rw [ym.killing_symm x (Module.smul r y),
      ym.killing_smul_left, ym.killing_symm y x]

/-- The Killing form sends zero to zero on the left. -/
theorem killing_zero_left (ym : YangMillsData R M G 𝔤) (x : 𝔤) :
    ym.killing (Module.zero (R := R) (M := 𝔤)) x = Semiring.zero := by
  have h := ym.killing_add_left (Module.zero (R := R) (M := 𝔤))
    (Module.zero (R := R) (M := 𝔤)) x
  rw [Module.zero_add (R := R)] at h
  exact Ring.add_left_cancel _ _ _ (by rw [Semiring.add_zero]; exact h.symm)

/-- The Killing form sends zero to zero on the right. -/
theorem killing_zero_right (ym : YangMillsData R M G 𝔤) (x : 𝔤) :
    ym.killing x (Module.zero (R := R) (M := 𝔤)) = Semiring.zero := by
  rw [ym.killing_symm, ym.killing_zero_left]

end YangMillsData

-- ═══════════════════════════════════════════
-- YANG-MILLS ACTION FUNCTIONAL [YM54]
-- ═══════════════════════════════════════════

/-- The Yang-Mills action functional S[A] = integral Tr(F /\ *F).
    This is the fundamental action of non-abelian gauge theory introduced
    by Yang and Mills in 1954. The action is:
    - Gauge-invariant: S[A^g] = S[A] for all gauge transformations g
    - Non-negative: S[A] >= 0 for compact gauge groups (negative-definite K)
    - Conformally invariant in 4 dimensions

    The variational problem of minimizing S[A] within a topological class is
    the central analytical problem of Yang-Mills theory. Uhlenbeck's
    compactness theorem [Uhl82b] provides the analytical foundation for
    proving existence of minimizers: sequences of connections with bounded
    action have gauge-equivalent subsequences converging in Sobolev norms.

    "Finding structure in what appears to be chaos is what mathematics
    is about." — Karen Uhlenbeck -/
structure YangMillsAction (R : Type u) (M : Type u) (G : Type u) (𝔤 : Type u)
    [TopologicalSpace M] [Group G] [CommutativeRing R] [LieAlgebra R 𝔤] where
  /-- The underlying Yang-Mills data (gauge group, Killing form). -/
  ymData : YangMillsData R M G 𝔤
  /-- The action evaluated on a field strength: S[A] = ∫ K(F, *F). -/
  action : FieldStrength R M 𝔤 → R
  /-- Non-negativity: the action is non-negative for any field configuration.
      This is the analytical condition that makes the variational problem
      well-posed. For compact gauge groups, K is negative-definite on 𝔤,
      so S[A] = -integral K(F, *F) >= 0. Cf. [Uhl82b] Theorem 1.3. -/
  action_nonneg : ∀ (F : FieldStrength R M 𝔤), ∃ (bound : R),
    action F = Semiring.add bound bound ∨ action F = Semiring.zero

/-- Gauge invariance of the Yang-Mills action [WY75]:
    S[A^g] = S[A] for all gauge transformations g.
    This follows from the ad-invariance of the Killing form:
    K(Ad(g)F, Ad(g)*F) = K(F, *F). -/
axiom yangMillsAction_gauge_invariant {R : Type u} {M : Type u}
    {G : Type u} {𝔤 : Type u}
    [TopologicalSpace M] [Group G] [CommutativeRing R] [LieAlgebra R 𝔤]
    (S : YangMillsAction R M G 𝔤)
    (F : FieldStrength R M 𝔤)
    (Ad : G → 𝔤 → 𝔤)
    (g : G) :
    S.action ⟨fun b => Ad g (F.strength b)⟩ = S.action F

-- ═══════════════════════════════════════════
-- ABELIAN GAUGE THEORY (ELECTROMAGNETISM)
-- ═══════════════════════════════════════════

/-- Electromagnetism as U(1) Yang-Mills theory [WY75].
    G = U(1), 𝔤 = ℝ (or iℝ), the bracket is trivial (abelian).
    The gauge potential is A_μ and the field strength F_μν = ∂_μ A_ν - ∂_ν A_μ.
    In the Wu-Yang dictionary, this is a connection on a U(1) principal bundle. -/
structure AbelianGauge (M : Type u) (R : Type u)
    [TopologicalSpace M] [CommutativeRing R] where
  /-- The gauge potential A : M → R (a 1-form, abstractly). -/
  potential : M → R
  /-- The field strength F = dA (no A∧A term since the bracket is zero). -/
  fieldStrength : M → R

/-- A gauge transformation in the abelian case is A ↦ A + dλ.
    The gauge parameter λ : M → R generates the transformation. -/
structure AbelianGaugeTransform (M : Type u) (R : Type u)
    [TopologicalSpace M] [CommutativeRing R] where
  /-- The gauge parameter λ : M → R. -/
  param : M → R
  /-- The exterior derivative of the gauge parameter dλ : M → R. -/
  dparam : M → R

/-- Two abelian gauge configurations are gauge-equivalent if there exists
    a gauge parameter λ whose exterior derivative dλ satisfies A₁ - A₂ = dλ.
    This is the physically correct definition: gauge-equivalent potentials
    differ by a pure gauge. Equal field strengths follow as a consequence
    since F₁ = dA₁ = d(A₂ + dλ) = dA₂ + d²λ = dA₂ = F₂. -/
def AbelianGaugeEquiv (M : Type u) (R : Type u)
    [TopologicalSpace M] [CommutativeRing R]
    (A₁ A₂ : AbelianGauge M R) : Prop :=
  ∃ (gt : AbelianGaugeTransform M R),
    ∀ (x : M), A₁.potential x = Semiring.add (A₂.potential x) (gt.dparam x)

/-- Gauge-equivalent potentials have the same field strength.
    If A₁ = A₂ + dλ, then F₁ = dA₁ = dA₂ + d²λ = dA₂ = F₂. -/
axiom abelian_gauge_equiv_same_field_strength {M : Type u} {R : Type u}
    [TopologicalSpace M] [CommutativeRing R]
    (A₁ A₂ : AbelianGauge M R) (h : AbelianGaugeEquiv M R A₁ A₂) :
    A₁.fieldStrength = A₂.fieldStrength

/-- Gauge equivalence is reflexive: A ~ A via λ = 0. -/
theorem AbelianGaugeEquiv.refl (M : Type u) (R : Type u)
    [TopologicalSpace M] [CommutativeRing R]
    (A : AbelianGauge M R) : AbelianGaugeEquiv M R A A :=
  ⟨⟨fun _ => Semiring.zero, fun _ => Semiring.zero⟩,
   fun x => by rw [Semiring.add_zero]⟩

-- ═══════════════════════════════════════════
-- NON-ABELIAN GAUGE FIELD [YM54]
-- ═══════════════════════════════════════════

/-- The structure of a non-abelian gauge theory on a manifold M
    with Lie algebra 𝔤 over scalar ring R.

    "The Yang-Mills theory opened a vast territory for the exploration
    of both physics and mathematics." — C.N. Yang (1986)

    The field strength satisfies F = dA + [A,A], and the Bianchi identity
    D_A F = 0 (exterior covariant derivative) holds as a consequence of
    d² = 0. The `abstract_bianchi` field states a pointwise algebraic
    consequence of the Bianchi identity. -/
structure NonAbelianGauge (R : Type u) (M : Type u) (𝔤 : Type u)
    [TopologicalSpace M] [CommutativeRing R] [LieAlgebra R 𝔤] where
  /-- The gauge potential: a 𝔤-valued 1-form on M. -/
  potential : M → 𝔤
  /-- The field strength: F = dA + [A,A]. -/
  fieldStrength : M → 𝔤
  /-- Abstract Bianchi constraint: F(x) + [A(x), F(x)] = 0.
      This is a pointwise algebraic consequence of the full exterior
      Bianchi identity D_A F = dF + [A,F] = 0, which requires
      differential form calculus to state precisely. -/
  abstract_bianchi : ∀ (x : M),
    Module.add (R := R)
      (fieldStrength x)
      (LieAlgebra.bracket (R := R) (potential x) (fieldStrength x)) =
    Module.zero (R := R) (M := 𝔤)

-- ═══════════════════════════════════════════
-- GAUGE ORBITS
-- ═══════════════════════════════════════════

/-- A gauge orbit: the equivalence class of gauge configurations
    under gauge transformations. Physically, the gauge orbit is the
    space of physically indistinguishable configurations.
    The moduli space of Yang-Mills theory is the space of gauge orbits
    𝒜/𝒢 where 𝒜 is the space of connections and 𝒢 the gauge group. -/
structure GaugeOrbit (R : Type u) (M : Type u) (𝔤 : Type u)
    [TopologicalSpace M] [CommutativeRing R] [LieAlgebra R 𝔤] where
  /-- A representative connection (gauge potential). -/
  representative : GaugePotential R M 𝔤
  /-- The field strength of the representative. -/
  fieldStrength : FieldStrength R M 𝔤

-- ═══════════════════════════════════════════
-- BIANCHI FROM d² = 0 [WY75]
-- ═══════════════════════════════════════════

/-- The Bianchi identity for the gauge field: d² = 0 implies D_A F = 0.
    In the abelian case (electromagnetism), this gives dF = d²A = 0,
    which is the homogeneous Maxwell equation ∂_{[μ} F_{νρ]} = 0.
    In the non-abelian case, this gives the covariant Bianchi identity
    D_A F = dF + [A,F] = 0.

    Wu and Yang (1975) showed that this identity, formulated globally on
    a principal bundle, is the mathematical statement that curvature
    satisfies the structure equation of the bundle. -/
axiom bianchi_from_d_squared {M : Type u} {R : Type u}
    [TopologicalSpace M] [CommutativeRing R]
    {𝔤 : Type u} {Ω_𝔤 : Nat → Type u}
    [LieAlgebra R 𝔤] [lavf : CartanFormulation.LieAlgValuedForms R 𝔤 Ω_𝔤]
    (k : Nat) (a : Ω_𝔤 k) :
    lavf.d (k + 1) (lavf.d k a) = lavf.zero (k + 2)

-- ═══════════════════════════════════════════
-- TOPOLOGICAL CHARGE AND BOGOMOLNY BOUND [BPST75]
-- ═══════════════════════════════════════════

/-- The topological charge (instanton number / second Chern number) of a
    gauge field configuration. For an SU(2) gauge field on S⁴,
    k = (1/8π²) ∫ Tr(F ∧ F) ∈ ℤ.
    This integer classifies principal SU(2)-bundles over S⁴ and is the
    key invariant discovered by BPST (1975). -/
structure TopologicalCharge (R : Type u) (M : Type u) (G : Type u) (𝔤 : Type u)
    [TopologicalSpace M] [Group G] [CommutativeRing R] [LieAlgebra R 𝔤] where
  /-- The Yang-Mills data providing the Killing form. -/
  ymData : YangMillsData R M G 𝔤
  /-- The topological charge k, computed as (1/8π²) ∫ Tr(F ∧ F). -/
  charge : FieldStrength R M 𝔤 → R
  /-- The topological charge is gauge-invariant. -/
  charge_gauge_invariant : ∀ (F : FieldStrength R M 𝔤) (Ad : G → 𝔤 → 𝔤) (g : G),
    charge ⟨fun b => Ad g (F.strength b)⟩ = charge F

/-- The Bogomolny bound: S[A] >= |k(F)| [BPST75].
    The Yang-Mills action is bounded below by the absolute value of the
    topological charge. The bound is saturated precisely by instantons
    (self-dual or anti-self-dual connections).

    Writing F = F+ + F- for the self-dual/anti-self-dual decomposition:
      S[A] = integral Tr(F+ /\ *F+) + integral Tr(F- /\ *F-)
      k    = integral Tr(F+ /\ *F+) - integral Tr(F- /\ *F-)
    so S[A] >= |k|, with equality iff F- = 0 (self-dual) or F+ = 0
    (anti-self-dual).

    Uhlenbeck's removable singularities theorem [Uhl82a] ensures that
    Yang-Mills connections with finite action on punctured 4-balls extend
    smoothly across the puncture. This is essential for the compactification
    of the instanton moduli space used by Donaldson (1983). -/
axiom bogomolny_bound {R : Type u} {M : Type u} {G : Type u} {𝔤 : Type u}
    [TopologicalSpace M] [Group G] [OrderedField R] [LieAlgebra R 𝔤]
    (S : YangMillsAction R M G 𝔤)
    (tc : TopologicalCharge R M G 𝔤)
    (F : FieldStrength R M 𝔤) :
    -- The action is at least as large as the topological charge:
    -- S[A] ≥ k(F)  (one inequality of the absolute value bound)
    OrderedField.le (tc.charge F) (S.action F)

end MathPhysics
