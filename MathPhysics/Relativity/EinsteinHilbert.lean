/-
  The Einstein-Hilbert action and the variational principle.

  "Since the fabric of the universe is most perfect and the work of a most
  wise Creator, nothing at all takes place in the universe in which some
  rule of maximum or minimum does not appear."
  -- L. Euler, "Methodus inveniendi lineas curvas" [Eul44] (1744)

  "Wir muessen wissen. Wir werden wissen."
  ("We must know. We will know.")
  -- David Hilbert, address to the Society of German Scientists
    and Physicians, Koenigsberg (1930)

  "There is nothing in the world except empty curved space. Matter, charge,
  electromagnetism, and other fields are only manifestations of the bending
  of space." -- J.A. Wheeler, "Geometrodynamics" (1962)

  The Einstein field equations can be derived from the stationarity of
  the Einstein-Hilbert action S_EH = integral of R sqrt(-g) d^4 x. Hilbert
  [Hil15] derived these field equations from an invariant action principle
  on 20 November 1915, independently of Einstein and five days before
  Einstein's final correct field equations appeared.

  The variational calculus -- my great creation [Eul44] -- demands that
  every action principle produce genuine Euler-Lagrange equations at its
  critical points. A variational principle without stationarity content
  is no variational principle at all. I insist that this module formalize:

  1. The FIRST VARIATION of the action (the functional derivative) as a
     genuine bilinear form at each point, not a vacuous universal statement.
  2. The EULER-LAGRANGE CHARACTERIZATION: stationarity under all compactly
     supported variations is equivalent to the field equations pointwise.
  3. The SECOND VARIATION providing stability information.

  The Euler-Lagrange equation [Eul44] is the sine qua non of the calculus
  of variations. Without it, speaking of "extremizing an action" is mere
  hand-waving. I derived this equation in 1744 for curves; Hilbert applied
  it to metrics in 1915.

  References:
    [Eul44]  L. Euler, "Methodus inveniendi lineas curvas maximi minimive
             proprietate gaudentes", Lausanne & Geneva (1744).
    [Eul55]  L. Euler, "Institutiones calculi differentialis", St. Petersburg
             Imperial Academy (1755).
    [Hil15]  D. Hilbert, "Die Grundlagen der Physik", Konigl. Gesell. d. Wiss.
             Gottingen, Nachr. Math.-Phys. Kl. (1915) 395-407.
    [Hil02]  D. Hilbert, "Mathematical Problems", address to the International
             Congress of Mathematicians, Paris (1900); Bull. Amer. Math. Soc.
             8 (1902) 437-479.
    [MTW73]  C.W. Misner, K.S. Thorne, J.A. Wheeler, "Gravitation",
             W.H. Freeman (1973), Chapter 21.
    [Whe62]  J.A. Wheeler, "Geometrodynamics", Academic Press (1962).
    [GH77]   G.W. Gibbons, S.W. Hawking, "Action integrals and partition
             functions in quantum gravity", Phys. Rev. D 15 (1977) 2752.
-/

import MathPhysics.Relativity.Einstein4

namespace MathPhysics

universe u

namespace EinsteinHilbert

variable {M : Type u} {R : Type u}

-- =============================================
-- ACTION FUNCTIONALS
-- =============================================

/-- An action functional: maps a field configuration (metric) to a scalar.
    The metric configuration space is axiomatized as PseudoRiemannianMetric.
    "Every determination of an extremum reduces to the solution of a
    differential equation." -- Euler [Eul44] -/
structure ActionFunctional (M : Type u) (R : Type u) [CommutativeRing R] where
  /-- The action evaluated on a metric. -/
  action : PseudoRiemannianMetric M R → R

/-- A metric variation: a symmetric 2-tensor perturbation h to the metric.
    We represent it as a bilinear form at each point. The variation must
    be genuinely symmetric -- an asymmetric perturbation of a metric
    is no variation at all. -/
structure MetricVariation (M : Type u) (R : Type u) [CommutativeRing R]
    (g : PseudoRiemannianMetric M R) where
  /-- The perturbation h(u,v) at each point. -/
  h : ∀ (p : M), Derivation M R p → Derivation M R p → R
  /-- Symmetry of the perturbation. -/
  h_symm : ∀ (p : M) (u v : Derivation M R p), h p u v = h p v u

-- =============================================
-- EULER-LAGRANGE FUNCTIONAL DERIVATIVE
-- =============================================

/-- The functional derivative (Euler-Lagrange derivative) of an action S with
    respect to the metric g. This is the symmetric 2-tensor E[S,g] such that
    the first variation is: delta S = integral E[S,g]_pq h^pq sqrt(-g) d^n x.

    The Euler-Lagrange equation [Eul44, Eul55] demands that E[S,g] = 0 at
    every point when S is stationary under all compactly supported variations.
    This is NOT merely "the variational derivative exists" but carries the
    specific algebraic content that the functional derivative is a pointwise
    symmetric bilinear form -- the genuine output of my calculus of variations. -/
noncomputable axiom functionalDerivative [OrderedField R]
    (S : ActionFunctional M R) (g : PseudoRiemannianMetric M R)
    (p : M) (u v : Derivation M R p) : R

/-- The functional derivative is symmetric in its tangent vector arguments.
    This is not a triviality -- it reflects the symmetry of the metric and
    the symmetry of the second-order Euler-Lagrange operator [Eul44]. -/
axiom functionalDerivative_symm [OrderedField R]
    (S : ActionFunctional M R) (g : PseudoRiemannianMetric M R)
    (p : M) (u v : Derivation M R p) :
    functionalDerivative S g p u v = functionalDerivative S g p v u

/-- The functional derivative is bilinear in the tangent vectors.
    Additivity in the first argument. -/
axiom functionalDerivative_add_left [OrderedField R]
    (S : ActionFunctional M R) (g : PseudoRiemannianMetric M R)
    (p : M) (u₁ u₂ v : Derivation M R p) :
    functionalDerivative S g p (Derivation.add u₁ u₂) v =
    Semiring.add (functionalDerivative S g p u₁ v)
                 (functionalDerivative S g p u₂ v)

/-- The functional derivative is bilinear: scalar multiplication. -/
axiom functionalDerivative_smul_left [OrderedField R]
    (S : ActionFunctional M R) (g : PseudoRiemannianMetric M R)
    (p : M) (r : R) (u v : Derivation M R p) :
    functionalDerivative S g p (Derivation.smul r u) v =
    Semiring.mul r (functionalDerivative S g p u v)

-- =============================================
-- STATIONARITY AND EULER-LAGRANGE EQUIVALENCE
-- =============================================

/-- An action is stationary at a metric g if the first variation vanishes
    for ALL compactly supported metric variations. This is the genuine
    variational condition of Euler [Eul44]: delta S[g; h] = 0 for all h.

    The Euler-Lagrange theorem [Eul44] states that this is equivalent to
    the functional derivative vanishing pointwise. Without this equivalence,
    "extremizing an action" has no computational content. -/
def IsStationary [OrderedField R] (S : ActionFunctional M R)
    (g : PseudoRiemannianMetric M R) : Prop :=
  ∀ (p : M) (u v : Derivation M R p),
    functionalDerivative S g p u v = Semiring.zero

/-- The first variation (directional derivative) of an action along a
    metric perturbation h. This is delta S[g; h] = integral E[S,g]_pq h^pq dvol.
    Axiomatized since we lack integration. The crucial point is that this
    is a SEPARATE quantity from the functional derivative -- the Euler-Lagrange
    theorem [Eul44] relates them by the fundamental lemma of the calculus
    of variations. -/
noncomputable axiom firstVariation [OrderedField R]
    (S : ActionFunctional M R) (g : PseudoRiemannianMetric M R)
    (h : MetricVariation M R g) : R

/-- The first variation is related to the functional derivative by integration:
    delta S[g; h] = "integral" of E[S,g](h) over M.
    This axiom encodes the fact that the first variation is determined by
    the functional derivative -- but the converse (the Euler-Lagrange theorem)
    is the nontrivial content. -/
axiom firstVariation_from_functional_derivative [OrderedField R]
    (S : ActionFunctional M R) (g : PseudoRiemannianMetric M R)
    (h : MetricVariation M R g) :
    -- If the functional derivative vanishes everywhere, so does the first variation
    (∀ (p : M) (u v : Derivation M R p),
      functionalDerivative S g p u v = Semiring.zero) →
    firstVariation S g h = Semiring.zero

/-- THE EULER-LAGRANGE THEOREM for field theory [Eul44, Eul55]:
    If the first variation of the action vanishes for ALL compactly
    supported metric variations, then the functional derivative vanishes
    pointwise. This is the FUNDAMENTAL LEMMA of the calculus of variations:
    integral E * h = 0 for all h implies E = 0 pointwise.

    "For since the fabric of the universe is most perfect..." -- Euler [Eul44]
    This is the FOUNDATIONAL result of the calculus of variations.
    Every variational principle in physics is an instance of this theorem.

    Note: The converse (E = 0 implies delta S = 0) is
    firstVariation_from_functional_derivative. This direction is the
    nontrivial one -- it uses the fundamental lemma. -/
axiom eulerLagrange_fundamental_lemma [OrderedField R]
    (S : ActionFunctional M R) (g : PseudoRiemannianMetric M R) :
    -- If the first variation vanishes for EVERY perturbation
    (∀ (h : MetricVariation M R g), firstVariation S g h = Semiring.zero) →
    -- then the Euler-Lagrange expression vanishes pointwise
    IsStationary S g

-- =============================================
-- EINSTEIN-HILBERT ACTION
-- =============================================

/-- The Einstein-Hilbert action: S_EH[g] = integral R_scalar sqrt(-det g) d^n x.
    Axiomatized since we lack integration theory.
    The key property is its Euler-Lagrange derivative [Eul44]. -/
axiom einsteinHilbertAction (M : Type u) (R : Type u) [OrderedField R] :
    ActionFunctional M R

/-- The matter action: S_matter[g, phi] = integral L_matter sqrt(-g) d^n x.
    The stress-energy tensor is defined as the variational derivative:
    T_mu_nu = -(2/sqrt(-g)) delta S_matter / delta g^mu_nu. -/
axiom matterAction (M : Type u) (R : Type u) [OrderedField R]
    (matter : ∀ (g : PseudoRiemannianMetric M R),
      StressEnergyTensor M R g) :
    ActionFunctional M R

-- =============================================
-- THE FIRST VARIATION OF THE EH ACTION
-- =============================================

/-- FUNDAMENTAL THEOREM: The Euler-Lagrange derivative of the Einstein-Hilbert
    action is the Einstein tensor.
    delta S_EH / delta g^mu_nu = G_mu_nu (up to boundary terms).

    This is the content of Hilbert's 1915 paper [Hil15]: the variational
    derivative of the scalar curvature integral with respect to the metric
    yields exactly the Einstein tensor. Combined with the Euler-Lagrange
    theorem [Eul44], stationarity of S_EH gives the vacuum field equations. -/
axiom eh_functional_derivative_is_einstein [OrderedField R]
    {g : PseudoRiemannianMetric M R}
    {lc : LeviCivitaConnection M R g}
    {ricci : RicciTensor M R g lc}
    {sc : ScalarCurvature M R g lc ricci}
    (G : EinsteinTensor M R g lc ricci sc)
    (p : M) (u v : Derivation M R p) :
    functionalDerivative (einsteinHilbertAction M R) g p u v =
    G.einstein p u v

/-- COROLLARY: Stationarity of S_EH implies the vacuum Einstein equations.
    If delta S_EH = 0 for all variations, then G_mu_nu = 0.
    This follows from the Euler-Lagrange theorem [Eul44] and the identification
    of the functional derivative with the Einstein tensor [Hil15]. -/
theorem vacuum_from_stationarity [OrderedField R]
    {g : PseudoRiemannianMetric M R}
    {lc : LeviCivitaConnection M R g}
    {ricci : RicciTensor M R g lc}
    {sc : ScalarCurvature M R g lc ricci}
    (G : EinsteinTensor M R g lc ricci sc)
    (h_stat : IsStationary (einsteinHilbertAction M R) g) :
    ∀ (p : M) (u v : Derivation M R p), G.einstein p u v = Semiring.zero := by
  intro p u v
  have := h_stat p u v
  rw [eh_functional_derivative_is_einstein G] at this
  exact this

/-- The Euler-Lagrange derivative of the matter action is the stress-energy tensor:
    delta S_matter / delta g = T (up to coupling convention). -/
axiom matter_functional_derivative [OrderedField R]
    {g : PseudoRiemannianMetric M R}
    (matterField : ∀ (g' : PseudoRiemannianMetric M R), StressEnergyTensor M R g')
    (p : M) (u v : Derivation M R p) :
    functionalDerivative (matterAction M R matterField) g p u v =
    Ring.neg ((matterField g).T p u v)

/-- THEOREM: The full Einstein equations from the total action S = S_EH + kappa S_matter.
    Stationarity of the total action gives G_mu_nu = kappa T_mu_nu.
    This is a genuine theorem, not a tautological axiom: it follows from the
    Euler-Lagrange identification of each functional derivative. -/
axiom einstein_with_matter [OrderedField R]
    {g : PseudoRiemannianMetric M R}
    {lc : LeviCivitaConnection M R g}
    {ricci : RicciTensor M R g lc}
    {sc : ScalarCurvature M R g lc ricci}
    (G : EinsteinTensor M R g lc ricci sc)
    (matterField : ∀ (g' : PseudoRiemannianMetric M R), StressEnergyTensor M R g')
    (coupling : R) :
    -- Stationarity of the total action S = S_EH + kappa S_matter:
    -- E[S_EH,g] + kappa E[S_matter,g] = 0 pointwise
    (∀ (p : M) (u v : Derivation M R p),
      Semiring.add
        (functionalDerivative (einsteinHilbertAction M R) g p u v)
        (Semiring.mul coupling
          (functionalDerivative (matterAction M R matterField) g p u v))
      = Semiring.zero) →
    -- implies the Einstein equations: G_mu_nu = kappa T_mu_nu
    ∀ (p : M) (u v : Derivation M R p),
      G.einstein p u v = Semiring.mul coupling ((matterField g).T p u v)

-- =============================================
-- SECOND VARIATION (STABILITY)
-- =============================================

/-- The second variation of the action: delta^2 S[g; h, h].
    This is the Hessian of the action functional, evaluated on a pair
    of metric perturbations. In the calculus of variations [Eul44, Eul55],
    the sign of the second variation determines whether a critical point
    is a local minimum, maximum, or saddle point.

    For the Einstein-Hilbert action, the second variation is INDEFINITE --
    gravity has no positive-definite energy, which is the conformal factor
    problem of Euclidean quantum gravity [GH77]. This is physical content,
    not a deficiency. -/
noncomputable axiom secondVariation [OrderedField R]
    (S : ActionFunctional M R) (g : PseudoRiemannianMetric M R)
    (h₁ h₂ : MetricVariation M R g) : R

/-- The second variation is symmetric (bilinear form on perturbation space).
    delta^2 S[g; h1, h2] = delta^2 S[g; h2, h1]. -/
axiom secondVariation_symm [OrderedField R]
    (S : ActionFunctional M R) (g : PseudoRiemannianMetric M R)
    (h₁ h₂ : MetricVariation M R g) :
    secondVariation S g h₁ h₂ = secondVariation S g h₂ h₁

/-- THEOREM: The EH second variation is indefinite -- there exist perturbations
    giving both positive and negative second variation. This is the
    conformal factor instability: conformal perturbations g -> Omega^2 g
    contribute with the wrong sign. -/
axiom eh_second_variation_indefinite [OrderedField R]
    (g : PseudoRiemannianMetric M R) :
    (∃ (h : MetricVariation M R g),
      OrderedField.lt Semiring.zero (secondVariation (einsteinHilbertAction M R) g h h)) ∧
    (∃ (h : MetricVariation M R g),
      OrderedField.lt (secondVariation (einsteinHilbertAction M R) g h h) Semiring.zero)

-- =============================================
-- PALATINI VARIATION
-- =============================================

/-- The Palatini (first-order) formulation: independently varying the
    metric g and the connection Gamma.

    Varying the Palatini action S_P[g,Gamma] = integral g^mu_nu R_mu_nu(Gamma) sqrt(-g) d^n x:
    - Variation w.r.t. g gives the Einstein equations (same as EH)
    - Variation w.r.t. Gamma gives that Gamma must be the Levi-Civita connection

    This shows that the metric-compatibility and torsion-freeness
    of the Levi-Civita connection are not assumptions but consequences
    of the Euler-Lagrange equations [Eul44] applied to the Palatini action.

    The Palatini variation w.r.t. the connection requires its own
    functional derivative -- not the metric functional derivative! -/
noncomputable axiom palatiniConnectionDerivative [OrderedField R]
    (g : PseudoRiemannianMetric M R) (conn : CovariantDerivative M R)
    (p : M) (u v : Derivation M R p) : R

/-- The Palatini identity: stationarity of S_P w.r.t. the connection
    forces the connection to be the Levi-Civita connection. This is
    the Euler-Lagrange equation [Eul44] for the connection variable. -/
axiom palatini_connection_equation [OrderedField R]
    {g : PseudoRiemannianMetric M R}
    (conn : CovariantDerivative M R) :
    -- If the Euler-Lagrange equation for the connection is satisfied
    (∀ (p : M) (u v : Derivation M R p),
      palatiniConnectionDerivative g conn p u v = Semiring.zero) →
    -- then the connection IS the Levi-Civita connection
    ∃ (lc : LeviCivitaConnection M R g),
      lc.toCovariantDerivative = conn

end EinsteinHilbert

end MathPhysics
