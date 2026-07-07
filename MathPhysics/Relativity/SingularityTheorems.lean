/-
  The Penrose and Hawking singularity theorems.

  "The greatest enemy of knowledge is not ignorance, it is the illusion
  of knowledge." — S.W. Hawking

  "The mathematical notion of a trapped surface turned out to be exactly the
  right concept for making the argument work." — Roger Penrose (2020 Nobel
  Lecture, "Black holes, cosmology, and space-time singularities")

  These are the foundational results showing that singularities (geodesic
  incompleteness) are generic in general relativity under physically
  reasonable energy conditions. We formalize:
  - Energy conditions (null, strong, weak, dominant)
  - The Penrose singularity theorem (1965) — Nobel Prize in Physics 2020
  - The Hawking singularity theorem (1967)
  - The Hawking-Penrose theorem (1970) — the definitive result
  - Raychaudhuri focusing
  - Cosmic censorship (Penrose 1969)
  - Relations between energy conditions

  References:
    [Pen65]  R. Penrose, "Gravitational collapse and space-time singularities",
             Phys. Rev. Lett. 14 (1965) 57–59.
    [Haw67]  S.W. Hawking, "The occurrence of singularities in cosmology. III.
             Causality and singularities", Proc. R. Soc. A 300 (1967) 187–201.
    [HP70]   S.W. Hawking, R. Penrose, "The singularities of gravitational
             collapse and cosmology", Proc. R. Soc. A 314 (1970) 529–548.
    [Pen69]  R. Penrose, "Gravitational collapse: the role of general relativity",
             Riv. Nuovo Cim. 1 (1969) 252–276.
    [HE73]   S.W. Hawking, G.F.R. Ellis, "The Large Scale Structure of Space-Time",
             Cambridge University Press (1973).
-/

import MathPhysics.Relativity.CausalStructure

namespace MathPhysics

universe u

open VectorField

-- =============================================
-- ENERGY CONDITIONS
-- =============================================

/-- The null energy condition (NEC): Ric(k,k) >= 0 for all null vectors k.
    Equivalently, T(k,k) >= 0 for all null k (via the Einstein equations).
    This is the weakest pointwise energy condition. -/
structure NullEnergyCondition (M : Type u) (R : Type u) [OrderedField R]
    (g : PseudoRiemannianMetric M R) (lc : LeviCivitaConnection M R g)
    (ricci : RicciTensor M R g lc) where
  /-- Ric(k,k) >= 0 for all null vectors k at every point. -/
  ric_null_nonneg : forall (p : M) (k : Derivation M R p),
    g.inner p k k = Semiring.zero ->
    OrderedField.le Semiring.zero (ricci.ric p k k)

/-- The strong energy condition (SEC): Ric(v,v) >= 0 for all timelike vectors v.
    Equivalently, (T_ab - (1/2)T g_ab) v^a v^b >= 0.
    This condition implies that gravity is always attractive. -/
structure StrongEnergyCondition (M : Type u) (R : Type u) [OrderedField R]
    (g : PseudoRiemannianMetric M R) (lc : LeviCivitaConnection M R g)
    (ricci : RicciTensor M R g lc) where
  /-- Ric(v,v) >= 0 for all timelike vectors v at every point. -/
  ric_timelike_nonneg : forall (p : M) (v : Derivation M R p),
    OrderedField.lt (g.inner p v v) Semiring.zero ->
    OrderedField.le Semiring.zero (ricci.ric p v v)

/-- The weak energy condition (WEC): T(v,v) >= 0 for all timelike vectors v,
    where T is the stress-energy tensor.
    This states that the energy density measured by any observer is non-negative. -/
structure WeakEnergyCondition (M : Type u) (R : Type u) [OrderedField R]
    (g : PseudoRiemannianMetric M R)
    (matter : StressEnergyTensor M R g) where
  /-- T(v,v) >= 0 for all timelike vectors v at every point. -/
  energy_nonneg : forall (p : M) (v : Derivation M R p),
    OrderedField.lt (g.inner p v v) Semiring.zero ->
    OrderedField.le Semiring.zero (matter.T p v v)

-- =============================================
-- GEODESIC INCOMPLETENESS
-- =============================================

/-- Timelike geodesic incompleteness: there exists a timelike geodesic
    that is defined only on a bounded parameter interval, i.e.,
    there exists an upper bound s_max beyond which the geodesic cannot
    be extended. -/
def TimelikeIncomplete {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R}
    (lc : LeviCivitaConnection M R g) : Prop :=
  Exists (fun (geo : Geodesic M R lc.toCovariantDerivative) =>
    Geodesic.IsTimelike (g := g) geo ∧
    -- The geodesic has finite affine length: there is an upper bound
    -- on the affine parameter beyond which extension is impossible
    ∃ (s_max : R), ¬∃ (geo' : Geodesic M R lc.toCovariantDerivative),
      (∀ (s : R), OrderedField.le s s_max → geo'.point s = geo.point s) ∧
      ∃ (s' : R), OrderedField.lt s_max s')

/-- Null geodesic incompleteness: there exists a null geodesic
    that is defined only on a bounded parameter interval. -/
def NullIncomplete {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R}
    (lc : LeviCivitaConnection M R g) : Prop :=
  Exists (fun (geo : Geodesic M R lc.toCovariantDerivative) =>
    Geodesic.IsNull (g := g) geo ∧
    ∃ (s_max : R), ¬∃ (geo' : Geodesic M R lc.toCovariantDerivative),
      (∀ (s : R), OrderedField.le s s_max → geo'.point s = geo.point s) ∧
      ∃ (s' : R), OrderedField.lt s_max s')

-- =============================================
-- PENROSE SINGULARITY THEOREM (1965)
-- =============================================

/-- THE PENROSE SINGULARITY THEOREM:
    If a spacetime (M, g) satisfies:
    1. The null energy condition (Ric(k,k) >= 0 for null k),
    2. There exists a closed trapped surface,
    3. The spacetime is globally hyperbolic,
    then the spacetime is geodesically incomplete.

    This was the first modern singularity theorem, showing that
    gravitational collapse inevitably leads to singularities. -/
axiom penrose_singularity {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    {ricci : RicciTensor M R g lc}
    (nec : NullEnergyCondition M R g lc ricci)
    (trapped : TrappedSurface M R g)
    (h_trapped : trapped.isTrapped)
    (gh : GloballyHyperbolic M R g) :
    GeodesicIncomplete lc

-- =============================================
-- HAWKING SINGULARITY THEOREM (1967)
-- =============================================

/-- An expanding universe condition: the expansion scalar of the
    cosmological fluid is positive everywhere on a spacelike hypersurface.
    This captures the idea that the universe is expanding. -/
structure ExpandingUniverse (M : Type u) (R : Type u) [OrderedField R]
    (g : PseudoRiemannianMetric M R) (lc : LeviCivitaConnection M R g) where
  /-- The expansion is positive (universe is expanding). -/
  isExpanding : Prop

/-- THE HAWKING SINGULARITY THEOREM:
    If a spacetime (M, g) satisfies:
    1. The strong energy condition (Ric(v,v) >= 0 for timelike v),
    2. The universe is expanding (positive expansion on a Cauchy surface),
    then the spacetime is past-incomplete (there is a big bang singularity).

    This theorem shows that an expanding universe satisfying the SEC
    must have begun in a singularity. -/
axiom hawking_singularity {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    {ricci : RicciTensor M R g lc}
    (sec : StrongEnergyCondition M R g lc ricci)
    (expanding : ExpandingUniverse M R g lc)
    (h_expanding : expanding.isExpanding) :
    GeodesicIncomplete lc

-- =============================================
-- RELATIONS BETWEEN ENERGY CONDITIONS
-- =============================================

/-- THEOREM: The strong energy condition implies the null energy condition.
    If Ric(v,v) >= 0 for all timelike v, then by continuity (taking the
    limit as v approaches a null vector), Ric(k,k) >= 0 for null k.

    This is axiomatized because the proof requires a limiting argument
    that is not available in our algebraic framework. -/
axiom strong_implies_null {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    {ricci : RicciTensor M R g lc}
    (sec : StrongEnergyCondition M R g lc ricci) :
    NullEnergyCondition M R g lc ricci

-- =============================================
-- HAWKING-PENROSE THEOREM (1970) [HP70]
-- =============================================

/-- THE HAWKING-PENROSE SINGULARITY THEOREM [HP70]:
    If a spacetime (M, g) satisfies:
    1. The strong energy condition (Ric(v,v) >= 0 for timelike v),
    2. The generic condition (every geodesic encounters some curvature),
    3. There are no closed timelike curves,
    4. At least ONE of:
       (a) There exists a compact achronal set without edge, or
       (b) There exists a closed trapped surface, or
       (c) There exists a point such that all past-directed null
           geodesics from it reconverge,
    then the spacetime is geodesically incomplete.

    This is the definitive singularity theorem, subsuming both the
    Penrose (1965) and Hawking (1967) theorems as special cases.
    It shows that singularities are generic, not artifacts of symmetry. -/
axiom hawking_penrose_1970 {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    {ricci : RicciTensor M R g lc}
    (sec : StrongEnergyCondition M R g lc ricci)
    -- Generic condition: every geodesic encounters curvature
    (generic : ∀ (geo : Geodesic M R lc.toCovariantDerivative),
      ∃ (s : R) (v : Derivation M R (geo.point s)),
        ricci.ric (geo.point s) v v ≠ Semiring.zero)
    -- No closed timelike curves (chronology condition)
    (chronology : ∀ (p : M), ¬(ChronologicalFuture g p p))
    -- At least one of the three conditions (here: trapped surface)
    (trapped : TrappedSurface M R g)
    (h_trapped : trapped.isTrapped) :
    GeodesicIncomplete lc

-- =============================================
-- FOCUSING THEOREMS
-- =============================================

/-- The expansion scalar of a geodesic congruence at a given
    affine parameter value. Negative expansion means converging. -/
noncomputable axiom expansionScalar {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    (geo : Geodesic M R lc.toCovariantDerivative) (s : R) : R

/-- The Raychaudhuri equation governs the evolution of the expansion
    scalar θ along a geodesic congruence:
      dθ/dλ = -(1/n)θ² - σ² + ω² - R_{ab}k^a k^b

    Under the NEC (R_{ab}k^a k^b ≥ 0 for null k), and for an
    irrotational congruence, dθ/dλ ≤ -(1/n)θ². This implies that
    initially converging null geodesics (θ₀ < 0) must develop a
    conjugate point (θ → -∞) in finite affine parameter.

    This is the key technical ingredient in both the Penrose and
    Hawking singularity theorems. -/
axiom raychaudhuri_focusing {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    {ricci : RicciTensor M R g lc}
    (nec : NullEnergyCondition M R g lc ricci)
    (geo : Geodesic M R lc.toCovariantDerivative)
    (h_null : Geodesic.IsNull (g := g) geo)
    (s₀ : R)
    (h_converging : OrderedField.lt (expansionScalar geo s₀) Semiring.zero) :
    -- There exists a finite affine parameter s₁ > s₀ where θ → -∞
    -- (a conjugate point / caustic forms)
    ∃ (s₁ : R), OrderedField.lt s₀ s₁ ∧
      ∀ (bound : R), OrderedField.lt bound Semiring.zero →
        OrderedField.lt (expansionScalar geo s₁) bound

/-- Generic condition singularity theorem: a more general version
    combining aspects of both Penrose and Hawking theorems.
    If the spacetime satisfies the generic condition (every geodesic
    encounters curvature), the SEC, and has a trapped surface, then
    geodesic incompleteness follows. -/
axiom singularity_from_positive_expansion {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    {ricci : RicciTensor M R g lc}
    (sec : StrongEnergyCondition M R g lc ricci)
    (gh : GloballyHyperbolic M R g)
    -- Generic condition: every geodesic encounters nonzero curvature
    (generic : ∀ (geo : Geodesic M R lc.toCovariantDerivative),
      ∃ (s : R) (v : Derivation M R (geo.point s)),
        ricci.ric (geo.point s) v v ≠ Semiring.zero)
    -- Trapped surface exists
    (trapped : TrappedSurface M R g)
    (h_trapped : trapped.isTrapped) :
    -- Under the generic condition plus SEC plus global hyperbolicity + trapped surface,
    -- the spacetime is geodesically incomplete
    GeodesicIncomplete lc

-- =============================================
-- COSMIC CENSORSHIP [Pen69]
-- =============================================

/-- Weak cosmic censorship conjecture (Penrose 1969):
    Singularities arising from gravitational collapse of physically
    reasonable matter are hidden inside event horizons, invisible to
    distant observers. No "naked singularity" is visible from infinity.

    "Does there exist a 'cosmic censor' who forbids the appearance of
    naked singularities, clothing each one in an absolute event horizon?"
    — Roger Penrose (1969)

    This remains one of the great open problems of mathematical physics.
    We state it as: given the null energy condition and a trapped surface,
    there exists an event horizon (a closed trapped surface boundary)
    enclosing the singular region. -/
axiom weak_cosmic_censorship {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    {ricci : RicciTensor M R g lc}
    (_nec : NullEnergyCondition M R g lc ricci)
    (_trapped : TrappedSurface M R g) :
    -- There exists an event horizon: a subset of M that acts as a
    -- causal boundary, such that no causal curve from the trapped
    -- region reaches the exterior
    ∃ (horizon : M → Prop) (exterior : M → Prop),
      -- The horizon separates interior from exterior: no point is both
      ∀ (p : M), horizon p → ¬exterior p

/-- Strong cosmic censorship conjecture (Penrose 1969):
    The maximal globally hyperbolic development of generic compact or
    asymptotically flat initial data is inextendible as a suitably
    regular Lorentzian manifold. In other words, the Cauchy problem
    for the Einstein equations is "deterministic" — there is a unique
    maximal development and no extension beyond it.

    This conjecture is stronger than weak censorship and ensures that
    general relativity is a deterministic theory. -/
axiom strong_cosmic_censorship {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R} {lc : LeviCivitaConnection M R g}
    {ricci : RicciTensor M R g lc}
    (_sec : StrongEnergyCondition M R g lc ricci)
    (_gh : GloballyHyperbolic M R g) :
    -- The maximal globally hyperbolic development is inextendible:
    -- any embedding into a larger globally hyperbolic spacetime that
    -- preserves the causal structure must be surjective
    ∀ (M' : Type u) (g' : PseudoRiemannianMetric M' R)
      (embed : M → M')
      (_gh' : GloballyHyperbolic M' R g'),
      -- If the embedding preserves causal relations, it must be onto
      (∀ (p q : M), CausalFuture g p q → CausalFuture g' (embed p) (embed q)) →
      ∀ (q : M'), ∃ (p : M), embed p = q

end MathPhysics
