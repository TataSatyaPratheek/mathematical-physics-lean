/-
  Friedmann-Lemaitre-Robertson-Walker cosmology.

  "The theory must not contradict empirical facts... The second point
  of view is not concerned with the relation to observation but with
  the premises of the theory itself, with what may briefly but vaguely
  be characterized as the 'naturalness' or 'logical simplicity' of
  the premises."
  — A. Einstein, "Autobiographical Notes" (1949) [Ein49]

  "If you are out to describe the truth, leave elegance to the tailor."
  — Ludwig Boltzmann

  "Spacetime tells matter how to move; matter tells spacetime how to curve."
  — J.A. Wheeler, in Misner, Thorne, Wheeler, "Gravitation" (1973)

  The FLRW metric describes a homogeneous and isotropic universe.
  The Einstein equations [Ein15] reduce to the Friedmann equations governing
  the scale factor a(t). Einstein himself introduced the cosmological
  constant [Ein17] to obtain a static universe; when Hubble's observations
  showed the universe is expanding, Einstein reportedly called the
  cosmological constant his "biggest blunder" — yet modern observations
  of accelerating expansion have vindicated it.

  Combined with the Hawking-Penrose singularity theorems, these equations
  imply that an expanding universe satisfying the strong energy condition
  must have begun in a singularity — the Big Bang.

  Boltzmann's statistical mechanics [Bol98] underpins cosmological
  thermodynamics: the radiation-dominated early universe is a thermal
  bath whose entropy density follows from Boltzmann statistics, and
  the cosmic microwave background is the most perfect blackbody
  spectrum ever observed — a direct manifestation of Boltzmann's
  equilibrium distribution.

  References:
    [Bol77]  L. Boltzmann, "Uber die Beziehung zwischen dem zweiten
             Hauptsatze der mechanischen Warmetheorie und der
             Wahrscheinlichkeitsrechnung", Wiener Berichte 76 (1877)
             373-435 — kinetic theory and H-theorem.
    [Bol98]  L. Boltzmann, "Vorlesungen uber Gastheorie", 2 vols.,
             J.A. Barth, Leipzig (1896-1898) — statistical mechanics
             of radiation and thermal equilibrium.
    [Ein15]  A. Einstein, "Die Feldgleichungen der Gravitation",
             Sitz. Preuss. Akad. Wiss. (1915) 844–847.
    [Ein17]  A. Einstein, "Kosmologische Betrachtungen zur allgemeinen
             Relativitaetstheorie", Sitz. Preuss. Akad. Wiss. (1917)
             142–152 — introduction of the cosmological constant.
    [Fri22]  A. Friedmann, "Uber die Krummung des Raumes", Z. Phys. 10
             (1922) 377-386.
    [Lem27]  G. Lemaitre, "Un Univers homogene de masse constante et de
             rayon croissant", Ann. Soc. Sci. Bruxelles A47 (1927) 49-59.
    [Ein49]  A. Einstein, "Autobiographical Notes", in P.A. Schilpp (ed.),
             Albert Einstein: Philosopher-Scientist, Library of Living
             Philosophers (1949).
    [Haw67]  S.W. Hawking, "The occurrence of singularities in cosmology. III.",
             Proc. R. Soc. A 300 (1967) 187-201.
    [HP70]   S.W. Hawking, R. Penrose, "The singularities of gravitational
             collapse and cosmology", Proc. R. Soc. A 314 (1970) 529-548.
    [MTW73]  C.W. Misner, K.S. Thorne, J.A. Wheeler, "Gravitation",
             W.H. Freeman (1973), Chapters 27-28 (Idealized cosmologies).
-/

import MathPhysics.Relativity.Einstein4

namespace MathPhysics

universe u

-- ═══════════════════════════════════════════
-- FLRW DATA
-- ═══════════════════════════════════════════

/-- FLRW cosmological data: a spacetime with homogeneous and isotropic
    spatial slices, parametrized by a scale factor a(t) and spatial
    curvature parameter k ∈ {-1, 0, 1}.
    ds² = -dt² + a(t)²[dr²/(1-kr²) + r²dΩ²]. -/
structure FLRWData (M : Type u) (R : Type u) [OrderedField R] where
  /-- The scale factor a : R → R (function of cosmic time). -/
  scaleFactor : R → R
  /-- The spatial curvature parameter: k = -1 (open), 0 (flat), or 1 (closed). -/
  curvatureParam : R
  /-- Cosmic time coordinate. -/
  cosmicTime : M → R
  /-- The FLRW metric. -/
  metric : PseudoRiemannianMetric M R
  /-- Levi-Civita connection. -/
  lc : LeviCivitaConnection M R metric
  /-- Scale factor is positive (universe exists). -/
  scale_positive : ∀ (t : R), OrderedField.lt Semiring.zero (scaleFactor t)

-- ═══════════════════════════════════════════
-- HUBBLE PARAMETER
-- ═══════════════════════════════════════════

/-- The Hubble parameter: H(t) = ȧ(t)/a(t).
    Measures the rate of expansion of the universe. -/
noncomputable axiom hubbleParameter {R : Type u} [OrderedField R]
    (scaleFactor : R → R) (t : R) : R

/-- The Hubble parameter at the present time t₀.
    H₀ ≈ 70 km/s/Mpc in physical units. -/
noncomputable def hubbleConstant {R : Type u} [OrderedField R]
    (scaleFactor : R → R) (t₀ : R) : R :=
  hubbleParameter scaleFactor t₀

-- ═══════════════════════════════════════════
-- FRIEDMANN EQUATIONS
-- ═══════════════════════════════════════════

/-- The energy density of the cosmological fluid. -/
structure CosmologicalFluid (R : Type u) [OrderedField R] where
  /-- Energy density ρ(t). -/
  density : R → R
  /-- Pressure P(t). -/
  pressure : R → R
  /-- Energy density is non-negative. -/
  density_nonneg : ∀ (t : R), OrderedField.le Semiring.zero (density t)

/-- The first Friedmann equation: H^2 = coupling * rho - k/a^2 + Lambda/3.
    This is the tt-component of the Einstein equations for FLRW.
    The coupling absorbs the factor 8 pi G / 3. [MTW73 eq. 27.74] -/
axiom friedmann_equation {M : Type u} {R : Type u} [OrderedField R]
    (flrw : FLRWData M R)
    (fluid : CosmologicalFluid R)
    (cosmologicalConstant : R)
    (coupling : R)
    (t : R) :
    Semiring.mul (hubbleParameter flrw.scaleFactor t)
                  (hubbleParameter flrw.scaleFactor t) =
    Semiring.add
      (Semiring.add
        (Semiring.mul coupling (fluid.density t))  -- (8 pi G / 3) rho
        (Ring.neg (Semiring.mul flrw.curvatureParam
          (Field.field_inv (Semiring.mul (flrw.scaleFactor t) (flrw.scaleFactor t))))))
      cosmologicalConstant  -- + Lambda/3 (absorbed into the constant)

/-- The deceleration parameter q(t) = -ä a / ȧ² measures whether
    the expansion is accelerating (q < 0) or decelerating (q > 0). -/
noncomputable axiom decelerationParameter {R : Type u} [OrderedField R]
    (scaleFactor : R → R) (t : R) : R

/-- The acceleration equation [Ein15, Ein17]: a''/a = -(coupling)(rho + 3P) + Lambda/3.
    This is the trace of the spatial Einstein equations for FLRW.

    If rho + 3P > 0 and Lambda = 0 (strong energy condition for a perfect fluid
    with no cosmological constant), then a'' < 0 and the expansion decelerates
    — gravity attracts. The deceleration parameter q = -a'' a / a'^2 is positive.

    Einstein's cosmological constant [Ein17] can counteract this deceleration;
    indeed, observations show q < 0 today (accelerating expansion). -/
axiom acceleration_equation {M : Type u} {R : Type u} [OrderedField R]
    (flrw : FLRWData M R)
    (fluid : CosmologicalFluid R)
    (coupling : R)
    (cosmologicalConstant : R)
    (t : R) :
    -- The deceleration parameter satisfies the acceleration equation:
    -- when the strong energy condition holds and Lambda = 0, q > 0 (decelerating)
    (OrderedField.le Semiring.zero
      (Semiring.add (fluid.density t)
        (Semiring.add (Semiring.add (fluid.pressure t) (fluid.pressure t))
          (fluid.pressure t)))) →
    (cosmologicalConstant = Semiring.zero) →
    (OrderedField.lt Semiring.zero coupling) →
      -- Positive coupling + SEC + no Lambda implies deceleration: q >= 0
      OrderedField.le Semiring.zero (decelerationParameter flrw.scaleFactor t)

-- ═══════════════════════════════════════════
-- COSMOLOGICAL REDSHIFT
-- ═══════════════════════════════════════════

/-- The cosmological redshift z of light emitted at t_emit and observed at t_obs.
    Axiomatized since we lack the null geodesic integration to derive it.
    The physical content is that z depends on the scale factor ratio. -/
noncomputable axiom cosmologicalRedshift {R : Type u} [OrderedField R]
    (scaleFactor : R → R) (t_emit t_obs : R) : R

/-- Cosmological redshift: the wavelength of light stretches with the
    scale factor. If light is emitted at time t_emit and observed at t_obs,
    then 1 + z = a(t_obs)/a(t_emit).
    This follows from the null geodesic equation in the FLRW metric. -/
axiom cosmological_redshift {R : Type u} [OrderedField R]
    (scaleFactor : R → R) (t_emit t_obs : R) :
    Semiring.add Semiring.one (cosmologicalRedshift scaleFactor t_emit t_obs) =
    Semiring.mul (scaleFactor t_obs)
      (Field.field_inv (scaleFactor t_emit))

/-- In a matter-dominated flat universe (k=0, P=0),
    a(t) ∝ t^(2/3). Since we lack exponentiation, we state the
    equivalent relation: a(t)³ ∝ t² (i.e., a³/t² = const).

    The hypotheses now carry actual content rather than being `True`. -/
axiom matter_dominated_expansion {M : Type u} {R : Type u} [OrderedField R]
    (flrw : FLRWData M R)
    (fluid : CosmologicalFluid R)
    (h_flat : flrw.curvatureParam = Semiring.zero)
    (h_dust : ∀ (t : R), fluid.pressure t = Semiring.zero) :
    -- a(t)³ / t² is constant: for any two times t₁, t₂,
    -- a(t₁)³ * t₂² = a(t₂)³ * t₁²
    ∀ (t₁ t₂ : R),
      Semiring.mul
        (Semiring.mul (Semiring.mul (flrw.scaleFactor t₁) (flrw.scaleFactor t₁))
          (flrw.scaleFactor t₁))
        (Semiring.mul t₂ t₂) =
      Semiring.mul
        (Semiring.mul (Semiring.mul (flrw.scaleFactor t₂) (flrw.scaleFactor t₂))
          (flrw.scaleFactor t₂))
        (Semiring.mul t₁ t₁)

-- ═══════════════════════════════════════════
-- COSMOLOGICAL SINGULARITY [HP70]
-- ═══════════════════════════════════════════

/-- The Hawking-Penrose cosmological singularity [HP70, Haw67]:
    an expanding universe satisfying the strong energy condition
    (ρ + 3P ≥ 0) is past-incomplete — there is a Big Bang singularity.

    This is the cosmological application of the Hawking singularity
    theorem (1967) and the Hawking-Penrose theorem (1970). The
    conclusion is that the universe had a beginning. -/
axiom cosmological_singularity {M : Type u} {R : Type u} [OrderedField R]
    (flrw : FLRWData M R)
    (fluid : CosmologicalFluid R)
    -- Strong energy condition for perfect fluid: ρ + 3P ≥ 0
    (h_sec : ∀ (t : R), OrderedField.le Semiring.zero
      (Semiring.add (fluid.density t)
        (Semiring.add (Semiring.add (fluid.pressure t) (fluid.pressure t))
          (fluid.pressure t)))) :
    -- There exists a time t₀ where a(t₀) → 0 (the Big Bang)
    ∃ (t₀ : R), ∀ (bound : R),
      OrderedField.lt Semiring.zero bound →
      OrderedField.lt (flrw.scaleFactor t₀) bound

end MathPhysics
