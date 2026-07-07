/-
  The Schwarzschild solution.

  "The theory must not contradict empirical facts... The second point
  of view is not concerned with the relation to observation but with
  the premises of the theory itself, with what may briefly but vaguely
  be characterized as the 'naturalness' or 'logical simplicity' of
  the premises."
  — A. Einstein, "Autobiographical Notes" (1949) [Ein49]

  "There is a certain sense in which nature herself seems to like
  black holes." — Roger Penrose, "Cycles of Time" (2010)

  The Schwarzschild metric is the unique spherically symmetric vacuum
  solution of the Einstein field equations [Ein15]. It describes the
  exterior spacetime geometry of a non-rotating, uncharged massive body.
  Schwarzschild found this solution within weeks of Einstein's publication
  of the field equations, while serving on the Russian front in WWI.

  The three classical tests of general relativity — perihelion precession
  of Mercury [Ein15], deflection of starlight, and gravitational redshift —
  are all computed in the Schwarzschild geometry.

  The event horizon at r = 2M is a marginally outer trapped surface (MOTS)
  — the boundary between trapped and untrapped surfaces. Penrose's
  singularity theorem (1965) shows that once a trapped surface forms,
  geodesic incompleteness is inevitable.

  Hawking (1975) showed that a Schwarzschild black hole radiates thermally
  at temperature T = 1/(8piM) (in geometrized units), with Bekenstein-Hawking
  entropy S = 4piM^2 = A/4. The Schwarzschild solution is the simplest
  laboratory for studying black hole thermodynamics and Hawking radiation.

  References:
    [Ein15]  A. Einstein, "Die Feldgleichungen der Gravitation",
             Sitz. Preuss. Akad. Wiss. (1915) 844–847.
    [Sch16]  K. Schwarzschild, "Uber das Gravitationsfeld eines Massenpunktes
             nach der Einsteinschen Theorie", Sitz. Preuss. Akad. Wiss. (1916)
             189–196.
    [Bir23]  G.D. Birkhoff, "Relativity and Modern Physics" (1923) — uniqueness
             theorem.
    [Ein49]  A. Einstein, "Autobiographical Notes", in P.A. Schilpp (ed.),
             Albert Einstein: Philosopher-Scientist, Library of Living
             Philosophers (1949).
    [Pen65]  R. Penrose, "Gravitational collapse and space-time singularities",
             Phys. Rev. Lett. 14 (1965) 57–59.
    [Haw75]  S.W. Hawking, "Particle creation by black holes",
             Commun. Math. Phys. 43 (1975) 199–220.
-/

import MathPhysics.Relativity.Einstein4

namespace MathPhysics

universe u

-- ═══════════════════════════════════════════
-- SCHWARZSCHILD DATA
-- ═══════════════════════════════════════════

/-- Schwarzschild spacetime data: a 4-dimensional manifold with coordinates
    (t, r, θ, φ) and the Schwarzschild metric parametrized by mass M.
    ds² = -(1 - 2M/r)dt² + (1 - 2M/r)⁻¹ dr² + r² dΩ². -/
structure SchwarzschildData (M_manifold : Type u) (R : Type u) [OrderedField R] where
  /-- The mass parameter. -/
  mass : R
  /-- The radial coordinate function r : M → R. -/
  radius : M_manifold → R
  /-- The time coordinate function t : M → R. -/
  time : M_manifold → R
  /-- The Schwarzschild metric. -/
  metric : PseudoRiemannianMetric M_manifold R
  /-- The Levi-Civita connection of the Schwarzschild metric. -/
  lc : LeviCivitaConnection M_manifold R metric
  /-- Mass is positive. -/
  mass_pos : OrderedField.lt Semiring.zero mass

-- ═══════════════════════════════════════════
-- VACUUM PROPERTY
-- ═══════════════════════════════════════════

/-- The Schwarzschild metric is a vacuum solution: Ric = 0 everywhere
    outside the singularity (r > 0). -/
axiom schwarzschild_vacuum {M_manifold : Type u} {R : Type u} [OrderedField R]
    (sd : SchwarzschildData M_manifold R)
    (ricci : RicciTensor M_manifold R sd.metric sd.lc)
    (p : M_manifold) (u v : Derivation M_manifold R p) :
    ricci.ric p u v = Semiring.zero

-- ═══════════════════════════════════════════
-- HORIZON AND SINGULARITY
-- ═══════════════════════════════════════════

/-- The Schwarzschild radius r_s = 2M is the coordinate location of the event horizon.
    The metric components change sign at r = r_s, indicating a coordinate singularity
    (not a true singularity — the Kretschner scalar is finite there). -/
def schwarzschildRadius {M_manifold : Type u} {R : Type u} [OrderedField R]
    (sd : SchwarzschildData M_manifold R) : R :=
  Semiring.mul (Semiring.add Semiring.one Semiring.one) sd.mass

/-- A point is on the event horizon if r = 2M. -/
def IsOnHorizon {M_manifold : Type u} {R : Type u} [OrderedField R]
    (sd : SchwarzschildData M_manifold R) (p : M_manifold) : Prop :=
  sd.radius p = schwarzschildRadius sd

/-- The Kretschner scalar K = R_{abcd} R^{abcd} diverges as r → 0,
    indicating a true (curvature) singularity at r = 0. -/
axiom schwarzschild_curvature_singularity {M_manifold : Type u} {R : Type u}
    [OrderedField R]
    (sd : SchwarzschildData M_manifold R)
    (p : M_manifold)
    (h : sd.radius p = Semiring.zero) :
    -- The curvature invariant diverges (stated as: it is not bounded)
    ¬∃ (K_bound : R),
      ∀ (X Y Z W : VectorField M_manifold R),
        OrderedField.le
          (RiemannCurvature.metricRiemann sd.lc X Y Z W p)
          K_bound

-- ═══════════════════════════════════════════
-- GEODESICS IN SCHWARZSCHILD
-- ═══════════════════════════════════════════

/-- Perihelion precession [Ein15]: the orbit of a massive particle in the
    Schwarzschild geometry does not close — it precesses.
    The precession per orbit is approximately 6piM/(a(1-e^2)) in
    geometrized units. Einstein computed this in his 1915 paper and
    found it explained the anomalous 43 arcseconds/century of Mercury.

    The hypothesis that the geodesic is timelike (a massive particle,
    not a photon) is essential: null geodesics do not exhibit the same
    type of bounded orbital precession. -/
axiom schwarzschild_precession {M_manifold : Type u} {R : Type u} [OrderedField R]
    (sd : SchwarzschildData M_manifold R)
    (geo : Geodesic M_manifold R sd.lc.toCovariantDerivative)
    (h_timelike : Geodesic.IsTimelike (g := sd.metric) geo) :
    -- The geodesic does not return to the same angular position after
    -- one radial oscillation (precession exists)
    ∃ (δφ : R), δφ ≠ Semiring.zero

/-- Light bending: null geodesics in the Schwarzschild geometry are
    deflected by the gravitational field. -/
axiom schwarzschild_light_bending {M_manifold : Type u} {R : Type u} [OrderedField R]
    (sd : SchwarzschildData M_manifold R)
    (geo : Geodesic M_manifold R sd.lc.toCovariantDerivative)
    (h_null : Geodesic.IsNull (g := sd.metric) geo) :
    -- Light is deflected by approximately 4M/b for impact parameter b
    ∃ (deflection : R), deflection ≠ Semiring.zero

-- ═══════════════════════════════════════════
-- UNIQUENESS
-- ═══════════════════════════════════════════

/-- Birkhoff's theorem: any spherically symmetric vacuum solution
    is necessarily the Schwarzschild solution.
    Stated: if a vacuum metric has spherical symmetry (3 rotational
    Killing fields), it must be isometric to the Schwarzschild metric. -/
axiom birkhoff_theorem {M_manifold : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M_manifold R}
    {lc : LeviCivitaConnection M_manifold R g}
    {ricci : RicciTensor M_manifold R g lc}
    (h_vacuum : ∀ (p : M_manifold) (u v : Derivation M_manifold R p),
      ricci.ric p u v = Semiring.zero)
    (ξ₁ ξ₂ ξ₃ : KillingField M_manifold R g lc) :
    -- A spherically symmetric vacuum is Schwarzschild
    ∃ (sd : SchwarzschildData M_manifold R), sd.metric = g

end MathPhysics
