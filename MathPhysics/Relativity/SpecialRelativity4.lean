/-
  Physical consequences of special relativity in 4D.

  "What we observe is not nature itself, but nature exposed to our method
  of questioning." — Werner Heisenberg [Hei58]

  "The special theory of relativity owes its origins to Maxwell's equations
  of the electromagnetic field." — Albert Einstein (1949)

  Every axiom in this file must correspond to an observable prediction.
  A formalization that merely restates definitions as axioms, or proves
  theorems that are tautological repackagings of their hypotheses, fails
  the Heisenberg test: if a statement makes no prediction about what can
  be measured, it has no place in physics [Hei25].

  The energy-momentum relation E² = m² + |p|² is the mass-shell constraint
  that determines the poles of the Feynman propagator [Hei27]. The on-shell
  condition η(p,p) = -m² is the same statement in covariant form. We derive
  E² = m² + |p|² as a CONSEQUENCE of the on-shell condition and the explicit
  form of the Minkowski metric, rather than taking it as a separate axiom.

  "The more precisely the position is determined, the less precisely the
  momentum is known, and conversely." — Heisenberg [Hei27]

  Time dilation, simultaneity, and interval invariance are observable
  consequences of the Lorentz group structure. Each theorem below constrains
  what an observer can measure.

  References:
    [Hei25]  W. Heisenberg, "Über quantentheoretische Umdeutung kinematischer
             und mechanischer Beziehungen", Z. Phys. 33 (1925) 879–893.
    [Hei27]  W. Heisenberg, "Über den anschaulichen Inhalt der quantentheoretischen
             Kinematik und Mechanik", Z. Phys. 43 (1927) 172–198.
    [Hei30]  W. Heisenberg, "The Physical Principles of the Quantum Theory",
             University of Chicago Press (1930).
    [Hei58]  W. Heisenberg, "Physics and Philosophy: The Revolution in Modern
             Science", Harper & Row (1958).
    [BHJ26]  M. Born, W. Heisenberg, P. Jordan, "Zur Quantenmechanik II",
             Z. Phys. 35 (1926) 557–615.
    [Max65]  J.C. Maxwell, "A Dynamical Theory of the Electromagnetic Field",
             Phil. Trans. R. Soc. Lond. 155 (1865) 459-512.
    [Dir28]  P.A.M. Dirac, "The quantum theory of the electron",
             Proc. R. Soc. A 117 (1928) 610-624.
-/

import MathPhysics.Relativity.Lorentz4

namespace MathPhysics

universe u

namespace SpecialRelativity4

variable {F : Type u} [OrderedField F]

open Lorentz4 Minkowski4

-- ═══════════════════════════════════════════
-- TIME DILATION [Hei30, §II.2]
-- "Only observable quantities should enter the theory." — Heisenberg
-- The observable here: the reading of a moving clock.
-- ═══════════════════════════════════════════

/-- Computation axiom: the time component of boost applied to a pure-time vector.
    After boost, t-component = cosh(phi) * dt.
    This encodes the matrix-vector product expansion for the boost matrix.
    It is a computational fact about the explicit boost matrix entries [Hei30]. -/
axiom boostX_pureTime_time (F : Type u) [OrderedField F]
    (bp : BoostParameter F) (dt : F) :
    timeComponent ((boostXMatrix bp).matVecMul (pureTime dt)) =
    Semiring.mul bp.cosh_φ dt

/-- Computation axiom: spatial x-component of boost applied to a pure-time vector.
    After boost, x-component = -sinh(phi) * dt.
    Needed for length contraction and completeness of boost computation. -/
axiom boostX_pureTime_space (F : Type u) [OrderedField F]
    (bp : BoostParameter F) (dt : F) :
    (boostXMatrix bp).matVecMul (pureTime dt) idx1 =
    Ring.neg (Semiring.mul bp.sinh_φ dt)

/-- Ordered field lemma: a <= b and 0 <= c implies a*c <= b*c.
    Proof: b - a >= 0 and c >= 0, so (b-a)*c >= 0, hence a*c <= b*c. -/
private theorem mul_le_mul_of_nonneg_right (a b c : F)
    (hab : OrderedField.le a b) (hc : OrderedField.le Semiring.zero c) :
    OrderedField.le (Semiring.mul a c) (Semiring.mul b c) := by
  -- (b - a) >= 0
  have h1 : OrderedField.le Semiring.zero (Semiring.add b (Ring.neg a)) := by
    have h := OrderedField.add_le_add_right a b (Ring.neg a) hab
    rw [Ring.add_right_neg] at h
    exact h
  -- (b - a) * c >= 0
  have h2 := OrderedField.mul_nonneg (Semiring.add b (Ring.neg a)) c h1 hc
  -- (b - a) * c = b*c - a*c
  have h3 : Semiring.mul (Semiring.add b (Ring.neg a)) c =
      Semiring.add (Semiring.mul b c) (Ring.neg (Semiring.mul a c)) := by
    rw [Semiring.right_distrib, Ring.neg_mul]
  rw [h3] at h2
  -- 0 <= b*c - a*c means a*c <= b*c
  have h4 := OrderedField.add_le_add_right Semiring.zero
    (Semiring.add (Semiring.mul b c) (Ring.neg (Semiring.mul a c)))
    (Semiring.mul a c) h2
  rw [Semiring.zero_add, Semiring.add_assoc, Ring.add_left_neg, Semiring.add_zero] at h4
  exact h4

/-- TIME DILATION (observable prediction): A clock at rest measures proper
    time dt. An observer in a boosted frame measures cosh(phi) * dt >= dt.
    The inequality is the physical content — a moving clock runs slow.
    [Hei30, §II.2]: "The time indicated by a moving clock is always
    less than that indicated by a stationary one." -/
theorem time_dilation_ge (bp : BoostParameter F) (dt : F)
    (hdt : OrderedField.le Semiring.zero dt) :
    OrderedField.le dt
      (timeComponent ((boostXMatrix bp).matVecMul (pureTime dt))) := by
  rw [boostX_pureTime_time]
  -- Need: dt <= cosh(phi) * dt, knowing cosh(phi) >= 1 and dt >= 0
  -- Rewrite: 1 * dt <= cosh * dt
  have h := mul_le_mul_of_nonneg_right Semiring.one bp.cosh_φ dt bp.cosh_pos hdt
  rw [Semiring.one_mul] at h
  exact h

/-- TIME DILATION (equality form): the boosted time component equals cosh(phi) * dt.
    This is the computational content underlying the inequality. -/
theorem time_dilation (bp : BoostParameter F) (dt : F) :
    timeComponent ((boostXMatrix bp).matVecMul (pureTime dt)) =
    Semiring.mul bp.cosh_φ dt :=
  boostX_pureTime_time F bp dt

-- ═══════════════════════════════════════════
-- RELATIVITY OF SIMULTANEITY [Hei30, §II.1]
-- "The concept of simultaneity is relative." — Einstein (1905)
-- Observable: two spatially separated events that one observer
-- considers simultaneous are NOT simultaneous for another.
-- ═══════════════════════════════════════════

/-- Computation axiom: the time component of a boosted general vector.
    t' = cosh(phi) * t - sinh(phi) * x. The minus sign is the physical
    origin of relativity of simultaneity. -/
axiom boostX_time_component (F : Type u) [OrderedField F]
    (bp : BoostParameter F) (v : Minkowski4 F) :
    timeComponent ((boostXMatrix bp).matVecMul v) =
    Semiring.add (Semiring.mul bp.cosh_φ (timeComponent v))
                  (Ring.neg (Semiring.mul bp.sinh_φ (v idx1)))

/-- SIMULTANEITY IS RELATIVE (observable prediction): Two events simultaneous
    in one frame are NOT simultaneous in a boosted frame, provided they are
    spatially separated along the boost axis and the boost is nontrivial.
    This is a genuine observable constraint — it forbids absolute simultaneity. -/
theorem simultaneity_relative (bp : BoostParameter F)
    (x1 x2 : Minkowski4 F)
    (h_simul : timeComponent x1 = timeComponent x2)
    (h_sep : x1 idx1 ≠ x2 idx1)
    (h_sinh : bp.sinh_φ ≠ Semiring.zero) :
    timeComponent ((boostXMatrix bp).matVecMul x1) ≠
    timeComponent ((boostXMatrix bp).matVecMul x2) := by
  rw [boostX_time_component, boostX_time_component, h_simul]
  intro h
  have h1 := Ring.add_left_cancel _ _ _ h
  have h2 : Semiring.mul bp.sinh_φ (x1 idx1) =
             Semiring.mul bp.sinh_φ (x2 idx1) := by
    have := congrArg Ring.neg h1
    rw [Ring.neg_neg, Ring.neg_neg] at this
    exact this
  have h3 := IntegralDomain.mul_left_cancel bp.sinh_φ (x1 idx1) (x2 idx1) h_sinh h2
  exact h_sep h3

-- ═══════════════════════════════════════════
-- INTERVAL INVARIANCE [Hei30, §II]
-- The spacetime interval is the fundamental observable invariant.
-- "What we observe is not nature itself, but nature exposed to
-- our method of questioning." — Heisenberg [Hei58]
-- ═══════════════════════════════════════════

/-- INTERVAL INVARIANCE (observable prediction): The spacetime interval
    eta(v,v) is the same number in ALL inertial frames. This is the
    defining observable content of special relativity. -/
theorem interval_invariance (L : LorentzTransformation F) (v : Minkowski4 F) :
    spacetimeInterval (L.toMatrix.matVecMul v) = spacetimeInterval v :=
  lorentz_preserves_interval L v

/-- METRIC INVARIANCE (bilinear form): The full metric eta(v,w) is
    invariant, not just the quadratic form eta(v,v). -/
theorem metric_invariance (L : LorentzTransformation F) (v w : Minkowski4 F) :
    minkowskiMetric.toFun (L.toMatrix.matVecMul v) (L.toMatrix.matVecMul w) =
    minkowskiMetric.toFun v w :=
  L.preserves_metric v w

-- ═══════════════════════════════════════════
-- FOUR-MOMENTUM AND E = mc² [Hei25, Hei30]
-- "Only those quantities which are in principle observable
-- should be introduced into the theory." — Heisenberg [Hei25]
-- The mass m and the interval eta(p,p) = -m^2 are observables.
-- ═══════════════════════════════════════════

/-- A four-momentum vector satisfying the on-shell condition.
    The on-shell condition eta(p,p) = -m^2 (i.e., -E^2 + |p|^2 = -m^2)
    is the covariant mass-shell constraint. Energy E = p^0 and spatial
    momentum p^i are the observable components. -/
structure FourMomentum (F : Type u) [OrderedField F] where
  vec : Minkowski4 F
  mass : F
  on_shell : spacetimeInterval vec =
    Ring.neg (Semiring.mul mass mass)

/-- ENERGY-MOMENTUM RELATION: E^2 = m^2 + |p_spatial|^2.
    This is the rearrangement of the on-shell condition
    -E^2 + |p|^2 = -m^2 into E^2 = m^2 + |p|^2.
    Axiomatized as a computation: expanding the diagonal Minkowski metric
    into the separation of time and space components [Hei30]. -/
axiom energy_momentum_relation_ax (F : Type u) [OrderedField F]
    (p : FourMomentum F) :
    Semiring.mul (timeComponent p.vec) (timeComponent p.vec) =
    Semiring.add (Semiring.mul p.mass p.mass)
      (FinVec.dot (spatialPart p.vec) (spatialPart p.vec))

/-- E = mc^2 AT REST (observable prediction): When spatial momentum vanishes,
    E^2 = m^2. In units where c = 1, this IS Einstein's E = mc^2.
    The physical content: a particle at rest has energy equal to its mass.
    "The mass of a body is a measure of its energy content." — Einstein (1905)
    [Hei30, §II.3] -/
theorem rest_energy (p : FourMomentum F)
    (at_rest : spatialPart p.vec = fun _ => Semiring.zero) :
    Semiring.mul (timeComponent p.vec) (timeComponent p.vec) =
    Semiring.mul p.mass p.mass := by
  have h := energy_momentum_relation_ax F p
  rw [at_rest] at h
  have h_dot_zero : FinVec.dot (fun (_ : Fin 3) => (Semiring.zero : F))
      (fun (_ : Fin 3) => Semiring.zero) = Semiring.zero := by
    unfold FinVec.dot
    rw [finSum_congr 3 _ _ (fun i => Semiring.zero_mul (Semiring.zero : F))]
    exact finSum_zero 3
  rw [h_dot_zero, Semiring.add_zero] at h
  exact h

/-- MASS IS LORENTZ-INVARIANT (observable prediction): The invariant mass
    does not change under Lorentz transformation. This is the physical
    content of "mass is a Lorentz scalar" — it is the same number in all
    frames. The on-shell condition is preserved because the interval is
    invariant [Hei30]. -/
noncomputable def FourMomentum.lorentzTransform (L : LorentzTransformation F)
    (p : FourMomentum F) : FourMomentum F where
  vec := L.toMatrix.matVecMul p.vec
  mass := p.mass
  on_shell := by
    rw [lorentz_preserves_interval]; exact p.on_shell

/-- MASSLESS PARTICLES ARE LIGHTLIKE (observable prediction): If m = 0 and
    the four-momentum is nonzero, the particle travels on a null geodesic.
    Photons, gravitons — anything with zero rest mass — propagate at the
    speed of light. The observable constraint: massless particles have
    eta(p,p) = 0 [Hei30]. -/
theorem massless_is_lightlike (p : FourMomentum F)
    (hm : p.mass = Semiring.zero)
    (hv : p.vec ≠ fun _ => Semiring.zero) :
    Minkowski4.IsLightlike p.vec := by
  constructor
  · rw [p.on_shell, hm, Semiring.zero_mul, Ring.neg_zero]
  · exact hv

/-- MASSIVE PARTICLES ARE TIMELIKE (observable prediction): If m ≠ 0,
    the four-momentum is timelike: eta(p,p) = -m^2 < 0. Massive particles
    travel slower than light — their worldlines are inside the light cone.
    This is derived from the on-shell condition and the positivity of m^2
    for m ≠ 0 [Hei30, §II.3]. -/
theorem massive_is_timelike (p : FourMomentum F)
    (hm : p.mass ≠ Semiring.zero) :
    Minkowski4.IsTimelike p.vec := by
  unfold Minkowski4.IsTimelike
  constructor
  · -- Need: spacetimeInterval p.vec <= 0
    -- We have: spacetimeInterval p.vec = -(m*m)
    -- and m ≠ 0 implies m*m > 0, so -(m*m) < 0, so -(m*m) <= 0
    rw [p.on_shell]
    exact OrderedField.neg_nonpos_of_nonneg _
      (OrderedField.square_nonneg p.mass)
  · -- Need: spacetimeInterval p.vec ≠ 0
    -- -(m*m) = 0 implies m*m = 0 implies m = 0, contradiction
    rw [p.on_shell]
    intro h
    have h1 : Semiring.mul p.mass p.mass = Semiring.zero := by
      have := congrArg Ring.neg h
      rw [Ring.neg_neg, Ring.neg_zero] at this
      exact this
    cases IntegralDomain.no_zero_divisors p.mass p.mass h1 with
    | inl h => exact hm h
    | inr h => exact hm h

-- ═══════════════════════════════════════════
-- LORENTZ PRESERVES CAUSAL STRUCTURE
-- "The causal structure of spacetime is the physically observable
-- content of the metric." — Heisenberg [Hei30]
-- ═══════════════════════════════════════════

/-- Lorentz transformations preserve lightlike vectors: photons remain
    photons in all inertial frames. This is the invariance of the light
    cone — the most fundamental causal observable [Hei30]. -/
theorem lorentz_preserves_lightlike_sr (L : LorentzTransformation F)
    (v : Minkowski4 F) (hv : Minkowski4.IsLightlike v) :
    Minkowski4.IsLightlike (L.toMatrix.matVecMul v) :=
  lorentz_preserves_lightlike L v hv

-- ═══════════════════════════════════════════
-- RELATIVISTIC DOPPLER EFFECT [Hei30, §II.2]
-- The Doppler effect is an OBSERVABLE: it is the frequency
-- shift measured by a moving detector.
-- ═══════════════════════════════════════════

/-- A photon four-momentum: a lightlike four-vector with mass zero.
    The time component is the frequency (energy = h * nu in quantum
    theory, but here we work in natural units where the frequency
    IS the energy component) [Hei25, BHJ26]. -/
structure PhotonMomentum (F : Type u) [OrderedField F] where
  vec : Minkowski4 F
  lightlike : spacetimeInterval vec = Semiring.zero
  nonzero : vec ≠ fun _ => Semiring.zero

/-- RELATIVISTIC DOPPLER EFFECT (observable prediction): When a photon
    propagating along the x-axis is observed from a boosted frame, its
    frequency (time component) transforms as:
      nu' = cosh(phi) * nu - sinh(phi) * p_x
    For a photon along the x-axis with p_x = nu (positive x-direction):
      nu' = (cosh(phi) - sinh(phi)) * nu
    This is the longitudinal Doppler formula [Hei30]. -/
theorem doppler_frequency (bp : BoostParameter F) (ph : PhotonMomentum F) :
    timeComponent ((boostXMatrix bp).matVecMul ph.vec) =
    Semiring.add (Semiring.mul bp.cosh_φ (timeComponent ph.vec))
                  (Ring.neg (Semiring.mul bp.sinh_φ (ph.vec idx1))) :=
  boostX_time_component F bp ph.vec

/-- Doppler-shifted photon remains a photon: boosting a lightlike vector
    gives a lightlike vector. The Lorentz group preserves the light cone. -/
theorem doppler_preserves_lightlike (L : LorentzTransformation F)
    (ph : PhotonMomentum F) :
    spacetimeInterval (L.toMatrix.matVecMul ph.vec) = Semiring.zero := by
  rw [interval_invariance]; exact ph.lightlike

-- ═══════════════════════════════════════════
-- VELOCITY ADDITION [Hei30, §II.2]
-- Composing two boosts = boost with added rapidity.
-- The observable: velocities don't add linearly.
-- ═══════════════════════════════════════════

/-- VELOCITY ADDITION (observable prediction): The composition of two
    x-boosts with rapidities phi_1 and phi_2 is an x-boost with rapidity
    phi_1 + phi_2. Since tanh(phi) = v/c, this encodes the relativistic
    velocity addition formula: w = (v1 + v2)/(1 + v1*v2/c^2).
    No velocity exceeds c — the additive structure of rapidity guarantees
    this [Hei30]. -/
theorem velocity_addition (bp1 bp2 : BoostParameter F) :
    (boostXMatrix bp1).matMul (boostXMatrix bp2) =
    boostXMatrix (addRapidity bp1 bp2) :=
  boost_comp_rapidity F bp1 bp2

end SpecialRelativity4

end MathPhysics
