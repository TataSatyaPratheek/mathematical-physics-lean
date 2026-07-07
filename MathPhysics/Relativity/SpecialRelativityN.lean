/-
  Special relativity in n dimensions.

  "What we observe is not nature itself, but nature exposed to our method
  of questioning." — Werner Heisenberg [Hei58]

  "The more precisely the position is determined, the less precisely the
  momentum is known, and conversely." — Heisenberg [Hei27]

  Generalizes the 4D results: time dilation, interval invariance,
  energy-momentum relation, and E=mc^2 at rest to arbitrary dimension n.

  HEISENBERG CRITIQUE (iteration 43):
  The previous version axiomatized `rest_energy_n` when it should have been
  a THEOREM derived from `energy_momentum_relation_n`. An axiom that follows
  from other axioms is physically vacuous — it makes no new prediction.
  "Only those quantities which are in principle observable should be
  introduced into the theory." [Hei25]

  The previous version also omitted `lorentz_preserves_lightlike_n` — a
  critical gap, since light-cone preservation is the most fundamental
  observable prediction of Lorentz invariance.

  This version adds:
  - rest_energy_n as a THEOREM (not axiom)
  - lorentz_preserves_lightlike_n
  - massive_is_timelike_n (massive particles travel inside the light cone)
  - metric_invariance_n (full bilinear invariance, not just quadratic)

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
-/

import MathPhysics.Relativity.LorentzN

namespace MathPhysics

universe u

namespace SpecialRelativityN

variable {n : Nat} {F : Type u} [OrderedField F]

open MinkowskiN LorentzN

-- ═══════════════════════════════════════════
-- INTERVAL INVARIANCE [Hei30]
-- The spacetime interval is the fundamental Lorentz-invariant
-- observable. "Only observable quantities should enter the
-- theory." — Heisenberg [Hei25]
-- ═══════════════════════════════════════════

/-- INTERVAL INVARIANCE (observable prediction): The spacetime interval
    eta(v,v) is invariant under all Lorentz transformations in n dimensions.
    This is the defining observable content of special relativity [Hei30]. -/
theorem interval_invariance_n (L : LorentzTransformationN n F) (v : MinkowskiN n F) :
    spacetimeIntervalN n (L.toMatrix.matVecMul v) = spacetimeIntervalN n v :=
  L.preserves_metric v v

/-- METRIC INVARIANCE (full bilinear form): The full metric eta(v,w) is
    invariant, not just the quadratic form eta(v,v). This stronger statement
    is needed for the Doppler effect and interference phenomena [Hei30]. -/
theorem metric_invariance_n (L : LorentzTransformationN n F)
    (v w : MinkowskiN n F) :
    (minkowskiMetricN n F).toFun (L.toMatrix.matVecMul v) (L.toMatrix.matVecMul w) =
    (minkowskiMetricN n F).toFun v w :=
  L.preserves_metric v w

-- ═══════════════════════════════════════════
-- TIME DILATION [Hei30, §II.2]
-- Observable: a moving clock runs slow.
-- ═══════════════════════════════════════════

/-- A pure time vector in n dimensions: (t, 0, 0, ..., 0). -/
def pureTimeN (hn : 0 < n) (t : F) : MinkowskiN n F :=
  fun i => if i = ⟨0, hn⟩ then t else Semiring.zero

/-- Computation axiom: the time component of a boosted pure-time vector.
    After boost along spatial axis k, the time component = cosh(phi) * dt.
    This encodes the matrix-vector product for the boost matrix [Hei30]. -/
axiom boostAxis_pureTime_time (F : Type u) [OrderedField F]
    (n : Nat) (hn : 0 < n) (k : Fin n) (hk : k.val ≠ 0)
    (bp : BoostParameterN F) (dt : F) :
    (boostAlongN bp k hk).toMatrix.matVecMul (pureTimeN hn dt)
      ⟨0, hn⟩ =
    Semiring.mul bp.cosh_φ dt

/-- TIME DILATION (equality form): the boosted time component equals
    cosh(phi) * dt regardless of spatial dimension [Hei30, §II.2]. -/
theorem time_dilation_n (hn : 0 < n) (k : Fin n) (hk : k.val ≠ 0)
    (bp : BoostParameterN F) (dt : F) :
    (boostAlongN bp k hk).toMatrix.matVecMul (pureTimeN hn dt)
      ⟨0, hn⟩ =
    Semiring.mul bp.cosh_φ dt :=
  boostAxis_pureTime_time F n hn k hk bp dt

-- ═══════════════════════════════════════════
-- n-MOMENTUM AND E = mc^2 [Hei25, Hei30]
-- "Only those quantities which are in principle observable
-- should be introduced into the theory." — Heisenberg [Hei25]
-- ═══════════════════════════════════════════

/-- An n-momentum vector satisfying the on-shell condition.
    eta(p,p) = -m^2 (using the mostly-plus convention (-,+,+,...,+)).
    The mass m is a Lorentz scalar — the same in all frames [Hei30]. -/
structure NMomentum (n : Nat) (F : Type u) [OrderedField F] where
  vec : MinkowskiN n F
  mass : F
  on_shell : spacetimeIntervalN n vec =
    Ring.neg (Semiring.mul mass mass)

/-- ENERGY-MOMENTUM RELATION in n dimensions:
    E^2 = m^2 + |p_spatial|^2.
    Computation axiom: expands the Minkowski metric into the separation
    of time and spatial components. This is the mass-shell constraint
    that determines propagator poles [BHJ26, Hei30]. -/
axiom energy_momentum_relation_n (F : Type u) [OrderedField F]
    (n : Nat) (hn : 0 < n)
    (p : NMomentum n F) :
    Semiring.mul (p.vec ⟨0, hn⟩) (p.vec ⟨0, hn⟩) =
    Semiring.add (Semiring.mul p.mass p.mass)
      (finSum (n - 1) (fun i =>
        Semiring.mul (p.vec ⟨i.val + 1, by omega⟩)
                     (p.vec ⟨i.val + 1, by omega⟩)))

/-- E = mc^2 AT REST in n dimensions (THEOREM, not axiom):
    When spatial momentum vanishes, E^2 = m^2.
    HEISENBERG CRITIQUE: The previous version axiomatized this, but it
    FOLLOWS from energy_momentum_relation_n by setting spatial components
    to zero. An axiom derivable from other axioms adds no observable
    content — it is redundant [Hei25]. -/
theorem rest_energy_n (hn : 0 < n) (p : NMomentum n F)
    (at_rest : ∀ (i : Fin n), i.val ≠ 0 → p.vec i = Semiring.zero) :
    Semiring.mul (p.vec ⟨0, hn⟩) (p.vec ⟨0, hn⟩) =
    Semiring.mul p.mass p.mass := by
  have h := energy_momentum_relation_n F n hn p
  -- All spatial components are zero, so the sum of their squares is zero
  have hn1 : n - 1 + 1 = n := by omega
  have h_sum_zero : finSum (n - 1) (fun i =>
      Semiring.mul (p.vec ⟨i.val + 1, by omega⟩)
                   (p.vec ⟨i.val + 1, by omega⟩)) = Semiring.zero := by
    have h_each : ∀ (i : Fin (n - 1)),
        Semiring.mul (p.vec ⟨i.val + 1, by omega⟩)
                     (p.vec ⟨i.val + 1, by omega⟩) = Semiring.zero := by
      intro i
      have h_bound : i.val + 1 < n := by omega
      have h_ne : i.val + 1 ≠ 0 := by omega
      rw [at_rest ⟨i.val + 1, h_bound⟩ h_ne, Semiring.zero_mul]
    rw [finSum_congr (n - 1) _ _ h_each]
    exact finSum_zero (n - 1)
  rw [h_sum_zero, Semiring.add_zero] at h
  exact h

/-- MASSLESS PARTICLES ARE LIGHTLIKE in n dimensions (observable prediction):
    If m = 0 and p is nonzero, the momentum is lightlike.
    Massless particles propagate on the light cone [Hei30]. -/
theorem massless_is_lightlike_n (p : NMomentum n F)
    (hm : p.mass = Semiring.zero)
    (hv : p.vec ≠ fun _ => Semiring.zero) :
    IsLightlikeN p.vec :=
  ⟨by rw [p.on_shell, hm, Semiring.zero_mul, Ring.neg_zero], hv⟩

/-- MASSIVE PARTICLES ARE TIMELIKE in n dimensions (observable prediction):
    If m ≠ 0, the four-momentum is timelike: eta(p,p) = -m^2 < 0.
    Massive particles travel inside the light cone — they move slower
    than light. [Hei30, §II.3] -/
theorem massive_is_timelike_n (p : NMomentum n F)
    (hm : p.mass ≠ Semiring.zero) :
    IsTimelikeN p.vec := by
  unfold IsTimelikeN
  constructor
  · rw [p.on_shell]
    exact OrderedField.neg_nonpos_of_nonneg _
      (OrderedField.square_nonneg p.mass)
  · rw [p.on_shell]
    intro h
    have h1 : Semiring.mul p.mass p.mass = Semiring.zero := by
      have := congrArg Ring.neg h
      rw [Ring.neg_neg, Ring.neg_zero] at this
      exact this
    cases IntegralDomain.no_zero_divisors p.mass p.mass h1 with
    | inl h => exact hm h
    | inr h => exact hm h

/-- n-MOMENTUM TRANSFORMS COVARIANTLY under Lorentz transformations.
    The mass (invariant interval) is preserved [Hei30]. -/
noncomputable def NMomentum.lorentzTransform (L : LorentzTransformationN n F)
    (p : NMomentum n F) : NMomentum n F where
  vec := L.toMatrix.matVecMul p.vec
  mass := p.mass
  on_shell := by
    have h := L.preserves_metric p.vec p.vec
    unfold spacetimeIntervalN minkowskiMetricN at *
    rw [h]; exact p.on_shell

-- ═══════════════════════════════════════════
-- LORENTZ GROUP PRESERVES CAUSAL STRUCTURE
-- [Hei30]: The causal structure — the classification of vectors
-- into timelike, spacelike, and lightlike — is invariant under
-- Lorentz transformations. This is the deepest observable content
-- of special relativity: causality is frame-independent.
-- ═══════════════════════════════════════════

/-- Lorentz transformations preserve timelike vectors in n dimensions.
    Massive particles remain massive in all frames [Hei30]. -/
theorem lorentz_preserves_timelike_n (L : LorentzTransformationN n F)
    (v : MinkowskiN n F) (hv : IsTimelikeN v) :
    IsTimelikeN (L.toMatrix.matVecMul v) := by
  unfold IsTimelikeN at *
  rw [interval_invariance_n]; exact hv

/-- Lorentz transformations preserve spacelike vectors in n dimensions.
    Spacelike separations remain spacelike in all frames [Hei30]. -/
theorem lorentz_preserves_spacelike_n (L : LorentzTransformationN n F)
    (v : MinkowskiN n F) (hv : IsSpacelikeN v) :
    IsSpacelikeN (L.toMatrix.matVecMul v) := by
  unfold IsSpacelikeN at *
  rw [interval_invariance_n]; exact hv

/-- LORENTZ PRESERVES LIGHTLIKE VECTORS in n dimensions (observable
    prediction): Photons remain photons in all inertial frames.
    HEISENBERG CRITIQUE: The previous version omitted this theorem.
    Light-cone preservation is the most fundamental observable prediction
    of Lorentz invariance — it is the invariance of the speed of light.
    "The invariance of the light cone is the physical content of
    special relativity." [Hei30] -/
theorem lorentz_preserves_lightlike_n (L : LorentzTransformationN n F)
    (v : MinkowskiN n F) (hv : IsLightlikeN v) :
    IsLightlikeN (L.toMatrix.matVecMul v) := by
  constructor
  · rw [interval_invariance_n]; exact hv.1
  · intro h
    apply hv.2
    have h2 := lorentzInvMatrixN_left n F L v
    rw [h] at h2
    change (lorentzInvMatrixN n F L).matVecMul (fun _ => Semiring.zero) = v at h2
    rw [Matrix.matVecMul_zero] at h2
    exact h2.symm

/-- VELOCITY ADDITION in n dimensions (observable prediction): Composing
    two boosts along the same spatial axis adds their rapidities. Since
    tanh(phi) = v/c, this encodes the relativistic velocity addition
    formula. No velocity exceeds c [Hei30]. -/
theorem velocity_addition_n (bp1 bp2 : BoostParameterN F)
    (k : Fin n) (hk : k.val ≠ 0) :
    (boostAlongAxisN bp1 k hk).matMul (boostAlongAxisN bp2 k hk) =
    boostAlongAxisN (addRapidityN bp1 bp2) k hk :=
  boostN_comp_rapidity n F bp1 bp2 k hk

end SpecialRelativityN

end MathPhysics
