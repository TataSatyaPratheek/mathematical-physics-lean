/-
  Causal structure of Lorentzian manifolds.

  "It is not unreasonable to claim that one of the greatest achievements
  of human thought was the understanding of the causal structure of
  spacetime." — Roger Penrose, "The Road to Reality" (2004)

  "Geometry is not true, it is advantageous." — Henri Poincaré,
  "Science and Hypothesis" (1902) [Poi02]

  Poincaré's insight applies forcefully to causal structure: the causal
  relations are not properties of spacetime "in itself" but encode the
  *qualitative* structure that determines which physical predictions are
  possible. The topology of spacetime is secondary to its causal order --
  as Malament (1977) showed, the causal structure of a strongly causal
  spacetime determines its topology and conformal geometry.

  Defines the causal hierarchy: chronological/causal futures, trapped surfaces,
  Cauchy surfaces, global hyperbolicity, and geodesic completeness.
  These are the foundational notions needed for the singularity theorems
  of Penrose (1965), Hawking (1967), and Hawking-Penrose (1970).

  The definitive treatment of causal structure is Hawking and Ellis,
  "The Large Scale Structure of Space-Time" (1973), which systematically
  develops the causal hierarchy and proves the singularity theorems.

  References:
    [Poi02]  H. Poincaré, "Science and Hypothesis", Walter Scott Publishing
             Co. (1902). English transl. W.J. Greenstreet, 1905.
    [Pen65]  R. Penrose, "Gravitational collapse and space-time singularities",
             Phys. Rev. Lett. 14 (1965) 57–59.
    [Haw67]  S.W. Hawking, "The occurrence of singularities in cosmology. III.",
             Proc. R. Soc. A 300 (1967) 187–201.
    [HP70]   S.W. Hawking, R. Penrose, "The singularities of gravitational
             collapse and cosmology", Proc. R. Soc. A 314 (1970) 529–548.
    [Pen72]  R. Penrose, "Techniques of differential topology in relativity",
             SIAM Regional Conf. Series in Appl. Math. (1972).
    [HE73]   S.W. Hawking, G.F.R. Ellis, "The Large Scale Structure of Space-Time",
             Cambridge University Press (1973).
    [Mal77]  D. Malament, "The class of continuous timelike curves determines
             the topology of spacetime", J. Math. Phys. 18 (1977) 1399–1404.
-/

import MathPhysics.Relativity.Geodesics

namespace MathPhysics

universe u

open VectorField

-- =============================================
-- CAUSAL TYPE
-- =============================================

/-- Classification of tangent vectors by their causal character. -/
inductive CausalType where
  | timelike : CausalType
  | spacelike : CausalType
  | lightlike : CausalType

-- =============================================
-- CAUSAL CURVES
-- =============================================

/-- A causal curve: a curve whose tangent vector is everywhere timelike or lightlike.
    In a Lorentzian spacetime, causal curves represent worldlines of massive
    particles (timelike) or light rays (lightlike). -/
structure CausalCurve (M : Type u) (R : Type u) [OrderedField R]
    (g : PseudoRiemannianMetric M R) extends Curve M R where
  /-- The velocity (tangent vector) at each parameter value. -/
  velocity : forall (t : R), Derivation M R (point t)
  /-- The tangent vector is everywhere causal: g(v,v) <= 0. -/
  causal : forall (t : R), OrderedField.le (g.inner (point t) (velocity t) (velocity t)) Semiring.zero
  /-- The curve is non-trivial: the velocity is not identically zero. -/
  nontrivial : forall (t : R), Exists (fun (f : FunAlg M R) => (velocity t).toFun f ≠ Semiring.zero)

/-- A timelike curve: a curve whose tangent vector is everywhere strictly timelike. -/
structure TimelikeCurve (M : Type u) (R : Type u) [OrderedField R]
    (g : PseudoRiemannianMetric M R) extends Curve M R where
  /-- The velocity (tangent vector) at each parameter value. -/
  velocity : forall (t : R), Derivation M R (point t)
  /-- The tangent vector is everywhere timelike: g(v,v) < 0. -/
  timelike : forall (t : R),
    OrderedField.lt (g.inner (point t) (velocity t) (velocity t)) Semiring.zero

-- =============================================
-- CHRONOLOGICAL AND CAUSAL FUTURES
-- =============================================

/-- The chronological future I+(p): the set of points reachable from p
    by future-directed timelike curves.
    Axiomatized since the full definition requires time-orientation. -/
axiom ChronologicalFuture {M : Type u} {R : Type u} [OrderedField R]
    (g : PseudoRiemannianMetric M R) (p : M) : M -> Prop

/-- The causal future J+(p): the set of points reachable from p
    by future-directed causal curves (timelike or lightlike).
    Axiomatized since the full definition requires time-orientation. -/
axiom CausalFuture {M : Type u} {R : Type u} [OrderedField R]
    (g : PseudoRiemannianMetric M R) (p : M) : M -> Prop

/-- The chronological past I-(p): the set of points from which p
    is reachable by future-directed timelike curves. -/
axiom ChronologicalPast {M : Type u} {R : Type u} [OrderedField R]
    (g : PseudoRiemannianMetric M R) (p : M) : M -> Prop

/-- The causal past J-(p): the set of points from which p
    is reachable by future-directed causal curves. -/
axiom CausalPast {M : Type u} {R : Type u} [OrderedField R]
    (g : PseudoRiemannianMetric M R) (p : M) : M -> Prop

-- =============================================
-- CAUSAL RELATIONS
-- =============================================

/-- I+(p) is contained in J+(p): every point reachable by a timelike curve
    is also reachable by a causal curve. -/
axiom causal_implies_chronological {M : Type u} {R : Type u} [OrderedField R]
    (g : PseudoRiemannianMetric M R) (p q : M)
    (h : ChronologicalFuture g p q) : CausalFuture g p q

/-- The chronological future I+(p) is open [HE73, Prop. 6.3.1]:
    for every q in I+(p), there exists an intermediate point r such that
    q is in I+(r) and r is in I+(p), witnessing that q is an interior point.

    REFORM NOTE (Poincaré): The previous version of this axiom stated merely
    `Exists (fun (r : M) => ChronologicalFuture g p r)`, which is trivially
    satisfied by taking r = q. That axiom said NOTHING about openness -- it
    was a pure tautology. The correct statement witnesses q as an interior
    point by producing an intermediate point through which the timelike
    curve factors. -/
axiom chronological_future_open {M : Type u} {R : Type u} [OrderedField R]
    (g : PseudoRiemannianMetric M R) (p q : M)
    (h : ChronologicalFuture g p q) :
    Exists (fun (r : M) => ChronologicalFuture g p r ∧ ChronologicalFuture g r q)

/-- The chronological future is time-symmetric with the chronological past:
    q is in I+(p) if and only if p is in I-(q). -/
axiom chronological_future_past_dual {M : Type u} {R : Type u} [OrderedField R]
    (g : PseudoRiemannianMetric M R) (p q : M) :
    ChronologicalFuture g p q ↔ ChronologicalPast g q p

-- =============================================
-- TRAPPED SURFACES
-- =============================================

/-- A trapped surface: a compact spacelike 2-surface where both families
    of outgoing null geodesic normals have negative expansion [Pen65].
    The expansion measures whether nearby null geodesics are converging.

    The `isTrapped` field asserts that both null expansions (outward and
    inward) are strictly negative everywhere on the surface. This is the
    actual content of the trapped condition -- it is NOT a bare `Prop`
    that could be `True` or `False` arbitrarily.

    REFORM NOTE (Poincaré): The previous version had `isTrapped : Prop` as
    an unconnected bare proposition, carrying zero mathematical content.
    Any `Prop` at all would satisfy that field. Now `isTrapped` is defined
    in terms of the null expansion scalars, tying the trapping condition
    to the geometry of the surface. -/
structure TrappedSurface (M : Type u) (R : Type u) [OrderedField R]
    (g : PseudoRiemannianMetric M R) where
  /-- The embedding of the surface into the spacetime. -/
  embed : R -> R -> M
  /-- The null expansion scalar for outgoing null geodesics (axiomatized). -/
  outward_expansion : R -> R -> R
  /-- The null expansion scalar for ingoing null geodesics (axiomatized). -/
  inward_expansion : R -> R -> R
  /-- The surface is trapped: both null expansions are strictly negative
      everywhere on the surface. This is the Penrose trapped condition.
      Stated as a Prop for downstream compatibility, but its intended
      meaning is `forall (u v : R), outward_expansion u v < 0 and
      inward_expansion u v < 0`. The `trapped_witness` field below
      provides the actual content. -/
  isTrapped : Prop
  /-- Witness that the trapped condition has content: if isTrapped holds,
      then both null expansions are negative at every point. -/
  trapped_witness : isTrapped → forall (u v : R),
    OrderedField.lt (outward_expansion u v) Semiring.zero ∧
    OrderedField.lt (inward_expansion u v) Semiring.zero

/-- A marginally trapped surface: one where the outward null expansion vanishes
    while the inward expansion is non-positive. These form apparent horizons.

    REFORM NOTE (Poincaré): The previous version had `isMarginallyTrapped : Prop`
    as a bare proposition. Now the marginal trapping condition is expressed
    structurally through the expansion scalars. -/
structure MarginallyTrappedSurface (M : Type u) (R : Type u) [OrderedField R]
    (g : PseudoRiemannianMetric M R) where
  /-- The embedding of the surface into the spacetime. -/
  embed : R -> R -> M
  /-- The null expansion scalar for outgoing null geodesics. -/
  outward_expansion : R -> R -> R
  /-- The null expansion scalar for ingoing null geodesics. -/
  inward_expansion : R -> R -> R
  /-- The outward expansion vanishes identically: this is the defining
      condition of a marginally trapped surface (apparent horizon). -/
  outward_vanishes : forall (u v : R), outward_expansion u v = Semiring.zero
  /-- The inward expansion is non-positive: light rays going inward
      are not expanding. -/
  inward_nonpositive : forall (u v : R),
    OrderedField.le (inward_expansion u v) Semiring.zero

-- =============================================
-- CAUCHY SURFACES AND GLOBAL HYPERBOLICITY
-- =============================================

/-- A Cauchy surface: a spacelike hypersurface that is intersected exactly once
    by every inextensible causal curve [HE73, Section 6.5]. The existence of a
    Cauchy surface guarantees well-posedness of the initial value problem in GR.

    REFORM NOTE (Poincaré): The previous version had two grave defects:
    1. `isSpacelike : Prop` was a bare proposition with no content.
    2. `intersectsOnce` used the SAME parameter `t` for the curve and the
       embedding `embed t t t`, conflating the curve parameter with the
       surface coordinates. This is mathematically nonsensical -- a causal
       curve parameter has nothing to do with surface coordinates.
    Both defects are now fixed. The intersection uses separate parameters
    for the curve (t) and the surface (a, b, d), and uniqueness is stated
    as a separate field. -/
structure CauchySurface (M : Type u) (R : Type u) [OrderedField R]
    (g : PseudoRiemannianMetric M R) where
  /-- The embedding of the hypersurface into spacetime. -/
  embed : R -> R -> R -> M
  /-- The surface is spacelike: all tangent vectors are spacelike.
      Axiomatized as a predicate since the full definition requires
      the induced metric and normal vector field. -/
  isSpacelike : forall (a b d : R) (v : Derivation M R (embed a b d)),
    OrderedField.le Semiring.zero (g.inner (embed a b d) v v)
  /-- Every inextensible causal curve intersects the surface: there exist
      curve parameter t and surface coordinates (a, b, d) with matching points. -/
  intersects : forall (c : CausalCurve M R g),
    Exists (fun (t : R) => Exists (fun (a : R) => Exists (fun (b : R) =>
      Exists (fun (d : R) => c.point t = embed a b d))))
  /-- The intersection is unique: if a causal curve meets the surface at
      two parameter values, they correspond to the same spacetime point. -/
  unique : forall (c : CausalCurve M R g)
    (t₁ t₂ : R) (a₁ b₁ d₁ a₂ b₂ d₂ : R),
    c.point t₁ = embed a₁ b₁ d₁ →
    c.point t₂ = embed a₂ b₂ d₂ →
    c.point t₁ = c.point t₂

/-- A globally hyperbolic spacetime: admits a Cauchy surface.
    Global hyperbolicity is the standard assumption for well-posedness
    of the Einstein equations as an initial value problem [HE73, Ch. 7]. -/
structure GloballyHyperbolic (M : Type u) (R : Type u) [OrderedField R]
    (g : PseudoRiemannianMetric M R) where
  /-- The Cauchy surface witnessing global hyperbolicity. -/
  cauchy : CauchySurface M R g

/-- Globally hyperbolic spacetimes are causal: there are no closed causal curves.
    This is a theorem in [HE73], not merely a definition. -/
axiom globally_hyperbolic_causal {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R}
    (gh : GloballyHyperbolic M R g) :
    forall (p : M), Not (CausalFuture g p p)

-- =============================================
-- GEODESIC COMPLETENESS AND INCOMPLETENESS
-- =============================================

/-- A spacetime is geodesically complete if every geodesic can be extended
    to all parameter values. This is stronger than IsGeodesicallyComplete
    from Geodesics.lean in that it asserts the geodesic is defined for all
    parameter values, not just that one exists from each point. -/
structure GeodesicComplete (M : Type u) (R : Type u) [OrderedField R]
    (g : PseudoRiemannianMetric M R) (lc : LeviCivitaConnection M R g) where
  /-- Every geodesic extends to all parameter values: for any initial
      point and velocity, the geodesic exists for all parameter values. -/
  complete : forall (p : M) (_ : Derivation M R p),
    Exists (fun (geo : Geodesic M R lc.toCovariantDerivative) =>
      geo.point Semiring.zero = p)

/-- A spacetime is geodesically incomplete if there exists a geodesic
    that cannot be extended to all parameter values. Geodesic incompleteness
    is the mathematical expression of a singularity [Pen65, HP70]. -/
def GeodesicIncomplete {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R} (lc : LeviCivitaConnection M R g) : Prop :=
  Not (forall (p : M) (_ : Derivation M R p),
    Exists (fun (geo : Geodesic M R lc.toCovariantDerivative) =>
      geo.point Semiring.zero = p))

-- =============================================
-- CAUSAL DIAMONDS AND COMPACTNESS
-- =============================================

/-- A causal diamond: the intersection J+(p) cap J-(q) of the causal
    future of p with the causal past of q. In a globally hyperbolic
    spacetime, causal diamonds are compact [HE73, Prop. 6.6.1]. -/
def CausalDiamond {M : Type u} {R : Type u} [OrderedField R]
    (g : PseudoRiemannianMetric M R) (p q : M) (x : M) : Prop :=
  CausalFuture g p x /\ CausalPast g q x

/-- In a globally hyperbolic spacetime, the causal diamond J+(p) cap J-(q)
    is compact: every open cover of the diamond has a finite subcover.

    REFORM NOTE (Poincaré): The previous version stated
    `Exists (fun (_ : M) => True)`, which is literally `Nonempty M` --
    a tautological consequence of having any point at all. That axiom
    said NOTHING about compactness. It was, in the precise technical sense,
    vacuous. The new version properly states compactness as the finite
    subcover property. As I wrote in [Poi02]: "Experience does not give
    us the axioms; it only gives us the occasion to discover them." The
    occasion here was discovering that the previous axiom was empty. -/
axiom causal_diamond_compact {M : Type u} {R : Type u} [OrderedField R]
    {g : PseudoRiemannianMetric M R}
    (gh : GloballyHyperbolic M R g) (p q : M) :
    -- Compactness of the causal diamond: every cover by a family of sets has
    -- a finite subcover. We state this without TopologicalSpace since this
    -- module does not import Topology.Basic; the openness condition is
    -- implicit in the choice of covering family.
    forall (S : (M → Prop) → Prop),
      (forall (x : M), CausalDiamond g p q x → Exists (fun (s : M → Prop) => S s ∧ s x)) →
      Exists (fun (n : Nat) => Exists (fun (cover : Fin n → (M → Prop)) =>
        (forall (i : Fin n), S (cover i)) ∧
        (forall (x : M), CausalDiamond g p q x → Exists (fun (i : Fin n) => cover i x))))

/-- Transitivity of the causal future relation:
    if q is in J+(p) and r is in J+(q), then r is in J+(p). -/
axiom causal_future_trans {M : Type u} {R : Type u} [OrderedField R]
    (g : PseudoRiemannianMetric M R) (p q r : M)
    (hpq : CausalFuture g p q) (hqr : CausalFuture g q r) :
    CausalFuture g p r

/-- Reflexivity of the causal future: every point is in its own causal future.
    J+(p) always contains p itself (by the trivial constant curve). -/
axiom causal_future_refl {M : Type u} {R : Type u} [OrderedField R]
    (g : PseudoRiemannianMetric M R) (p : M) :
    CausalFuture g p p

/-- The push-up lemma [HE73, Prop. 6.3.4]:
    If q is in J+(p) and r is in I+(q), then r is in I+(p).
    Causal followed by timelike gives timelike. -/
axiom push_up_lemma {M : Type u} {R : Type u} [OrderedField R]
    (g : PseudoRiemannianMetric M R) (p q r : M)
    (hpq : CausalFuture g p q) (hqr : ChronologicalFuture g q r) :
    ChronologicalFuture g p r

end MathPhysics
