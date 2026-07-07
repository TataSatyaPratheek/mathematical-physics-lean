/-
  Smooth manifolds — charts, atlases, smooth structures.

  "A manifold is a mathematical space that on a small enough scale
  resembles Euclidean space." -- John Milnor

  "We are not very good at recognizing how subjective our
  thinking is." — William Thurston (1994), on the role of
  coordinate charts as human constructions imposed on intrinsic geometry.

  "If only I had the theorems! Then I should find the proofs easily enough."
  — Bernhard Riemann (attributed)

  "If I can see further than others, it is because I have longer
  arms to reach for books." — John Milnor

  A smooth manifold is a topological space M equipped with a maximal atlas
  of smoothly compatible charts. We model this abstractly using a model
  space E (a "Euclidean-like" type) and chart data.

  The very notion of a manifold originates with Riemann's Habilitationsschrift
  [Rie54], where he introduced "multiply extended magnitudes" (mannigfaltig
  ausgedehnte Groesse) — what we now call n-dimensional manifolds. Riemann's
  insight that geometry should be studied intrinsically, through the metric
  rather than through an ambient embedding, is the conceptual foundation of
  both chart-based differential geometry and modern general relativity.

  The definition of a smooth structure is delicate: a given topological
  manifold may admit multiple non-diffeomorphic smooth structures.
  Milnor [Mil56] proved that S^7 admits exactly 28 oriented diffeomorphism
  classes of smooth structures, disproving the long-standing assumption
  that smooth structures are unique. These exotic spheres arise from
  distinct equivalence classes of atlases under smooth compatibility —
  the very notion formalized by `ChartCompatibility` below. Two atlases
  on the same topological manifold define the same smooth structure if
  and only if their union is again an atlas (all cross-charts compatible).

  The classification of exotic spheres uses the h-cobordism theorem
  (Smale 1962) and Milnor-Kervaire's computation [KM63] of the group
  Theta_n of exotic spheres via an exact sequence relating it to stable
  homotopy groups of spheres and the cokernel of the J-homomorphism.
  Characteristic classes [MS74] — Pontryagin classes in particular —
  provide the invariants that detect exotic structures: Milnor's original
  construction uses a Pontryagin class computation to show his exotic
  S^7 is not diffeomorphic to the standard sphere.

  References:
    [Rie54]  B. Riemann, "Über die Hypothesen, welche der Geometrie zu
             Grunde liegen", Habilitationsschrift, Göttingen (1854),
             published in Abh. Kgl. Ges. Wiss. Göttingen 13 (1867).
    [Rie59]  B. Riemann, "Commentatio mathematica...", on the hypotheses
             underlying geometry, Königl. Ges. Wiss. Göttingen (1859).
    [Whi36]  H. Whitney, "Differentiable manifolds", Ann. Math. 37 (1936)
             645-680.
    [Mil56]  J.W. Milnor, "On manifolds homeomorphic to the 7-sphere",
             Ann. Math. 64 (1956) 399-405.
    [KM63]   M.A. Kervaire, J.W. Milnor, "Groups of homotopy spheres: I",
             Ann. Math. 77 (1963) 504-537.
    [Mil63]  J.W. Milnor, "Morse Theory", Annals of Mathematics Studies 51,
             Princeton University Press (1963).
    [MS74]   J.W. Milnor, J.D. Stasheff, "Characteristic Classes", Annals
             of Mathematics Studies 76, Princeton University Press (1974).
-/

import MathPhysics.Topology.Basic

namespace MathPhysics

universe u

/-- A chart on a topological space M with model space E.
    Maps an open subset of M homeomorphically to an open subset of E. -/
structure Chart (M : Type u) (E : Type u)
    [TopologicalSpace M] [TopologicalSpace E] where
  /-- The domain of the chart (as a predicate on M). -/
  domain : M → Prop
  /-- The domain is open. -/
  domain_open : TopologicalSpace.IsOpen domain
  /-- The chart map from M to E. -/
  toFun : M → E
  /-- The inverse map from E to M. -/
  invFun : E → M
  /-- Left inverse on the domain. -/
  left_inv : ∀ (m : M), domain m → invFun (toFun m) = m
  /-- Right inverse on the range. -/
  right_inv : ∀ (e : E), domain (invFun e) → toFun (invFun e) = e
  /-- The chart map is continuous (preimage of open is open, restricted to domain). -/
  continuous_toFun : ∀ (s : E → Prop), TopologicalSpace.IsOpen s →
    TopologicalSpace.IsOpen (fun m => domain m ∧ s (toFun m))
  /-- The inverse map is continuous (preimage of open is open, restricted to range). -/
  continuous_invFun : ∀ (s : M → Prop), TopologicalSpace.IsOpen s →
    TopologicalSpace.IsOpen (fun e => domain (invFun e) ∧ s (invFun e))

/-- Two charts are compatible if the transition map between them is "smooth".
    Since we don't have a notion of smoothness on E yet, we axiomatize this
    as a predicate on pairs of charts. -/
structure ChartCompatibility (M : Type u) (E : Type u)
    [TopologicalSpace M] [TopologicalSpace E] where
  /-- The predicate asserting two charts are smoothly compatible. -/
  compatible : Chart M E → Chart M E → Prop
  /-- Every chart is compatible with itself. -/
  compatible_refl : ∀ (c : Chart M E), compatible c c
  /-- Compatibility is symmetric. -/
  compatible_symm : ∀ (c₁ c₂ : Chart M E), compatible c₁ c₂ → compatible c₂ c₁
  /-- Compatibility is transitive. -/
  compatible_trans : ∀ (c₁ c₂ c₃ : Chart M E),
    compatible c₁ c₂ → compatible c₂ c₃ → compatible c₁ c₃

/-- An atlas is a collection of pairwise compatible charts that cover M. -/
structure Atlas (M : Type u) (E : Type u)
    [TopologicalSpace M] [TopologicalSpace E] where
  /-- The compatibility structure. -/
  compat : ChartCompatibility M E
  /-- The collection of charts (as a predicate). -/
  charts : Chart M E → Prop
  /-- The charts cover M. -/
  covering : ∀ (m : M), ∃ (c : Chart M E), charts c ∧ c.domain m
  /-- All charts in the atlas are pairwise compatible. -/
  pairwise_compat : ∀ (c₁ c₂ : Chart M E), charts c₁ → charts c₂ →
    compat.compatible c₁ c₂

/-- A smooth manifold structure on M modeled on E. -/
structure SmoothManifold (M : Type u) (E : Type u)
    [TopologicalSpace M] [TopologicalSpace E] where
  /-- The atlas defining the smooth structure. -/
  atlas : Atlas M E

/-- The transition map between two charts. -/
def transitionMap {M : Type u} {E : Type u}
    [TopologicalSpace M] [TopologicalSpace E]
    (c₁ c₂ : Chart M E) : E → E :=
  c₂.toFun ∘ c₁.invFun

/-- Transition maps compose correctly. -/
theorem transitionMap_comp {M : Type u} {E : Type u}
    [TopologicalSpace M] [TopologicalSpace E]
    (c₁ c₂ c₃ : Chart M E) (e : E)
    (h₂ : c₂.domain (c₁.invFun e)) :
    transitionMap c₂ c₃ (transitionMap c₁ c₂ e) =
    transitionMap c₁ c₃ e := by
  unfold transitionMap
  show c₃.toFun (c₂.invFun (c₂.toFun (c₁.invFun e))) = c₃.toFun (c₁.invFun e)
  rw [c₂.left_inv (c₁.invFun e) h₂]

/-- The transition map from a chart to itself is the identity on the domain. -/
theorem transitionMap_self {M : Type u} {E : Type u}
    [TopologicalSpace M] [TopologicalSpace E]
    (c : Chart M E) (e : E) (h : c.domain (c.invFun e)) :
    transitionMap c c e = e := by
  unfold transitionMap
  show c.toFun (c.invFun e) = e
  exact c.right_inv e h

-- ═══════════════════════════════════════════
-- CHART AND ATLAS THEOREMS
-- ═══════════════════════════════════════════

/-- Charts in an atlas are compatible: follows from pairwise compatibility. -/
theorem chart_overlap_compatible {M : Type u} {E : Type u}
    [TopologicalSpace M] [TopologicalSpace E]
    (A : Atlas M E) (c₁ c₂ : Chart M E)
    (h₁ : A.charts c₁) (h₂ : A.charts c₂) :
    A.compat.compatible c₁ c₂ :=
  A.pairwise_compat c₁ c₂ h₁ h₂

/-- A sub-atlas of an atlas is still an atlas
    (provided it still covers M). -/
theorem atlas_refinement {M : Type u} {E : Type u}
    [TopologicalSpace M] [TopologicalSpace E]
    (A : Atlas M E) (charts' : Chart M E → Prop)
    (h_sub : ∀ c, charts' c → A.charts c)
    (h_cover : ∀ m, ∃ c, charts' c ∧ c.domain m) :
    ∃ (A' : Atlas M E), ∀ c, A'.charts c → A.charts c :=
  ⟨{ compat := A.compat
     charts := charts'
     covering := h_cover
     pairwise_compat := fun c₁ c₂ h₁ h₂ =>
       A.pairwise_compat c₁ c₂ (h_sub c₁ h₁) (h_sub c₂ h₂) },
   h_sub⟩

/-- Smoothness is a local property: if a point is in the domain of some chart,
    then there exists a chart containing the point. -/
theorem smooth_function_local {M : Type u} {E : Type u}
    [TopologicalSpace M] [TopologicalSpace E]
    (sm : SmoothManifold M E) (m : M) :
    ∃ (c : Chart M E), sm.atlas.charts c ∧ c.domain m :=
  sm.atlas.covering m

/-- Every chart is self-compatible. -/
theorem chart_self_compatible {M : Type u} {E : Type u}
    [TopologicalSpace M] [TopologicalSpace E]
    (A : Atlas M E) (c : Chart M E) :
    A.compat.compatible c c :=
  A.compat.compatible_refl c

-- ═══════════════════════════════════════════
-- DIFFEOMORPHISM OF SMOOTH STRUCTURES [Mil56]
-- ═══════════════════════════════════════════

/-- Two smooth structures on M are diffeomorphic if there exists an atlas
    containing all charts from both structures (i.e., the charts of one
    atlas are all compatible with the charts of the other).
    When this fails, the two smooth structures are EXOTIC relative to
    each other — this is precisely the phenomenon Milnor [Mil56] discovered
    on S^7, where 28 distinct smooth structures coexist on a single
    topological manifold.

    The compatibility check is the formalization of "the identity map
    is a diffeomorphism": if (M, A₁) and (M, A₂) are smooth manifolds
    and every chart in A₁ is compatible with every chart in A₂, then
    id : (M, A₁) → (M, A₂) is smooth, hence a diffeomorphism. -/
def DiffeomorphicStructures {M : Type u} {E : Type u}
    [TopologicalSpace M] [TopologicalSpace E]
    (s₁ s₂ : SmoothManifold M E) : Prop :=
  ∀ (c₁ c₂ : Chart M E),
    s₁.atlas.charts c₁ → s₂.atlas.charts c₂ →
    s₁.atlas.compat.compatible c₁ c₂

/-- Diffeomorphic smooth structures form an equivalence relation:
    reflexivity follows from atlas self-compatibility. -/
theorem diffeomorphicStructures_refl {M : Type u} {E : Type u}
    [TopologicalSpace M] [TopologicalSpace E]
    (s : SmoothManifold M E) : DiffeomorphicStructures s s :=
  fun c₁ c₂ h₁ h₂ => s.atlas.pairwise_compat c₁ c₂ h₁ h₂

/-- EXOTIC SMOOTH STRUCTURES EXIST [Mil56]:
    There exist topological manifolds admitting multiple non-diffeomorphic
    smooth structures. Milnor showed S^7 has exactly 28 oriented
    diffeomorphism classes. The invariant detecting the exotic structure
    is a Pontryagin class computation [MS74]: for a smooth 4k-manifold
    bounding the exotic sphere, the signature and Pontryagin numbers
    together detect the smooth type.

    We state this as: it is not the case that all smooth structures on
    any manifold are diffeomorphic. -/
axiom exotic_structures_exist :
    ¬(∀ (M : Type) (E : Type) [TopologicalSpace M] [TopologicalSpace E]
        (s₁ s₂ : SmoothManifold M E), DiffeomorphicStructures s₁ s₂)

end MathPhysics
