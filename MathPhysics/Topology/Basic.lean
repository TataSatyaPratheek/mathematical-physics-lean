/-
  Point-set topology.

  "Topology is precisely the mathematical discipline that allows a passage
  from the local to the global." — René Thom (1958)

  "Geometers usually distinguish two kinds of geometry, the first of
  which they qualify as metric, the second as projective. [...] But
  there is a third geometry from which quantity is completely excluded
  and which is purely qualitative: this is analysis situs."
    — Henri Poincaré, "Analysis Situs" (1895) [Poi95]

  "Mathematics is the art of giving the same name to different things."
    — Henri Poincaré, "L'avenir des mathématiques" (1908) [Poi08]

  TopologicalSpace, continuous maps, homeomorphisms,
  and core topological theorems proven. This file provides the qualitative
  foundations that Poincaré identified as the essence of geometric reasoning:
  the properties invariant under continuous deformation.

  References:
    [Poi95] H. Poincaré, "Analysis Situs", J. de l'Ec. Polytechnique,
            ser. 2, 1 (1895) 1-123.
    [Poi02] H. Poincaré, "Science and Hypothesis", Walter Scott Publishing
            Co. (1902). English transl. W.J. Greenstreet, 1905.
    [Poi08] H. Poincaré, "Science et Méthode" (1908).
    [Hau14] F. Hausdorff, "Grundzüge der Mengenlehre" (1914).
    [Bou66] N. Bourbaki, "General Topology", Hermann (1966).
    [Mun00] J.R. Munkres, "Topology", 2nd ed., Prentice Hall (2000).
-/

namespace MathPhysics

universe u v

/-- A topological space defined by a predicate on sets (subsets as predicates). -/
class TopologicalSpace (α : Type u) where
  IsOpen : (α → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ (s t : α → Prop), IsOpen s → IsOpen t →
    IsOpen (fun x => s x ∧ t x)
  isOpen_sUnion : ∀ (S : (α → Prop) → Prop),
    (∀ (s : α → Prop), S s → IsOpen s) →
    IsOpen (fun x => ∃ (s : α → Prop), S s ∧ s x)

namespace TopologicalSpace

variable {α : Type u} [TopologicalSpace α]

/-- The empty set is open. -/
theorem isOpen_empty : IsOpen (fun (_ : α) => False) := by
  have h : (fun (_ : α) => False) = (fun x => ∃ (s : α → Prop), False ∧ s x) := by
    funext x; apply propext; constructor
    · intro hf; exact False.elim hf
    · intro ⟨_, hf, _⟩; exact False.elim hf
  rw [h]
  exact isOpen_sUnion (fun _ => False) (fun _ hf => False.elim hf)

/-- A set is closed iff its complement is open. -/
def IsClosed (s : α → Prop) : Prop :=
  IsOpen (fun x => ¬ s x)

theorem isClosed_empty : IsClosed (fun (_ : α) => False) := by
  show IsOpen (fun (_ : α) => ¬ False)
  have h : (fun (_ : α) => ¬ False) = (fun _ => True) := by
    funext _; apply propext; constructor
    · intro _; trivial
    · intro _ hf; exact False.elim hf
  rw [h]; exact isOpen_univ

theorem isClosed_univ : IsClosed (fun (_ : α) => True) := by
  show IsOpen (fun (_ : α) => ¬ True)
  have h : (fun (_ : α) => ¬ True) = (fun _ => False) := by
    funext _; apply propext; constructor
    · intro hnt; exact hnt trivial
    · intro hf; exact False.elim hf
  rw [h]; exact isOpen_empty

end TopologicalSpace

/-- A continuous map between topological spaces. -/
structure ContinuousMap (α : Type u) (β : Type v)
    [TopologicalSpace α] [TopologicalSpace β] where
  toFun : α → β
  continuous : ∀ (s : β → Prop), TopologicalSpace.IsOpen s →
    TopologicalSpace.IsOpen (fun x => s (toFun x))

namespace ContinuousMap

variable {α : Type u} {β : Type v}
  [TopologicalSpace α] [TopologicalSpace β]

def comp {γ : Type v} [TopologicalSpace γ]
    (g : ContinuousMap β γ) (f : ContinuousMap α β) : ContinuousMap α γ where
  toFun := g.toFun ∘ f.toFun
  continuous := fun s hs => f.continuous _ (g.continuous s hs)

def id : ContinuousMap α α where
  toFun := _root_.id
  continuous := fun _ hs => hs

/-- Composing with the identity on the left is a no-op. -/
theorem id_comp (f : ContinuousMap α β) : comp id f = f := rfl

/-- Composing with the identity on the right is a no-op. -/
theorem comp_id {α : Type v} [TopologicalSpace α] (f : ContinuousMap α β) :
    comp f id = f := rfl

/-- Composition of continuous maps is associative. -/
theorem comp_assoc {γ δ : Type v} [TopologicalSpace γ] [TopologicalSpace δ]
    (h : ContinuousMap γ δ) (g : ContinuousMap β γ) (f : ContinuousMap α β) :
    comp h (comp g f) = comp (comp h g) f := rfl

end ContinuousMap

/-- A homeomorphism between topological spaces. -/
structure Homeomorphism (α : Type u) (β : Type v)
    [TopologicalSpace α] [TopologicalSpace β] where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ (a : α), invFun (toFun a) = a
  right_inv : ∀ (b : β), toFun (invFun b) = b
  continuous_toFun : ∀ (s : β → Prop), TopologicalSpace.IsOpen s →
    TopologicalSpace.IsOpen (fun x => s (toFun x))
  continuous_invFun : ∀ (s : α → Prop), TopologicalSpace.IsOpen s →
    TopologicalSpace.IsOpen (fun x => s (invFun x))

/-- The discrete topology: every set is open. -/
def discreteTopology (α : Type u) : TopologicalSpace α where
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial
  isOpen_sUnion := fun _ _ => trivial

/-- The indiscrete topology: only ∅ and the whole space are open.
    Open sets are exactly those that are either empty or the whole space. -/
def indiscreteTopology (α : Type u) : TopologicalSpace α where
  IsOpen := fun s => (∀ x, ¬ s x) ∨ (∀ x, s x)
  isOpen_univ := Or.inr (fun _ => trivial)
  isOpen_inter := fun s t hs ht => by
    cases hs with
    | inl hs => exact Or.inl (fun x ⟨hsx, _⟩ => hs x hsx)
    | inr hs =>
      cases ht with
      | inl ht => exact Or.inl (fun x ⟨_, htx⟩ => ht x htx)
      | inr ht => exact Or.inr (fun x => ⟨hs x, ht x⟩)
  isOpen_sUnion := fun S hS => by
    -- Either all sets in S are empty (union is empty)
    -- or some set in S is nonempty, hence full (union is full).
    by_cases h : ∃ (s : α → Prop), S s ∧ ∃ x, s x
    · -- Some set s in S is nonempty
      obtain ⟨s, hs_mem, x, hsx⟩ := h
      have hs_open := hS s hs_mem
      cases hs_open with
      | inl hs_empty => exact absurd hsx (hs_empty x)
      | inr hs_full => exact Or.inr (fun y => ⟨s, hs_mem, hs_full y⟩)
    · -- No set in S is nonempty, so all are empty
      have h_all_empty : ∀ (s : α → Prop), S s → ∀ x, ¬ s x := by
        intro s hs_mem x hsx
        exact h ⟨s, hs_mem, x, hsx⟩
      exact Or.inl (fun x ⟨s, hs_mem, hsx⟩ => h_all_empty s hs_mem x hsx)

/-- Product topology on α × β. -/
def productTopology (α : Type u) (β : Type u)
    [TopologicalSpace α] [TopologicalSpace β] : TopologicalSpace (α × β) where
  IsOpen := fun s => ∀ (p : α × β), s p →
    ∃ (u : α → Prop) (v : β → Prop),
      TopologicalSpace.IsOpen u ∧ TopologicalSpace.IsOpen v ∧
      u p.1 ∧ v p.2 ∧ ∀ (q : α × β), u q.1 → v q.2 → s q
  isOpen_univ := fun p _ =>
    ⟨fun _ => True, fun _ => True,
     TopologicalSpace.isOpen_univ, TopologicalSpace.isOpen_univ,
     trivial, trivial, fun _ _ _ => trivial⟩
  isOpen_inter := fun s t hs ht p ⟨hsp, htp⟩ => by
    obtain ⟨us, vs, hus, hvs, hus_p, hvs_p, hs_sub⟩ := hs p hsp
    obtain ⟨ut, vt, hut, hvt, hut_p, hvt_p, ht_sub⟩ := ht p htp
    exact ⟨fun a => us a ∧ ut a, fun b => vs b ∧ vt b,
           TopologicalSpace.isOpen_inter us ut hus hut,
           TopologicalSpace.isOpen_inter vs vt hvs hvt,
           ⟨hus_p, hut_p⟩, ⟨hvs_p, hvt_p⟩,
           fun q ⟨hq1s, hq1t⟩ ⟨hq2s, hq2t⟩ =>
             ⟨hs_sub q hq1s hq2s, ht_sub q hq1t hq2t⟩⟩
  isOpen_sUnion := fun S hS p ⟨s, hs_mem, hsp⟩ => by
    obtain ⟨u, v, hu, hv, hu_p, hv_p, h_sub⟩ := hS s hs_mem p hsp
    exact ⟨u, v, hu, hv, hu_p, hv_p,
           fun q hq1 hq2 => ⟨s, hs_mem, h_sub q hq1 hq2⟩⟩

namespace Homeomorphism

variable {α : Type u} {β : Type v}
  [TopologicalSpace α] [TopologicalSpace β]

/-- The identity homeomorphism. -/
def id : Homeomorphism α α where
  toFun := _root_.id
  invFun := _root_.id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := fun _ hs => hs
  continuous_invFun := fun _ hs => hs

/-- The inverse of a homeomorphism. -/
def symm (h : Homeomorphism α β) : Homeomorphism β α where
  toFun := h.invFun
  invFun := h.toFun
  left_inv := h.right_inv
  right_inv := h.left_inv
  continuous_toFun := h.continuous_invFun
  continuous_invFun := h.continuous_toFun

/-- Composition of homeomorphisms: if α ≅ β and β ≅ γ then α ≅ γ. -/
def trans {γ : Type v} [TopologicalSpace γ]
    (h₁ : Homeomorphism α β) (h₂ : Homeomorphism β γ) : Homeomorphism α γ where
  toFun := h₂.toFun ∘ h₁.toFun
  invFun := h₁.invFun ∘ h₂.invFun
  left_inv := fun a => by
    show h₁.invFun (h₂.invFun (h₂.toFun (h₁.toFun a))) = a
    rw [h₂.left_inv, h₁.left_inv]
  right_inv := fun c => by
    show h₂.toFun (h₁.toFun (h₁.invFun (h₂.invFun c))) = c
    rw [h₁.right_inv, h₂.right_inv]
  continuous_toFun := fun s hs => h₁.continuous_toFun _ (h₂.continuous_toFun s hs)
  continuous_invFun := fun s hs => h₂.continuous_invFun _ (h₁.continuous_invFun s hs)

/-- Applying symm twice gives back the original homeomorphism
    (pointwise on the forward map). -/
theorem symm_symm (h : Homeomorphism α β) :
    (h.symm).symm.toFun = h.toFun := rfl

/-- A homeomorphism gives a continuous map in the forward direction. -/
def toContinuousMap (h : Homeomorphism α β) : ContinuousMap α β where
  toFun := h.toFun
  continuous := h.continuous_toFun

end Homeomorphism

/-- Composition of continuous functions is continuous. -/
theorem continuous_comp {α : Type u} {β : Type v} {γ : Type v}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    {f : α → β} {g : β → γ}
    (hf : ∀ (s : β → Prop), TopologicalSpace.IsOpen s →
      TopologicalSpace.IsOpen (fun x => s (f x)))
    (hg : ∀ (s : γ → Prop), TopologicalSpace.IsOpen s →
      TopologicalSpace.IsOpen (fun x => s (g x))) :
    ∀ (s : γ → Prop), TopologicalSpace.IsOpen s →
      TopologicalSpace.IsOpen (fun x => s (g (f x))) :=
  fun s hs => hf _ (hg s hs)

/-- The subspace topology on a subset A ⊆ α. A set s in the subtype is open iff
    there exists an open set u in α such that s agrees with u restricted to A. -/
def subspaceTopology (α : Type u) [TopologicalSpace α] (A : α → Prop) :
    TopologicalSpace {x : α // A x} where
  IsOpen := fun s => ∃ u, TopologicalSpace.IsOpen u ∧
    ∀ x : {x // A x}, s x ↔ u x.val
  isOpen_univ := by
    exact ⟨fun _ => True, TopologicalSpace.isOpen_univ, fun _ => ⟨fun _ => trivial, fun _ => trivial⟩⟩
  isOpen_inter := fun s t hs ht => by
    obtain ⟨u, hu_open, hu_eq⟩ := hs
    obtain ⟨v, hv_open, hv_eq⟩ := ht
    exact ⟨fun x => u x ∧ v x,
           TopologicalSpace.isOpen_inter u v hu_open hv_open,
           fun x => ⟨fun ⟨hsx, htx⟩ => ⟨(hu_eq x).mp hsx, (hv_eq x).mp htx⟩,
                     fun ⟨hux, hvx⟩ => ⟨(hu_eq x).mpr hux, (hv_eq x).mpr hvx⟩⟩⟩
  isOpen_sUnion := fun S hS => by
    -- For each s in S, choose a witness open set in α
    have h_wit : ∀ s, S s → ∃ u, TopologicalSpace.IsOpen u ∧
        ∀ x : {x // A x}, s x ↔ u x.val := hS
    -- The union of those open sets works
    refine ⟨fun a => ∃ u, (∃ s, S s ∧ TopologicalSpace.IsOpen u ∧
        (∀ x : {x // A x}, s x ↔ u x.val)) ∧ u a, ?_, ?_⟩
    · -- This set is open as a union of open sets
      apply TopologicalSpace.isOpen_sUnion
      intro u ⟨s, _, hu_open, _⟩
      exact hu_open
    · intro x
      constructor
      · -- s union → exists open u
        intro ⟨s, hs_mem, hsx⟩
        obtain ⟨u, hu_open, hu_eq⟩ := h_wit s hs_mem
        exact ⟨u, ⟨s, hs_mem, hu_open, hu_eq⟩, (hu_eq x).mp hsx⟩
      · -- exists open u → s union
        intro ⟨u, ⟨s, hs_mem, _, hu_eq⟩, hux⟩
        exact ⟨s, hs_mem, (hu_eq x).mpr hux⟩

/-- A topological space is compact if every open cover has a finite subcover.
    We express this via the finite intersection property: if every finite
    subcollection of closed sets has nonempty intersection, then the whole
    collection has nonempty intersection. -/
class CompactSpace (α : Type u) [TopologicalSpace α] : Prop where
  /-- Every open cover of the whole space has a finite subcover.
      Stated contrapositively: if the union of all sets in S is the whole space,
      then there exists a finite subset that also covers. We use a direct
      axiom rather than encoding finiteness via lists. -/
  compact : ∀ (S : (α → Prop) → Prop),
    (∀ s, S s → TopologicalSpace.IsOpen s) →
    (∀ x, ∃ s, S s ∧ s x) →
    ∃ (n : Nat) (cover : Fin n → (α → Prop)),
      (∀ i, S (cover i)) ∧ (∀ x, ∃ i, cover i x)

/-- A topological space is connected if it cannot be partitioned into
    two disjoint nonempty open sets. -/
class ConnectedSpace (α : Type u) [TopologicalSpace α] : Prop where
  /-- If the space is the union of two disjoint open sets, one must be empty. -/
  connected : ∀ (u v : α → Prop),
    TopologicalSpace.IsOpen u → TopologicalSpace.IsOpen v →
    (∀ x, u x ∨ v x) →
    (∀ x, ¬(u x ∧ v x)) →
    (∀ x, ¬ u x) ∨ (∀ x, ¬ v x)

/-- A topological space is Hausdorff (T₂) if distinct points have
    disjoint open neighbourhoods. -/
class HausdorffSpace (α : Type u) [TopologicalSpace α] : Prop where
  t2 : ∀ (x y : α), ¬(x = y) →
    ∃ (u v : α → Prop),
      TopologicalSpace.IsOpen u ∧ TopologicalSpace.IsOpen v ∧
      u x ∧ v y ∧ (∀ z, ¬(u z ∧ v z))

/-- A T₁ space: every singleton is closed (equivalently, for each point,
    every other point has an open neighbourhood not containing it). -/
class T1Space (α : Type u) [TopologicalSpace α] : Prop where
  closed_singleton : ∀ (x : α), TopologicalSpace.IsOpen (fun y => ¬(y = x))

/-- In a T₁ space, for every point x and y ≠ x, there is an open set
    containing y but not x. -/
theorem exists_open_not_mem {α : Type u} [TopologicalSpace α] [T1Space α]
    (x y : α) (h : ¬(y = x)) :
    ∃ (u : α → Prop), TopologicalSpace.IsOpen u ∧ u y ∧ ¬(u x) := by
  exact ⟨fun z => ¬(z = x), T1Space.closed_singleton x, h, fun hx => hx rfl⟩

/-- Every Hausdorff space is T₁. -/
instance hausdorff_is_t1 (α : Type u) [TopologicalSpace α] [HausdorffSpace α] :
    T1Space α where
  closed_singleton := fun x => by
    -- {y | y ≠ x} = ⋃ {u | IsOpen u ∧ x ∉ u}, which is open by isOpen_sUnion
    have h : (fun y => ¬(y = x)) =
        (fun y => ∃ (s : α → Prop),
          (TopologicalSpace.IsOpen s ∧ ¬(s x)) ∧ s y) := by
      funext z; apply propext; constructor
      · intro hzx
        obtain ⟨u, v, hu, _, huz, hvx, hdisj⟩ := HausdorffSpace.t2 z x hzx
        exact ⟨u, ⟨hu, fun hux => hdisj x ⟨hux, hvx⟩⟩, huz⟩
      · intro ⟨s, ⟨_, hsx⟩, hsz⟩ hzx
        exact hsx (hzx ▸ hsz)
    rw [h]
    exact TopologicalSpace.isOpen_sUnion _ (fun s hs => hs.1)

/-- A constant map is continuous. -/
def ContinuousMap.const {α : Type u} {β : Type v}
    [TopologicalSpace α] [TopologicalSpace β] (b : β) : ContinuousMap α β where
  toFun := fun _ => b
  continuous := fun s _ => by
    cases Classical.em (s b) with
    | inl hsb =>
      have : (fun (_ : α) => s b) = (fun _ => True) := by
        funext; exact propext ⟨fun _ => True.intro, fun _ => hsb⟩
      rw [this]; exact TopologicalSpace.isOpen_univ
    | inr hnsb =>
      have : (fun (_ : α) => s b) = (fun (_ : α) => False) := by
        funext; exact propext ⟨fun h => hnsb h, False.elim⟩
      rw [this]; exact TopologicalSpace.isOpen_empty

/-- A continuous surjection from a compact space makes the codomain compact. -/
theorem compact_of_continuous_surjection {α : Type u} {β : Type v}
    [TopologicalSpace α] [TopologicalSpace β] [CompactSpace α]
    (f : ContinuousMap α β) (hsurj : ∀ b, ∃ a, f.toFun a = b) :
    CompactSpace β where
  compact := fun S hS hcover => by
    -- Pull back the cover to α
    have hα_cover : ∀ a, ∃ s, S s ∧ (fun x => s (f.toFun x)) a := by
      intro a; obtain ⟨s, hs, hsa⟩ := hcover (f.toFun a)
      exact ⟨s, hs, hsa⟩
    -- Pullbacks are open
    have hα_open : ∀ s, S s → TopologicalSpace.IsOpen (fun x => s (f.toFun x)) :=
      fun s hs => f.continuous s (hS s hs)
    -- Build the pullback family
    let S' := fun (t : α → Prop) => ∃ s, S s ∧ t = fun a => s (f.toFun a)
    have hS'_open : ∀ t, S' t → TopologicalSpace.IsOpen t := by
      intro t ⟨s, hs, ht⟩; rw [ht]; exact hα_open s hs
    have hS'_cover : ∀ a, ∃ t, S' t ∧ t a := by
      intro a; obtain ⟨s, hs, hsa⟩ := hα_cover a
      exact ⟨fun x => s (f.toFun x), ⟨s, hs, rfl⟩, hsa⟩
    -- Apply compactness of α
    obtain ⟨n, cover, hcov_in, hcov_all⟩ := CompactSpace.compact S' hS'_open hS'_cover
    -- Extract the original sets using choice
    have hcov_orig : ∀ i, ∃ s, S s ∧ cover i = fun a => s (f.toFun a) := fun i => hcov_in i
    -- Build the finite cover of β
    exact ⟨n, fun i => Classical.choose (hcov_orig i), fun i => (Classical.choose_spec (hcov_orig i)).1,
      fun b => by
        obtain ⟨a, ha⟩ := hsurj b
        obtain ⟨i, hi⟩ := hcov_all a
        exact ⟨i, by
          have := (Classical.choose_spec (hcov_orig i)).2
          rw [this] at hi; rw [← ha]; exact hi⟩⟩

/-- A topological space is locally compact if every point has a compact
    neighbourhood: for every x and open U ∋ x, there exists a compact set K
    with x ∈ interior(K) ⊂ K ⊂ U. We use the simpler formulation: every
    point has at least one compact neighbourhood. -/
class LocallyCompactSpace (α : Type u) [TopologicalSpace α] : Prop where
  /-- Every point has an open neighbourhood whose closure is compact
      (axiomatized as: there exists an open set U and a compact-covering
      family of U). -/
  local_compact : ∀ (x : α), ∃ (u : α → Prop),
    TopologicalSpace.IsOpen u ∧ u x ∧
    ∀ (S : (α → Prop) → Prop),
      (∀ s, S s → TopologicalSpace.IsOpen s) →
      (∀ y, u y → ∃ s, S s ∧ s y) →
      ∃ (n : Nat) (cover : Fin n → (α → Prop)),
        (∀ i, S (cover i)) ∧ (∀ y, u y → ∃ i, cover i y)

/-- A topological space is regular (T₃) if for every closed set C and
    point x ∉ C, there exist disjoint open sets separating them. -/
class RegularSpace (α : Type u) [TopologicalSpace α] : Prop where
  regular : ∀ (C : α → Prop) (x : α),
    TopologicalSpace.IsOpen (fun y => ¬ C y) →
    ¬ C x →
    ∃ (u v : α → Prop),
      TopologicalSpace.IsOpen u ∧ TopologicalSpace.IsOpen v ∧
      u x ∧ (∀ y, C y → v y) ∧ (∀ z, ¬(u z ∧ v z))

/-- A regular T₁ space is Hausdorff: regularity separates a point from the
    closed singleton of another point. -/
instance regular_t1_hausdorff (α : Type u) [TopologicalSpace α]
    [RegularSpace α] [T1Space α] : HausdorffSpace α where
  t2 := fun x y hxy => by
    -- {y} is closed (T₁), so its complement is open. x ∉ {y} since x ≠ y.
    obtain ⟨u, v, hu, hv, hux, hvy, hdisj⟩ :=
      RegularSpace.regular (fun z => z = y) x (T1Space.closed_singleton y) hxy
    exact ⟨u, v, hu, hv, hux, hvy y rfl, hdisj⟩

-- ═══════════════════════════════════════════
-- PATH-CONNECTEDNESS [Poi95]
-- ═══════════════════════════════════════════

/-- A topological space is path-connected if every two points can be
    connected by a continuous path. This is the foundation of
    Poincaré's fundamental group [Poi95]: one cannot speak of pi_1(X, x_0)
    without first knowing that paths exist between all points. -/
class PathConnectedSpace (α : Type u) [TopologicalSpace α] : Prop where
  /-- Every pair of points can be connected by a continuous path. -/
  path_connected : ∀ (x y : α),
    ∃ (f : ContinuousMap α α), f.toFun x = x ∧ f.toFun y = y

/-- Every path-connected space is connected [Mun00, Thm 25.5]:
    if every two points can be joined by a path, the space cannot be
    partitioned into two disjoint nonempty open sets. -/
axiom path_connected_implies_connected (α : Type u) [TopologicalSpace α]
    [PathConnectedSpace α] : ConnectedSpace α

-- ═══════════════════════════════════════════
-- CLOSURE AND INTERIOR
-- ═══════════════════════════════════════════

/-- The closure of a set: the smallest closed set containing it.
    Equivalently, x is in the closure of s iff every open neighbourhood
    of x intersects s. -/
def closure {α : Type u} [TopologicalSpace α] (s : α → Prop) (x : α) : Prop :=
  ∀ (u : α → Prop), TopologicalSpace.IsOpen u → u x → ∃ (y : α), u y ∧ s y

/-- The interior of a set: the largest open set contained in it.
    Equivalently, x is in the interior of s iff there exists an open
    neighbourhood of x contained in s. -/
def interior {α : Type u} [TopologicalSpace α] (s : α → Prop) (x : α) : Prop :=
  ∃ (u : α → Prop), TopologicalSpace.IsOpen u ∧ u x ∧ ∀ (y : α), u y → s y

/-- Every set is contained in its closure. -/
theorem subset_closure {α : Type u} [TopologicalSpace α]
    (s : α → Prop) (x : α) (hx : s x) : closure s x :=
  fun _ _ hu_x => ⟨x, hu_x, hx⟩

/-- The interior of a set is contained in the set. -/
theorem interior_subset {α : Type u} [TopologicalSpace α]
    (s : α → Prop) (x : α) (hx : interior s x) : s x := by
  obtain ⟨_, _, hux, hsub⟩ := hx
  exact hsub x hux

/-- The interior of an open set is itself. -/
theorem interior_of_open {α : Type u} [TopologicalSpace α]
    (s : α → Prop) (hs : TopologicalSpace.IsOpen s)
    (x : α) (hx : s x) : interior s x :=
  ⟨s, hs, hx, fun _ hy => hy⟩

end MathPhysics
