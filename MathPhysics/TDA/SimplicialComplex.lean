/-
  Simplicial complexes and persistent homology for TDA.
  Complete, no sorry.

  Provides the data structures for topological data analysis:
  abstract simplicial complexes, filtrations, and persistence.
-/

import MathPhysics.Algebra.Ring

namespace MathPhysics

universe u

/-- An abstract simplicial complex on a vertex set V.
    A simplex is a finite subset of V (modeled as V → Prop),
    and the complex is downward closed. -/
structure SimplicialComplex (V : Type u) where
  /-- The simplices of the complex (as a predicate on subsets). -/
  simplices : (V → Prop) → Prop
  /-- The empty set is a simplex. -/
  empty_mem : simplices (fun _ => False)
  /-- Every singleton is ... actually we need: every face of a simplex is a simplex. -/
  face_closed : ∀ (σ τ : V → Prop),
    simplices σ → (∀ v, τ v → σ v) → simplices τ

namespace SimplicialComplex

variable {V : Type u}

-- The dimension of a simplex (number of vertices minus 1).
-- For abstract simplices as predicates, we can't compute this without
-- decidability, so we define k-simplices structurally.

/-- A 0-simplex (vertex) is a singleton. -/
def IsVertex (K : SimplicialComplex V) (v : V) : Prop :=
  K.simplices (fun w => w = v)

/-- A 1-simplex (edge) connects two distinct vertices. -/
def IsEdge (K : SimplicialComplex V) (v w : V) : Prop :=
  v ≠ w ∧ K.simplices (fun x => x = v ∨ x = w)

/-- A simplicial map between simplicial complexes. -/
structure SimplicialMap (K : SimplicialComplex V) (L : SimplicialComplex V) where
  toFun : V → V
  map_simplex : ∀ (σ : V → Prop), K.simplices σ →
    L.simplices (fun w => ∃ v, σ v ∧ toFun v = w)

namespace SimplicialMap

/-- The identity simplicial map. -/
def id (K : SimplicialComplex V) : SimplicialMap K K where
  toFun := _root_.id
  map_simplex := fun σ hσ => by
    have h : (fun w => ∃ v, σ v ∧ _root_.id v = w) = σ := by
      funext w; apply propext; constructor
      · intro ⟨v, hv, he⟩; rw [← he]; exact hv
      · intro hw; exact ⟨w, hw, rfl⟩
    rw [h]; exact hσ

/-- Composition of simplicial maps. -/
def comp {K L M : SimplicialComplex V}
    (g : SimplicialMap L M) (f : SimplicialMap K L) : SimplicialMap K M where
  toFun := g.toFun ∘ f.toFun
  map_simplex := fun σ hσ => by
    have h := g.map_simplex _ (f.map_simplex σ hσ)
    have heq : (fun u => ∃ w, (∃ v, σ v ∧ f.toFun v = w) ∧ g.toFun w = u) =
               (fun u => ∃ v, σ v ∧ g.toFun (f.toFun v) = u) := by
      funext u; apply propext; constructor
      · intro ⟨w, ⟨v, hv, hfv⟩, hgw⟩
        exact ⟨v, hv, by subst hfv; exact hgw⟩
      · intro ⟨v, hv, hgfv⟩
        exact ⟨f.toFun v, ⟨v, hv, rfl⟩, hgfv⟩
    rw [heq] at h; exact h

end SimplicialMap

end SimplicialComplex

/-- A filtration of simplicial complexes: K₀ ⊂ K₁ ⊂ ... ⊂ K_n.
    This is the input to persistent homology. -/
structure Filtration (V : Type u) where
  /-- The simplicial complex at each filtration level. -/
  level : Nat → SimplicialComplex V
  /-- The filtration is monotone: K_i ⊂ K_{i+1}. -/
  monotone : ∀ (i : Nat) (σ : V → Prop),
    (level i).simplices σ → (level (i + 1)).simplices σ

namespace Filtration

variable {V : Type u}

/-- Transitivity: K_i ⊂ K_j for i ≤ j. -/
theorem monotone_trans (F : Filtration V) (i j : Nat) (h : i ≤ j) (σ : V → Prop) :
    (F.level i).simplices σ → (F.level j).simplices σ := by
  intro hs
  induction h with
  | refl => exact hs
  | step _ ih => exact F.monotone _ σ ih

end Filtration

/-- A persistence module: a sequence of modules with linear maps between them.
    This is the algebraic object computed by persistent homology. -/
structure PersistenceModule (R : Type u) [Ring R] where
  /-- The module at each filtration level. -/
  module : Nat → Type u
  /-- The structure maps: ι_{i,i+1} : M_i → M_{i+1}. -/
  structureMap : ∀ (i : Nat), module i → module (i + 1)

/-- A barcode interval: records the birth and death of a topological feature.
    `death = none` represents an essential feature (never dies).
    `death = some d` means the feature dies at filtration level d. -/
structure BarcodeInterval where
  birth : Nat
  death : Option Nat
  birth_le_death : ∀ d, death = some d → birth ≤ d

/-- A barcode: the complete persistence diagram as a multiset of intervals. -/
structure Barcode where
  intervals : List BarcodeInterval

/-- The Vietoris-Rips complex at scale ε.
    Given a "distance" function d : V → V → Nat (discretized),
    the VR complex at scale ε includes all simplices whose pairwise
    distances are ≤ ε. -/
def vietorisRips (V : Type u) (dist : V → V → Nat) (epsilon : Nat) :
    SimplicialComplex V where
  simplices := fun σ => ∀ (v w : V), σ v → σ w → dist v w ≤ epsilon
  empty_mem := fun _ _ hv _ => False.elim hv
  face_closed := fun _ _ hσ h_sub v w hv hw =>
    hσ v w (h_sub v hv) (h_sub w hw)

/-- The VR filtration: increasing ε gives a filtration. -/
def vrFiltration (V : Type u) (dist : V → V → Nat) : Filtration V where
  level := fun n => vietorisRips V dist n
  monotone := fun _i _σ h v w hv hw => Nat.le_succ_of_le (h v w hv hw)

-- ═══════════════════════════════════════════
-- PERSISTENCE THEOREMS
-- ═══════════════════════════════════════════

/-- In a barcode interval, birth comes before death. -/
theorem BarcodeInterval.birth_le_death_val (b : BarcodeInterval) (d : Nat)
    (hd : b.death = some d) : b.birth ≤ d :=
  b.birth_le_death d hd

/-- The VR filtration at scale 0: only diagonal pairs (distance 0) are included. -/
theorem vr_zero_is_discrete (V : Type u) (dist : V → V → Nat)
    (v w : V) (hv : (vietorisRips V dist 0).simplices (fun x => x = v ∨ x = w))
    : dist v w ≤ 0 :=
  hv v w (Or.inl rfl) (Or.inr rfl)

/-- Persistence is functorial: inclusion of filtration levels
    induces inclusion of simplices. -/
theorem persistence_functorial {V : Type u} (F : Filtration V)
    (i j : Nat) (h : i ≤ j) (σ : V → Prop) :
    (F.level i).simplices σ → (F.level j).simplices σ :=
  F.monotone_trans i j h σ

/-- A simplex born at level i persists to all later levels. -/
theorem simplex_persistence {V : Type u} (F : Filtration V)
    (i : Nat) (σ : V → Prop) (h : (F.level i).simplices σ)
    (j : Nat) (hij : i ≤ j) : (F.level j).simplices σ :=
  F.monotone_trans i j hij σ h

end MathPhysics
