/-
  Principal bundles — complete, no sorry.

  A principal G-bundle is a fibre bundle where the structure group G
  acts freely and transitively on each fibre. This is the foundation
  of gauge theory: connections on principal bundles are gauge potentials,
  and gauge transformations are bundle automorphisms.
-/

import MathPhysics.Algebra.Group
import MathPhysics.Topology.Basic
import MathPhysics.FibreBundles.Basic

namespace MathPhysics

universe u

/-- A right action of a group G on a type E. -/
structure RightAction (E : Type u) (G : Type u) [Group G] where
  act : E → G → E
  act_one : ∀ (e : E), act e Monoid.one = e
  act_assoc : ∀ (e : E) (g h : G),
    act (act e g) h = act e (Semigroup.mul g h)

/-- A principal G-bundle: a fibre bundle with a free and transitive
    right G-action on each fibre, compatible with the projection. -/
structure PrincipalBundle (P : Type u) (B : Type u) (G : Type u)
    [TopologicalSpace P] [TopologicalSpace B] [Group G] where
  /-- The projection map. -/
  proj : P → B
  /-- The projection is surjective. -/
  proj_surj : ∀ (b : B), ∃ (p : P), proj p = b
  /-- The right G-action on P. -/
  action : RightAction P G
  /-- The action preserves fibres: π(p·g) = π(p). -/
  action_preserves_fibre : ∀ (p : P) (g : G), proj (action.act p g) = proj p
  /-- The action is free: p·g = p ⟹ g = e. -/
  action_free : ∀ (p : P) (g : G), action.act p g = p → g = Monoid.one
  /-- The action is transitive on fibres: if π(p) = π(q) then ∃ g, p·g = q. -/
  action_transitive : ∀ (p q : P), proj p = proj q →
    ∃ (g : G), action.act p g = q

namespace RightAction

variable {E : Type u} {G : Type u} [Group G]

/-- Acting by the inverse undoes the action: (e · g) · g⁻¹ = e. -/
theorem act_inv (a : RightAction E G) (e : E) (g : G) :
    a.act (a.act e g) (Group.inv g) = e := by
  rw [a.act_assoc, Group.mul_right_inv, a.act_one]

/-- Acting by the inverse on the left: e · g⁻¹ · g = e. -/
theorem act_inv_cancel (a : RightAction E G) (e : E) (g : G) :
    a.act (a.act e (Group.inv g)) g = e := by
  rw [a.act_assoc, Group.mul_left_inv, a.act_one]

end RightAction

namespace PrincipalBundle

variable {P : Type u} {B : Type u} {G : Type u}
  [TopologicalSpace P] [TopologicalSpace B] [Group G]

/-- The unique group element taking p to q in the same fibre.
    Uniqueness follows from freeness of the G-action: if p·g = q and p·g' = q,
    then p·g = p·g', so p·(g·g⁻¹·g') = p·g', giving p·(g'·g⁻¹) = p.
    Freeness forces g'·g⁻¹ = e, hence g' = g. -/
theorem unique_transition (bundle : PrincipalBundle P B G)
    (p q : P) (h : bundle.proj p = bundle.proj q) :
    ∃ (g : G), bundle.action.act p g = q ∧
      ∀ (g' : G), bundle.action.act p g' = q → g' = g := by
  obtain ⟨g, hg⟩ := bundle.action_transitive p q h
  exact ⟨g, hg, fun g' hg' => by
    -- p·g = q and p·g' = q, so p·g = p·g'
    -- (p·g)·g⁻¹ = (p·g')·g⁻¹
    -- p·(g·g⁻¹) = p·(g'·g⁻¹)
    -- p·e = p·(g'·g⁻¹)
    -- p = p·(g'·g⁻¹)
    -- By freeness: g'·g⁻¹ = e, so g' = g
    have h1 : bundle.action.act p g = bundle.action.act p g' := by
      rw [hg, hg']
    have h2 : bundle.action.act (bundle.action.act p g) (Group.inv g) =
        bundle.action.act (bundle.action.act p g') (Group.inv g) := by
      rw [h1]
    rw [bundle.action.act_assoc, bundle.action.act_assoc] at h2
    rw [Group.mul_right_inv, bundle.action.act_one] at h2
    -- h2 : p = act p (g' · g⁻¹)
    have h3 := bundle.action_free p (Semigroup.mul g' (Group.inv g)) h2.symm
    -- h3 : g' · g⁻¹ = e
    -- g' = g' · e = g' · (g⁻¹ · g) ... actually:
    -- g' · g⁻¹ = e → (g' · g⁻¹) · g = e · g → g' · (g⁻¹ · g) = g → g' · e = g → g' = g
    calc g'
        = Semigroup.mul g' Monoid.one := by rw [Monoid.mul_one]
      _ = Semigroup.mul g' (Semigroup.mul (Group.inv g) g) := by
          rw [Group.mul_left_inv]
      _ = Semigroup.mul (Semigroup.mul g' (Group.inv g)) g := by
          rw [Semigroup.mul_assoc]
      _ = Semigroup.mul Monoid.one g := by rw [h3]
      _ = g := by rw [Monoid.one_mul]⟩

/-- A gauge transformation is a G-equivariant automorphism of the principal bundle.
    An automorphism requires invertibility, so we include an inverse with
    left_inv and right_inv proofs. -/
structure GaugeTransformation (bundle : PrincipalBundle P B G) where
  /-- The transformation map. -/
  toFun : P → P
  /-- The inverse map. -/
  invFun : P → P
  /-- Left inverse: invFun ∘ toFun = id. -/
  left_inv : ∀ (p : P), invFun (toFun p) = p
  /-- Right inverse: toFun ∘ invFun = id. -/
  right_inv : ∀ (p : P), toFun (invFun p) = p
  /-- Preserves fibres: π ∘ φ = π. -/
  preserves_fibre : ∀ (p : P), bundle.proj (toFun p) = bundle.proj p
  /-- G-equivariant: φ(p·g) = φ(p)·g. -/
  equivariant : ∀ (p : P) (g : G),
    toFun (bundle.action.act p g) = bundle.action.act (toFun p) g

/-- The identity gauge transformation. -/
def GaugeTransformation.id (bundle : PrincipalBundle P B G) :
    GaugeTransformation bundle where
  toFun := _root_.id
  invFun := _root_.id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  preserves_fibre := fun _ => rfl
  equivariant := fun _ _ => rfl

/-- Composition of gauge transformations. -/
def GaugeTransformation.comp {bundle : PrincipalBundle P B G}
    (φ ψ : GaugeTransformation bundle) : GaugeTransformation bundle where
  toFun := φ.toFun ∘ ψ.toFun
  invFun := ψ.invFun ∘ φ.invFun
  left_inv := fun p => by
    show ψ.invFun (φ.invFun (φ.toFun (ψ.toFun p))) = p
    rw [φ.left_inv, ψ.left_inv]
  right_inv := fun p => by
    show φ.toFun (ψ.toFun (ψ.invFun (φ.invFun p))) = p
    rw [ψ.right_inv, φ.right_inv]
  preserves_fibre := fun p => by
    show bundle.proj (φ.toFun (ψ.toFun p)) = bundle.proj p
    rw [φ.preserves_fibre, ψ.preserves_fibre]
  equivariant := fun p g => by
    show φ.toFun (ψ.toFun (bundle.action.act p g)) =
      bundle.action.act (φ.toFun (ψ.toFun p)) g
    rw [ψ.equivariant, φ.equivariant]

/-- The inverse of a gauge transformation. -/
def GaugeTransformation.inv {bundle : PrincipalBundle P B G}
    (φ : GaugeTransformation bundle) : GaugeTransformation bundle where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  preserves_fibre := fun p => by
    have h := φ.preserves_fibre (φ.invFun p)
    rw [φ.right_inv] at h
    exact h.symm
  equivariant := fun p g => by
    -- Need: φ⁻¹(p·g) = φ⁻¹(p)·g
    -- Apply φ to both sides: φ(φ⁻¹(p·g)) = φ(φ⁻¹(p)·g)
    -- LHS = p·g, RHS = φ(φ⁻¹(p))·g = p·g
    have h : φ.toFun (φ.invFun (bundle.action.act p g)) =
        φ.toFun (bundle.action.act (φ.invFun p) g) := by
      rw [φ.right_inv, φ.equivariant, φ.right_inv]
    -- Injectivity of φ.toFun (since φ has a left inverse)
    calc φ.invFun (bundle.action.act p g)
        = φ.invFun (φ.toFun (φ.invFun (bundle.action.act p g))) := by
          rw [φ.left_inv]
      _ = φ.invFun (φ.toFun (bundle.action.act (φ.invFun p) g)) := by
          rw [h]
      _ = bundle.action.act (φ.invFun p) g := by rw [φ.left_inv]

end PrincipalBundle

end MathPhysics
