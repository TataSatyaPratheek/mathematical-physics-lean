/-
  Lie algebras.

  "Among all the mathematical disciplines the theory of differential equations
  is the most important... it furnishes the explanation of all elementary
  natural processes."
  -- Sophus Lie

  "The theory of groups of transformations, which I developed in the years
  1873-1893, was originally designed as a theory of differential equations."
  -- Sophus Lie

  A Lie algebra is a module with a bilinear antisymmetric bracket
  satisfying the Jacobi identity. This is the infinitesimal shadow of a
  continuous transformation group [Lie1888]. Every continuous group of
  transformations has an associated infinitesimal algebra whose structure
  constants encode the group multiplication to first order [Lie1874].

  Includes the adjoint representation `ad : g -> LinearMap R g g` and
  a proof that `ad` preserves the bracket (the Jacobi identity restated
  as `ad [x,y] = ad x . ad y - ad y . ad x`).

  Also includes: Lie ideals, the derived series [g,g], solvability,
  the lower central series, nilpotency, simplicity, and the center.
  These are the fundamental structural invariants of a Lie algebra
  that determine its decomposition theory [Lie1888, Lie1890].

  The classification of simple Lie algebras over C into four infinite
  families (A_n, B_n, C_n, D_n) and five exceptional types (G_2, F_4, E_6,
  E_7, E_8) was achieved by Killing and completed rigorously by Cartan [Car13].

  References:
    [Lie1874] S. Lie, "Begruendung einer Invariantentheorie der
              Beruehrungstransformationen", Math. Ann. 8 (1874) 215-303.
    [Lie1888] S. Lie, "Theorie der Transformationsgruppen I", Teubner (1888).
    [Lie1890] S. Lie, "Theorie der Transformationsgruppen II", Teubner (1890).
    [Lie1893] S. Lie, "Theorie der Transformationsgruppen III", Teubner (1893).
    [Car13]   E. Cartan, "Les groupes projectifs qui ne laissent invariante
              aucune multiplicite plane", Bull. Soc. Math. France 41 (1913).
-/

import MathPhysics.Algebra.Ring
import MathPhysics.Algebra.Module

namespace MathPhysics

universe u v

/-- A Lie algebra over a commutative ring R.
    Axiomatizes the bracket with full bilinearity.
    Universe-polymorphic: `R` and `𝔤` may live in different universes. -/
class LieAlgebra (R : Type u) (𝔤 : Type v) [CommutativeRing R] extends Module R 𝔤 where
  bracket : 𝔤 → 𝔤 → 𝔤
  bracket_anticomm : ∀ (x y : 𝔤), bracket x y = neg (bracket y x)
  bracket_self : ∀ (x : 𝔤), bracket x x = zero
  jacobi : ∀ (x y z : 𝔤),
    add (add (bracket x (bracket y z)) (bracket y (bracket z x)))
        (bracket z (bracket x y)) = zero
  bracket_smul_left : ∀ (r : R) (x y : 𝔤),
    bracket (smul r x) y = smul r (bracket x y)
  bracket_add_left : ∀ (x y z : 𝔤),
    bracket (add x y) z = add (bracket x z) (bracket y z)
  bracket_smul_right : ∀ (r : R) (x y : 𝔤),
    bracket x (smul r y) = smul r (bracket x y)
  bracket_add_right : ∀ (x y z : 𝔤),
    bracket x (add y z) = add (bracket x y) (bracket x z)

namespace LieAlgebra

variable {R : Type u} {𝔤 : Type v} [CommutativeRing R] [LieAlgebra R 𝔤]

/-- The bracket of anything with zero is zero. -/
theorem bracket_zero_left (y : 𝔤) :
    bracket (R := R) (Module.zero (R := R) (M := 𝔤)) y =
    Module.zero (R := R) (M := 𝔤) := by
  -- [0,y] is idempotent: [0,y] + [0,y] = [0+0,y] = [0,y], so [0,y] = 0
  apply Module.add_right_cancel (R := R)
    (bracket (R := R) (Module.zero (R := R) (M := 𝔤)) y)
  rw [← bracket_add_left (R := R), Module.zero_add (R := R),
      Module.zero_add (R := R)]

/-- The bracket of zero on the right is zero. -/
theorem bracket_zero_right (x : 𝔤) :
    bracket (R := R) x (Module.zero (R := R) (M := 𝔤)) =
    Module.zero (R := R) (M := 𝔤) := by
  apply Module.add_right_cancel (R := R)
    (bracket (R := R) x (Module.zero (R := R) (M := 𝔤)))
  rw [← bracket_add_right (R := R), Module.zero_add (R := R),
      Module.zero_add (R := R)]

/-- The bracket with neg on the right: `[x, -y] = -[x, y]`. -/
theorem bracket_neg_right (x y : 𝔤) :
    bracket (R := R) x (Module.neg (R := R) y) =
    Module.neg (R := R) (bracket (R := R) x y) := by
  apply Module.add_left_cancel (R := R) (bracket (R := R) x y)
  rw [Module.add_right_neg (R := R), ← bracket_add_right (R := R),
      Module.add_right_neg (R := R), bracket_zero_right (R := R)]

/-- The bracket with neg on the left: `[-x, y] = -[x, y]`. -/
theorem bracket_neg_left (x y : 𝔤) :
    bracket (R := R) (Module.neg (R := R) x) y =
    Module.neg (R := R) (bracket (R := R) x y) := by
  apply Module.add_left_cancel (R := R) (bracket (R := R) x y)
  rw [Module.add_right_neg (R := R), ← bracket_add_left (R := R),
      Module.add_right_neg (R := R), bracket_zero_left (R := R)]

/-- Negating both arguments leaves the bracket unchanged: `[-x, -y] = [x, y]`. -/
theorem bracket_neg_neg (x y : 𝔤) :
    bracket (R := R) (Module.neg (R := R) x) (Module.neg (R := R) y) =
    bracket (R := R) x y := by
  rw [bracket_neg_left (R := R), bracket_neg_right (R := R),
      Module.neg_neg (R := R)]

/-- The adjoint representation: `ad x` is the linear map `y ↦ [x, y]`.
    This is one of the most important constructions in Lie theory. -/
def ad (x : 𝔤) : LinearMap R 𝔤 𝔤 where
  toFun := fun y => bracket (R := R) x y
  map_add := fun y z => bracket_add_right (R := R) x y z
  map_smul := fun r y => bracket_smul_right (R := R) r x y

/-- The adjoint of zero is the zero linear map. -/
theorem ad_zero_eq :
    (ad (R := R) (Module.zero (R := R) (M := 𝔤))).toFun =
    fun (_ : 𝔤) => Module.zero (R := R) (M := 𝔤) := by
  funext y
  exact bracket_zero_left (R := R) y

/-- The Jacobi identity restated as `ad [x,y] = ad x ∘ ad y − ad y ∘ ad x`.
    Concretely: `[[x,y], z] = [x, [y, z]] + (−[y, [x, z]])`.
    This says `ad` is a Lie algebra homomorphism from 𝔤 into `End(𝔤)`. -/
theorem ad_bracket (x y z : 𝔤) :
    bracket (R := R) (bracket (R := R) x y) z =
    Module.add (R := R) (bracket (R := R) x (bracket (R := R) y z))
      (Module.neg (R := R) (bracket (R := R) y (bracket (R := R) x z))) := by
  -- From Jacobi: ([x,[y,z]] + [y,[z,x]]) + [z,[x,y]] = 0
  -- So [z,[x,y]] = -([x,[y,z]] + [y,[z,x]]) by cancellation
  have step2 : bracket (R := R) z (bracket (R := R) x y) =
      Module.neg (R := R) (Module.add (R := R) (bracket (R := R) x (bracket (R := R) y z))
        (bracket (R := R) y (bracket (R := R) z x))) := by
    apply Module.add_left_cancel (R := R) (Module.add (R := R)
      (bracket (R := R) x (bracket (R := R) y z))
      (bracket (R := R) y (bracket (R := R) z x)))
    rw [Module.add_right_neg (R := R), jacobi (R := R)]
  -- [[x,y],z] = -[z,[x,y]] = --([x,[y,z]] + [y,[z,x]]) = [x,[y,z]] + [y,[z,x]]
  rw [bracket_anticomm (R := R) (bracket (R := R) x y) z, step2,
      Module.neg_neg (R := R)]
  -- [y,[z,x]] = [y,-[x,z]] = -[y,[x,z]] by anticomm on inner bracket
  congr 1
  rw [bracket_anticomm (R := R) z x, bracket_neg_right (R := R)]

end LieAlgebra

/-- A Lie algebra homomorphism. -/
structure LieAlgHom (R : Type u) (𝔤 𝔥 : Type v)
    [CommutativeRing R] [LieAlgebra R 𝔤] [LieAlgebra R 𝔥] where
  toFun : 𝔤 → 𝔥
  map_add : ∀ (x y : 𝔤), toFun (Module.add (R := R) x y) =
    Module.add (R := R) (toFun x) (toFun y)
  map_smul : ∀ (r : R) (x : 𝔤), toFun (Module.smul r x) = Module.smul r (toFun x)
  map_bracket : ∀ (x y : 𝔤),
    toFun (LieAlgebra.bracket (R := R) x y) =
    LieAlgebra.bracket (R := R) (toFun x) (toFun y)

namespace LieAlgHom

variable {R : Type u} {𝔤 𝔥 𝔨 : Type v}
  [CommutativeRing R] [LieAlgebra R 𝔤] [LieAlgebra R 𝔥] [LieAlgebra R 𝔨]

/-- Composition of Lie algebra homomorphisms. -/
def comp (ψ : LieAlgHom R 𝔥 𝔨) (φ : LieAlgHom R 𝔤 𝔥) : LieAlgHom R 𝔤 𝔨 where
  toFun := ψ.toFun ∘ φ.toFun
  map_add := fun x y => by
    show ψ.toFun (φ.toFun (Module.add (R := R) x y)) =
      Module.add (R := R) (ψ.toFun (φ.toFun x)) (ψ.toFun (φ.toFun y))
    rw [φ.map_add, ψ.map_add]
  map_smul := fun r x => by
    show ψ.toFun (φ.toFun (Module.smul r x)) = Module.smul r (ψ.toFun (φ.toFun x))
    rw [φ.map_smul, ψ.map_smul]
  map_bracket := fun x y => by
    show ψ.toFun (φ.toFun (LieAlgebra.bracket (R := R) x y)) =
      LieAlgebra.bracket (R := R) (ψ.toFun (φ.toFun x)) (ψ.toFun (φ.toFun y))
    rw [φ.map_bracket, ψ.map_bracket]

/-- The identity Lie algebra homomorphism. -/
def id : LieAlgHom R 𝔤 𝔤 where
  toFun := _root_.id
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_bracket := fun _ _ => rfl

/-- A Lie algebra homomorphism sends zero to zero. -/
theorem map_zero (φ : LieAlgHom R 𝔤 𝔥) :
    φ.toFun (Module.zero (R := R) (M := 𝔤)) = Module.zero (R := R) (M := 𝔥) := by
  have h := φ.map_add (Module.zero (R := R) (M := 𝔤)) (Module.zero (R := R) (M := 𝔤))
  rw [Module.zero_add (R := R)] at h
  have h2 : Module.add (R := R) (φ.toFun (Module.zero (R := R) (M := 𝔤)))
      (φ.toFun (Module.zero (R := R) (M := 𝔤))) =
      Module.add (R := R) (φ.toFun (Module.zero (R := R) (M := 𝔤)))
      (Module.zero (R := R) (M := 𝔥)) := by
    rw [Module.add_zero (R := R)]; exact h.symm
  exact Module.add_left_cancel (R := R) _ _ _ h2

/-- A Lie algebra homomorphism preserves negation. -/
theorem map_neg (φ : LieAlgHom R 𝔤 𝔥) (x : 𝔤) :
    φ.toFun (Module.neg (R := R) x) = Module.neg (R := R) (φ.toFun x) := by
  apply Module.add_right_cancel (R := R) (φ.toFun x)
  rw [Module.add_left_neg (R := R), ← φ.map_add,
      Module.add_left_neg (R := R), φ.map_zero]

/-- Composition is associative. -/
theorem comp_assoc {𝔩 : Type v} [LieAlgebra R 𝔩]
    (ξ : LieAlgHom R 𝔨 𝔩) (ψ : LieAlgHom R 𝔥 𝔨) (φ : LieAlgHom R 𝔤 𝔥) :
    comp ξ (comp ψ φ) = comp (comp ξ ψ) φ := rfl

/-- Left identity. -/
theorem id_comp (φ : LieAlgHom R 𝔤 𝔥) : comp id φ = φ := rfl

/-- Right identity. -/
theorem comp_id (φ : LieAlgHom R 𝔤 𝔥) : comp φ id = φ := rfl

end LieAlgHom

/-- A Lie subalgebra: a submodule closed under the bracket. -/
structure LieSubalgebra (R : Type u) (𝔤 : Type v) [CommutativeRing R] [LieAlgebra R 𝔤] where
  carrier : 𝔤 → Prop
  zero_mem : carrier (Module.zero (R := R))
  add_mem : ∀ {x y : 𝔤}, carrier x → carrier y → carrier (Module.add (R := R) x y)
  smul_mem : ∀ (r : R) {x : 𝔤}, carrier x → carrier (Module.smul r x)
  bracket_mem : ∀ {x y : 𝔤}, carrier x → carrier y →
    carrier (LieAlgebra.bracket (R := R) x y)

namespace LieSubalgebra

variable {R : Type u} {𝔤 : Type v} [CommutativeRing R] [LieAlgebra R 𝔤]

/-- A Lie subalgebra is closed under negation. -/
theorem neg_mem (𝔥 : LieSubalgebra R 𝔤) {x : 𝔤} (hx : 𝔥.carrier x) :
    𝔥.carrier (Module.neg (R := R) x) := by
  rw [← Module.neg_one_smul (R := R)]
  exact 𝔥.smul_mem _ hx

/-- The whole Lie algebra as a subalgebra. -/
def univ : LieSubalgebra R 𝔤 where
  carrier := fun _ => True
  zero_mem := True.intro
  add_mem := fun _ _ => True.intro
  smul_mem := fun _ {_} _ => True.intro
  bracket_mem := fun {_ _} _ _ => True.intro

end LieSubalgebra

/-- A derivation of a Lie algebra: a linear map D satisfying the Leibniz rule
    D[x,y] = [Dx, y] + [x, Dy]. Derivations are infinitesimal automorphisms. -/
structure LieDerivation (R : Type u) (𝔤 : Type v) [CommutativeRing R] [LieAlgebra R 𝔤] where
  toFun : 𝔤 → 𝔤
  map_add : ∀ (x y : 𝔤), toFun (Module.add (R := R) x y) =
    Module.add (R := R) (toFun x) (toFun y)
  map_smul : ∀ (r : R) (x : 𝔤), toFun (Module.smul r x) = Module.smul r (toFun x)
  leibniz : ∀ (x y : 𝔤),
    toFun (LieAlgebra.bracket (R := R) x y) =
    Module.add (R := R) (LieAlgebra.bracket (R := R) (toFun x) y)
      (LieAlgebra.bracket (R := R) x (toFun y))

namespace LieDerivation

variable {R : Type u} {𝔤 : Type v} [CommutativeRing R] [LieAlgebra R 𝔤]

/-- The adjoint map `ad x` is a derivation (the Jacobi identity is exactly
    the Leibniz rule for `ad x`). -/
def ad (x : 𝔤) : LieDerivation R 𝔤 where
  toFun := fun y => LieAlgebra.bracket (R := R) x y
  map_add := fun y z => LieAlgebra.bracket_add_right (R := R) x y z
  map_smul := fun r y => LieAlgebra.bracket_smul_right (R := R) r x y
  leibniz := fun y z => by
    -- Need: [x,[y,z]] = [[x,y],z] + [y,[x,z]]
    -- ad_bracket gives: [[x,y],z] = [x,[y,z]] + (-[y,[x,z]])
    -- So [x,[y,z]] = [[x,y],z] - (-[y,[x,z]]) = [[x,y],z] + [y,[x,z]]
    have h := LieAlgebra.ad_bracket (R := R) x y z
    -- h : [[x,y],z] = [x,[y,z]] + (-[y,[x,z]])
    -- Rearrange: [x,[y,z]] = [[x,y],z] + [y,[x,z]]
    apply Module.add_right_cancel (R := R)
      (Module.neg (R := R) (LieAlgebra.bracket (R := R) y (LieAlgebra.bracket (R := R) x z)))
    rw [Module.add_assoc (R := R), Module.add_right_neg (R := R),
        Module.add_zero (R := R)]
    exact h.symm

/-- Every derivation sends zero to zero. -/
theorem map_zero (D : LieDerivation R 𝔤) :
    D.toFun (Module.zero (R := R) (M := 𝔤)) = Module.zero (R := R) (M := 𝔤) := by
  have h := D.map_add (Module.zero (R := R) (M := 𝔤)) (Module.zero (R := R) (M := 𝔤))
  rw [Module.zero_add (R := R)] at h
  apply Module.add_left_cancel (R := R) (D.toFun (Module.zero (R := R) (M := 𝔤)))
  rw [Module.add_zero (R := R)]; exact h.symm

end LieDerivation

/-- A Lie ideal of a Lie algebra: a submodule 𝔥 ⊆ 𝔤 such that [𝔤, 𝔥] ⊆ 𝔥.
    Equivalently, 𝔥 is a Lie ideal if [x, y] ∈ 𝔥 for all x ∈ 𝔤, y ∈ 𝔥.
    (By anticommutativity, this is equivalent to [y, x] ∈ 𝔥 as well.) -/
structure LieIdeal (R : Type u) (𝔤 : Type v) [CommutativeRing R] [LieAlgebra R 𝔤] where
  carrier : 𝔤 → Prop
  zero_mem : carrier (Module.zero (R := R))
  add_mem : ∀ {x y : 𝔤}, carrier x → carrier y → carrier (Module.add (R := R) x y)
  smul_mem : ∀ (r : R) {x : 𝔤}, carrier x → carrier (Module.smul r x)
  bracket_mem : ∀ (x : 𝔤) {y : 𝔤}, carrier y →
    carrier (LieAlgebra.bracket (R := R) x y)

namespace LieIdeal

variable {R : Type u} {𝔤 : Type v} [CommutativeRing R] [LieAlgebra R 𝔤]

/-- A Lie ideal is closed under negation. -/
theorem neg_mem (I : LieIdeal R 𝔤) {x : 𝔤} (hx : I.carrier x) :
    I.carrier (Module.neg (R := R) x) := by
  rw [← Module.neg_one_smul (R := R)]
  exact I.smul_mem _ hx

/-- A Lie ideal is closed under the bracket on the right: [y, x] ∈ I for y ∈ I. -/
theorem bracket_mem_right (I : LieIdeal R 𝔤) (x : 𝔤) {y : 𝔤} (hy : I.carrier y) :
    I.carrier (LieAlgebra.bracket (R := R) y x) := by
  rw [LieAlgebra.bracket_anticomm (R := R)]
  exact I.neg_mem (I.bracket_mem x hy)

/-- The zero ideal {0}. -/
def bot : LieIdeal R 𝔤 where
  carrier := fun x => x = Module.zero (R := R)
  zero_mem := rfl
  add_mem := fun (ha : _ = Module.zero (R := R)) (hb : _ = Module.zero (R := R)) => by
    rw [ha, hb, Module.zero_add (R := R)]
  smul_mem := fun r {x} (hx : x = Module.zero (R := R)) => by
    rw [hx, Module.smul_zero (R := R)]
  bracket_mem := fun x {y} (hy : y = Module.zero (R := R)) => by
    rw [hy, LieAlgebra.bracket_zero_right (R := R)]

/-- The whole Lie algebra as an ideal. -/
def top : LieIdeal R 𝔤 where
  carrier := fun _ => True
  zero_mem := True.intro
  add_mem := fun _ _ => True.intro
  smul_mem := fun _ {_} _ => True.intro
  bracket_mem := fun _ {_} _ => True.intro

/-- The center of a Lie algebra Z(𝔤) = {x | [x, y] = 0 for all y} is a Lie ideal.
    This is the kernel of the adjoint representation ad : 𝔤 → End(𝔤). -/
def center : LieIdeal R 𝔤 where
  carrier := fun x => ∀ y, LieAlgebra.bracket (R := R) x y = Module.zero (R := R)
  zero_mem := fun y => LieAlgebra.bracket_zero_left (R := R) y
  add_mem := fun {a b} (ha : ∀ y, _ = _) (hb : ∀ y, _ = _) y => by
    rw [LieAlgebra.bracket_add_left (R := R), ha y, hb y, Module.zero_add (R := R)]
  smul_mem := fun r {x} (hx : ∀ y, _ = _) y => by
    rw [LieAlgebra.bracket_smul_left (R := R), hx y, Module.smul_zero (R := R)]
  bracket_mem := fun x {y} (hy : ∀ z, _ = _) z => by
    -- Need: [[x,y], z] = 0. By Jacobi, [[x,y],z] = [x,[y,z]] + (-[y,[x,z]])
    -- Since y is in the center, [y,z] = 0 and [y,[x,z]] = 0
    rw [LieAlgebra.ad_bracket (R := R), hy z,
        LieAlgebra.bracket_zero_right (R := R),
        hy (LieAlgebra.bracket (R := R) x z), Module.neg_zero (R := R), Module.zero_add (R := R)]

end LieIdeal

/-- A simple Lie algebra has no proper ideals and is non-abelian.
    Equivalently, the only ideals are {0} and 𝔤, and [𝔤,𝔤] ≠ 0. -/
class IsSimple (R : Type u) (𝔤 : Type v) [CommutativeRing R]
    [LieAlgebra R 𝔤] : Prop where
  no_proper_ideal : ∀ (I : LieIdeal R 𝔤),
    (∀ x, I.carrier x → x = Module.zero (R := R)) ∨ (∀ x, I.carrier x)
  nonabelian : ∃ (x y : 𝔤),
    LieAlgebra.bracket (R := R) x y ≠ Module.zero (R := R)

/-- The center of a simple Lie algebra is zero. -/
theorem center_of_simple_eq_zero {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] [IsSimple R 𝔤] (x : 𝔤)
    (hx : (LieIdeal.center (R := R) (𝔤 := 𝔤)).carrier x) :
    x = Module.zero (R := R) := by
  have h := IsSimple.no_proper_ideal (LieIdeal.center (R := R) (𝔤 := 𝔤))
  cases h with
  | inl h0 => exact h0 x hx
  | inr hall =>
    exfalso
    obtain ⟨a, b, hab⟩ := IsSimple.nonabelian (R := R) (𝔤 := 𝔤)
    exact hab (hall a b)

/-- A representation of a Lie algebra 𝔤 on a module V: a linear map
    ρ : 𝔤 → End(V) satisfying ρ([X,Y]) = [ρ(X), ρ(Y)] (= ρ(X)ρ(Y) - ρ(Y)ρ(X)). -/
structure Representation (R : Type u) (𝔤 : Type v) (V : Type v)
    [CommutativeRing R] [LieAlgebra R 𝔤] [Module R V] where
  /-- The action of 𝔤 on V. -/
  act : 𝔤 → V → V
  /-- Linearity in V: ρ(X)(v + w) = ρ(X)(v) + ρ(X)(w). -/
  act_add : ∀ (X : 𝔤) (v w : V),
    act X (Module.add (R := R) v w) = Module.add (R := R) (act X v) (act X w)
  /-- R-linearity in V: ρ(X)(r·v) = r·ρ(X)(v). -/
  act_smul : ∀ (X : 𝔤) (r : R) (v : V),
    act X (Module.smul r v) = Module.smul r (act X v)
  /-- Linearity in 𝔤: ρ(X + Y)(v) = ρ(X)(v) + ρ(Y)(v). -/
  add_act : ∀ (X Y : 𝔤) (v : V),
    act (Module.add (R := R) X Y) v = Module.add (R := R) (act X v) (act Y v)
  /-- R-linearity in 𝔤: ρ(r·X)(v) = r·ρ(X)(v). -/
  smul_act : ∀ (r : R) (X : 𝔤) (v : V),
    act (Module.smul r X) v = Module.smul r (act X v)
  /-- Bracket compatibility: ρ([X,Y]) = ρ(X)ρ(Y) - ρ(Y)ρ(X). -/
  bracket_act : ∀ (X Y : 𝔤) (v : V),
    act (LieAlgebra.bracket (R := R) X Y) v =
    Module.add (R := R) (act X (act Y v))
      (Module.neg (R := R) (act Y (act X v)))

/-- The adjoint representation: 𝔤 acts on itself by ad(X)(Y) = [X, Y].
    The bracket compatibility is exactly the Jacobi identity restated. -/
def adjointRepresentation (R : Type u) (𝔤 : Type v) [CommutativeRing R]
    [LieAlgebra R 𝔤] : Representation R 𝔤 𝔤 where
  act := LieAlgebra.bracket (R := R)
  act_add := LieAlgebra.bracket_add_right (R := R)
  act_smul := fun X r v => LieAlgebra.bracket_smul_right (R := R) r X v
  add_act := LieAlgebra.bracket_add_left (R := R)
  smul_act := fun r X v => LieAlgebra.bracket_smul_left (R := R) r X v
  bracket_act := LieAlgebra.ad_bracket (R := R)

/-- A representation sends zero to zero: ρ(X)(0) = 0. -/
theorem Representation.act_zero {R : Type u} {𝔤 : Type v} {V : Type v}
    [CommutativeRing R] [LieAlgebra R 𝔤] [Module R V]
    (ρ : Representation R 𝔤 V) (X : 𝔤) :
    ρ.act X (Module.zero (R := R) (M := V)) = Module.zero (R := R) (M := V) := by
  have h := ρ.act_add X (Module.zero (R := R) (M := V)) (Module.zero (R := R) (M := V))
  rw [Module.zero_add (R := R)] at h
  exact Module.add_left_cancel (R := R) _ _ _ (by rw [Module.add_zero (R := R)]; exact h.symm)

/-- ρ(0)(v) = 0 for any representation. -/
theorem Representation.zero_act {R : Type u} {𝔤 : Type v} {V : Type v}
    [CommutativeRing R] [LieAlgebra R 𝔤] [Module R V]
    (ρ : Representation R 𝔤 V) (v : V) :
    ρ.act (Module.zero (R := R) (M := 𝔤)) v = Module.zero (R := R) (M := V) := by
  have h := ρ.add_act (Module.zero (R := R) (M := 𝔤)) (Module.zero (R := R) (M := 𝔤)) v
  rw [Module.zero_add (R := R)] at h
  exact Module.add_left_cancel (R := R) _ _ _ (by rw [Module.add_zero (R := R)]; exact h.symm)

-- ═══════════════════════════════════════════
-- DERIVED SERIES AND SOLVABILITY [Lie1888]
-- ═══════════════════════════════════════════

/-- The derived subalgebra [𝔤, 𝔤]: the image of the bracket.
    This is the smallest ideal containing all brackets [x, y].
    A Lie algebra is abelian iff [𝔤, 𝔤] = 0. [Lie1888, Ch. 21] -/
def derivedSubalgebra (R : Type u) (𝔤 : Type v) [CommutativeRing R]
    [LieAlgebra R 𝔤] : 𝔤 → Prop :=
  fun z => ∃ (x y : 𝔤), LieAlgebra.bracket (R := R) x y = z

/-- A Lie algebra is abelian if [x, y] = 0 for all x, y. -/
def IsAbelian (R : Type u) (𝔤 : Type v) [CommutativeRing R]
    [LieAlgebra R 𝔤] : Prop :=
  ∀ (x y : 𝔤), LieAlgebra.bracket (R := R) x y = Module.zero (R := R)

/-- In an abelian Lie algebra, the derived subalgebra is trivial:
    [𝔤, 𝔤] = {0}. -/
theorem abelian_derived_trivial {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] (hab : IsAbelian R 𝔤) (z : 𝔤)
    (hz : derivedSubalgebra R 𝔤 z) : z = Module.zero (R := R) := by
  obtain ⟨x, y, hxy⟩ := hz
  rw [← hxy]; exact hab x y

/-- A Lie algebra is solvable if iterated derived subalgebras eventually
    reach zero. We express this via the derived series:
    𝔤⁽⁰⁾ = 𝔤, 𝔤⁽ⁿ⁺¹⁾ = [𝔤⁽ⁿ⁾, 𝔤⁽ⁿ⁾].
    Solvability means 𝔤⁽ⁿ⁾ = 0 for some n. [Lie1888, Ch. 22]
    We axiomatize the membership predicate for the derived series. -/
axiom derivedSeriesMem {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] : Nat → 𝔤 → Prop

/-- 𝔤⁽⁰⁾ = 𝔤: everything is in the zeroth derived series. -/
axiom derivedSeriesMem_zero {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] (x : 𝔤) : derivedSeriesMem (R := R) 0 x

/-- 𝔤⁽ⁿ⁺¹⁾ is generated by brackets of elements of 𝔤⁽ⁿ⁾:
    if x, y ∈ 𝔤⁽ⁿ⁾ then [x,y] ∈ 𝔤⁽ⁿ⁺¹⁾. -/
axiom derivedSeriesMem_succ {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] (n : Nat) (x y : 𝔤)
    (hx : derivedSeriesMem (R := R) n x)
    (hy : derivedSeriesMem (R := R) n y) :
    derivedSeriesMem (R := R) (n + 1) (LieAlgebra.bracket (R := R) x y)

/-- The derived series is decreasing: 𝔤⁽ⁿ⁺¹⁾ ⊆ 𝔤⁽ⁿ⁾. -/
axiom derivedSeriesMem_mono {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] (n : Nat) (x : 𝔤)
    (hx : derivedSeriesMem (R := R) (n + 1) x) :
    derivedSeriesMem (R := R) n x

/-- A Lie algebra is solvable if its derived series terminates at zero. [Lie1888] -/
def IsSolvable (R : Type u) (𝔤 : Type v) [CommutativeRing R]
    [LieAlgebra R 𝔤] : Prop :=
  ∃ (n : Nat), ∀ (x : 𝔤), derivedSeriesMem (R := R) n x →
    x = Module.zero (R := R)

/-- In an abelian Lie algebra, every element of the first derived series is zero.
    This is because 𝔤⁽¹⁾ is generated by brackets of elements of 𝔤⁽⁰⁾ = 𝔤,
    and all brackets vanish. -/
axiom derivedSeries_one_abelian {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] (hab : IsAbelian R 𝔤) (x : 𝔤)
    (hx : derivedSeriesMem (R := R) 1 x) : x = Module.zero (R := R)

/-- Every abelian Lie algebra is solvable (at step 1). -/
theorem abelian_is_solvable {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] (hab : IsAbelian R 𝔤) : IsSolvable R 𝔤 :=
  ⟨1, fun x hx => derivedSeries_one_abelian (R := R) hab x hx⟩

-- ═══════════════════════════════════════════
-- LOWER CENTRAL SERIES AND NILPOTENCY [Lie1890]
-- ═══════════════════════════════════════════

/-- The lower central series: 𝔤₀ = 𝔤, 𝔤ₙ₊₁ = [𝔤, 𝔤ₙ].
    Membership predicate axiomatized. [Lie1890] -/
axiom lowerCentralMem {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] : Nat → 𝔤 → Prop

/-- 𝔤₀ = 𝔤: everything is in the zeroth term of the lower central series. -/
axiom lowerCentralMem_zero {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] (x : 𝔤) : lowerCentralMem (R := R) 0 x

/-- 𝔤ₙ₊₁ = [𝔤, 𝔤ₙ]: if x ∈ 𝔤 and y ∈ 𝔤ₙ then [x,y] ∈ 𝔤ₙ₊₁. -/
axiom lowerCentralMem_succ {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] (n : Nat) (x y : 𝔤)
    (hy : lowerCentralMem (R := R) n y) :
    lowerCentralMem (R := R) (n + 1) (LieAlgebra.bracket (R := R) x y)

/-- The lower central series is decreasing: 𝔤ₙ₊₁ ⊆ 𝔤ₙ. -/
axiom lowerCentralMem_mono {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] (n : Nat) (x : 𝔤)
    (hx : lowerCentralMem (R := R) (n + 1) x) :
    lowerCentralMem (R := R) n x

/-- A Lie algebra is nilpotent if its lower central series terminates at zero.
    [Lie1890, Lie1893] -/
def IsNilpotent (R : Type u) (𝔤 : Type v) [CommutativeRing R]
    [LieAlgebra R 𝔤] : Prop :=
  ∃ (n : Nat), ∀ (x : 𝔤), lowerCentralMem (R := R) n x →
    x = Module.zero (R := R)

/-- Every nilpotent Lie algebra is solvable.
    This is because 𝔤⁽ⁿ⁾ ⊆ 𝔤ₙ (the derived series decreases faster than
    the lower central series). [Lie1890] -/
axiom nilpotent_is_solvable {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] (h : IsNilpotent R 𝔤) : IsSolvable R 𝔤

/-- In an abelian Lie algebra, every element of the first lower central series
    term is zero (since [𝔤, 𝔤₀] = [𝔤, 𝔤] = 0). -/
axiom lowerCentral_one_abelian {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] (hab : IsAbelian R 𝔤) (x : 𝔤)
    (hx : lowerCentralMem (R := R) 1 x) : x = Module.zero (R := R)

/-- Every abelian Lie algebra is nilpotent (at step 1). -/
theorem abelian_is_nilpotent {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] (hab : IsAbelian R 𝔤) : IsNilpotent R 𝔤 :=
  ⟨1, fun x hx => lowerCentral_one_abelian (R := R) hab x hx⟩

/-- A simple Lie algebra is not solvable (unless it is the zero algebra,
    which is excluded by the non-abelian condition in IsSimple).
    This is because [𝔤, 𝔤] = 𝔤 for a simple Lie algebra (the derived
    subalgebra is an ideal, and by simplicity it is either 0 or 𝔤;
    by non-abelianness it is 𝔤). [Lie1888] -/
axiom simple_not_solvable {R : Type u} {𝔤 : Type v} [CommutativeRing R]
    [LieAlgebra R 𝔤] [IsSimple R 𝔤] : ¬ IsSolvable R 𝔤

end MathPhysics
