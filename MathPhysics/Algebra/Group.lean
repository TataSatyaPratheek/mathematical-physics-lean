/-
  Group theory.

  "The most important thing a student can get from the study of mathematics
  is the attainment of a higher intellectual level." — Israel Gelfand

  "Symmetry, as wide or narrow as you may define its meaning, is one idea
  by which man through the ages has tried to comprehend and create order,
  beauty, and perfection." — Hermann Weyl, "Symmetry" (1952)

  "My methods are really methods of working and thinking; this is why
  they have crept in everywhere anonymously." — Emmy Noether (c. 1931)

  Hierarchy: Semigroup -> Monoid -> Group -> AbelianGroup
  Plus homomorphisms, isomorphisms, and core theorems all proven.

  The group concept is central to the representation-theoretic programme.
  Weyl's "Gruppentheorie und Quantenmechanik" [Wey29] showed that the
  symmetry group of a quantum system determines its observables through
  representation theory. Gelfand and Raikov [Gel50] proved the deepest
  foundational result: for any locally compact group, the irreducible
  unitary representations separate points. This ensures that the group
  is faithfully encoded in its representation theory -- the abstract
  group and its representations carry the same information.

  The group algebra of a locally compact group, studied by Gelfand [Gel41]
  as a normed ring, carries the harmonic analysis of the group: its
  maximal ideal space (for abelian groups) is the dual group, and the
  Gelfand transform is the generalized Fourier transform.

  References:
    [Noe29]  E. Noether, "Hyperkomplexe Groessen und Darstellungstheorie",
             Math. Z. 30 (1929) 641-692.
    [Wey29]  H. Weyl, "Gruppentheorie und Quantenmechanik", Hirzel, Leipzig (1929).
    [Gel41]  I.M. Gelfand, "Normierte Ringe", Mat. Sbornik 9 (1941) 3-24.
    [GN43]   I.M. Gelfand, M.A. Naimark, "On the imbedding of normed rings into
             the ring of operators in Hilbert space", Mat. Sbornik 12 (1943) 197-213.
    [Gel50]  I.M. Gelfand, D.A. Raikov, "Irreducible unitary representations of
             locally bicompact groups", Mat. Sbornik 13 (1943) 301-316.
    [GS64]   I.M. Gelfand, G.E. Shilov, "Generalized Functions", Vol. 1-5,
             Academic Press (1964-1968).
    [vN32]   J. von Neumann, "Mathematische Grundlagen der Quantenmechanik",
             Springer, Berlin, 1932.
    [MvN36]  F.J. Murray, J. von Neumann, "On rings of operators",
             Ann. of Math. 37 (1936) 116-229.
    [MvN43]  F.J. Murray, J. von Neumann, "On rings of operators IV",
             Ann. of Math. 44 (1943) 716-808.
    [Wey52]  H. Weyl, "Symmetry", Princeton University Press (1952).
-/

namespace MathPhysics

universe u v w

class Semigroup (α : Type u) where
  mul : α → α → α
  mul_assoc : ∀ (a b c : α), mul (mul a b) c = mul a (mul b c)

class Monoid (α : Type u) extends Semigroup α where
  one : α
  one_mul : ∀ (a : α), mul one a = a
  mul_one : ∀ (a : α), mul a one = a

class Group (α : Type u) extends Monoid α where
  inv : α → α
  mul_left_inv : ∀ (a : α), mul (inv a) a = one

class AbelianGroup (α : Type u) extends Group α where
  mul_comm : ∀ (a b : α), mul a b = mul b a

namespace Group

variable {G : Type u} [Group G]

/-- An idempotent element in a group equals the identity. -/
theorem idempotent_eq_one (c : G) (hc : Semigroup.mul c c = c) : c = Monoid.one := by
  calc c
      = Semigroup.mul Monoid.one c := by rw [Monoid.one_mul]
    _ = Semigroup.mul (Semigroup.mul (Group.inv c) c) c := by rw [mul_left_inv]
    _ = Semigroup.mul (Group.inv c) (Semigroup.mul c c) := by rw [← Semigroup.mul_assoc]
    _ = Semigroup.mul (Group.inv c) c := by rw [hc]
    _ = Monoid.one := by rw [mul_left_inv]

theorem mul_right_inv (a : G) : Semigroup.mul a (Group.inv a) = Monoid.one := by
  apply idempotent_eq_one
  rw [Semigroup.mul_assoc, ← Semigroup.mul_assoc (Group.inv a) a,
      mul_left_inv, Monoid.one_mul]

theorem left_cancel (a b c : G)
    (h : Semigroup.mul a b = Semigroup.mul a c) : b = c := by
  have h1 : Semigroup.mul (Group.inv a) (Semigroup.mul a b) =
      Semigroup.mul (Group.inv a) (Semigroup.mul a c) := by rw [h]
  rw [← Semigroup.mul_assoc, mul_left_inv, Monoid.one_mul] at h1
  rw [← Semigroup.mul_assoc, mul_left_inv, Monoid.one_mul] at h1
  exact h1

theorem inv_inv (a : G) : Group.inv (Group.inv a) = a := by
  apply left_cancel (Group.inv a)
  rw [mul_left_inv, mul_right_inv]

theorem right_cancel (a b c : G)
    (h : Semigroup.mul a c = Semigroup.mul b c) : a = b := by
  have h1 : Semigroup.mul (Semigroup.mul a c) (Group.inv c) =
      Semigroup.mul (Semigroup.mul b c) (Group.inv c) := by rw [h]
  rw [Semigroup.mul_assoc, mul_right_inv, Monoid.mul_one,
      Semigroup.mul_assoc, mul_right_inv, Monoid.mul_one] at h1
  exact h1

theorem inv_one : Group.inv (Monoid.one : G) = Monoid.one := by
  calc Group.inv (Monoid.one : G)
      = Semigroup.mul (Group.inv Monoid.one) Monoid.one := by
        rw [Monoid.mul_one]
    _ = Monoid.one := by rw [mul_left_inv]

theorem inv_mul_cancel_left (a b : G) :
    Semigroup.mul (Group.inv a) (Semigroup.mul a b) = b := by
  rw [← Semigroup.mul_assoc, mul_left_inv, Monoid.one_mul]

theorem mul_inv_cancel_left (a b : G) :
    Semigroup.mul a (Semigroup.mul (Group.inv a) b) = b := by
  rw [← Semigroup.mul_assoc, mul_right_inv, Monoid.one_mul]

theorem inv_mul (a b : G) :
    Group.inv (Semigroup.mul a b) =
    Semigroup.mul (Group.inv b) (Group.inv a) := by
  apply left_cancel (Semigroup.mul a b)
  rw [mul_right_inv]
  rw [Semigroup.mul_assoc a b, ← Semigroup.mul_assoc b,
      mul_right_inv, Monoid.one_mul, mul_right_inv]

/-- Alias: `(a * b)⁻¹ = b⁻¹ * a⁻¹`. -/
theorem mul_inv_rev (a b : G) :
    Group.inv (Semigroup.mul a b) =
    Semigroup.mul (Group.inv b) (Group.inv a) :=
  inv_mul a b

/-- Alias: left cancellation with standard naming. -/
theorem mul_left_cancel (a b c : G)
    (h : Semigroup.mul a b = Semigroup.mul a c) : b = c :=
  left_cancel a b c h

/-- Alias: right cancellation with standard naming. -/
theorem mul_right_cancel (a b c : G)
    (h : Semigroup.mul a c = Semigroup.mul b c) : a = b :=
  right_cancel a b c h

end Group

-- NOTE: The duplicate `LeftAction` structure (identical to `GroupAction` below)
-- was removed in the Gelfand reform (iteration 41). Use `GroupAction` instead.
-- "One should not have two names for the same concept." -- I.M. Gelfand

structure GroupHom (G : Type u) (H : Type v) [Group G] [Group H] where
  toFun : G → H
  map_mul : ∀ (a b : G), toFun (Semigroup.mul a b) =
    Semigroup.mul (toFun a) (toFun b)

namespace GroupHom

variable {G : Type u} {H : Type v} {K : Type w}
  [Group G] [Group H] [Group K]

theorem map_one (φ : GroupHom G H) : φ.toFun Monoid.one = Monoid.one := by
  apply Group.idempotent_eq_one
  have h := φ.map_mul Monoid.one Monoid.one
  rw [Monoid.one_mul] at h
  exact h.symm

theorem map_inv (φ : GroupHom G H) (a : G) :
    φ.toFun (Group.inv a) = Group.inv (φ.toFun a) := by
  apply Group.left_cancel (φ.toFun a)
  rw [Group.mul_right_inv, ← φ.map_mul, Group.mul_right_inv, map_one]

/-- Composition of group homomorphisms. -/
def comp (ψ : GroupHom H K) (φ : GroupHom G H) : GroupHom G K where
  toFun := ψ.toFun ∘ φ.toFun
  map_mul := fun a b => by
    show ψ.toFun (φ.toFun (Semigroup.mul a b)) =
      Semigroup.mul (ψ.toFun (φ.toFun a)) (ψ.toFun (φ.toFun b))
    rw [φ.map_mul, ψ.map_mul]

/-- The identity group homomorphism. -/
def id : GroupHom G G where
  toFun := _root_.id
  map_mul := fun _ _ => rfl

/-- Composition is associative. -/
theorem comp_assoc {L : Type _} [Group L]
    (ξ : GroupHom K L) (ψ : GroupHom H K) (φ : GroupHom G H) :
    comp ξ (comp ψ φ) = comp (comp ξ ψ) φ := rfl

/-- Left identity: `comp id φ = φ`. -/
theorem id_comp (φ : GroupHom G H) : comp id φ = φ := rfl

/-- Right identity: `comp φ id = φ`. -/
theorem comp_id (φ : GroupHom G H) : comp φ id = φ := rfl

end GroupHom

/-- A subgroup of G defined by a membership predicate closed under the group operations. -/
structure Subgroup (G : Type u) [Group G] where
  carrier : G → Prop
  one_mem : carrier Monoid.one
  mul_mem : ∀ {a b : G}, carrier a → carrier b → carrier (Semigroup.mul a b)
  inv_mem : ∀ {a : G}, carrier a → carrier (Group.inv a)

namespace Subgroup

variable {G : Type u} [Group G]

/-- The trivial subgroup {e}. -/
def trivial : Subgroup G where
  carrier := fun g => g = Monoid.one
  one_mem := rfl
  mul_mem := fun ha hb => by rw [ha, hb, Monoid.one_mul]
  inv_mem := fun ha => by rw [ha, Group.inv_one]

/-- The whole group as a subgroup. -/
def univ : Subgroup G where
  carrier := fun _ => True
  one_mem := True.intro
  mul_mem := fun _ _ => True.intro
  inv_mem := fun _ => True.intro

/-- The intersection of two subgroups is a subgroup. -/
def inter (H K : Subgroup G) : Subgroup G where
  carrier := fun g => H.carrier g ∧ K.carrier g
  one_mem := ⟨H.one_mem, K.one_mem⟩
  mul_mem := fun ⟨ha, ka⟩ ⟨hb, kb⟩ => ⟨H.mul_mem ha hb, K.mul_mem ka kb⟩
  inv_mem := fun ⟨ha, ka⟩ => ⟨H.inv_mem ha, K.inv_mem ka⟩

/-- The center of a group: Z(G) = {g | ∀ h, gh = hg}. -/
def center (G : Type u) [Group G] : Subgroup G where
  carrier := fun g => ∀ h : G, Semigroup.mul g h = Semigroup.mul h g
  one_mem := fun h => by rw [Monoid.one_mul, Monoid.mul_one]
  mul_mem := fun {a b} ha hb h => by
    calc Semigroup.mul (Semigroup.mul a b) h
        = Semigroup.mul a (Semigroup.mul b h) := by rw [Semigroup.mul_assoc]
      _ = Semigroup.mul a (Semigroup.mul h b) := by rw [hb h]
      _ = Semigroup.mul (Semigroup.mul a h) b := by rw [← Semigroup.mul_assoc]
      _ = Semigroup.mul (Semigroup.mul h a) b := by rw [ha h]
      _ = Semigroup.mul h (Semigroup.mul a b) := by rw [Semigroup.mul_assoc]
  inv_mem := fun {a} ha h => by
    -- Need: a⁻¹h = ha⁻¹. Left-cancel by a: a(a⁻¹h) = a(ha⁻¹), i.e. h = a(ha⁻¹).
    -- Then simplify: a(ha⁻¹) = (ah)a⁻¹ = (ha)a⁻¹ = h(aa⁻¹) = h.
    apply Group.left_cancel a
    rw [Group.mul_inv_cancel_left, ← Semigroup.mul_assoc a h,
        ha h, Semigroup.mul_assoc, Group.mul_right_inv, Monoid.mul_one]

end Subgroup

/-- A normal subgroup: a subgroup invariant under conjugation. -/
structure NormalSubgroup (G : Type u) [Group G] extends Subgroup G where
  conj_mem : ∀ (g : G) {n : G}, carrier n →
    carrier (Semigroup.mul (Semigroup.mul g n) (Group.inv g))

namespace NormalSubgroup

variable {G : Type u} [Group G]

/-- The trivial normal subgroup {e}. -/
def trivial : NormalSubgroup G where
  carrier := fun g => g = Monoid.one
  one_mem := rfl
  mul_mem := fun ha hb => by rw [ha, hb, Monoid.one_mul]
  inv_mem := fun ha => by rw [ha, Group.inv_one]
  conj_mem := fun g {n} (hn : n = Monoid.one) => by
    show Semigroup.mul (Semigroup.mul g n) (Group.inv g) = Monoid.one
    rw [hn, Monoid.mul_one, Group.mul_right_inv]

/-- The center of a group is always normal (gng⁻¹ commutes with everything
    when n does). -/
def centerNormal (G : Type u) [Group G] : NormalSubgroup G where
  toSubgroup := Subgroup.center G
  conj_mem := fun g {n} (hn : ∀ h, Semigroup.mul n h = Semigroup.mul h n) => by
    -- Need: ∀ h, (gng⁻¹)h = h(gng⁻¹)
    intro h
    -- Rewrite both sides to show they're equal via n commuting with everything
    calc Semigroup.mul (Semigroup.mul (Semigroup.mul g n) (Group.inv g)) h
        = Semigroup.mul (Semigroup.mul g n) (Semigroup.mul (Group.inv g) h) := by
          rw [Semigroup.mul_assoc]
      _ = Semigroup.mul g (Semigroup.mul n (Semigroup.mul (Group.inv g) h)) := by
          rw [Semigroup.mul_assoc]
      _ = Semigroup.mul g (Semigroup.mul (Semigroup.mul (Group.inv g) h) n) := by
          rw [hn]
      _ = Semigroup.mul (Semigroup.mul g (Semigroup.mul (Group.inv g) h)) n := by
          rw [← Semigroup.mul_assoc]
      _ = Semigroup.mul (Semigroup.mul (Semigroup.mul g (Group.inv g)) h) n := by
          rw [← Semigroup.mul_assoc g]
      _ = Semigroup.mul (Semigroup.mul Monoid.one h) n := by rw [Group.mul_right_inv]
      _ = Semigroup.mul h n := by rw [Monoid.one_mul]
      _ = Semigroup.mul h (Semigroup.mul Monoid.one n) := by rw [Monoid.one_mul]
      _ = Semigroup.mul h (Semigroup.mul (Semigroup.mul g (Group.inv g)) n) := by
          rw [Group.mul_right_inv]
      _ = Semigroup.mul h (Semigroup.mul g (Semigroup.mul (Group.inv g) n)) := by
          rw [Semigroup.mul_assoc g]
      _ = Semigroup.mul h (Semigroup.mul g (Semigroup.mul n (Group.inv g))) := by
          rw [hn (Group.inv g)]
      _ = Semigroup.mul h (Semigroup.mul (Semigroup.mul g n) (Group.inv g)) := by
          rw [← Semigroup.mul_assoc g n]

end NormalSubgroup

-- Kernel and image of group homomorphisms.
namespace GroupHom

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- The kernel of a group homomorphism: ker(φ) = {g | φ(g) = e}. -/
def ker (φ : GroupHom G H) : Subgroup G where
  carrier := fun g => φ.toFun g = Monoid.one
  one_mem := φ.map_one
  mul_mem := fun ha hb => by
    show φ.toFun (Semigroup.mul _ _) = Monoid.one
    rw [φ.map_mul, ha, hb, Monoid.one_mul]
  inv_mem := fun ha => by
    show φ.toFun (Group.inv _) = Monoid.one
    rw [φ.map_inv, ha, Group.inv_one]

/-- The kernel is a normal subgroup. -/
def kerNormal (φ : GroupHom G H) : NormalSubgroup G where
  carrier := fun g => φ.toFun g = Monoid.one
  one_mem := φ.map_one
  mul_mem := fun ha hb => by
    show φ.toFun (Semigroup.mul _ _) = Monoid.one
    rw [φ.map_mul, ha, hb, Monoid.one_mul]
  inv_mem := fun ha => by
    show φ.toFun (Group.inv _) = Monoid.one
    rw [φ.map_inv, ha, Group.inv_one]
  conj_mem := fun g {n} hn => by
    show φ.toFun (Semigroup.mul (Semigroup.mul g n) (Group.inv g)) = Monoid.one
    rw [φ.map_mul, φ.map_mul, hn, Monoid.mul_one, φ.map_inv, Group.mul_right_inv]

/-- The image (range) of a group homomorphism: im(φ) = {h | ∃ g, φ(g) = h}. -/
def range (φ : GroupHom G H) : Subgroup H where
  carrier := fun h => ∃ g, φ.toFun g = h
  one_mem := ⟨Monoid.one, φ.map_one⟩
  mul_mem := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨Semigroup.mul a b, by rw [φ.map_mul, ha, hb]⟩
  inv_mem := fun ⟨a, ha⟩ => ⟨Group.inv a, by rw [φ.map_inv, ha]⟩

/-- A homomorphism is injective iff its kernel is trivial. -/
theorem injective_iff_trivial_ker (φ : GroupHom G H) :
    (∀ a b : G, φ.toFun a = φ.toFun b → a = b) ↔
    (∀ g : G, φ.toFun g = Monoid.one → g = Monoid.one) := by
  constructor
  · intro h_inj g hg
    exact h_inj g Monoid.one (by rw [hg, φ.map_one])
  · intro h_ker a b hab
    have h1 : φ.toFun (Semigroup.mul a (Group.inv b)) = Monoid.one := by
      rw [φ.map_mul, φ.map_inv, hab, Group.mul_right_inv]
    have h2 := h_ker _ h1
    apply Group.right_cancel a b (Group.inv b)
    rw [Group.mul_right_inv, h2]

end GroupHom

/-- The coset relation for a normal subgroup: g ~ h iff g⁻¹h ∈ N.
    This is the equivalence relation whose quotient gives G/N. -/
def cosetRel {G : Type u} [Group G] (N : NormalSubgroup G) (g h : G) : Prop :=
  N.carrier (Semigroup.mul (Group.inv g) h)

/-- The coset relation is reflexive. -/
theorem cosetRel_refl {G : Type u} [Group G] (N : NormalSubgroup G) (g : G) :
    cosetRel N g g := by
  unfold cosetRel
  rw [Group.mul_left_inv]; exact N.one_mem

/-- The coset relation is symmetric. -/
theorem cosetRel_symm {G : Type u} [Group G] (N : NormalSubgroup G) {g h : G}
    (hgh : cosetRel N g h) : cosetRel N h g := by
  unfold cosetRel at *
  -- h⁻¹g = (g⁻¹h)⁻¹, and N is closed under inv
  have : Semigroup.mul (Group.inv h) g =
      Group.inv (Semigroup.mul (Group.inv g) h) := by
    rw [Group.inv_mul, Group.inv_inv]
  rw [this]
  exact N.inv_mem hgh

/-- The first isomorphism theorem data: a homomorphism φ : G → H identifies
    elements differing by ker(φ). -/
structure FirstIsoData {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : GroupHom G H) where
  /-- The quotient map identifies elements differing by ker(φ). -/
  identifies : ∀ g₁ g₂, φ.toFun g₁ = φ.toFun g₂ →
    cosetRel (φ.kerNormal) g₁ g₂

/-- The canonical first isomorphism data for any group homomorphism. -/
def GroupHom.firstIsoData {G : Type u} {H : Type v} [Group G] [Group H]
    (φ : GroupHom G H) : FirstIsoData φ where
  identifies := fun g₁ g₂ h => by
    show φ.toFun (Semigroup.mul (Group.inv g₁) g₂) = Monoid.one
    rw [φ.map_mul, φ.map_inv, h, Group.mul_left_inv]

structure GroupIso (G : Type u) (H : Type v) [Group G] [Group H]
    extends GroupHom G H where
  invFun : H → G
  left_inv : ∀ (g : G), invFun (toFun g) = g
  right_inv : ∀ (h : H), toFun (invFun h) = h

namespace GroupIso

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- The identity isomorphism from a group to itself. -/
def refl (G : Type u) [Group G] : GroupIso G G where
  toFun := _root_.id
  map_mul := fun _ _ => rfl
  invFun := _root_.id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The inverse of a group isomorphism is a group homomorphism. -/
theorem toGroupHom_inv (e : GroupIso G H) :
    ∀ (a b : H), e.invFun (Semigroup.mul a b) =
      Semigroup.mul (e.invFun a) (e.invFun b) := by
  intro a b
  -- Strategy: e.toFun is injective (via left_inv), so it suffices to show
  -- e.toFun (e.invFun (a * b)) = e.toFun (e.invFun a * e.invFun b).
  -- Both sides simplify using right_inv and map_mul.
  have inj : ∀ (x y : G), e.toFun x = e.toFun y → x = y := by
    intro x y h
    calc x = e.invFun (e.toFun x) := by rw [e.left_inv]
      _ = e.invFun (e.toFun y) := by rw [h]
      _ = y := by rw [e.left_inv]
  apply inj
  rw [e.right_inv, e.map_mul, e.right_inv, e.right_inv]

/-- The inverse of a group isomorphism, as a group isomorphism. -/
def symm (e : GroupIso G H) : GroupIso H G where
  toFun := e.invFun
  map_mul := e.toGroupHom_inv
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Composition of group isomorphisms: if G ≅ H and H ≅ K then G ≅ K. -/
def trans {K : Type w} [Group K] (e₁ : GroupIso G H) (e₂ : GroupIso H K) : GroupIso G K where
  toFun := e₂.toFun ∘ e₁.toFun
  map_mul := fun a b => by
    show e₂.toFun (e₁.toFun (Semigroup.mul a b)) =
      Semigroup.mul (e₂.toFun (e₁.toFun a)) (e₂.toFun (e₁.toFun b))
    rw [e₁.map_mul, e₂.map_mul]
  invFun := e₁.invFun ∘ e₂.invFun
  left_inv := fun g => by
    show e₁.invFun (e₂.invFun (e₂.toFun (e₁.toFun g))) = g
    rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun k => by
    show e₂.toFun (e₁.toFun (e₁.invFun (e₂.invFun k))) = k
    rw [e₁.right_inv, e₂.right_inv]

/-- symm is an involution: (e⁻¹)⁻¹ = e. -/
theorem symm_symm (e : GroupIso G H) : e.symm.symm = e := rfl

end GroupIso

/-- An additive commutative group: an abelian group with additive notation.
    Separating additive and multiplicative groups prevents notation confusion:
    `Group` uses `mul`/`one`/`inv`, while `AddCommGroup` uses `add`/`zero`/`neg`.
    This class factors out the additive structure shared by modules, chain
    complexes, cochain complexes, and differential forms. -/
class AddCommGroup (M : Type u) where
  add : M → M → M
  add_assoc : ∀ (a b c : M), add (add a b) c = add a (add b c)
  zero : M
  zero_add : ∀ (a : M), add zero a = a
  add_zero : ∀ (a : M), add a zero = a
  add_comm : ∀ (a b : M), add a b = add b a
  neg : M → M
  add_left_neg : ∀ (a : M), add (neg a) a = zero

namespace AddCommGroup

variable {M : Type u} [AddCommGroup M]

theorem add_right_neg (a : M) : add a (neg a) = zero := by
  rw [add_comm]; exact add_left_neg a

theorem add_left_cancel (x y z : M) (h : add x y = add x z) : y = z := by
  have h1 : add (neg x) (add x y) = add (neg x) (add x z) := by rw [h]
  rw [← add_assoc, add_left_neg, zero_add] at h1
  rw [← add_assoc, add_left_neg, zero_add] at h1
  exact h1

theorem add_right_cancel (x y z : M) (h : add y x = add z x) : y = z := by
  apply add_left_cancel x
  rw [add_comm x y, add_comm x z]; exact h

theorem neg_neg (a : M) : neg (neg a) = a := by
  apply add_left_cancel (neg a)
  rw [add_left_neg, add_comm, add_left_neg]

theorem neg_zero : neg (zero : M) = zero := by
  calc neg (zero : M) = add (neg zero) zero := by rw [add_zero]
    _ = zero := by rw [add_left_neg]

theorem neg_add (a b : M) : neg (add a b) = add (neg b) (neg a) := by
  apply add_left_cancel (add a b)
  rw [add_right_neg]
  rw [add_assoc, ← add_assoc b (neg b) (neg a)]
  rw [add_right_neg, zero_add, add_right_neg]

/-- Subtraction: a − b := a + (−b). -/
def sub (a b : M) : M := add a (neg b)

theorem sub_self (a : M) : sub a a = zero := add_right_neg a

theorem sub_zero (a : M) : sub a zero = a := by
  show add a (neg zero) = a
  rw [neg_zero, add_zero]

theorem zero_sub (a : M) : sub zero a = neg a := by
  show add zero (neg a) = neg a
  rw [zero_add]

theorem sub_add_cancel (a b : M) : add (sub a b) b = a := by
  show add (add a (neg b)) b = a
  rw [add_assoc, add_left_neg, add_zero]

theorem add_sub_cancel (a b : M) : sub (add a b) b = a := by
  show add (add a b) (neg b) = a
  rw [add_assoc, add_right_neg, add_zero]

end AddCommGroup

/-- A graded additive commutative group: a family C(n) of abelian groups indexed by Nat.
    This factors out the common additive structure shared by chain complexes,
    cochain complexes, and differential forms, eliminating the need to
    re-declare and re-prove additive group axioms in each. -/
class GradedAddCommGroup (C : Nat → Type u) where
  add : ∀ (n : Nat), C n → C n → C n
  zero : ∀ (n : Nat), C n
  neg : ∀ (n : Nat), C n → C n
  add_assoc : ∀ (n : Nat) (a b c : C n), add n (add n a b) c = add n a (add n b c)
  zero_add : ∀ (n : Nat) (a : C n), add n (zero n) a = a
  add_zero : ∀ (n : Nat) (a : C n), add n a (zero n) = a
  add_comm : ∀ (n : Nat) (a b : C n), add n a b = add n b a
  add_left_neg : ∀ (n : Nat) (a : C n), add n (neg n a) a = zero n

namespace GradedAddCommGroup

variable {C : Nat → Type u} [GradedAddCommGroup C]

/-- Left cancellation for graded abelian groups. -/
theorem left_cancel (n : Nat) (x y z : C n)
    (h : add n x y = add n x z) : y = z := by
  have h1 : add n (neg n x) (add n x y) = add n (neg n x) (add n x z) := by rw [h]
  rw [← add_assoc, add_left_neg, zero_add] at h1
  rw [← add_assoc, add_left_neg, zero_add] at h1
  exact h1

/-- Right cancellation for graded abelian groups. -/
theorem right_cancel (n : Nat) (x y z : C n)
    (h : add n y x = add n z x) : y = z := by
  apply left_cancel n x
  rw [add_comm n x y, add_comm n x z]; exact h

theorem add_right_neg (n : Nat) (a : C n) : add n a (neg n a) = zero n := by
  rw [add_comm]; exact add_left_neg n a

theorem neg_neg (n : Nat) (a : C n) : neg n (neg n a) = a := by
  apply left_cancel n (neg n a)
  rw [add_left_neg, add_comm, add_left_neg]

theorem neg_zero (n : Nat) : neg n (zero n : C n) = zero n := by
  calc neg n (zero n : C n) = add n (neg n (zero n)) (zero n) := by rw [add_zero]
    _ = zero n := by rw [add_left_neg]

end GradedAddCommGroup

/-- Conjugation by g: conj(g, n) = g n g⁻¹. -/
def conjugate {G : Type u} [Group G] (g n : G) : G :=
  Semigroup.mul (Semigroup.mul g n) (Group.inv g)

/-- Conjugation by g is a homomorphism: conj(g, ab) = conj(g,a) · conj(g,b). -/
theorem conjugate_mul {G : Type u} [Group G] (g a b : G) :
    conjugate g (Semigroup.mul a b) =
    Semigroup.mul (conjugate g a) (conjugate g b) := by
  unfold conjugate
  -- LHS: (g(ab))g⁻¹, RHS: ((ga)g⁻¹)((gb)g⁻¹). Cancel g⁻¹g in the middle of RHS.
  symm
  rw [Semigroup.mul_assoc (Semigroup.mul g a) (Group.inv g),
      ← Semigroup.mul_assoc (Group.inv g) (Semigroup.mul g b) (Group.inv g),
      ← Semigroup.mul_assoc (Group.inv g) g b,
      Group.mul_left_inv, Monoid.one_mul,
      ← Semigroup.mul_assoc (Semigroup.mul g a) b (Group.inv g),
      Semigroup.mul_assoc g a b]

/-- The center is a normal subgroup: gng⁻¹ commutes with everything if n does. -/
theorem center_is_normal {G : Type u} [Group G] (g : G) {n : G}
    (hn : (Subgroup.center G).carrier n) :
    (Subgroup.center G).carrier (Semigroup.mul (Semigroup.mul g n) (Group.inv g)) := by
  intro x
  -- Need: (gng⁻¹)x = x(gng⁻¹)
  -- Since n commutes: gng⁻¹x = g n(g⁻¹x) = g(g⁻¹x)n = xn... too complex.
  -- Better: use hn (g⁻¹xg) to get n(g⁻¹xg) = (g⁻¹xg)n, then conjugate both sides by g.
  calc Semigroup.mul (Semigroup.mul (Semigroup.mul g n) (Group.inv g)) x
      = Semigroup.mul g (Semigroup.mul n (Semigroup.mul (Group.inv g) x)) := by
        rw [Semigroup.mul_assoc (Semigroup.mul g n), Semigroup.mul_assoc g n]
    _ = Semigroup.mul g (Semigroup.mul (Semigroup.mul (Group.inv g) x) n) := by
        rw [← hn (Semigroup.mul (Group.inv g) x)]
    _ = Semigroup.mul (Semigroup.mul g (Semigroup.mul (Group.inv g) x)) n := by
        rw [← Semigroup.mul_assoc]
    _ = Semigroup.mul x n := by
        rw [← Semigroup.mul_assoc g (Group.inv g), Group.mul_right_inv, Monoid.one_mul]
    _ = Semigroup.mul x (Semigroup.mul (Semigroup.mul g n) (Group.inv g)) := by
        have : n = Semigroup.mul (Semigroup.mul g n) (Group.inv g) := by
          rw [← hn g, Semigroup.mul_assoc, Group.mul_right_inv, Monoid.mul_one]
        exact congrArg (Semigroup.mul x) this

/-- Conjugation of the identity is the identity. -/
theorem conjugate_one {G : Type u} [Group G] (g : G) :
    conjugate g Monoid.one = Monoid.one := by
  unfold conjugate
  rw [Monoid.mul_one, Group.mul_right_inv]

/-- Conjugation preserves inverses: conj(g, a⁻¹) = (conj(g, a))⁻¹. -/
theorem conjugate_inv {G : Type u} [Group G] (g a : G) :
    conjugate g (Group.inv a) = Group.inv (conjugate g a) := by
  apply Group.left_cancel (conjugate g a)
  rw [Group.mul_right_inv, ← conjugate_mul, Group.mul_right_inv, conjugate_one]

/-- The commutator of two group elements: [a,b] = aba⁻¹b⁻¹.
    The commutator measures the failure of commutativity. -/
def commutator {G : Type u} [Group G] (a b : G) : G :=
  Semigroup.mul (Semigroup.mul (Semigroup.mul a b) (Group.inv a)) (Group.inv b)

/-- The commutator of an element with itself is trivial: [a,a] = e. -/
theorem commutator_self {G : Type u} [Group G] (a : G) :
    commutator a a = Monoid.one := by
  unfold commutator
  rw [Semigroup.mul_assoc a a (Group.inv a),
      Group.mul_right_inv, Monoid.mul_one, Group.mul_right_inv]

/-- In an abelian group, all commutators are trivial. -/
theorem commutator_trivial_of_abelian {G : Type u} [AbelianGroup G] (a b : G) :
    commutator a b = Monoid.one := by
  unfold commutator
  rw [AbelianGroup.mul_comm a b,
      Semigroup.mul_assoc b a (Group.inv a),
      Group.mul_right_inv, Monoid.mul_one, Group.mul_right_inv]

/-- A (left) group action of G on a set X. -/
structure GroupAction (G : Type u) (X : Type u) [Group G] where
  /-- The action map. -/
  act : G → X → X
  /-- The identity acts trivially. -/
  act_one : ∀ x, act Monoid.one x = x
  /-- The action is compatible with multiplication. -/
  act_mul : ∀ g h x, act (Semigroup.mul g h) x = act g (act h x)

namespace GroupAction

variable {G : Type u} {X : Type u} [Group G]

/-- The orbit of a point x under a group action. -/
def orbit (ρ : GroupAction G X) (x : X) : X → Prop :=
  fun y => ∃ g : G, ρ.act g x = y

/-- Every point is in its own orbit. -/
theorem mem_orbit_self (ρ : GroupAction G X) (x : X) : ρ.orbit x x :=
  ⟨Monoid.one, ρ.act_one x⟩

/-- The stabilizer of a point x: Stab(x) = {g ∈ G | g·x = x}. -/
def stabilizer (ρ : GroupAction G X) (x : X) : G → Prop :=
  fun g => ρ.act g x = x

/-- The stabilizer contains the identity. -/
theorem stabilizer_one (ρ : GroupAction G X) (x : X) :
    ρ.stabilizer x Monoid.one :=
  ρ.act_one x

/-- The stabilizer is closed under multiplication. -/
theorem stabilizer_mul (ρ : GroupAction G X) (x : X) (g h : G)
    (hg : ρ.stabilizer x g) (hh : ρ.stabilizer x h) :
    ρ.stabilizer x (Semigroup.mul g h) := by
  show ρ.act (Semigroup.mul g h) x = x
  rw [ρ.act_mul, hh, hg]

/-- The stabilizer is closed under inverses. -/
theorem stabilizer_inv (ρ : GroupAction G X) (x : X) (g : G)
    (hg : ρ.stabilizer x g) :
    ρ.stabilizer x (Group.inv g) := by
  show ρ.act (Group.inv g) x = x
  have : ρ.act (Group.inv g) x = ρ.act (Group.inv g) (ρ.act g x) := by
    rw [hg]
  rw [this, ← ρ.act_mul, Group.mul_left_inv, ρ.act_one]

/-- The stabilizer of a point is a subgroup of G. -/
def stabilizerSubgroup (ρ : GroupAction G X) (x : X) : Subgroup G where
  carrier := ρ.stabilizer x
  one_mem := ρ.stabilizer_one x
  mul_mem := fun hg hh => ρ.stabilizer_mul x _ _ hg hh
  inv_mem := fun hg => ρ.stabilizer_inv x _ hg

/-- The orbit relation is symmetric: if y is in the orbit of x, then x is in
    the orbit of y. -/
theorem orbit_symm (ρ : GroupAction G X) (x y : X) (h : ρ.orbit x y) :
    ρ.orbit y x := by
  obtain ⟨g, hg⟩ := h
  exact ⟨Group.inv g, by rw [← hg, ← ρ.act_mul, Group.mul_left_inv, ρ.act_one]⟩

/-- The orbit relation is transitive: if y ∈ Orb(x) and z ∈ Orb(y),
    then z ∈ Orb(x). -/
theorem orbit_trans (ρ : GroupAction G X) (x y z : X)
    (hxy : ρ.orbit x y) (hyz : ρ.orbit y z) : ρ.orbit x z := by
  obtain ⟨g, hg⟩ := hxy
  obtain ⟨h, hh⟩ := hyz
  exact ⟨Semigroup.mul h g, by rw [ρ.act_mul, hg, hh]⟩

/-- Being in the same orbit is an equivalence relation. -/
theorem orbit_equivalence (ρ : GroupAction G X) (x y : X) :
    ρ.orbit x y ↔ ρ.orbit y x :=
  ⟨ρ.orbit_symm x y, ρ.orbit_symm y x⟩

/-- A fixed point is a point whose orbit is a singleton: g·x = x for all g. -/
def isFixedPoint (ρ : GroupAction G X) (x : X) : Prop :=
  ∀ g : G, ρ.act g x = x

/-- A fixed point has trivial stabilizer (everything stabilizes it). -/
theorem fixedPoint_full_stabilizer (ρ : GroupAction G X) (x : X)
    (hfixed : ρ.isFixedPoint x) (g : G) : ρ.stabilizer x g :=
  hfixed g

/-- Acting by g⁻¹ reverses the action of g: g⁻¹·(g·x) = x. -/
theorem act_inv_cancel (ρ : GroupAction G X) (g : G) (x : X) :
    ρ.act (Group.inv g) (ρ.act g x) = x := by
  rw [← ρ.act_mul, Group.mul_left_inv, ρ.act_one]

/-- Acting by g reverses the action of g⁻¹: g·(g⁻¹·x) = x. -/
theorem act_cancel_inv (ρ : GroupAction G X) (g : G) (x : X) :
    ρ.act g (ρ.act (Group.inv g) x) = x := by
  rw [← ρ.act_mul, Group.mul_right_inv, ρ.act_one]

/-- Acting by any group element is injective. -/
theorem act_injective (ρ : GroupAction G X) (g : G) (x y : X)
    (h : ρ.act g x = ρ.act g y) : x = y := by
  have : ρ.act (Group.inv g) (ρ.act g x) = ρ.act (Group.inv g) (ρ.act g y) :=
    congrArg (ρ.act (Group.inv g)) h
  rw [act_inv_cancel, act_inv_cancel] at this
  exact this

end GroupAction

end MathPhysics
