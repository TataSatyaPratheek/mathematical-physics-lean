/-
  Category theory -- complete, no sorry.

  "All relations between numbers, functions, and operations become
  perspicuous, capable of generalization, and truly fruitful after being
  detached from specific examples, and traced back to conceptual connections."
  -- Emmy Noether

  "I didn't invent categories to talk about functors, and I didn't invent
  functors to talk about natural transformations. I came to realize that
  natural transformations are the key mathematical concept."
  -- Saunders Mac Lane (1998)

  "The introduction of the cipher 0 or the group concept was general nonsense
  too, and mathematics was more or less stagnating for thousands of years
  because nobody was around to take such childish steps."
  -- Alexander Grothendieck, "Recoltes et Semailles" (1985-1987)

  Core definitions and constructions:
    Category, Functor, NatTrans, Isomorphism,
    opposite category, product category, Yoneda embedding,
    adjunctions, equivalences, limits (products, equalizers, pullbacks),
    presheaves, contravariant functors.

  Noether's structural revolution in algebra -- replacing computation with
  conceptual reasoning about morphisms and ideals [Noe21, Noe29] -- is the
  direct ancestor of category theory. Eilenberg and Mac Lane [EM45] made
  Noether's "conceptual connections" into a formal language. Cartan and
  Eilenberg [CE56] then showed that homological algebra is the study of
  derived functors between abelian categories, completing the passage from
  Noether's ideal theory to modern cohomological algebra.

  References:
    [Noe21] E. Noether, "Idealtheorie in Ringbereichen", Math. Ann. 83 (1921)
            24-66.
    [Noe29] E. Noether, "Hyperkomplexe Grossen und Darstellungstheorie",
            Math. Z. 30 (1929) 641-692.
    [EM45]  S. Eilenberg, S. Mac Lane, "General theory of natural equivalences",
            Trans. Amer. Math. Soc. 58 (1945) 231-294.
    [CE56]  H. Cartan, S. Eilenberg, "Homological Algebra",
            Princeton University Press (1956).
    [ML71]  S. Mac Lane, "Categories for the Working Mathematician",
            Springer GTM 5 (1971).
    [Gro57] A. Grothendieck, "Sur quelques points d'algebre homologique"
            (Tohoku Math. J. 9, 1957). -- Introduced abelian categories,
            enough injectives, and the spectral sequence machinery that
            undergirds modern cohomological algebra.
    [SGA4]  M. Artin, A. Grothendieck, J.L. Verdier, "Theorie des topos et
            cohomologie etale des schemas", Lecture Notes in Math. 269, 270, 305
            (Springer, 1972-1973). -- Topos theory: a category of sheaves on a
            site generalizing both topological spaces and algebraic geometry.
    [Gro60] A. Grothendieck, J. Dieudonne, "Elements de geometrie algebrique"
            (Publ. Math. IHES, 1960-1967). -- The functorial refounding of
            algebraic geometry via representable functors and schemes.
-/

namespace MathPhysics

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-- A category consists of objects (as a type), morphisms between objects,
    identity morphisms, and composition, satisfying associativity and
    unit laws. -/
class Category (Obj : Type u) where
  Hom : Obj → Obj → Type v
  id : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  comp_assoc : {A B C D : Obj} → (f : Hom A B) → (g : Hom B C) → (h : Hom C D) →
    comp h (comp g f) = comp (comp h g) f
  id_comp : {A B : Obj} → (f : Hom A B) → comp f (id A) = f
  comp_id : {A B : Obj} → (f : Hom A B) → comp (id B) f = f

namespace Category

variable {Obj : Type u} [Category.{u, v} Obj]

/-- Associativity in the other direction, as a convenience lemma. -/
theorem comp_assoc' {A B C D : Obj} (f : Hom A B) (g : Hom B C) (h : Hom C D) :
    comp (comp h g) f = comp h (comp g f) := by
  rw [← comp_assoc]

/-- An isomorphism in a category is a morphism with a two-sided inverse. -/
structure Iso (A B : Obj) where
  forward : Hom A B
  backward : Hom B A
  forward_backward : comp backward forward = id A
  backward_forward : comp forward backward = id B

/-- The identity isomorphism. -/
def Iso.refl (A : Obj) : Iso A A where
  forward := id A
  backward := id A
  forward_backward := id_comp (id A)
  backward_forward := id_comp (id A)

/-- The inverse of an isomorphism. -/
def Iso.symm {A B : Obj} (i : Iso A B) : Iso B A where
  forward := i.backward
  backward := i.forward
  forward_backward := i.backward_forward
  backward_forward := i.forward_backward

/-- Composition of isomorphisms. -/
def Iso.trans {A B C : Obj} (i : Iso A B) (j : Iso B C) : Iso A C where
  forward := comp j.forward i.forward
  backward := comp i.backward j.backward
  forward_backward := by
    -- Goal: comp (comp i.backward j.backward) (comp j.forward i.forward) = id A
    calc comp (comp i.backward j.backward) (comp j.forward i.forward)
        = comp (comp (comp i.backward j.backward) j.forward) i.forward := by
          rw [comp_assoc]
      _ = comp (comp i.backward (comp j.backward j.forward)) i.forward := by
          rw [comp_assoc' j.forward j.backward i.backward]
      _ = comp (comp i.backward (id B)) i.forward := by
          rw [j.forward_backward]
      _ = comp i.backward i.forward := by
          rw [id_comp]
      _ = id A := i.forward_backward
  backward_forward := by
    calc comp (comp j.forward i.forward) (comp i.backward j.backward)
        = comp (comp (comp j.forward i.forward) i.backward) j.backward := by
          rw [comp_assoc]
      _ = comp (comp j.forward (comp i.forward i.backward)) j.backward := by
          rw [comp_assoc' i.backward i.forward j.forward]
      _ = comp (comp j.forward (id B)) j.backward := by
          rw [i.backward_forward]
      _ = comp j.forward j.backward := by
          rw [id_comp]
      _ = id C := j.backward_forward

/-- The inverse of the inverse of an isomorphism is the original. -/
theorem Iso.symm_symm {A B : Obj} (i : Iso A B) : i.symm.symm = i := rfl

end Category

/-- A functor between categories maps objects and morphisms,
    preserving identity and composition. -/
structure Functor (Obj₁ : Type u₁) (Obj₂ : Type u₂)
    [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂] where
  obj : Obj₁ → Obj₂
  map : {A B : Obj₁} → Category.Hom A B → Category.Hom (obj A) (obj B)
  map_id : (A : Obj₁) → map (Category.id A) = Category.id (obj A)
  map_comp : {A B C : Obj₁} → (f : Category.Hom A B) → (g : Category.Hom B C) →
    map (Category.comp g f) = Category.comp (map g) (map f)

namespace Functor

/-- The identity functor on a category. -/
def id (Obj : Type u) [Category.{u, v} Obj] : Functor Obj Obj where
  obj := _root_.id
  map := _root_.id
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors. -/
def comp {Obj₁ : Type u₁} {Obj₂ : Type u₂} {Obj₃ : Type u₃}
    [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂] [Category.{u₃, v₃} Obj₃]
    (G : Functor Obj₂ Obj₃) (F : Functor Obj₁ Obj₂) : Functor Obj₁ Obj₃ where
  obj := fun A => G.obj (F.obj A)
  map := fun f => G.map (F.map f)
  map_id := fun A => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

/-- A functor preserves isomorphisms: if i : A ≅ B in C, then F(A) ≅ F(B) in D. -/
def mapIso {Obj₁ : Type u₁} {Obj₂ : Type u₂}
    [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂]
    (F : Functor Obj₁ Obj₂) {A B : Obj₁} (i : Category.Iso A B) :
    Category.Iso (F.obj A) (F.obj B) where
  forward := F.map i.forward
  backward := F.map i.backward
  forward_backward := by
    rw [← F.map_comp, i.forward_backward, F.map_id]
  backward_forward := by
    rw [← F.map_comp, i.backward_forward, F.map_id]

end Functor

/-- A natural transformation between functors F and G assigns to each object A
    a morphism (component A : F(A) → G(A)) such that the naturality square commutes:
    for any f : A → B, G(f) ∘ α_A = α_B ∘ F(f). -/
structure NatTrans {Obj₁ : Type u₁} {Obj₂ : Type u₂}
    [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂]
    (F G : Functor Obj₁ Obj₂) where
  component : (A : Obj₁) → Category.Hom (F.obj A) (G.obj A)
  naturality : {A B : Obj₁} → (f : Category.Hom A B) →
    Category.comp (component B) (F.map f) = Category.comp (G.map f) (component A)

namespace NatTrans

variable {Obj₁ : Type u₁} {Obj₂ : Type u₂}
  [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂]

/-- The identity natural transformation from F to F. -/
def id (F : Functor Obj₁ Obj₂) : NatTrans F F where
  component := fun A => Category.id (F.obj A)
  naturality := fun f => by
    rw [Category.comp_id, Category.id_comp]

/-- Vertical composition of natural transformations. -/
def vcomp {F G H : Functor Obj₁ Obj₂}
    (β : NatTrans G H) (α : NatTrans F G) : NatTrans F H where
  component := fun A => Category.comp (β.component A) (α.component A)
  naturality := fun {A B} f => by
    calc Category.comp (Category.comp (β.component B) (α.component B)) (F.map f)
        = Category.comp (β.component B) (Category.comp (α.component B) (F.map f)) := by
          rw [← Category.comp_assoc]
      _ = Category.comp (β.component B) (Category.comp (G.map f) (α.component A)) := by
          rw [α.naturality]
      _ = Category.comp (Category.comp (β.component B) (G.map f)) (α.component A) := by
          rw [Category.comp_assoc]
      _ = Category.comp (Category.comp (H.map f) (β.component A)) (α.component A) := by
          rw [β.naturality]
      _ = Category.comp (H.map f) (Category.comp (β.component A) (α.component A)) := by
          rw [← Category.comp_assoc]

/-- Left identity for vertical composition (componentwise):
    (id_G ∘ α)_A = α_A. -/
theorem vcomp_id_component {F G : Functor Obj₁ Obj₂}
    (α : NatTrans F G) (A : Obj₁) :
    (vcomp (id G) α).component A = α.component A :=
  Category.comp_id (α.component A)

/-- Right identity for vertical composition (componentwise):
    (α ∘ id_F)_A = α_A. -/
theorem id_vcomp_component {F G : Functor Obj₁ Obj₂}
    (α : NatTrans F G) (A : Obj₁) :
    (vcomp α (id F)).component A = α.component A :=
  Category.id_comp (α.component A)

/-- Associativity of vertical composition (componentwise):
    ((γ ∘ β) ∘ α)_A = (γ ∘ (β ∘ α))_A. -/
theorem vcomp_assoc_component {F G H K : Functor Obj₁ Obj₂}
    (α : NatTrans F G) (β : NatTrans G H) (γ : NatTrans H K) (A : Obj₁) :
    (vcomp γ (vcomp β α)).component A =
    (vcomp (vcomp γ β) α).component A := by
  show Category.comp (γ.component A) (Category.comp (β.component A) (α.component A)) =
    Category.comp (Category.comp (γ.component A) (β.component A)) (α.component A)
  rw [← Category.comp_assoc]

/-- Left whiskering: given H : C → D and α : F ⟹ G (with F, G : B → C),
    produce H ∘ α : H ∘ F ⟹ H ∘ G. -/
def whiskerLeft {Obj₃ : Type u₃} [Category.{u₃, v₃} Obj₃]
    (H : Functor Obj₂ Obj₃) {F G : Functor Obj₁ Obj₂}
    (α : NatTrans F G) : NatTrans (Functor.comp H F) (Functor.comp H G) where
  component := fun A => H.map (α.component A)
  naturality := fun {A B} f => by
    show Category.comp (H.map (α.component B)) (H.map (F.map f)) =
      Category.comp (H.map (G.map f)) (H.map (α.component A))
    rw [← H.map_comp, ← H.map_comp, α.naturality]

/-- Right whiskering: given α : F ⟹ G (with F, G : B → C) and H : A → B,
    produce α ∘ H : F ∘ H ⟹ G ∘ H. -/
def whiskerRight {Obj₃ : Type u₃} [Category.{u₃, v₃} Obj₃]
    {F G : Functor Obj₁ Obj₂} (α : NatTrans F G)
    (H : Functor Obj₃ Obj₁) : NatTrans (Functor.comp F H) (Functor.comp G H) where
  component := fun A => α.component (H.obj A)
  naturality := fun f => α.naturality (H.map f)

end NatTrans

/-- A natural isomorphism between functors: a natural transformation whose
    components are all isomorphisms. -/
structure NatIso {Obj₁ : Type u₁} {Obj₂ : Type u₂}
    [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂]
    (F G : Functor Obj₁ Obj₂) where
  forward : NatTrans F G
  backward : NatTrans G F
  forward_backward : ∀ (A : Obj₁),
    Category.comp (backward.component A) (forward.component A) = Category.id (F.obj A)
  backward_forward : ∀ (A : Obj₁),
    Category.comp (forward.component A) (backward.component A) = Category.id (G.obj A)

namespace NatIso

variable {Obj₁ : Type u₁} {Obj₂ : Type u₂}
  [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂]

/-- The identity natural isomorphism. -/
def refl (F : Functor Obj₁ Obj₂) : NatIso F F where
  forward := NatTrans.id F
  backward := NatTrans.id F
  forward_backward := fun A => Category.id_comp (Category.id (F.obj A))
  backward_forward := fun A => Category.id_comp (Category.id (F.obj A))

/-- The inverse of a natural isomorphism. -/
def symm {F G : Functor Obj₁ Obj₂} (η : NatIso F G) : NatIso G F where
  forward := η.backward
  backward := η.forward
  forward_backward := η.backward_forward
  backward_forward := η.forward_backward

/-- Each component of a natural isomorphism is a categorical isomorphism. -/
def componentIso {F G : Functor Obj₁ Obj₂} (η : NatIso F G) (A : Obj₁) :
    Category.Iso (F.obj A) (G.obj A) where
  forward := η.forward.component A
  backward := η.backward.component A
  forward_backward := η.forward_backward A
  backward_forward := η.backward_forward A

end NatIso

/-- A faithful functor is injective on morphisms. -/
class FaithfulFunctor {Obj₁ : Type u₁} {Obj₂ : Type u₂}
    [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂]
    (F : Functor Obj₁ Obj₂) : Prop where
  map_injective : ∀ {A B : Obj₁} (f g : Category.Hom A B),
    F.map f = F.map g → f = g

/-- A full functor is surjective on morphisms. -/
class FullFunctor {Obj₁ : Type u₁} {Obj₂ : Type u₂}
    [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂]
    (F : Functor Obj₁ Obj₂) : Prop where
  map_surjective : ∀ {A B : Obj₁} (g : Category.Hom (F.obj A) (F.obj B)),
    ∃ f : Category.Hom A B, F.map f = g

/-! ### Opposite Category -/

/-- Wrapper type for the opposite category. The objects are the same, but
    morphisms are reversed. -/
def Op (α : Type u) := α

namespace Op

/-- Wrap a value into the opposite type. -/
def op {α : Type u} (a : α) : Op α := a

/-- Unwrap a value from the opposite type. -/
def unop {α : Type u} (a : Op α) : α := a

theorem op_unop {α : Type u} (a : Op α) : op (unop a) = a := rfl
theorem unop_op {α : Type u} (a : α) : unop (op a) = a := rfl

end Op

/-- The opposite category reverses the direction of all morphisms.
    A morphism from A to B in Obj^op is a morphism from B to A in Obj. -/
instance opCategory (Obj : Type u) [Category.{u, v} Obj] : Category (Op Obj) where
  Hom := fun A B => Category.Hom (Op.unop B) (Op.unop A)
  id := fun A => Category.id (Op.unop A)
  comp := fun g f => Category.comp f g
  comp_assoc := fun f g h => by
    show Category.comp (Category.comp f g) h = Category.comp f (Category.comp g h)
    rw [← Category.comp_assoc h g f]
  id_comp := fun f => Category.comp_id f
  comp_id := fun f => Category.id_comp f

/-! ### Product Category -/

/-- Auxiliary lemma: pairs are equal when their components are equal. -/
theorem prod_ext {α : Type u₁} {β : Type u₂} {p q : α × β}
    (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := by
  cases p; cases q
  cases h1; cases h2
  rfl

/-- The product of two categories has pairs of objects and pairs of morphisms,
    composed componentwise. -/
instance prodCategory (Obj₁ : Type u₁) (Obj₂ : Type u₂)
    [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂] :
    Category (Obj₁ × Obj₂) where
  Hom := fun A B => Category.Hom A.1 B.1 × Category.Hom A.2 B.2
  id := fun A => (Category.id A.1, Category.id A.2)
  comp := fun g f => (Category.comp g.1 f.1, Category.comp g.2 f.2)
  comp_assoc := fun f g h =>
    prod_ext (Category.comp_assoc f.1 g.1 h.1) (Category.comp_assoc f.2 g.2 h.2)
  id_comp := fun f =>
    prod_ext (Category.id_comp f.1) (Category.id_comp f.2)
  comp_id := fun f =>
    prod_ext (Category.comp_id f.1) (Category.comp_id f.2)

/-! ### Category of Types -/

/-- The category of types in a given universe, where morphisms are functions,
    identity is the identity function, and composition is function composition. -/
instance typeCategory : Category.{u + 1, u} (Type u) where
  Hom := fun A B => A → B
  id := fun _ => _root_.id
  comp := fun g f => g ∘ f
  comp_assoc := fun _ _ _ => rfl
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl

/-! ### Yoneda Embedding -/

/-- The covariant representable functor Hom(A, −) maps an object B to the
    hom-set Hom(A, B) and a morphism g : B → C to post-composition with g.
    This is the type-level statement of the Yoneda embedding for a fixed object.

    For this to land in the category of types, we require objects to be in
    universe u+1 and morphisms in universe u. -/
def yonedaObj {Obj : Type (u + 1)} [inst : Category.{u + 1, u} Obj] (A : Obj) :
    Functor Obj (Type u) where
  obj := fun B => inst.Hom A B
  map := fun g f => Category.comp g f
  map_id := fun _ => by
    funext f
    exact Category.comp_id f
  map_comp := fun f g => by
    funext h
    exact (Category.comp_assoc h f g).symm

/-- For any morphism φ : A₂ → A₁, pre-composing with φ gives a natural
    transformation Hom(A₁, −) ⟹ Hom(A₂, −).
    This is the contravariant action of the Yoneda embedding on morphisms. -/
def yonedaMap {Obj : Type (u + 1)} [Category.{u + 1, u} Obj]
    {A₁ A₂ : Obj} (φ : Category.Hom A₂ A₁) :
    NatTrans (yonedaObj A₁) (yonedaObj A₂) where
  component := fun _ f => Category.comp f φ
  naturality := fun {_ _} g => by
    funext f
    exact (Category.comp_assoc φ f g).symm

/-! ### Adjunctions -/

/-- An adjunction F ⊣ G between categories C and D consists of
    functors F : C → D and G : D → C with a natural bijection
    Hom_D(F(A), B) ≅ Hom_C(A, G(B)). We capture this via unit and counit. -/
structure Adjunction {Obj₁ : Type u₁} {Obj₂ : Type u₂}
    [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂]
    (F : Functor Obj₁ Obj₂) (G : Functor Obj₂ Obj₁) where
  /-- The unit η : Id_C ⟹ G ∘ F. -/
  unit : ∀ (A : Obj₁), Category.Hom A (G.obj (F.obj A))
  /-- The counit ε : F ∘ G ⟹ Id_D. -/
  counit : ∀ (B : Obj₂), Category.Hom (F.obj (G.obj B)) B
  /-- Triangle identity: ε_{F(A)} ∘ F(η_A) = id_{F(A)}. -/
  triangle_left : ∀ (A : Obj₁),
    Category.comp (counit (F.obj A)) (F.map (unit A)) = Category.id (F.obj A)
  /-- Triangle identity: G(ε_B) ∘ η_{G(B)} = id_{G(B)}. -/
  triangle_right : ∀ (B : Obj₂),
    Category.comp (G.map (counit B)) (unit (G.obj B)) = Category.id (G.obj B)

/-- An equivalence of categories: functors F : C → D and G : D → C with
    natural isomorphisms η : Id_C ≅ G ∘ F and ε : F ∘ G ≅ Id_D.
    This is the correct notion of "sameness" for categories (stronger than
    adjunction, weaker than isomorphism). -/
structure Equivalence {Obj₁ : Type u₁} {Obj₂ : Type u₂}
    [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂]
    (F : Functor Obj₁ Obj₂) (G : Functor Obj₂ Obj₁) where
  /-- The unit: Id_C ≅ G ∘ F. -/
  unit : ∀ (A : Obj₁), Category.Iso A (G.obj (F.obj A))
  /-- The counit: F ∘ G ≅ Id_D. -/
  counit : ∀ (B : Obj₂), Category.Iso (F.obj (G.obj B)) B
  /-- Unit is natural: for f : A → B, G(F(f)) ∘ η_A = η_B ∘ f. -/
  unit_natural : ∀ {A B : Obj₁} (f : Category.Hom A B),
    Category.comp (G.map (F.map f)) (unit A).forward =
      Category.comp (unit B).forward f
  /-- Counit is natural: for g : A → B, g ∘ ε_A = ε_B ∘ F(G(g)). -/
  counit_natural : ∀ {A B : Obj₂} (g : Category.Hom A B),
    Category.comp g (counit A).forward =
      Category.comp (counit B).forward (F.map (G.map g))

/-! ### Monomorphisms and Epimorphisms -/

/-- A monomorphism is a morphism that is left-cancellable. -/
class Mono {Obj : Type u} [Category.{u, v} Obj] {A B : Obj}
    (f : Category.Hom A B) : Prop where
  cancel_left : ∀ {C : Obj} (g₁ g₂ : Category.Hom C A),
    Category.comp f g₁ = Category.comp f g₂ → g₁ = g₂

/-- An epimorphism is a morphism that is right-cancellable. -/
class Epi {Obj : Type u} [Category.{u, v} Obj] {A B : Obj}
    (f : Category.Hom A B) : Prop where
  cancel_right : ∀ {C : Obj} (g₁ g₂ : Category.Hom B C),
    Category.comp g₁ f = Category.comp g₂ f → g₁ = g₂

/-- Every isomorphism is a monomorphism. -/
theorem iso_mono {Obj : Type u} [Category.{u, v} Obj] {A B : Obj}
    (i : Category.Iso A B) : Mono i.forward where
  cancel_left := fun {C} g₁ g₂ h => by
    have : Category.comp i.backward (Category.comp i.forward g₁) =
        Category.comp i.backward (Category.comp i.forward g₂) := by rw [h]
    rw [Category.comp_assoc, i.forward_backward, Category.comp_id] at this
    rw [Category.comp_assoc, i.forward_backward, Category.comp_id] at this
    exact this

/-- Every isomorphism is an epimorphism. -/
theorem iso_epi {Obj : Type u} [Category.{u, v} Obj] {A B : Obj}
    (i : Category.Iso A B) : Epi i.forward where
  cancel_right := fun {C} g₁ g₂ h => by
    have : Category.comp (Category.comp g₁ i.forward) i.backward =
        Category.comp (Category.comp g₂ i.forward) i.backward := by rw [h]
    rw [← Category.comp_assoc, i.backward_forward, Category.id_comp] at this
    rw [← Category.comp_assoc, i.backward_forward, Category.id_comp] at this
    exact this

/-- Every equivalence functor is faithful (injective on morphisms).
    Proof: if F(f) = F(g), apply G to get GF(f) = GF(g), then use
    naturality of the unit η to show η_B ∘ f = η_B ∘ g, and cancel
    the mono η_B. -/
theorem Equivalence.faithful {Obj₁ : Type u₁} {Obj₂ : Type u₂}
    [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂]
    {F : Functor Obj₁ Obj₂} {G : Functor Obj₂ Obj₁}
    (e : Equivalence F G) : FaithfulFunctor F where
  map_injective := fun {A B} f g hfg => by
    have h1 : G.map (F.map f) = G.map (F.map g) := congrArg G.map hfg
    have h2 : Category.comp (e.unit B).forward f =
              Category.comp (e.unit B).forward g := by
      rw [← e.unit_natural f, ← e.unit_natural g, h1]
    exact (iso_mono (e.unit B)).cancel_left f g h2

/-! ### Categorical Products and Coproducts -/

/-- A categorical product of A and B with universal property. -/
structure Product {Obj : Type u} [Category.{u, v} Obj] (A B : Obj) where
  obj : Obj
  fst : Category.Hom obj A
  snd : Category.Hom obj B
  lift : ∀ {C : Obj}, Category.Hom C A → Category.Hom C B → Category.Hom C obj
  lift_fst : ∀ {C : Obj} (f : Category.Hom C A) (g : Category.Hom C B),
    Category.comp fst (lift f g) = f
  lift_snd : ∀ {C : Obj} (f : Category.Hom C A) (g : Category.Hom C B),
    Category.comp snd (lift f g) = g
  lift_unique : ∀ {C : Obj} (f : Category.Hom C A) (g : Category.Hom C B)
    (h : Category.Hom C obj),
    Category.comp fst h = f → Category.comp snd h = g → h = lift f g

/-- A categorical coproduct of A and B with universal property. -/
structure Coproduct {Obj : Type u} [Category.{u, v} Obj] (A B : Obj) where
  obj : Obj
  inl : Category.Hom A obj
  inr : Category.Hom B obj
  desc : ∀ {C : Obj}, Category.Hom A C → Category.Hom B C → Category.Hom obj C
  desc_inl : ∀ {C : Obj} (f : Category.Hom A C) (g : Category.Hom B C),
    Category.comp (desc f g) inl = f
  desc_inr : ∀ {C : Obj} (f : Category.Hom A C) (g : Category.Hom B C),
    Category.comp (desc f g) inr = g
  desc_unique : ∀ {C : Obj} (f : Category.Hom A C) (g : Category.Hom B C)
    (h : Category.Hom obj C),
    Category.comp h inl = f → Category.comp h inr = g → h = desc f g

/-! ### Equalizers -/

/-- An equalizer of two parallel morphisms f, g : A → B is the universal
    object through which any morphism that equalizes f and g factors. -/
structure Equalizer {Obj : Type u} [Category.{u, v} Obj] {A B : Obj}
    (f g : Category.Hom A B) where
  obj : Obj
  ι : Category.Hom obj A
  eq : Category.comp f ι = Category.comp g ι
  lift : ∀ {C : Obj} (h : Category.Hom C A),
    Category.comp f h = Category.comp g h → Category.Hom C obj
  lift_comm : ∀ {C : Obj} (h : Category.Hom C A)
    (hfg : Category.comp f h = Category.comp g h),
    Category.comp ι (lift h hfg) = h
  lift_unique : ∀ {C : Obj} (h : Category.Hom C A)
    (hfg : Category.comp f h = Category.comp g h)
    (k : Category.Hom C obj), Category.comp ι k = h → k = lift h hfg

/-- A pullback of f : A → C and g : B → C is the universal object
    with morphisms to A and B making the square commute. -/
structure Pullback {Obj : Type u} [Category.{u, v} Obj] {A B C : Obj}
    (f : Category.Hom A C) (g : Category.Hom B C) where
  obj : Obj
  fst : Category.Hom obj A
  snd : Category.Hom obj B
  commutes : Category.comp f fst = Category.comp g snd
  lift : ∀ {D : Obj} (p : Category.Hom D A) (q : Category.Hom D B),
    Category.comp f p = Category.comp g q → Category.Hom D obj
  lift_fst : ∀ {D : Obj} (p : Category.Hom D A) (q : Category.Hom D B)
    (h : Category.comp f p = Category.comp g q),
    Category.comp fst (lift p q h) = p
  lift_snd : ∀ {D : Obj} (p : Category.Hom D A) (q : Category.Hom D B)
    (h : Category.comp f p = Category.comp g q),
    Category.comp snd (lift p q h) = q

/-- A contravariant functor from C to D reverses the direction of morphisms:
    if f : A → B in C, then F(f) : F(B) → F(A) in D.
    Equivalently, a covariant functor from C^op to D.
    Cohomology is the prototypical example: H^n is contravariant in spaces. -/
structure ContravariantFunctor (Obj₁ : Type u₁) (Obj₂ : Type u₂)
    [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂] where
  /-- The action on objects. -/
  obj : Obj₁ → Obj₂
  /-- The action on morphisms (reverses direction). -/
  map : ∀ {A B : Obj₁}, Category.Hom A B → Category.Hom (obj B) (obj A)
  /-- Preserves identity. -/
  map_id : ∀ (A : Obj₁), map (Category.id A) = Category.id (obj A)
  /-- Reverses composition: F(g ∘ f) = F(f) ∘ F(g). -/
  map_comp : ∀ {A B C : Obj₁} (f : Category.Hom A B) (g : Category.Hom B C),
    map (Category.comp g f) = Category.comp (map f) (map g)

/-- A presheaf on C with values in D is a contravariant functor C → D.
    Presheaves are fundamental in algebraic geometry and sheaf theory. -/
def Presheaf (Obj₁ : Type u₁) (Obj₂ : Type u₂)
    [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂] :=
  ContravariantFunctor Obj₁ Obj₂

/-- Composition of contravariant functors: two contravariant compositions
    give a covariant functor (direction reverses twice). -/
def ContravariantFunctor.toCovariant {Obj₁ : Type u₁} {Obj₂ : Type u₂} {Obj₃ : Type u₃}
    [Category.{u₁, v₁} Obj₁] [Category.{u₂, v₂} Obj₂] [Category.{u₃, v₃} Obj₃]
    (G : ContravariantFunctor Obj₂ Obj₃)
    (F : ContravariantFunctor Obj₁ Obj₂) : Functor Obj₁ Obj₃ where
  obj := G.obj ∘ F.obj
  map := fun f => G.map (F.map f)
  map_id := fun A => by
    show G.map (F.map (Category.id A)) = Category.id (G.obj (F.obj A))
    rw [F.map_id, G.map_id]
  map_comp := fun f g => by
    show G.map (F.map (Category.comp g f)) = Category.comp (G.map (F.map g)) (G.map (F.map f))
    rw [F.map_comp, G.map_comp]

end MathPhysics
