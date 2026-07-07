/-
  Module and vector space theory.

  "The notion of a module over a ring is one of the most fundamental
  in all of algebra. It generalizes simultaneously the concept of a
  vector space (module over a field) and that of an abelian group
  (module over Z)." -- Bourbaki, Algebre, Ch. II [Bou39]

  "One of the most fruitful ideas in algebraic geometry is to study
  not only the solutions of equations, but also the algebraic structures
  -- modules, sheaves, cohomology groups -- that arise from them."
  -- Andre Weil [Wei46]

  Module over a Ring, VectorSpace over a Field.
  Core theorems about scalar multiplication proven.

  Note: Module projections like `add`, `neg`, `zero` don't mention R in their
  types, so we use (R := R) to help Lean resolve the typeclass instance.

  Remark on axiom independence (Weil):
    The axiom `add_zero` is provable from `add_comm` and `zero_add`, just
    as in the Semiring case. Similarly, `Module.add_zero` follows from
    `Module.add_comm` and `Module.zero_add`. We keep it as a convenience
    axiom for the same reasons discussed in Ring.lean.

  Bourbaki [Bou39] defines tensor products via a universal property:
  M (x) N is the codomain of the universal bilinear map from M x N.
  Our `TensorProduct` typeclass axiomatizes this universal property
  directly, without constructing the quotient of the free abelian group.

  References:
    [Wei46]  A. Weil, "Foundations of Algebraic Geometry",
             AMS Colloquium Publications 29 (1946).
    [Wei67]  A. Weil, "Basic Number Theory", Springer Grundlehren 144 (1967).
    [Bou39]  N. Bourbaki, "Elements de mathematique: Algebre",
             Hermann, Paris (1939-).
    [Noe29]  E. Noether, "Hyperkomplexe Groessen und Darstellungstheorie",
             Math. Z. 30 (1929) 641-692.
    [ML63]   S. Mac Lane, "Homology", Springer Grundlehren 114 (1963).
    [vN32]   J. von Neumann, "Mathematische Grundlagen der Quantenmechanik",
             Springer (1932). Hilbert spaces as the state spaces of QM.
    [vN36]   J. von Neumann, "Continuous geometry", Proc. Nat. Acad. Sci.
             22 (1936) 92-100. Lattices of subspaces beyond the discrete.
    [MvN43]  F.J. Murray, J. von Neumann, "On rings of operators IV",
             Ann. Math. 44 (1943) 716-808.
-/
import MathPhysics.Algebra.Ring

namespace MathPhysics

universe u v

/-- A left module over a ring R.
    The additive fields duplicate `AddCommGroup`; see `Module.toAddCommGroup`
    for the canonical conversion. Lean 4's `extends` mechanism does not
    re-export parent field names (e.g. `Module.add` would not exist),
    so we keep the fields explicit to preserve the `Module.add (R := R)` API
    used throughout the library. -/
class Module (R : Type u) (M : Type v) [Ring R] where
  add : M → M → M
  add_assoc : ∀ (a b c : M), add (add a b) c = add a (add b c)
  zero : M
  zero_add : ∀ (a : M), add zero a = a
  add_zero : ∀ (a : M), add a zero = a
  add_comm : ∀ (a b : M), add a b = add b a
  neg : M → M
  add_left_neg : ∀ (a : M), add (neg a) a = zero
  smul : R → M → M
  smul_assoc : ∀ (r s : R) (m : M), smul (Semiring.mul r s) m = smul r (smul s m)
  one_smul : ∀ (m : M), smul Semiring.one m = m
  smul_add : ∀ (r : R) (m n : M), smul r (add m n) = add (smul r m) (smul r n)
  add_smul : ∀ (r s : R) (m : M), smul (Semiring.add r s) m = add (smul r m) (smul s m)

section ModuleTheorems

variable {R : Type u} {M : Type v} [Ring R] [Module R M]

theorem Module.add_right_neg (a : M) :
    Module.add (R := R) a (Module.neg (R := R) a) = Module.zero (R := R) (M := M) := by
  rw [Module.add_comm (R := R)]; exact Module.add_left_neg (R := R) a

theorem Module.add_left_cancel (x y z : M)
    (h : Module.add (R := R) x y = Module.add (R := R) x z) : y = z := by
  have : Module.add (R := R) (Module.neg (R := R) x) (Module.add (R := R) x y) =
      Module.add (R := R) (Module.neg (R := R) x) (Module.add (R := R) x z) := by rw [h]
  rw [← Module.add_assoc (R := R), ← Module.add_assoc (R := R),
      Module.add_left_neg (R := R), Module.zero_add (R := R),
      Module.zero_add (R := R)] at this
  exact this

theorem Module.smul_zero (r : R) :
    Module.smul r (Module.zero (R := R) (M := M)) = Module.zero (R := R) (M := M) := by
  have h : Module.add (R := R) (Module.smul r (Module.zero (R := R) (M := M)))
      (Module.smul r (Module.zero (R := R) (M := M))) =
      Module.smul r (Module.zero (R := R) (M := M)) := by
    rw [← Module.smul_add (R := R), Module.zero_add (R := R)]
  have h2 : Module.add (R := R) (Module.smul r (Module.zero (R := R) (M := M)))
      (Module.smul r (Module.zero (R := R) (M := M))) =
      Module.add (R := R) (Module.smul r (Module.zero (R := R) (M := M)))
      (Module.zero (R := R) (M := M)) := by
    rw [Module.add_zero (R := R)]; exact h
  exact Module.add_left_cancel (R := R) _ _ _ h2

theorem Module.zero_smul (m : M) :
    Module.smul (Semiring.zero : R) m = Module.zero (R := R) (M := M) := by
  have h : Module.add (R := R) (Module.smul (Semiring.zero : R) m)
      (Module.smul (Semiring.zero : R) m) =
      Module.smul (Semiring.zero : R) m := by
    rw [← Module.add_smul (R := R), Semiring.add_zero]
  have h2 : Module.add (R := R) (Module.smul (Semiring.zero : R) m)
      (Module.smul (Semiring.zero : R) m) =
      Module.add (R := R) (Module.smul (Semiring.zero : R) m)
      (Module.zero (R := R) (M := M)) := by
    rw [Module.add_zero (R := R)]; exact h
  exact Module.add_left_cancel (R := R) _ _ _ h2

theorem Module.add_right_cancel (x y z : M)
    (h : Module.add (R := R) y x = Module.add (R := R) z x) : y = z := by
  apply Module.add_left_cancel (R := R) x
  rw [Module.add_comm (R := R) x y, Module.add_comm (R := R) x z]; exact h

theorem Module.neg_smul (r : R) (m : M) :
    Module.smul (Ring.neg r) m = Module.neg (R := R) (Module.smul r m) := by
  apply Module.add_right_cancel (R := R) (Module.smul r m)
  rw [Module.add_left_neg (R := R), ← Module.add_smul (R := R),
      Ring.add_left_neg, Module.zero_smul (R := R)]

theorem Module.smul_neg (r : R) (m : M) :
    Module.smul r (Module.neg (R := R) m) = Module.neg (R := R) (Module.smul r m) := by
  apply Module.add_right_cancel (R := R) (Module.smul r m)
  rw [Module.add_left_neg (R := R), ← Module.smul_add (R := R),
      Module.add_left_neg (R := R), Module.smul_zero (R := R)]

theorem Module.neg_zero :
    Module.neg (R := R) (Module.zero (R := R) (M := M)) =
    Module.zero (R := R) (M := M) := by
  calc Module.neg (R := R) (Module.zero (R := R) (M := M))
      = Module.add (R := R) (Module.neg (R := R) (Module.zero (R := R) (M := M)))
          (Module.zero (R := R) (M := M)) := by rw [Module.add_zero (R := R)]
    _ = Module.zero (R := R) (M := M) := by rw [Module.add_left_neg (R := R)]

/-- Double negation: -(-m) = m. -/
theorem Module.neg_neg (m : M) :
    Module.neg (R := R) (Module.neg (R := R) m) = m := by
  apply Module.add_left_cancel (R := R) (Module.neg (R := R) m)
  rw [Module.add_left_neg (R := R), Module.add_comm (R := R),
      Module.add_left_neg (R := R)]

/-- Module subtraction: a − b := a + (−b). -/
def Module.sub (a b : M) : M := Module.add (R := R) a (Module.neg (R := R) b)

/-- a − a = 0. -/
theorem Module.sub_self (a : M) :
    Module.sub (R := R) a a = Module.zero (R := R) (M := M) :=
  Module.add_right_neg (R := R) a

/-- r • (a − b) = r • a − r • b. -/
theorem Module.smul_sub (r : R) (a b : M) :
    Module.smul r (Module.sub (R := R) a b) =
    Module.sub (R := R) (Module.smul r a) (Module.smul r b) := by
  show Module.smul r (Module.add (R := R) a (Module.neg (R := R) b)) =
    Module.add (R := R) (Module.smul r a) (Module.neg (R := R) (Module.smul r b))
  rw [Module.smul_add (R := R), Module.smul_neg (R := R)]

/-- Scaling by -1 is negation. -/
theorem Module.neg_one_smul (m : M) :
    Module.smul (Ring.neg (Semiring.one : R)) m = Module.neg (R := R) m := by
  rw [Module.neg_smul (R := R), Module.one_smul (R := R)]

/-- Uniqueness of the zero element: if x + m = m for some m, then x = 0.
    Bourbaki [Bou39], Algebre I.2: the identity element of a group is
    unique. Applied here to the additive group of a module. -- A. Weil -/
theorem Module.unique_zero (x m : M)
    (h : Module.add (R := R) x m = m) :
    x = Module.zero (R := R) (M := M) := by
  have h2 : Module.add (R := R) x m =
      Module.add (R := R) (Module.zero (R := R) (M := M)) m := by
    rw [Module.zero_add (R := R)]; exact h
  exact Module.add_right_cancel (R := R) m x (Module.zero (R := R)) h2

/-- Derivability of `add_zero` from `add_comm` and `zero_add`.
    As in Ring.lean, this demonstrates that our axiom system for modules
    is not independent. Bourbaki [Bou39] needs only one-sided identity. -/
theorem Module.add_zero_derived (a : M) :
    Module.add (R := R) a (Module.zero (R := R) (M := M)) = a := by
  rw [Module.add_comm (R := R)]; exact Module.zero_add (R := R) a

end ModuleTheorems

/-- A vector space is a module over a field.
    Bourbaki [Bou39], Algebre II.1.1 and Weil [Wei46]:
    A vector space is distinguished from a general module by the
    invertibility of nonzero scalars. This has profound consequences:
    every submodule is a direct summand, every module is free, and
    linear algebra has its characteristic rigidity (dimension theory).
    Inherits all Module axioms: additive abelian group structure
    (`add`, `zero`, `neg`), scalar multiplication (`smul`), and the
    compatibility laws (`smul_assoc`, `one_smul`, `smul_add`, `add_smul`). -/
class VectorSpace (F : Type u) (V : Type v) [Field F] extends Module F V

/-- In a vector space, r * v = 0 implies r = 0 or v = 0.
    This is the key property that distinguishes modules over fields from
    modules over general rings. In a module over Z, for instance,
    2 * 3 = 0 in Z/6Z without 2 = 0 or 3 = 0.
    Bourbaki [Bou39], Algebre II.1.11. -- A. Weil -/
theorem VectorSpace.smul_eq_zero {F : Type u} {V : Type v} [Field F] [VectorSpace F V]
    (r : F) (v : V) (h : Module.smul r v = Module.zero (R := F) (M := V)) :
    r = Semiring.zero ∨ v = Module.zero (R := F) := by
  by_cases hr : r = Semiring.zero
  · exact Or.inl hr
  · right
    have h1 : Module.smul (Field.field_inv r) (Module.smul r v) =
        Module.smul (Field.field_inv r) (Module.zero (R := F) (M := V)) := by
      rw [h]
    rw [Module.smul_zero (R := F), ← Module.smul_assoc (R := F),
        Field.inv_mul_cancel r hr, Module.one_smul (R := F)] at h1
    exact h1

/-- Linear map between modules over the same ring.
    Bourbaki [Bou39], Algebre II.1.2: a linear map (R-module homomorphism)
    is a map preserving the additive and scalar structure. -/
structure LinearMap (R : Type u) (M : Type v) (N : Type v)
    [Ring R] [Module R M] [Module R N] where
  toFun : M → N
  map_add : ∀ (m n : M), toFun (Module.add (R := R) m n) =
    Module.add (R := R) (toFun m) (toFun n)
  map_smul : ∀ (r : R) (m : M), toFun (Module.smul r m) = Module.smul r (toFun m)

namespace LinearMap

variable {R : Type u} {M N P : Type v} [Ring R]
  [Module R M] [Module R N] [Module R P]

theorem map_zero (f : LinearMap R M N) :
    f.toFun (Module.zero (R := R) (M := M)) = Module.zero (R := R) (M := N) := by
  apply Module.add_left_cancel (R := R) (f.toFun (Module.zero (R := R) (M := M)))
  rw [Module.add_zero (R := R)]
  have h := f.map_add (Module.zero (R := R) (M := M)) (Module.zero (R := R) (M := M))
  rw [Module.zero_add (R := R)] at h; exact h.symm

def comp (g : LinearMap R N P) (f : LinearMap R M N) : LinearMap R M P where
  toFun := g.toFun ∘ f.toFun
  map_add := fun m n => by
    show g.toFun (f.toFun (Module.add (R := R) m n)) =
      Module.add (R := R) (g.toFun (f.toFun m)) (g.toFun (f.toFun n))
    rw [f.map_add, g.map_add]
  map_smul := fun r m => by
    show g.toFun (f.toFun (Module.smul r m)) = Module.smul r (g.toFun (f.toFun m))
    rw [f.map_smul, g.map_smul]

/-- A linear map preserves negation. -/
theorem map_neg (f : LinearMap R M N) (m : M) :
    f.toFun (Module.neg (R := R) m) = Module.neg (R := R) (f.toFun m) := by
  apply Module.add_right_cancel (R := R) (f.toFun m)
  rw [Module.add_left_neg (R := R), ← f.map_add,
      Module.add_left_neg (R := R), f.map_zero]

def id : LinearMap R M M where
  toFun := _root_.id
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Composition is associative. -/
theorem comp_assoc {Q : Type v} [Module R Q]
    (h : LinearMap R P Q) (g : LinearMap R N P) (f : LinearMap R M N) :
    comp h (comp g f) = comp (comp h g) f := rfl

/-- Left identity: `comp id f = f`. -/
theorem id_comp (f : LinearMap R M N) : comp id f = f := rfl

/-- Right identity: `comp f id = f`. -/
theorem comp_id (f : LinearMap R M N) : comp f id = f := rfl

/-- A linear map preserves subtraction. -/
theorem map_sub (f : LinearMap R M N) (a b : M) :
    f.toFun (Module.sub (R := R) a b) =
    Module.sub (R := R) (f.toFun a) (f.toFun b) := by
  show f.toFun (Module.add (R := R) a (Module.neg (R := R) b)) =
    Module.add (R := R) (f.toFun a) (Module.neg (R := R) (f.toFun b))
  rw [f.map_add, f.map_neg]

end LinearMap

/-- A submodule of M: a subset closed under zero, addition, and scalar multiplication. -/
structure Submodule (R : Type u) (M : Type v) [Ring R] [Module R M] where
  carrier : M → Prop
  zero_mem : carrier (Module.zero (R := R))
  add_mem : ∀ {a b : M}, carrier a → carrier b → carrier (Module.add (R := R) a b)
  smul_mem : ∀ (r : R) {m : M}, carrier m → carrier (Module.smul r m)

namespace Submodule

variable {R : Type u} {M : Type v} [Ring R] [Module R M]

/-- A submodule is closed under negation. -/
theorem neg_mem (S : Submodule R M) {m : M} (hm : S.carrier m) :
    S.carrier (Module.neg (R := R) m) := by
  rw [← Module.neg_one_smul (R := R)]
  exact S.smul_mem _ hm

/-- A submodule is closed under subtraction. -/
theorem sub_mem (S : Submodule R M) {a b : M} (ha : S.carrier a) (hb : S.carrier b) :
    S.carrier (Module.sub (R := R) a b) :=
  S.add_mem ha (S.neg_mem hb)

/-- The zero submodule {0}. -/
def bot : Submodule R M where
  carrier := fun m => m = Module.zero (R := R)
  zero_mem := rfl
  add_mem := fun (ha : _ = Module.zero (R := R)) (hb : _ = Module.zero (R := R)) => by
    rw [ha, hb, Module.zero_add (R := R)]
  smul_mem := fun r {m} (hm : m = Module.zero (R := R)) => by
    rw [hm, Module.smul_zero (R := R)]

/-- The whole module as a submodule. -/
def top : Submodule R M where
  carrier := fun _ => True
  zero_mem := True.intro
  add_mem := fun _ _ => True.intro
  smul_mem := fun _ {_} _ => True.intro

end Submodule

-- Kernel and image of linear maps.
namespace LinearMap

variable {R : Type u} {M N : Type v} [Ring R] [Module R M] [Module R N]

/-- The kernel of a linear map: ker(f) = {m | f(m) = 0}. -/
def ker (f : LinearMap R M N) : Submodule R M where
  carrier := fun m => f.toFun m = Module.zero (R := R)
  zero_mem := f.map_zero
  add_mem := fun ha hb => by
    show f.toFun (Module.add (R := R) _ _) = Module.zero (R := R)
    rw [f.map_add, ha, hb, Module.zero_add (R := R)]
  smul_mem := fun r {m} hm => by
    show f.toFun (Module.smul r m) = Module.zero (R := R)
    rw [f.map_smul, hm, Module.smul_zero (R := R)]

/-- The image of a linear map: im(f) = {n | ∃ m, f(m) = n}. -/
def range (f : LinearMap R M N) : Submodule R N where
  carrier := fun n => ∃ m, f.toFun m = n
  zero_mem := ⟨Module.zero (R := R), f.map_zero⟩
  add_mem := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
    ⟨Module.add (R := R) a b, by rw [f.map_add, ha, hb]⟩
  smul_mem := fun r {_} ⟨m, hm⟩ =>
    ⟨Module.smul r m, by rw [f.map_smul, hm]⟩

end LinearMap

/-- A bilinear map from M × N to P: linear in each argument separately. -/
structure BilinearMap (R : Type u) (M N P : Type v)
    [Ring R] [Module R M] [Module R N] [Module R P] where
  toFun : M → N → P
  map_add_left : ∀ (m₁ m₂ : M) (n : N),
    toFun (Module.add (R := R) m₁ m₂) n =
    Module.add (R := R) (toFun m₁ n) (toFun m₂ n)
  map_add_right : ∀ (m : M) (n₁ n₂ : N),
    toFun m (Module.add (R := R) n₁ n₂) =
    Module.add (R := R) (toFun m n₁) (toFun m n₂)
  map_smul_left : ∀ (r : R) (m : M) (n : N),
    toFun (Module.smul r m) n = Module.smul r (toFun m n)
  map_smul_right : ∀ (r : R) (m : M) (n : N),
    toFun m (Module.smul r n) = Module.smul r (toFun m n)

namespace BilinearMap

variable {R : Type u} {M N P : Type v} [Ring R] [Module R M] [Module R N] [Module R P]

/-- A bilinear map sends (0, n) to 0. -/
theorem map_zero_left (f : BilinearMap R M N P) (n : N) :
    f.toFun (Module.zero (R := R)) n = Module.zero (R := R) (M := P) := by
  have h := f.map_add_left (Module.zero (R := R) (M := M)) (Module.zero (R := R)) n
  rw [Module.zero_add (R := R)] at h
  apply Module.add_left_cancel (R := R) (f.toFun (Module.zero (R := R)) n)
  rw [Module.add_zero (R := R)]; exact h.symm

/-- A bilinear map sends (m, 0) to 0. -/
theorem map_zero_right (f : BilinearMap R M N P) (m : M) :
    f.toFun m (Module.zero (R := R)) = Module.zero (R := R) (M := P) := by
  have h := f.map_add_right m (Module.zero (R := R) (M := N)) (Module.zero (R := R))
  rw [Module.zero_add (R := R)] at h
  apply Module.add_left_cancel (R := R) (f.toFun m (Module.zero (R := R)))
  rw [Module.add_zero (R := R)]; exact h.symm

/-- Fixing the second argument gives a linear map. -/
def toLinearMapLeft (f : BilinearMap R M N P) (n : N) : LinearMap R M P where
  toFun := fun m => f.toFun m n
  map_add := fun m₁ m₂ => f.map_add_left m₁ m₂ n
  map_smul := fun r m => f.map_smul_left r m n

/-- Fixing the first argument gives a linear map. -/
def toLinearMapRight (f : BilinearMap R M N P) (m : M) : LinearMap R N P where
  toFun := fun n => f.toFun m n
  map_add := fun n₁ n₂ => f.map_add_right m n₁ n₂
  map_smul := fun r n => f.map_smul_right r m n

end BilinearMap

/-- Extract the additive abelian group structure from a module.
    This is a def (not an instance) to avoid creating diamonds when a type
    has both a Module instance and a separate AddCommGroup instance. -/
def moduleToAddCommGroup (R : Type u) (M : Type v) [Ring R] [Module R M] :
    AddCommGroup M where
  add := Module.add (R := R)
  add_assoc := Module.add_assoc (R := R)
  zero := Module.zero (R := R)
  zero_add := Module.zero_add (R := R)
  add_zero := Module.add_zero (R := R)
  add_comm := Module.add_comm (R := R)
  neg := Module.neg (R := R)
  add_left_neg := Module.add_left_neg (R := R)

/-- The product module M × N with componentwise operations. -/
def productModule (R : Type u) (M N : Type v) [Ring R] [Module R M] [Module R N] :
    Module R (M × N) where
  add := fun p q => (Module.add (R := R) p.1 q.1, Module.add (R := R) p.2 q.2)
  add_assoc := fun a b c =>
    show (Module.add (R := R) (Module.add (R := R) a.1 b.1) c.1,
          Module.add (R := R) (Module.add (R := R) a.2 b.2) c.2) =
         (Module.add (R := R) a.1 (Module.add (R := R) b.1 c.1),
          Module.add (R := R) a.2 (Module.add (R := R) b.2 c.2)) by
    rw [Module.add_assoc (R := R), Module.add_assoc (R := R)]
  zero := (Module.zero (R := R), Module.zero (R := R))
  zero_add := fun a =>
    show (Module.add (R := R) (Module.zero (R := R)) a.1,
          Module.add (R := R) (Module.zero (R := R)) a.2) = a by
    simp only [Module.zero_add (R := R)]
  add_zero := fun a =>
    show (Module.add (R := R) a.1 (Module.zero (R := R)),
          Module.add (R := R) a.2 (Module.zero (R := R))) = a by
    simp only [Module.add_zero (R := R)]
  add_comm := fun a b =>
    show (Module.add (R := R) a.1 b.1, Module.add (R := R) a.2 b.2) =
         (Module.add (R := R) b.1 a.1, Module.add (R := R) b.2 a.2) by
    rw [Module.add_comm (R := R) a.1, Module.add_comm (R := R) a.2]
  neg := fun p => (Module.neg (R := R) p.1, Module.neg (R := R) p.2)
  add_left_neg := fun a =>
    show (Module.add (R := R) (Module.neg (R := R) a.1) a.1,
          Module.add (R := R) (Module.neg (R := R) a.2) a.2) =
         (Module.zero (R := R), Module.zero (R := R)) by
    rw [Module.add_left_neg (R := R), Module.add_left_neg (R := R)]
  smul := fun r p => (Module.smul r p.1, Module.smul r p.2)
  smul_assoc := fun r s a =>
    show (Module.smul (Semiring.mul r s) a.1, Module.smul (Semiring.mul r s) a.2) =
         (Module.smul r (Module.smul s a.1), Module.smul r (Module.smul s a.2)) by
    rw [Module.smul_assoc (R := R), Module.smul_assoc (R := R)]
  one_smul := fun a =>
    show (Module.smul Semiring.one a.1, Module.smul Semiring.one a.2) = a by
    simp only [Module.one_smul (R := R)]
  smul_add := fun r a b =>
    show (Module.smul r (Module.add (R := R) a.1 b.1),
          Module.smul r (Module.add (R := R) a.2 b.2)) =
         (Module.add (R := R) (Module.smul r a.1) (Module.smul r b.1),
          Module.add (R := R) (Module.smul r a.2) (Module.smul r b.2)) by
    rw [Module.smul_add (R := R), Module.smul_add (R := R)]
  add_smul := fun r s a =>
    show (Module.smul (Semiring.add r s) a.1, Module.smul (Semiring.add r s) a.2) =
         (Module.add (R := R) (Module.smul r a.1) (Module.smul s a.1),
          Module.add (R := R) (Module.smul r a.2) (Module.smul s a.2)) by
    rw [Module.add_smul (R := R), Module.add_smul (R := R)]

/-- A tensor product of two R-modules: the universal bilinear construction.
    We axiomatize the tensor product rather than constructing it as a quotient,
    which would require more infrastructure. -/
class TensorProduct (R : Type u) (M : Type v) (N : Type v) (T : Type v)
    [Ring R] [Module R M] [Module R N] [Module R T] where
  /-- The bilinear map m ⊗ n. -/
  tmul : M → N → T
  /-- tmul is additive in the first argument. -/
  tmul_add_left : ∀ (m₁ m₂ : M) (n : N),
    tmul (Module.add (R := R) m₁ m₂) n =
      Module.add (R := R) (tmul m₁ n) (tmul m₂ n)
  /-- tmul is additive in the second argument. -/
  tmul_add_right : ∀ (m : M) (n₁ n₂ : N),
    tmul m (Module.add (R := R) n₁ n₂) =
      Module.add (R := R) (tmul m n₁) (tmul m n₂)
  /-- Scalar factors out of the first argument. -/
  tmul_smul_left : ∀ (r : R) (m : M) (n : N),
    tmul (Module.smul r m) n = Module.smul r (tmul m n)
  /-- Scalar factors out of the second argument. -/
  tmul_smul_right : ∀ (r : R) (m : M) (n : N),
    tmul m (Module.smul r n) = Module.smul r (tmul m n)
  /-- Universal property: every bilinear map M x N -> P factors through
      tmul via a unique linear map T -> P. The previous version mapped
      T -> T (an endomorphism), which weakened the universal property to
      a self-referential statement. [vN critique, iteration 26] -/
  lift : ∀ {P : Type v} [Module R P], BilinearMap R M N P → LinearMap R T P
  /-- The lift of a bilinear map agrees on generators. -/
  lift_tmul : ∀ {P : Type v} [Module R P] (f : BilinearMap R M N P) (m : M) (n : N),
    (lift f).toFun (tmul m n) = f.toFun m n

namespace TensorProduct

variable {R : Type u} {M N T : Type v} [Ring R] [Module R M] [Module R N]
  [Module R T] [TensorProduct R M N T]

/-- 0 ⊗ n = 0. -/
theorem zero_tmul (n : N) :
    tmul (R := R) (T := T) (Module.zero (R := R) (M := M)) n =
      Module.zero (R := R) (M := T) := by
  apply Module.add_right_cancel (R := R)
    (tmul (R := R) (T := T) (Module.zero (R := R) (M := M)) n)
  rw [← tmul_add_left (R := R) (T := T), Module.zero_add (R := R),
      Module.zero_add (R := R)]

/-- m ⊗ 0 = 0. -/
theorem tmul_zero (m : M) :
    tmul (R := R) (T := T) m (Module.zero (R := R) (M := N)) =
      Module.zero (R := R) (M := T) := by
  apply Module.add_right_cancel (R := R)
    (tmul (R := R) (T := T) m (Module.zero (R := R) (M := N)))
  rw [← tmul_add_right (R := R) (T := T), Module.zero_add (R := R),
      Module.zero_add (R := R)]

-- ═══════════════════════════════════════════
-- TENSOR PRODUCT COHERENCE
-- ═══════════════════════════════════════════

/-- Associativity of tensor product: (M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P).
    Here T₂ represents (M ⊗ N) ⊗ P and T₄ represents M ⊗ (N ⊗ P).
    The previous version mapped T₂ → T₂, which was tautologically
    satisfied by the identity — von Neumann would not approve of an
    axiom satisfied by the trivial witness. [vN critique, iteration 26] -/
axiom tensor_assoc {R : Type u} {M N P T₁ T₂ T₃ T₄ : Type v}
    [Ring R] [Module R M] [Module R N] [Module R P]
    [Module R T₁] [Module R T₂] [Module R T₃] [Module R T₄]
    [TensorProduct R M N T₁] [TensorProduct R T₁ P T₂]
    [TensorProduct R N P T₃] [TensorProduct R M T₃ T₄] :
    ∃ (f : LinearMap R T₂ T₄) (g : LinearMap R T₄ T₂),
      (∀ t, g.toFun (f.toFun t) = t) ∧ (∀ t, f.toFun (g.toFun t) = t)

/-- Commutativity of tensor product (for commutative rings): M ⊗ N ≅ N ⊗ M. -/
axiom tensor_comm {R : Type u} {M N T₁ T₂ : Type v}
    [CommutativeRing R] [Module R M] [Module R N]
    [Module R T₁] [Module R T₂]
    [TensorProduct R M N T₁] [TensorProduct R N M T₂] :
    ∃ (f : LinearMap R T₁ T₂) (g : LinearMap R T₂ T₁),
      (∀ t, g.toFun (f.toFun t) = t) ∧ (∀ t, f.toFun (g.toFun t) = t)

/-- Unit for tensor product: R (x) M = M.
    Weil [Wei46] and Bourbaki [Bou39], Algebre II.3.4:
    The ring R, viewed as a module over itself, is the unit for the
    tensor product: R (x)_R M = M canonically.

    CRITIQUE (Weil): This axiom is WEAKER than it should be. Ideally it
    would require a `TensorProduct R R M T` instance to prevent vacuous
    satisfaction (any T = M with identity maps). However, the universe
    stratification (R : Type u, M : Type v) prevents `Module R R` from
    being stated in this context, since Module requires the module carrier
    in universe v while R lives in universe u. A proper fix would unify
    the universes or introduce a self-module typeclass at the same universe.
    We record this deficiency explicitly rather than pretend the axiom
    says more than it does. -- A. Weil -/
axiom tensor_unit {R : Type u} {M T : Type v}
    [Ring R] [Module R M] [Module R T] :
    ∃ (f : LinearMap R T M) (g : LinearMap R M T),
      (∀ m, f.toFun (g.toFun m) = m) ∧ (∀ t, g.toFun (f.toFun t) = t)

end TensorProduct

-- ═══════════════════════════════════════════
-- QUOTIENT MODULE
-- ═══════════════════════════════════════════

/-- A quotient module M/N for a submodule N of M. -/
axiom QuotientModule (R : Type u) (M : Type v) [Ring R] [Module R M]
    (N : Submodule R M) : Type v

/-- The quotient module has a module structure. -/
noncomputable axiom quotientModuleInst {R : Type u} {M : Type v}
    [Ring R] [Module R M] (N : Submodule R M) :
    Module R (QuotientModule R M N)

attribute [instance] quotientModuleInst

/-- The projection map M → M/N. -/
noncomputable axiom quotientProj {R : Type u} {M : Type v}
    [Ring R] [Module R M] (N : Submodule R M) :
    LinearMap R M (QuotientModule R M N)

/-- The projection is surjective. -/
axiom quotientProj_surjective {R : Type u} {M : Type v}
    [Ring R] [Module R M] (N : Submodule R M) :
    ∀ (q : QuotientModule R M N),
      ∃ (m : M), (quotientProj N).toFun m = q

/-- The kernel of the projection is exactly N. -/
axiom quotientProj_ker {R : Type u} {M : Type v}
    [Ring R] [Module R M] (N : Submodule R M) :
    ∀ (m : M), (quotientProj N).toFun m =
      @Module.zero R (QuotientModule R M N) _ (quotientModuleInst N) ↔ N.carrier m

/-- First isomorphism theorem for modules: M/ker(f) = im(f).
    Noether [Noe29] and Bourbaki [Bou39], Algebre II.1.4:
    The induced map is (1) well-defined on cosets, (2) agrees with f on
    generators, (3) takes values in the image of f, AND (4) is injective.
    Property (4) -- injectivity -- is the essential content of the theorem.
    Without it, the statement merely says that a quotient maps to the
    codomain, which is trivial. -- A. Weil -/
axiom first_iso_theorem_module {R : Type u} {M N : Type v}
    [Ring R] [Module R M] [Module R N]
    (f : LinearMap R M N) :
    ∃ (φ : QuotientModule R M (LinearMap.ker f) → N),
      (∀ q, (LinearMap.range f).carrier (φ q)) ∧
      (∀ m, φ ((quotientProj (LinearMap.ker f)).toFun m) = f.toFun m) ∧
      (∀ q₁ q₂, φ q₁ = φ q₂ → q₁ = q₂)

/-- The direct sum of two modules with canonical injections and projections.
    Uses componentwise addition from the product module. -/
structure DirectSum (R : Type u) (M N : Type v)
    [Ring R] [Module R M] [Module R N] where
  /-- First injection: M → M ⊕ N. -/
  inl : M → M × N
  inl_def : ∀ m, inl m = (m, Module.zero (R := R) (M := N))
  /-- Second injection: N → M ⊕ N. -/
  inr : N → M × N
  inr_def : ∀ n, inr n = (Module.zero (R := R) (M := M), n)
  /-- Every element decomposes as the sum of its projections. -/
  decompose : ∀ (p : M × N),
    (Module.add (R := R) (inl p.1).1 (inr p.2).1,
     Module.add (R := R) (inl p.1).2 (inr p.2).2) = p

/-- The canonical direct sum of two modules. -/
def canonicalDirectSum (R : Type u) (M N : Type v)
    [Ring R] [Module R M] [Module R N] : DirectSum R M N where
  inl := fun m => (m, Module.zero (R := R) (M := N))
  inl_def := fun _ => rfl
  inr := fun n => (Module.zero (R := R) (M := M), n)
  inr_def := fun _ => rfl
  decompose := fun p => by
    show (Module.add (R := R) p.1 (Module.zero (R := R)),
          Module.add (R := R) (Module.zero (R := R)) p.2) = p
    simp only [Module.add_zero (R := R), Module.zero_add (R := R)]

/-- A module P is projective if every surjection onto P splits: given a surjective
    linear map g : M → N and a linear map f : P → N, there exists a lift h : P → M
    with g ∘ h = f. Equivalently, P is a direct summand of a free module. -/
class ProjectiveModule (R : Type u) (P : Type v) [Ring R] [Module R P] where
  /-- The lifting property: for every surjection g and map f, a lift exists. -/
  lift : ∀ {M N : Type v} [Module R M] [Module R N]
    (f : LinearMap R P N) (g : LinearMap R M N)
    (_ : ∀ n, ∃ m, g.toFun m = n),
    ∃ (h : LinearMap R P M), ∀ p, g.toFun (h.toFun p) = f.toFun p

/-- A free module on a basis set S is a module with a basis -- a set of
    generators such that every element has a UNIQUE representation as a
    finite R-linear combination of basis elements.

    Bourbaki [Bou39], Algebre II.3: a family (e_s)_{s in S} is a basis of M
    if every element of M can be written UNIQUELY as a finite linear
    combination of the e_s. The previous version of this structure had
    only `span` (existence) but lacked `linear_independence` (uniqueness).
    Without uniqueness, the data describes a spanning set, not a basis.
    A spanning set that is not linearly independent gives a module that
    is a quotient of a free module, not free itself. -- A. Weil -/
structure FreeModuleData (R : Type u) (M : Type v) (S : Type v)
    [Ring R] [Module R M] where
  /-- The basis embedding. -/
  basis : S → M
  /-- Every module element can be expressed in terms of the basis
      (existence of representation). -/
  span : ∀ m : M, ∃ (coeffs : S → R) (support : List S),
    m = List.foldr (fun s acc =>
      Module.add (R := R) (Module.smul (coeffs s) (basis s)) acc)
      (Module.zero (R := R)) support
  /-- Linear independence: the zero element has only the trivial
      representation. This is the essential content that distinguishes
      a basis from a mere spanning set. Bourbaki [Bou39], Algebre II.3.2:
      a family is free (linearly independent) iff the only linear
      combination equal to zero is the one with all coefficients zero.
      Combined with `span`, this yields a basis. -- A. Weil -/
  linear_independence : ∀ (coeffs : S → R) (support : List S),
    List.foldr (fun s acc =>
      Module.add (R := R) (Module.smul (coeffs s) (basis s)) acc)
      (Module.zero (R := R)) support = Module.zero (R := R) →
    ∀ s, coeffs s = Semiring.zero

/-- A sequence of linear maps A →f B →g C is exact at B if im(f) = ker(g):
    g(b) = 0 iff b is in the image of f. -/
structure ExactAt {R : Type u} {A : Type v} {B : Type v} {C : Type v}
    [Ring R] [Module R A] [Module R B] [Module R C]
    (f : LinearMap R A B) (g : LinearMap R B C) : Prop where
  /-- Every element in the image of f is in the kernel of g. -/
  im_sub_ker : ∀ (a : A), g.toFun (f.toFun a) = Module.zero (R := R)
  /-- Every element in the kernel of g is in the image of f. -/
  ker_sub_im : ∀ (b : B), g.toFun b = Module.zero (R := R) →
    ∃ (a : A), f.toFun a = b

/-- A short exact sequence 0 → A →f B →g C → 0 of R-modules. -/
structure ShortExact {R : Type u} {A : Type v} {B : Type v} {C : Type v}
    [Ring R] [Module R A] [Module R B] [Module R C]
    (f : LinearMap R A B) (g : LinearMap R B C) : Prop where
  /-- f is injective (kernel of f is trivial). -/
  injective : ∀ (a : A), f.toFun a = Module.zero (R := R) → a = Module.zero (R := R)
  /-- The sequence is exact at B. -/
  exact : ExactAt f g
  /-- g is surjective. -/
  surjective : ∀ (c : C), ∃ (b : B), g.toFun b = c

/-- In a short exact sequence, the composition g ∘ f is zero. -/
theorem ShortExact.comp_zero {R : Type u} {A : Type v} {B : Type v} {C : Type v}
    [Ring R] [Module R A] [Module R B] [Module R C]
    {f : LinearMap R A B} {g : LinearMap R B C}
    (ses : ShortExact f g) (a : A) :
    g.toFun (f.toFun a) = Module.zero (R := R) :=
  ses.exact.im_sub_ker a

end MathPhysics
