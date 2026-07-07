/-
  Lie groups and the exponential map.

  "The theory of transformation groups, which I have developed in these
  three volumes, contains the theory of continuous groups as a special case."
  -- Sophus Lie, Theorie der Transformationsgruppen III (1893)

  "Among all the mathematical disciplines the theory of differential equations
  is the most important... it furnishes the explanation of all elementary
  natural processes."
  -- Sophus Lie

  A Lie group is a group G with a Lie algebra g connected by the
  exponential map exp : g -> G. The fundamental discovery [Lie1874] is that
  every continuous transformation group determines an infinitesimal algebra,
  and conversely. The exponential map is the bridge: it maps the tangent
  space at the identity (the Lie algebra) into the group.

  The adjoint representation Ad : G -> Aut(g) connects the group to its
  Lie algebra via conjugation. Its derivative at the identity is the small
  adjoint ad : g -> End(g), ad(X)(Y) = [X,Y]. This is Lie's fundamental
  insight: group structure is encoded in the bracket operation [Lie1888].

  The Baker-Campbell-Hausdorff formula exp(X)exp(Y) = exp(Z) where
  Z = X + Y + 1/2[X,Y] + ... expresses the group product entirely in
  terms of the Lie bracket [Lie1888, Ch. 5].

  References:
    [Lie1874] S. Lie, "Begruendung einer Invariantentheorie der
              Beruehrungstransformationen", Math. Ann. 8 (1874) 215-303.
    [Lie1888] S. Lie, "Theorie der Transformationsgruppen I", Teubner (1888).
    [Lie1890] S. Lie, "Theorie der Transformationsgruppen II", Teubner (1890).
    [Lie1893] S. Lie, "Theorie der Transformationsgruppen III", Teubner (1893).
    [Car13]   E. Cartan, "Les groupes projectifs qui ne laissent invariante
              aucune multiplicite plane", Bull. Soc. Math. France 41 (1913).
-/

import MathPhysics.Algebra.LieAlgebra
import MathPhysics.Algebra.Group
import MathPhysics.Algebra.Representation

namespace MathPhysics

universe u

-- ═══════════════════════════════════════════
-- LIE GROUP DATA
-- ═══════════════════════════════════════════

/-- Lie group data: a group G with a Lie algebra 𝔤 connected by the exponential map.
    This packages the algebraic relationship between a Lie group and its Lie algebra
    without requiring manifold structure on G. -/
structure LieGroupData (R : Type u) (G : Type u) (𝔤 : Type u)
    [CommutativeRing R] [Group G] [LieAlgebra R 𝔤] where
  /-- The exponential map: exp : 𝔤 → G. -/
  exp : 𝔤 → G
  /-- exp(0) = e (the identity). -/
  exp_zero : exp (Module.zero (R := R) (M := 𝔤)) = Monoid.one
  /-- exp is a group homomorphism for commuting elements:
      exp(X + Y) = exp(X) · exp(Y) when [X,Y] = 0. -/
  exp_add_commuting : ∀ (X Y : 𝔤),
    LieAlgebra.bracket (R := R) X Y = Module.zero (R := R) (M := 𝔤) →
    exp (Module.add (R := R) X Y) = Semigroup.mul (exp X) (exp Y)
  /-- exp(-X) = (exp X)⁻¹. -/
  exp_neg : ∀ (X : 𝔤),
    exp (Module.neg (R := R) X) = Group.inv (exp X)

namespace LieGroupData

variable {R : Type u} {G : Type u} {𝔤 : Type u}
  [CommutativeRing R] [Group G] [LieAlgebra R 𝔤]

/-- THEOREM: exp(X) · exp(-X) = e. -/
theorem exp_mul_exp_neg (lgd : LieGroupData R G 𝔤) (X : 𝔤) :
    Semigroup.mul (lgd.exp X) (lgd.exp (Module.neg (R := R) X)) = Monoid.one := by
  rw [lgd.exp_neg]; exact Group.mul_right_inv _

/-- THEOREM: exp(-X) · exp(X) = e. -/
theorem exp_neg_mul_exp (lgd : LieGroupData R G 𝔤) (X : 𝔤) :
    Semigroup.mul (lgd.exp (Module.neg (R := R) X)) (lgd.exp X) = Monoid.one := by
  rw [lgd.exp_neg]; exact Group.mul_left_inv _

/-- THEOREM: exp(X + (-X)) = e, combining exp_add_commuting with bracket_self. -/
theorem exp_add_neg_self (lgd : LieGroupData R G 𝔤) (X : 𝔤) :
    lgd.exp (Module.add (R := R) X (Module.neg (R := R) X)) = Monoid.one := by
  have hcomm : LieAlgebra.bracket (R := R) X (Module.neg (R := R) X) =
      Module.zero (R := R) (M := 𝔤) := by
    rw [LieAlgebra.bracket_neg_right (R := R), LieAlgebra.bracket_self (R := R),
        Module.neg_zero (R := R)]
  rw [lgd.exp_add_commuting X (Module.neg (R := R) X) hcomm,
      lgd.exp_neg, Group.mul_right_inv]

end LieGroupData

-- ═══════════════════════════════════════════
-- ADJOINT REPRESENTATION
-- ═══════════════════════════════════════════

/-- The adjoint representation of G on 𝔤: Ad(g)(X) = gXg⁻¹ (abstractly).
    Ad : G → End(𝔤) is a group homomorphism to the automorphism group of 𝔤. -/
structure AdjointRepresentation (R : Type u) (G : Type u) (𝔤 : Type u)
    [CommutativeRing R] [Group G] [LieAlgebra R 𝔤] where
  /-- The adjoint action Ad(g)(X). -/
  Ad : G → 𝔤 → 𝔤
  /-- Ad(e) = id. -/
  Ad_one : ∀ (X : 𝔤), Ad Monoid.one X = X
  /-- Ad is a group homomorphism: Ad(gh) = Ad(g) ∘ Ad(h). -/
  Ad_mul : ∀ (g h : G) (X : 𝔤),
    Ad (Semigroup.mul g h) X = Ad g (Ad h X)
  /-- Ad preserves the bracket: Ad(g)([X,Y]) = [Ad(g)(X), Ad(g)(Y)]. -/
  Ad_bracket : ∀ (g : G) (X Y : 𝔤),
    Ad g (LieAlgebra.bracket (R := R) X Y) =
    LieAlgebra.bracket (R := R) (Ad g X) (Ad g Y)

/-- The small adjoint representation ad : 𝔤 → End(𝔤) defined by ad(X)(Y) = [X,Y].
    This is the derivative of Ad at the identity. -/
def smallAd {R : Type u} {𝔤 : Type u}
    [CommutativeRing R] [LieAlgebra R 𝔤]
    (X Y : 𝔤) : 𝔤 :=
  LieAlgebra.bracket (R := R) X Y

/-- ad is a Lie algebra homomorphism: ad([X,Y]) = [ad(X), ad(Y)].
    This is exactly the Jacobi identity restated via `ad_bracket`.
    Previously axiomatized, now proven from the existing Lie algebra theory. -/
theorem ad_is_lie_hom {R : Type u} {𝔤 : Type u}
    [CommutativeRing R] [LieAlgebra R 𝔤]
    (X Y Z : 𝔤) :
    smallAd (R := R) (LieAlgebra.bracket (R := R) X Y) Z =
    Module.add (R := R)
      (smallAd (R := R) X (smallAd (R := R) Y Z))
      (Module.neg (R := R) (smallAd (R := R) Y (smallAd (R := R) X Z))) := by
  -- smallAd unfolds to LieAlgebra.bracket, so this is ad_bracket
  show LieAlgebra.bracket (R := R) (LieAlgebra.bracket (R := R) X Y) Z =
    Module.add (R := R)
      (LieAlgebra.bracket (R := R) X (LieAlgebra.bracket (R := R) Y Z))
      (Module.neg (R := R) (LieAlgebra.bracket (R := R) Y (LieAlgebra.bracket (R := R) X Z)))
  exact LieAlgebra.ad_bracket (R := R) X Y Z

/-- The relationship between Ad and ad: the derivative of Ad at the identity is ad.
    For any X in g, ad(X)(Y) = d/dt|_{t=0} Ad(exp(tX))(Y).
    This is the infinitesimal version of the adjoint representation [Lie1888].

    The CORRECT finite statement is Ad(exp X) = exp(ad X), i.e.,
    Ad(exp X)(Y) = Y + [X,Y] + 1/2[X,[X,Y]] + ...
    The naive claim Ad(exp X)(Y) = Y + [X,Y] holds only to first order
    and is unsound as an exact equality.

    We axiomatize the infinitesimal property: Ad(exp(0)) = id and the
    derivative condition connects Ad to ad. For the algebraic framework
    without calculus, we state: Ad(e)(Y) = Y (from Ad_one) and
    for commuting elements [X,Y] = 0, Ad(exp X)(Y) = Y. -/
axiom Ad_exp_commuting {R : Type u} {G : Type u} {𝔤 : Type u}
    [CommutativeRing R] [Group G] [LieAlgebra R 𝔤]
    (lgd : LieGroupData R G 𝔤)
    (adj : AdjointRepresentation R G 𝔤)
    (X Y : 𝔤)
    (hcomm : LieAlgebra.bracket (R := R) X Y = Module.zero (R := R) (M := 𝔤)) :
    adj.Ad (lgd.exp X) Y = Y

-- ═══════════════════════════════════════════
-- BAKER-CAMPBELL-HAUSDORFF (FIRST ORDER)
-- ═══════════════════════════════════════════

/-- Baker-Campbell-Hausdorff formula (existence form) [Lie1888]:
    exp(X) · exp(Y) = exp(Z) for some Z in 𝔤.
    The BCH series gives Z = X + Y + 1/2[X,Y] + 1/12[X,[X,Y]] - ... as a
    formal series in iterated brackets. This is the fundamental fact that
    the group law is DETERMINED by the Lie bracket [Lie1888, Lie1890].

    We axiomatize the existence of Z: the image of exp is (locally) closed
    under the group operation. This is the essential content of Lie's
    correspondence between groups and algebras. -/
axiom bch_existence {R : Type u} {G : Type u} {𝔤 : Type u}
    [Field R] [Group G] [LieAlgebra R 𝔤]
    (lgd : LieGroupData R G 𝔤)
    (X Y : 𝔤) :
    ∃ (Z : 𝔤), Semigroup.mul (lgd.exp X) (lgd.exp Y) = lgd.exp Z

/-- The BCH formula for commuting elements: when [X,Y] = 0,
    the BCH series collapses to Z = X + Y. This is already in
    LieGroupData.exp_add_commuting but stated here for emphasis as a
    consequence of the BCH formula [Lie1888]. -/
theorem bch_commuting {R : Type u} {G : Type u} {𝔤 : Type u}
    [Field R] [Group G] [LieAlgebra R 𝔤]
    (lgd : LieGroupData R G 𝔤)
    (X Y : 𝔤)
    (hcomm : LieAlgebra.bracket (R := R) X Y = Module.zero (R := R) (M := 𝔤)) :
    Semigroup.mul (lgd.exp X) (lgd.exp Y) =
    lgd.exp (Module.add (R := R) X Y) :=
  (lgd.exp_add_commuting X Y hcomm).symm

-- ═══════════════════════════════════════════
-- LIE'S FUNDAMENTAL THEOREMS [Lie1888, Lie1893]
-- ═══════════════════════════════════════════

/-- Lie's First Fundamental Theorem (existence, algebraic form) [Lie1888]:
    Every Lie group G determines a Lie algebra 𝔤, and the exponential map
    exp : 𝔤 -> G is a local diffeomorphism near the identity.
    In our algebraic setting, we express this as: exp is injective near zero,
    i.e., if exp(X) = exp(Y) and both are "small" (here: commuting with
    everything in the center), then X = Y.
    We axiomatize the weaker statement that exp is injective on the center. -/
axiom lie_first_theorem_center {R : Type u} {G : Type u} {𝔤 : Type u}
    [Field R] [Group G] [LieAlgebra R 𝔤]
    (lgd : LieGroupData R G 𝔤)
    (X Y : 𝔤)
    (hX : ∀ (Z : 𝔤), LieAlgebra.bracket (R := R) X Z = Module.zero (R := R))
    (hY : ∀ (Z : 𝔤), LieAlgebra.bracket (R := R) Y Z = Module.zero (R := R))
    (hexp : lgd.exp X = lgd.exp Y) : X = Y

/-- Lie's Third Fundamental Theorem (existence, algebraic form) [Lie1893]:
    Every (finite-dimensional) Lie algebra is the Lie algebra of some Lie group.
    We axiomatize this: given any Lie algebra 𝔤 over a field, there exists a
    group G and LieGroupData connecting them. -/
axiom lie_third_theorem {R : Type u} {𝔤 : Type u}
    [Field R] [LieAlgebra R 𝔤] :
    ∃ (G : Type u) (_ : Group G), Nonempty (LieGroupData R G 𝔤)

end MathPhysics
