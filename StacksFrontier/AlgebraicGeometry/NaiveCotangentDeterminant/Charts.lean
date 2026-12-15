module

public import StacksFrontier.AlgebraicGeometry.ChartModuleSystem.Index
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.RingHomProperty
public import StacksFrontier.RingTheory.NaiveCotangent.DeterminantBaseChange

/-!
# The rings of the affine charts of a morphism of schemes

Let `f : Y ⟶ X` be a morphism of schemes. A chart of `f`
(`AlgebraicGeometry.Scheme.AffineChartIndex.ofHom f`) is a pair of affine opens `U ⊆ X` and
`V ⊆ Y` with `f(V) ⊆ U`; it carries the ring map `Γ(X, U) → Γ(Y, V)`. For two nested pairs
`U' ⊆ U`, `V' ⊆ V` the restriction maps form a commutative square of rings. This file records
the algebra structures of these squares and the facts about them that the gluing of
`det(NL_{Γ(V)/Γ(U)})` along the charts uses:

* the ring map of a chart of a syntomic (locally quasi-finite) morphism is syntomic
  (quasi-finite);
* the squares of nested charts satisfy the scalar tower conditions;
* the square of a refinement of charts is good for the naive cotangent complex
  (`NaiveCotangent.IsGoodSquare`), both restriction maps being localizations (Stacks 00S7 and
  07BS).

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.chartAlgebra`: the algebra `Γ(Y, V)` over `Γ(X, U)` of a pair
  `f(V) ⊆ U`.
* `AlgebraicGeometry.Scheme.Hom.restrictAlgebra`: the restriction `Γ(X, U) → Γ(X, U')` as an
  algebra.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isGoodSquare_of_isBasicOpenOf`: the square of rings of a
  refinement of charts is good.
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory Opposite

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

namespace Scheme
open scoped _root_.AlgebraicGeometry.Scheme

/-- The restriction `Γ(X, U) → Γ(X, U')` along `U' ≤ U`, as an algebra structure. -/
abbrev restrictAlgebra (X : AlgebraicGeometry.Scheme.{u}) {U U' : X.Opens} (h : U' ≤ U) :
    Algebra Γ(X, U) Γ(X, U') :=
  (X.presheaf.map (homOfLE h).op).hom.toAlgebra

/-- Restricting along `U'' ≤ U' ≤ U` is restricting along `U'' ≤ U`. -/
theorem isScalarTower_restrictAlgebra (X : AlgebraicGeometry.Scheme.{u}) {U U' U'' : X.Opens} (h : U' ≤ U)
    (h' : U'' ≤ U') :
    letI := (AlgebraicGeometry.Scheme.restrictAlgebra X h)
    letI := (AlgebraicGeometry.Scheme.restrictAlgebra X h')
    letI := (AlgebraicGeometry.Scheme.restrictAlgebra X (h'.trans h))
    IsScalarTower Γ(X, U) Γ(X, U') Γ(X, U'') := by
  let := (AlgebraicGeometry.Scheme.restrictAlgebra X h)
  let := (AlgebraicGeometry.Scheme.restrictAlgebra X h')
  let := (AlgebraicGeometry.Scheme.restrictAlgebra X (h'.trans h))
  refine .of_algebraMap_eq fun x => ?_
  simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- Restricting along `U ≤ U` is bijective. -/
theorem bijective_restrict_self (X : AlgebraicGeometry.Scheme.{u}) (U : X.Opens) (h : U ≤ U) :
    Function.Bijective (X.presheaf.map (homOfLE h).op).hom := by
  have : homOfLE h = 𝟙 U := rfl
  rw [this, op_id, X.presheaf.map_id]
  exact Function.bijective_id

end Scheme

namespace Scheme.Hom
open scoped _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Hom

variable {X Y : AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ X)

/-- The algebra `Γ(Y, V)` over `Γ(X, U)` attached to opens with `f(V) ⊆ U`. -/
abbrev chartAlgebra {U : X.Opens} {V : Y.Opens} (e : V ≤ f ⁻¹ᵁ U) : Algebra Γ(X, U) Γ(Y, V) :=
  (f.appLE U V e).hom.toAlgebra

/-- The ring map of a chart of a syntomic morphism is syntomic. -/
theorem syntomic_chartAlgebra (hf : Syntomic f) (U : X.affineOpens) (V : Y.affineOpens)
    (e : V.val ≤ f ⁻¹ᵁ U.val) :
    letI := (Hom.chartAlgebra f e)
    Algebra.Syntomic Γ(X, U.val) Γ(Y, V.val) :=
  AlgebraicGeometry.HasRingHomProperty.appLE (P := @Syntomic) f hf U V e

/-- The ring map of a chart of a locally quasi-finite morphism is quasi-finite. -/
theorem quasiFinite_chartAlgebra (hf : AlgebraicGeometry.LocallyQuasiFinite f) (U : X.affineOpens)
    (V : Y.affineOpens) (e : V.val ≤ f ⁻¹ᵁ U.val) :
    letI := (Hom.chartAlgebra f e)
    Algebra.QuasiFinite Γ(X, U.val) Γ(Y, V.val) :=
  AlgebraicGeometry.HasRingHomProperty.appLE (P := @AlgebraicGeometry.LocallyQuasiFinite) f hf U V e

/-! ### The square of rings of two nested charts -/

section Square

variable {U U' : X.Opens} {V V' : Y.Opens} (e : V ≤ f ⁻¹ᵁ U) (e' : V' ≤ f ⁻¹ᵁ U')
  (hU : U' ≤ U) (hV : V' ≤ V)

/-- In the square of two nested charts, `Γ(X, U) → Γ(X, U') → Γ(Y, V')` is the diagonal. -/
theorem isScalarTower_chartAlgebra_restrict :
    letI := (Hom.chartAlgebra f e')
    letI := (AlgebraicGeometry.Scheme.restrictAlgebra X hU)
    letI := (Hom.chartAlgebra f (hV.trans e))
    IsScalarTower Γ(X, U) Γ(X, U') Γ(Y, V') := by
  let := (Hom.chartAlgebra f e')
  let := (AlgebraicGeometry.Scheme.restrictAlgebra X hU)
  let := (Hom.chartAlgebra f (hV.trans e))
  refine .of_algebraMap_eq fun x => ?_
  simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply, AlgebraicGeometry.Scheme.Hom.map_appLE]

/-- In the square of two nested charts, `Γ(X, U) → Γ(Y, V) → Γ(Y, V')` is the diagonal. -/
theorem isScalarTower_restrict_chartAlgebra :
    letI := (Hom.chartAlgebra f e)
    letI := (AlgebraicGeometry.Scheme.restrictAlgebra Y hV)
    letI := (Hom.chartAlgebra f (hV.trans e))
    IsScalarTower Γ(X, U) Γ(Y, V) Γ(Y, V') := by
  let := (Hom.chartAlgebra f e)
  let := (AlgebraicGeometry.Scheme.restrictAlgebra Y hV)
  let := (Hom.chartAlgebra f (hV.trans e))
  refine .of_algebraMap_eq fun x => ?_
  simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply, AlgebraicGeometry.Scheme.Hom.appLE_map]

end Square

/-- **The square of rings of a refinement of charts is good for the naive cotangent complex**:
if `U'` is a basic open of `U` and `V'` a basic open of `V`, the comparison
`NL_{Γ(V)/Γ(U)} ⊗ Γ(V') ⟶ NL_{Γ(V')/Γ(U')}` is a quasi-isomorphism, both restrictions being
localizations (Stacks 00S7 and 07BS). -/
theorem isGoodSquare_of_isBasicOpenOf {U U' : X.affineOpens} {V V' : Y.affineOpens}
    (e : V.val ≤ f ⁻¹ᵁ U.val) (e' : V'.val ≤ f ⁻¹ᵁ U'.val) (hU : (IsBasicOpenOf (X := X) U.val U'.val))
    (hV : (IsBasicOpenOf (X := Y) V.val V'.val)) :
    letI := (Hom.chartAlgebra f e)
    letI := (Hom.chartAlgebra f e')
    letI := (AlgebraicGeometry.Scheme.restrictAlgebra X hU.le)
    letI := (AlgebraicGeometry.Scheme.restrictAlgebra Y hV.le)
    letI := (Hom.chartAlgebra f (hV.le.trans e))
    haveI := (Hom.isScalarTower_chartAlgebra_restrict f e e' hU.le hV.le)
    haveI := (Hom.isScalarTower_restrict_chartAlgebra f e hV.le)
    NaiveCotangent.IsGoodSquare Γ(X, U.val) Γ(Y, V.val) Γ(X, U'.val) Γ(Y, V'.val) := by
  let := (Hom.chartAlgebra f e)
  let := (Hom.chartAlgebra f e')
  let := (AlgebraicGeometry.Scheme.restrictAlgebra X hU.le)
  let := (AlgebraicGeometry.Scheme.restrictAlgebra Y hV.le)
  let := (Hom.chartAlgebra f (hV.le.trans e))
  have := (Hom.isScalarTower_chartAlgebra_restrict f e e' hU.le hV.le)
  have := (Hom.isScalarTower_restrict_chartAlgebra f e hV.le)
  obtain ⟨a, ha⟩ := hU
  obtain ⟨g, hg⟩ := hV
  have : IsLocalization.Away a Γ(X, U'.val) :=
    U.property.isLocalization_of_eq_basicOpen a (homOfLE _) ha
  have : IsLocalization.Away g Γ(Y, V'.val) :=
    V.property.isLocalization_of_eq_basicOpen g (homOfLE _) hg
  intro k
  exact NaiveCotangent.isQuasiIso_nlExtensionBaseChangeMap_of_isLocalization_of_isLocalization
    (Submonoid.powers g) (Submonoid.powers a) k


/-! ### The square of rings of charts over a commutative square of schemes -/

section BaseChangeSquare

variable {X' Y' : AlgebraicGeometry.Scheme.{u}} {f' : Y' ⟶ X'} {a : X' ⟶ X} {b : Y' ⟶ Y}
  {U : X.Opens} {V : Y.Opens} {U' : X'.Opens} {V' : Y'.Opens}

/-- The ring map `Γ(X, U) → Γ(Y', V')` of a chart `(U', V')` of `f'` lying over a chart `(U, V)`
of `f` along `a`, through `Γ(X', U')`. -/
abbrev squareAlgebra (f' : Y' ⟶ X') (a : X' ⟶ X) (hU : U' ≤ a ⁻¹ᵁ U) (e' : V' ≤ f' ⁻¹ᵁ U') :
    Algebra Γ(X, U) Γ(Y', V') :=
  (a.appLE U U' hU ≫ f'.appLE U' V' e').hom.toAlgebra

/-- In the square of rings of charts over a commutative square, `Γ(X, U) → Γ(X', U') → Γ(Y', V')`
is the diagonal. -/
theorem isScalarTower_squareAlgebra_left (hU : U' ≤ a ⁻¹ᵁ U) (e' : V' ≤ f' ⁻¹ᵁ U') :
    letI := (Hom.chartAlgebra a hU)
    letI := (Hom.chartAlgebra f' e')
    letI := squareAlgebra f' a hU e'
    IsScalarTower Γ(X, U) Γ(X', U') Γ(Y', V') := by
  let := (Hom.chartAlgebra a hU)
  let := (Hom.chartAlgebra f' e')
  let := squareAlgebra f' a hU e'
  exact .of_algebraMap_eq fun _ => rfl

/-- In the square of rings of charts over a commutative square `b ≫ f = f' ≫ a`,
`Γ(X, U) → Γ(Y, V) → Γ(Y', V')` is the diagonal. -/
theorem isScalarTower_squareAlgebra_right (w : b ≫ f = f' ≫ a) (e : V ≤ f ⁻¹ᵁ U)
    (hU : U' ≤ a ⁻¹ᵁ U) (hV : V' ≤ b ⁻¹ᵁ V) (e' : V' ≤ f' ⁻¹ᵁ U') :
    letI := (Hom.chartAlgebra f e)
    letI := (Hom.chartAlgebra b hV)
    letI := squareAlgebra f' a hU e'
    IsScalarTower Γ(X, U) Γ(Y, V) Γ(Y', V') := by
  let := (Hom.chartAlgebra f e)
  let := (Hom.chartAlgebra b hV)
  let := squareAlgebra f' a hU e'
  refine .of_algebraMap_eq fun x => ?_
  simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply,
    AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE]
  have key : ∀ (g h : Y' ⟶ X) (_ : g = h) (e₁ : V' ≤ g ⁻¹ᵁ U) (e₂ : V' ≤ h ⁻¹ᵁ U),
      g.appLE U V' e₁ = h.appLE U V' e₂ := by
    rintro g _ rfl _ _
    rfl
  rw [key _ _ w]

/-- **The square of rings of a chart `(U', V')` of `f'` over a chart `(U, V)` of `f` is good**
for the naive cotangent complex, along a commutative square `b ≫ f = f' ≫ a`: the comparison
`NL_{Γ(V)/Γ(U)} ⊗ Γ(V') ⟶ NL_{Γ(V')/Γ(U')}` is a quasi-isomorphism. -/
def IsGoodChartSquare (w : b ≫ f = f' ≫ a) (e : V ≤ f ⁻¹ᵁ U) (e' : V' ≤ f' ⁻¹ᵁ U')
    (hU : U' ≤ a ⁻¹ᵁ U) (hV : V' ≤ b ⁻¹ᵁ V) : Prop :=
  letI := (Hom.chartAlgebra f e)
  letI := (Hom.chartAlgebra f' e')
  letI := (Hom.chartAlgebra a hU)
  letI := (Hom.chartAlgebra b hV)
  letI := squareAlgebra f' a hU e'
  haveI := isScalarTower_squareAlgebra_left hU e'
  haveI := (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_squareAlgebra_right f) w e hU hV e'
  NaiveCotangent.IsGoodSquare Γ(X, U) Γ(Y, V) Γ(X', U') Γ(Y', V')

end BaseChangeSquare

end Scheme.Hom

end AlgebraicGeometry

end
end Stacks
