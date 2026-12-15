module

public import StacksFrontier.AlgebraicGeometry.Quot.ProperFlatFamilyCartesian
public import StacksFrontier.AlgebraicGeometry.Quot.ProperFlatSpacesNotEffective
public import StacksFrontier.AlgebraicGeometry.Spaces.AdmissibleBlowupSmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
public import StacksFrontier.AlgebraicGeometry.Stacks.TwoFibreProductAlgebraicStackLocallySmall
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStackSmallModel
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStackEquivalence
public import StacksFrontier.AlgebraicGeometry.Stacks.ChangeOfBase
public import StacksFrontier.CategoryTheory.FiberedCategory.EquivalenceOfFullyFaithful
public import StacksFrontier.CategoryTheory.TwoFibreProduct.OverIso

/-!
# Change of base for the stack of proper flat algebraic spaces

Let `g : S ⟶ S'` be a morphism of a big fppf site. The stack `p'_{fp, flat, proper}` of Stacks 0D1D
over the big fppf site of `S` (`AlgebraicGeometry.cartesianProperFlatBasedCategory B S hS`) is the
base change along `S ⟶ S'` of the stack `p'_{fp, flat, proper}` over the big fppf site of `S'`:
read over `S'` by Construction A of Stacks 04X5, it is equivalent over `(Sch/S')_{fppf}` to the
2-fibre product `(Sch/S) ×_{(Sch/S')} Spaces'_{fp, flat, proper}`. The equivalence sends a family
`X ⟶ T` over a scheme `T ⟶ S` to `T ⟶ S ⟶ S'` with its factorization through `S` and the
lower-shriek extension `Λ X ⟶ Λ h_T = h_{(T ⟶ S ⟶ S')}` of the family (Stacks 03I5 (2)); it is
fully faithful and essentially surjective by Stacks 04SG (algebraic spaces over `S` are algebraic
spaces over `S'` with a morphism to `S`), finite presentation, flatness and properness not
depending on the base, and `Λ` preserving and reflecting fibre products.

Consequently algebraicity of `p'_{fp, flat, proper}` over `S'` gives algebraicity over `S`
(Stacks 04TF for the 2-fibre product, Stacks 04X5 to return to the site of `S`), and a
non-effective formal object over `S` shows that `p'_{fp, flat, proper}` over `S'` is not
algebraic (Stacks 07X8). This is the step "after base change to `Spec(ℂ)`" in the proof of
Stacks 0D1R.

## Main definitions

* `AlgebraicGeometry.CartesianProperFlatSpaces.relocalize`: a family over `S`, read over `S'`.
* `AlgebraicGeometry.ProperFlatChangeOfBase.BaseChange`: the 2-fibre product
  `(Sch/S) ×_{(Sch/S')} Spaces'_{fp, flat, proper}` over the big fppf site of `S'`.
* `AlgebraicGeometry.ProperFlatChangeOfBase.comparison` and
  `AlgebraicGeometry.ProperFlatChangeOfBase.equivalence`: the comparison functor from Construction
  A of `Spaces'_{fp, flat, proper}` over `S`, and the equivalence over the site of `S'` it is.

## Main results

* `AlgebraicGeometry.Stack.isAlgebraicStack_of_isAlgebraicStack_changeBase_of_largeHoms`:
  Construction A reflects algebraicity for categories with large hom-sets.
* `AlgebraicGeometry.isAlgebraicStack_cartesianProperFlatBasedCategory_of_changeBase`:
  `p'_{fp, flat, proper}` algebraic over `S'` implies algebraic over `S`.
* `AlgebraicGeometry.not_isAlgebraicStack_cartesianProperFlatBasedCategory_of_changeBase`:
  a non-effective formal object over `S` makes `p'_{fp, flat, proper}` over `S'` non-algebraic.

## References

* [Stacks Project, Tag 0D1D](https://stacks.math.columbia.edu/tag/0D1D)
* [Stacks Project, Tag 0D1R](https://stacks.math.columbia.edu/tag/0D1R)
* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
* [Stacks Project, Tag 04TF](https://stacks.math.columbia.edu/tag/04TF)
* [Stacks Project, Tag 04X5](https://stacks.math.columbia.edu/tag/04X5)
* [Stacks Project, Tag 07X8](https://stacks.math.columbia.edu/tag/07X8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry

/-- Discrete limits of presheaves on the big fppf site (instance search times out without this
shortcut). -/
local instance (priority := high) _root_.Stacks.AlgebraicGeometry.hasLimitsOfShape_discrete_presheaf_properFlatChangeOfBase
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (J : Type) :
    HasLimitsOfShape (Discrete J) ((Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  functorCategoryHasLimitsOfShape

namespace CartesianProperFlatSpaces

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S S' : Scheme.{u}} {hS : B.Contains S} {hS' : B.Contains S'}
  (g : B.obj hS ⟶ B.obj hS')

/-- The factorization through `S` of a scheme over `S`, read over `S'`. -/
def _root_.Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.point (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) : (Over.map g).obj T ⟶ Over.mk g :=
  Over.homMk T.hom

/-- Read over `S'`, a morphism of schemes over `S` commutes with the factorizations through
`S`. -/
@[reassoc]
theorem _root_.Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.map_comp_point {T T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (c : T ⟶ T') :
    (Over.map g).map c ≫ Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.point g T' = Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.point g T :=
  Over.OverMorphism.ext (Over.w c)

/-- The lower-shriek extension of the representable presheaf of `T`, read through
`Λ h_T ≅ h_{(T ⟶ S ⟶ S')}`, has as structural morphism the factorization of `T` through `S`. -/
theorem _root_.Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeYonedaIso_hom_app_comp_yoneda_map_point (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    (Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso g).hom.app T ≫ yoneda.map (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.point g T) =
      Stacks.CategoryTheory.OverShriek.viewStructureMap g (yoneda.obj T) := by
  ext W x
  rcases x with ⟨⟨ψ, s⟩, hψ⟩
  exact Over.OverMorphism.ext (Over.w s)

/-! ### Properties of the structure morphism across the lower-shriek extension -/

section Properties

variable {X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS}

/-- Finite presentation of `Λ t`, read with target `h_{(T ⟶ S ⟶ S')}`, is finite presentation
of `t`. -/
theorem _root_.Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.isFinitePresentation_relocalize_comp_iff (t : X ⟶ yoneda.obj T) :
    Stacks.AlgebraicGeometry.Space.IsFinitePresentation B S' hS'
        ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor g).map t ≫
          (Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso g).hom.app T) ↔
      Stacks.AlgebraicGeometry.Space.IsFinitePresentation B S hS t := by
  let ι := (Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso g).hom.app T
  let Λt := (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor g).map t
  refine Iff.trans ⟨fun h => Stacks.AlgebraicGeometry.Space.isFinitePresentation_of_arrowIso B S' hS' (Λt ≫ ι) Λt (𝟙 _)
      (inv ι) (by simp) h,
    fun h => Stacks.AlgebraicGeometry.Space.isFinitePresentation_of_arrowIso B S' hS' Λt (Λt ≫ ι) (𝟙 _) ι (by simp) h⟩ ?_
  exact and_congr (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_relocalizeMap_iff B S S' hS hS' g _ t)
    (and_congr (Stacks.AlgebraicGeometry.Space.isQuasiCompact_relocalize_iff B S hS S' hS' g t)
      (Stacks.AlgebraicGeometry.Space.isQuasiSeparated_relocalize_iff B S hS S' hS' g t))

/-- Flatness of `Λ t`, read with target `h_{(T ⟶ S ⟶ S')}`, is flatness of `t`. -/
theorem _root_.Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.isFlat_relocalize_comp_iff (t : X ⟶ yoneda.obj T) :
    Stacks.AlgebraicGeometry.Space.IsFlat B S' hS'
        ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor g).map t ≫
          (Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso g).hom.app T) ↔
      Stacks.AlgebraicGeometry.Space.IsFlat B S hS t :=
  (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_comp_iso_iff B S' hS' _ _ _).trans
    (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_relocalizeMap_iff B S S' hS hS' g _ t)

/-- Properness of `Λ t`, read with target `h_{(T ⟶ S ⟶ S')}`, is properness of `t`. -/
theorem _root_.Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.isProper_relocalize_comp_iff (hX : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS X) (t : X ⟶ yoneda.obj T) :
    Stacks.AlgebraicGeometry.Space.IsProper B S' hS'
        ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor g).map t ≫
          (Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso g).hom.app T) ↔
      Stacks.AlgebraicGeometry.Space.IsProper B S hS t :=
  (Stacks.AlgebraicGeometry.Space.isProper_comp_isIso_iff B S' hS' _ _).trans
    (Stacks.AlgebraicGeometry.Space.isProper_relocalize_iff B S hS S' hS' g hX (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T) t)

end Properties

/-! ### The functor `Spaces'_{fp, flat, proper}` over `S` to the one over `S'` -/

variable {g} in
/-- The structure morphism of the lower-shriek extension of a family, with target the
representable presheaf of its base read over `S'`. -/
abbrev _root_.Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase (x : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S hS) :
    (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor g).obj x.total ⟶ yoneda.obj ((Over.map g).obj x.base) :=
  (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor g).map x.toBase ≫
    (Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso g).hom.app x.base

/-- A family over a scheme `T` of the big fppf site of `S`, read over `S'`: the lower-shriek
extension of its total space over `T ⟶ S ⟶ S'`. -/
def _root_.Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeObj (x : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S hS) : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S' hS' :=
  Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.mk' ((Over.map g).obj x.base) ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor g).obj x.total)
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_viewOver B S S' hS hS' g _ x.isAlgebraicSpace_total)
    (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase (g := g) x)
    ((Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.isFinitePresentation_relocalize_comp_iff g x.toBase).2 x.isFinitePresentation_toBase)
    ((Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.isFlat_relocalize_comp_iff g x.toBase).2 x.isFlat_toBase)
    ((Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.isProper_relocalize_comp_iff g x.isAlgebraicSpace_total x.toBase).2 x.isProper_toBase)

/-- The cartesian square of a morphism of families, extended along `Λ`. -/
theorem _root_.Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.isPullback_relocalize {x y : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S hS} (φ : x ⟶ y) :
    IsPullback ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor g).map φ.hom.hom.left.hom)
      (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase (g := g) x) (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase (g := g) y)
      (yoneda.map ((Over.map g).map φ.hom.hom.right)) :=
  ((Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.isPullback_hom φ).map (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor g)).of_iso (Iso.refl _)
    (Iso.refl _) ((Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso g).app x.base)
    ((Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso g).app y.base) (by simp) (by simp) (by simp)
    ((Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso g).hom.naturality φ.hom.hom.right)

/-- **A family over `S`, read over `S'`.** The functor `Spaces'_{fp, flat, proper}` over `S` to
`Spaces'_{fp, flat, proper}` over `S'` given by the lower-shriek extension along `g : S ⟶ S'`
(Stacks 04SG). -/
def _root_.Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalize : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S hS ⥤ Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S' hS' where
  obj := Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeObj g
  map {x y} φ := Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.homOfIsPullback (x := Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeObj g x) (y := Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeObj g y)
    ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor g).map φ.hom.hom.left.hom)
    ((Over.map g).map φ.hom.hom.right) (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.isPullback_relocalize g φ)
  map_id x := Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.hom_ext' (by simp; rfl) (by simp; rfl)
  map_comp φ ψ := Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.hom_ext' (by simp; rfl) (by simp; rfl)

/-- The structure morphism of the lower-shriek extension of a family, followed by the
factorization of its base through `S`, is the structural morphism `Λ X ⟶ h_{(S ⟶ S')}`. -/
@[reassoc]
theorem _root_.Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase_comp_point (x : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S hS) :
    Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase (g := g) x ≫ yoneda.map (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.point g x.base) =
      Stacks.CategoryTheory.OverShriek.viewStructureMap g x.total := by
  rw [Category.assoc, Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeYonedaIso_hom_app_comp_yoneda_map_point]
  ext W s
  rfl

/-- A family over `S` whose lower-shriek extension is identified with a family over `S'`, on
total spaces and on bases compatibly with the structure morphisms, is isomorphic to it after
`relocalize g`. -/
def _root_.Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeIsoOfIso (z : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S hS)
    (Y : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S' hS')
    (eX : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor g).obj z.total ≅ Y.total)
    (θ : (Over.map g).obj z.base ≅ Y.base)
    (h : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase (g := g) z = eX.hom ≫ Y.toBase ≫ yoneda.map θ.inv) :
    (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalize g).obj z ≅ Y :=
  have sq₁ : IsPullback eX.hom (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase (g := g) z) Y.toBase (yoneda.map θ.hom) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [h]
      simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id]⟩
  have sq₂ : IsPullback eX.inv Y.toBase (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase (g := g) z) (yoneda.map θ.inv) :=
    IsPullback.of_horiz_isIso ⟨by rw [h, Iso.inv_hom_id_assoc]⟩
  { hom := Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.homOfIsPullback (x := Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeObj g z) eX.hom θ.hom sq₁
    inv := Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.homOfIsPullback (y := Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeObj g z) eX.inv θ.inv sq₂
    hom_inv_id := Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.hom_ext' eX.hom_inv_id θ.hom_inv_id
    inv_hom_id := Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.hom_ext' eX.inv_hom_id θ.inv_hom_id }

/-- The map of bases of `relocalizeIsoOfIso` is `θ`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeIsoOfIso_hom_right (z : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S hS)
    (Y : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S' hS')
    (eX : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor g).obj z.total ≅ Y.total)
    (θ : (Over.map g).obj z.base ≅ Y.base)
    (h : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase (g := g) z = eX.hom ≫ Y.toBase ≫ yoneda.map θ.inv) :
    (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeIsoOfIso g z Y eX θ h).hom.hom.hom.right = θ.hom :=
  rfl

/-- `relocalize g` lies strictly over `Over.map g`. -/
theorem _root_.Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalize_comp_projection :
    Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalize g ⋙ Stacks.AlgebraicGeometry.cartesianProperFlatProjection B S' hS' =
      Stacks.AlgebraicGeometry.cartesianProperFlatProjection B S hS ⋙ Over.map g :=
  rfl

end CartesianProperFlatSpaces

/-! ### The comparison with the base change of `Spaces'_{fp, flat, proper}` over `S'` -/

/-- A morphism of a category lying over an identity for the identity functor is an `eqToHom`. -/
theorem _root_.Stacks.AlgebraicGeometry.eq_eqToHom_of_isHomLift_id {C : Type*} [Category C] {X Y U : C} (f : X ⟶ Y)
    (hX : X = U) (hY : Y = U) [h : (𝟭 C).IsHomLift (𝟙 U) f] :
    f = eqToHom (hX.trans hY.symm) := by
  subst hY
  subst hX
  exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (𝟭 C) X X (𝟙 X) f h).symm.trans
    (eqToHom_refl _ _).symm

/-- A composite of `eqToHom`s from an object to itself is the identity. -/
theorem _root_.Stacks.AlgebraicGeometry.id_eq_eqToHom_comp_comp {C : Type*} [Category C] {U A A' A'' : C} (a : U = A)
    (b : A = A') (c : A' = A'') (d : A'' = U) :
    𝟙 U = eqToHom a ≫ (eqToHom b ≫ eqToHom c) ≫ eqToHom d := by
  subst a b c
  simp

namespace ProperFlatChangeOfBase

open CartesianProperFlatSpaces

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S S' : Scheme.{u}} {hS : B.Contains S} {hS' : B.Contains S'}
  (g : B.obj hS ⟶ B.obj hS')

/-- The lower-shriek extension along `g`. -/
local notation "Λ" => Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor g

/-- `Λ h_T ≅ h_{(T ⟶ S ⟶ S')}`. -/
local notation "ι" => Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso g

/-- The 2-fibre product `(Sch/S) ×_{(Sch/S')} Spaces'_{fp, flat, proper}` over the big fppf site
of `S'`, where `Sch/S` is the big fppf site of `S` read over `S'` along `g`: the base change of
`p'_{fp, flat, proper}` over `S'` along `S ⟶ S'`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.BaseChange :=
  Stacks.CategoryTheory.TwoFibreProductOver (Over.forget (Over.mk g)) (Stacks.AlgebraicGeometry.cartesianProperFlatProjection B S' hS')
    (𝟭 (Stacks.AlgebraicGeometry.BigFppfOver B S' hS')) (Over.forget (Over.mk g)) (Stacks.AlgebraicGeometry.cartesianProperFlatProjection B S' hS')

/-- `ProperFlatChangeOfBase.BaseChange g` as a category over the big fppf site of `S'`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.baseChangeBased : BasedCategory (Stacks.AlgebraicGeometry.BigFppfOver B S' hS') :=
  BasedCategory.ofFunctor (Stacks.CategoryTheory.TwoFibreProductOver.structureFunctor (Over.forget (Over.mk g))
    (Stacks.AlgebraicGeometry.cartesianProperFlatProjection B S' hS') (𝟭 (Stacks.AlgebraicGeometry.BigFppfOver B S' hS'))
    (Over.forget (Over.mk g)) (Stacks.AlgebraicGeometry.cartesianProperFlatProjection B S' hS'))

/-- A family over a scheme `T` over `S`, as an object of the base change: the scheme `T` over
`S'` with its factorization through `S`, and the family read over `S'`. -/
def _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonObj (z : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S hS) : Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.BaseChange g where
  base := (Over.map g).obj z.base
  x := Over.mk (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.point g z.base)
  y := (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalize g).obj z
  hx := rfl
  hy := rfl
  iso := Iso.refl _
  vertical := IsHomLift.id rfl

/-- A morphism of families over `S`, as a morphism of the base change. -/
def _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonMap {z₁ z₂ : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S hS} (φ : z₁ ⟶ z₂) :
    Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonObj g z₁ ⟶ Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonObj g z₂ where
  hbase := (Over.map g).map φ.hom.hom.right
  a := Over.homMk ((Over.map g).map φ.hom.hom.right) (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.map_comp_point g _)
  b := (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalize g).map φ
  ha := IsHomLift.map (p := Over.forget (Over.mk g))
    (Over.homMk ((Over.map g).map φ.hom.hom.right) (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.map_comp_point g _) :
      Over.mk (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.point g z₁.base) ⟶ Over.mk (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.point g z₂.base))
  hb := IsHomLift.map (p := Stacks.AlgebraicGeometry.cartesianProperFlatProjection B S' hS') ((Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalize g).map φ)
  w := by
    change (Over.map g).map φ.hom.hom.right ≫ 𝟙 _ = 𝟙 _ ≫ (Over.map g).map φ.hom.hom.right
    simp

/-- **The comparison functor** from Construction A of `Spaces'_{fp, flat, proper}` over `S` to
the base change of `Spaces'_{fp, flat, proper}` over `S'` along `S ⟶ S'`, over the big fppf
site of `S'`. -/
def _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparison :
    Stacks.AlgebraicGeometry.Stack.changeBase B S S' hS hS' g (Stacks.AlgebraicGeometry.cartesianProperFlatBasedCategory B S hS) ⥤ᵇ
      Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.baseChangeBased g where
  obj := Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonObj g
  map := Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonMap g
  map_id z := Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
    (Over.OverMorphism.ext (by
      change (Over.map g).map (𝟙 z.base) = 𝟙 _
      exact (Over.map g).map_id _))
    ((Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalize g).map_id z)
  map_comp φ ψ := Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
    (Over.OverMorphism.ext (by
      change (Over.map g).map (φ.hom.hom.right ≫ ψ.hom.hom.right) = _
      exact (Over.map g).map_comp _ _))
    ((Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalize g).map_comp φ ψ)
  w := rfl

/-- The comparison functor is faithful: a morphism of families over `S` is determined by its
lower-shriek extension, `Λ` and `Over.map g` being faithful. -/
instance _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparison_faithful : (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparison g).toFunctor.Faithful where
  map_injective {z₁ z₂} φ ψ h := by
    change Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonMap g φ = Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonMap g ψ at h
    have hb : (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalize g).map φ = (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalize g).map ψ :=
      congrArg Stacks.CategoryTheory.TwoFibreProductOver.Hom.b h
    have hl : (Λ).map φ.hom.hom.left.hom =
        (Λ).map ψ.hom.hom.left.hom :=
      congrArg (fun m => m.hom.hom.left.hom) hb
    have hr : (Over.map g).map φ.hom.hom.right = (Over.map g).map ψ.hom.hom.right :=
      congrArg (fun m => m.hom.hom.right) hb
    have := Stacks.AlgebraicGeometry.relocalizePresheaf_faithful g
    have hr' := congrArg CommaMorphism.left hr
    exact Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.hom_ext' ((Λ).map_injective hl)
      (Over.OverMorphism.ext hr')

/-- The square of a morphism of the base change between two families read over `S'` reads, on
structure morphisms, as a factorization through `S`: the lower-shriek extension of the morphism of
total spaces commutes with the structural morphisms to `h_{(S ⟶ S')}`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comp_viewStructureMap_of_comp {z₁ z₂ : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S hS}
    (β : (Λ).obj z₁.total ⟶
      (Λ).obj z₂.total) (c : z₁.base ⟶ z₂.base)
    (hβ : β ≫ Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase (g := g) z₂ =
      Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase (g := g) z₁ ≫ yoneda.map ((Over.map g).map c)) :
    β ≫ Stacks.CategoryTheory.OverShriek.viewStructureMap g z₂.total = Stacks.CategoryTheory.OverShriek.viewStructureMap g z₁.total := by
  rw [← Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase_comp_point, ← Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase_comp_point, ← Category.assoc, hβ,
    Category.assoc, ← Functor.map_comp, Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.map_comp_point]

/-- The comparison functor is full: a morphism of the base change has a factorization through
`S` of its morphism of bases, and its morphism of total spaces commutes with the structural
morphisms to `h_{(S ⟶ S')}`, so it is the lower-shriek extension of a morphism of total spaces
over `S` (Stacks 04SG), whose square is cartesian because `Λ` reflects fibre products. -/
theorem _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparison_map_surjective {z₁ z₂ : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S hS}
    (m : Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonObj g z₁ ⟶ Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonObj g z₂) : ∃ φ : z₁ ⟶ z₂, Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonMap g φ = m := by
    have hm_a : m.hbase = m.a.left :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (Over.forget (Over.mk g)) (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonObj g z₁).x
        (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonObj g z₂).x m.hbase m.a m.ha
    have hm_b : m.b.hom.hom.right = m.hbase :=
      @Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.hom_right_eq _ _ _ _ _ m.hbase m.b m.hb
    have hw := congrArg CommaMorphism.left (Over.w m.a)
    let c : z₁.base ⟶ z₂.base := Over.homMk m.a.left.left hw
    have hc : (Over.map g).map c = m.a.left := Over.OverMorphism.ext rfl
    have hbc : m.b.hom.hom.right = (Over.map g).map c := by rw [hm_b, hm_a, hc]
    let β : (Λ).obj z₁.total ⟶ (Λ).obj z₂.total := m.b.hom.hom.left.hom
    have hsq : IsPullback β (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase (g := g) z₁) (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase (g := g) z₂)
        (yoneda.map ((Over.map g).map c)) := by
      have h := Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.isPullback_hom m.b
      rw [hbc] at h
      exact h
    obtain ⟨α, hα⟩ := Stacks.AlgebraicGeometry.Space.exists_map_eq_of_comp_viewStructureMap B hS hS' g β
      (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comp_viewStructureMap_of_comp g β c hsq.w)
    have := Stacks.AlgebraicGeometry.relocalizePresheaf_faithful g
    have hn : (Λ).map (yoneda.map c) ≫ (ι).hom.app z₂.base =
        (ι).hom.app z₁.base ≫ yoneda.map ((Over.map g).map c) :=
      (ι).hom.naturality c
    have hcomm : α ≫ z₂.toBase = z₁.toBase ≫ yoneda.map c := by
      refine (Λ).map_injective ?_
      rw [← Iso.cancel_iso_hom_right _ _ ((ι).app z₂.base)]
      calc (Λ).map (α ≫ z₂.toBase) ≫ (ι).hom.app z₂.base
          = β ≫ ((Λ).map z₂.toBase ≫ (ι).hom.app z₂.base) := by
            rw [Functor.map_comp, Category.assoc, hα]
        _ = ((Λ).map z₁.toBase ≫ (ι).hom.app z₁.base) ≫ yoneda.map ((Over.map g).map c) := hsq.w
        _ = (Λ).map (z₁.toBase ≫ yoneda.map c) ≫ (ι).hom.app z₂.base := by
            rw [Functor.map_comp]
            simp only [Category.assoc]
            rw [hn]
    have hΛsq : IsPullback ((Λ).map α) ((Λ).map z₁.toBase) ((Λ).map z₂.toBase)
        ((Λ).map (yoneda.map c)) := by
      rw [hα]
      refine hsq.of_iso (Iso.refl _) (Iso.refl _) ((ι).app z₁.base).symm ((ι).app z₂.base).symm
        (by simp) (by simp [Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase]) (by simp [Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeToBase]) ?_
      rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact hn.symm
    have := Stacks.AlgebraicGeometry.relocalizePresheaf_reflectsPullbacks g
    have hαsq : IsPullback α z₁.toBase z₂.toBase (yoneda.map c) :=
      IsPullback.of_map Λ hcomm hΛsq
    exact ⟨Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.homOfIsPullback α c hαsq, Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
      (Over.OverMorphism.ext hc) (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.hom_ext' hα hbc.symm)⟩

/-- The comparison functor is full. -/
instance _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparison_full : (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparison g).toFunctor.Full where
  map_surjective m := Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparison_map_surjective g m

/-- Every object of the base change is isomorphic to one in the image of the comparison: a
family over `S'` with a factorization of its base through `S` is the lower-shriek extension of a
family over `S` (Stacks 04SG). -/
theorem _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.exists_comparisonObj_iso (y : Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.BaseChange g) :
    ∃ (z : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S hS) (e : Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonObj g z ≅ y),
      (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.baseChangeBased g).p.IsHomLift (𝟙 y.base) e.hom := by
    let Y := y.y
    let ψ : Y.base ⟶ Over.mk g := y.iso.inv ≫ y.x.hom
    let T : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Over.mk ψ.left
    let θ : (Over.map g).obj T ≅ Y.base :=
      Over.isoMk (Iso.refl _) (by rw [Iso.refl_hom, Category.id_comp]; exact (Over.w ψ).symm)
    have hθψ : θ.inv ≫ Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.point g T = ψ := Over.OverMorphism.ext (by simp [θ, Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.point, T])
    let X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S' hS' := ⟨Y.total, Y.isAlgebraicSpace_total⟩
    let f : X ⟶ Stacks.AlgebraicGeometry.schemeSpace (Over.mk g) := ObjectProperty.homMk (Y.toBase ≫ yoneda.map ψ)
    obtain ⟨XT, e, he⟩ := Stacks.AlgebraicGeometry.Space.exists_relocalizeSpace_iso B hS hS' g X f
    let eX : (Λ).obj XT.obj ≅ Y.total := (ObjectProperty.ι _).mapIso e
    let k : (Λ).obj XT.obj ⟶ (Λ).obj (yoneda.obj T) :=
      eX.hom ≫ Y.toBase ≫ yoneda.map θ.inv ≫ (ι).inv.app T
    have hk : k ≫ Stacks.CategoryTheory.OverShriek.viewStructureMap g (yoneda.obj T) =
        Stacks.CategoryTheory.OverShriek.viewStructureMap g XT.obj := by
      rw [← Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeYonedaIso_hom_app_comp_yoneda_map_point]
      simp only [k, Category.assoc, Iso.inv_hom_id_app_assoc]
      rw [← Functor.map_comp, hθψ]
      exact (congrArg (fun φ => φ.hom) he).trans
        (Stacks.AlgebraicGeometry.Space.relocalizeHom_comp_relocalizeBaseHom B hS hS' g XT.property _)
    obtain ⟨t, ht⟩ := Stacks.AlgebraicGeometry.Space.exists_map_eq_of_comp_viewStructureMap B hS hS' g k hk
    have hΛ : (Λ).map t ≫ (ι).hom.app T = eX.hom ≫ Y.toBase ≫ yoneda.map θ.inv := by
      rw [ht]
      simp [k]
    have hw : eX.inv ≫ ((Λ).map t ≫ (ι).hom.app T) = Y.toBase ≫ yoneda.map θ.inv := by
      rw [hΛ, Iso.inv_hom_id_assoc]
    have hfp : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B S hS t :=
      (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.isFinitePresentation_relocalize_comp_iff g t).1
        (Stacks.AlgebraicGeometry.Space.isFinitePresentation_of_arrowIso B S' hS' Y.toBase _ eX.inv
          (yoneda.map θ.inv) hw Y.isFinitePresentation_toBase)
    have hfl : Stacks.AlgebraicGeometry.Space.IsFlat B S hS t := by
      refine (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.isFlat_relocalize_comp_iff g t).1 ?_
      change Stacks.AlgebraicGeometry.Space.IsFlat B S' hS' ((Λ).map t ≫ (ι).hom.app T)
      rw [hΛ]
      exact (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iso_comp_iff B S' hS' _ eX.hom _).2
        ((Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_comp_iso_iff B S' hS' _ Y.toBase _).2 Y.isFlat_toBase)
    have hpr : Stacks.AlgebraicGeometry.Space.IsProper B S hS t :=
      (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.isProper_relocalize_comp_iff g XT.property t).1
        (Stacks.AlgebraicGeometry.Space.isProper_of_arrowIso B S' hS' Y.toBase _ eX.inv (yoneda.map θ.inv) hw
          Y.isProper_toBase)
    let i : Over.mk (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.point g T) ≅ y.x :=
      Over.isoMk (θ ≪≫ y.iso.symm)
        ((Category.assoc _ _ _).trans ((congrArg (θ.hom ≫ ·) hθψ.symm).trans
          (θ.hom_inv_id_assoc _)))
    have hv := y.vertical
    have hiso : y.iso.hom = eqToHom (y.hx.trans y.hy.symm) :=
      @Stacks.AlgebraicGeometry.eq_eqToHom_of_isHomLift_id _ _ _ _ _ y.iso.hom y.hx y.hy y.vertical
    have hinv : y.iso.inv = eqToHom (y.hx.trans y.hy.symm).symm :=
      Iso.inv_ext (by rw [hiso]; exact eqToHom_trans _ _ |>.trans (eqToHom_refl _ _))
    have hT : (Over.map g).obj T = Y.base := by
      change Over.mk (ψ.left ≫ g) = Y.base
      have h : ψ.left ≫ g = Y.base.hom := Over.w ψ
      rw [h]
      rfl
    have hθ : θ.hom = eqToHom hT :=
      Over.OverMorphism.ext (by rw [Over.eqToHom_left]; exact (eqToHom_refl _ _).symm)
    refine ⟨Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.mk' T XT.obj XT.property t hfp hfl hpr, Stacks.CategoryTheory.TwoFibreProductOver.isoMk i
      (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.relocalizeIsoOfIso g (Stacks.AlgebraicGeometry.CartesianProperFlatSpaces.mk' T XT.obj XT.property t hfp hfl hpr) Y eX θ hΛ) ?_ ?_, ?_⟩
    · change 𝟙 _ ≫ θ.hom ≫ eqToHom y.hy = 𝟙 _ ≫ (θ.hom ≫ y.iso.inv) ≫ eqToHom y.hx
      rw [hinv, Category.id_comp, Category.id_comp]
      exact (congrArg (θ.hom ≫ ·) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _).symm
    · change (θ.hom ≫ y.iso.inv) ≫ y.iso.hom = 𝟙 _ ≫ θ.hom
      exact (Category.assoc _ _ _).trans ((congrArg (θ.hom ≫ ·) y.iso.inv_hom_id).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    · refine Stacks.CategoryTheory.TwoFibreProductOver.structureFunctor_isHomLift _ (𝟙 y.base) ?_
      refine IsHomLift.of_fac (p := Over.forget (Over.mk g)) (𝟙 y.base) i.hom (hT.trans y.hy)
        y.hx ?_
      change 𝟙 y.base = eqToHom (hT.trans y.hy).symm ≫ (θ.hom ≫ y.iso.inv) ≫ eqToHom y.hx
      rw [hθ, hinv]
      exact Stacks.AlgebraicGeometry.id_eq_eqToHom_comp_comp _ _ _ _

/-- Every object of the base change is isomorphic to one in the image of the comparison. -/
instance _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparison_essSurj : (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparison g).toFunctor.EssSurj where
  mem_essImage y :=
    let ⟨z, e, _⟩ := Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.exists_comparisonObj_iso g y
    ⟨z, ⟨e⟩⟩

/-- The preimage, under the comparison, of an object of the base change. -/
def _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.preimageObj (y : Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.BaseChange g) : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S hS :=
  (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.exists_comparisonObj_iso g y).choose

/-- The vertical isomorphism from the image of `preimageObj g y` to `y`. -/
def _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.preimageIso (y : Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.BaseChange g) : Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparisonObj g (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.preimageObj g y) ≅ y :=
  (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.exists_comparisonObj_iso g y).choose_spec.choose

/-- `preimageIso g y` lies over the identity of the base of `y`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.isHomLift_preimageIso (y : Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.BaseChange g) :
    (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.baseChangeBased g).p.IsHomLift (𝟙 ((Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.baseChangeBased g).p.obj y)) (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.preimageIso g y).hom :=
  (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.exists_comparisonObj_iso g y).choose_spec.choose_spec

/-- **Construction A of `Spaces'_{fp, flat, proper}` over `S` is equivalent, over the big fppf
site of `S'`, to the base change `(Sch/S) ×_{(Sch/S')} Spaces'_{fp, flat, proper}` of
`Spaces'_{fp, flat, proper}` over `S'` along `S ⟶ S'`.** -/
def _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.equivalence :
    Stacks.CategoryTheory.BasedCategory.Equivalence
      (Stacks.AlgebraicGeometry.Stack.changeBase B S S' hS hS' g (Stacks.AlgebraicGeometry.cartesianProperFlatBasedCategory B S hS))
      (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.baseChangeBased g) :=
  Stacks.CategoryTheory.BasedCategory.Equivalence.ofFullyFaithfulLift (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.comparison g)
    (Functor.FullyFaithful.ofFullyFaithful _) (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.preimageObj g) (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.preimageIso g)
    (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.isHomLift_preimageIso g)

/-- The base change of an algebraic stack `Spaces'_{fp, flat, proper}` over `S'` along `S ⟶ S'`
is an algebraic stack over `S'` (Stacks 04TF). -/
theorem _root_.Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.isAlgebraicStack_baseChangeBased
    (h : Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, w} B S' hS' (Stacks.AlgebraicGeometry.cartesianProperFlatBasedCategory B S' hS')) :
    Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, w} B S' hS' (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.baseChangeBased g) := by
  have := Stacks.AlgebraicGeometry.Stack.locallySmall_of_isAlgebraicStack B S' hS' h
  obtain ⟨_hTfib, hTst, hTdiag, _hTatlas⟩ := Stacks.AlgebraicGeometry.Stack.isAlgebraicStack_terminal.{u, w} B S' hS'
  exact Stacks.AlgebraicGeometry.Stack.isAlgebraicStack_twoFibreProduct_of_locallySmall B S' hS'
    (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S' hS' (Over.mk g)).val
    (Stacks.AlgebraicGeometry.cartesianProperFlatBasedCategory B S' hS') (BasedCategory.ofFunctor (𝟭 _))
    ⟨Over.forget (Over.mk g), Functor.comp_id _⟩
    ⟨Stacks.AlgebraicGeometry.cartesianProperFlatProjection B S' hS', Functor.comp_id _⟩ hTst hTdiag
    (Stacks.AlgebraicGeometry.Stack.isAlgebraicStack_schemeFibredCategory.{u, w} B S' hS' (Over.mk g)) h

end ProperFlatChangeOfBase

/-! ### Algebraicity across a change of base -/

/-- **Construction A reflects algebraicity, for categories with large morphisms.** A category over
the big fppf site of `S` whose image under Construction A along `g : S ⟶ S'` is an algebraic
stack over `S'` is an algebraic stack over `S`. This is
`AlgebraicGeometry.Stack.isAlgebraicStack_changeBase_iff` (Stacks 04X5) for categories whose
morphisms live one universe up, through their shrunken forms. -/
theorem _root_.Stacks.AlgebraicGeometry.Stack.isAlgebraicStack_of_isAlgebraicStack_changeBase_of_largeHoms
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S S' : Scheme.{u}} {hS : B.Contains S} {hS' : B.Contains S'}
    (g : B.obj hS ⟶ B.obj hS') (𝒳 : BasedCategory.{v, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS))
    (h : Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, w} B S' hS' (Stacks.AlgebraicGeometry.Stack.changeBase B S S' hS hS' g 𝒳)) :
    Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, w} B S hS 𝒳 := by
  have hls : LocallySmall.{u} (Stacks.AlgebraicGeometry.Stack.changeBase B S S' hS hS' g 𝒳).obj :=
    Stacks.AlgebraicGeometry.Stack.locallySmall_of_isAlgebraicStack B S' hS' h
  have : LocallySmall.{u} 𝒳.obj := hls
  have h₁ : Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, w} B S' hS'
      (Stacks.AlgebraicGeometry.Stack.changeBase B S S' hS hS' g (Stacks.CategoryTheory.BasedCategory.shrinkHoms 𝒳)) :=
    (Stacks.AlgebraicGeometry.Stack.isAlgebraicStack_shrinkHoms_iff B S' hS' (Stacks.AlgebraicGeometry.Stack.changeBase B S S' hS hS' g 𝒳)).2 h
  exact (Stacks.AlgebraicGeometry.Stack.isAlgebraicStack_shrinkHoms_iff B S hS 𝒳).1
    ((Stacks.AlgebraicGeometry.Stack.isAlgebraicStack_changeBase_iff B S S' hS hS' g (Stacks.CategoryTheory.BasedCategory.shrinkHoms 𝒳)).1 h₁)

/-- **Algebraicity of `Spaces'_{fp, flat, proper}` is inherited by every smaller base.** If the
stack `p'_{fp, flat, proper}` of finitely presented, flat and proper algebraic spaces over the big
fppf site of `S'` is an algebraic stack, then so is the stack `p'_{fp, flat, proper}` over the big
fppf site of any `S` with a morphism `S ⟶ S'` of the site. The latter is, after Construction A
(Stacks 04X5), the base change of the former along `S ⟶ S'`, which is algebraic by Stacks 04TF. -/
theorem _root_.Stacks.AlgebraicGeometry.isAlgebraicStack_cartesianProperFlatBasedCategory_of_changeBase
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S S' : Scheme.{u}} {hS : B.Contains S} {hS' : B.Contains S'}
    (g : B.obj hS ⟶ B.obj hS')
    (h : Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, w} B S' hS' (Stacks.AlgebraicGeometry.cartesianProperFlatBasedCategory B S' hS')) :
    Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, w} B S hS (Stacks.AlgebraicGeometry.cartesianProperFlatBasedCategory B S hS) :=
  Stacks.AlgebraicGeometry.Stack.isAlgebraicStack_of_isAlgebraicStack_changeBase_of_largeHoms g _
    ((Stacks.AlgebraicGeometry.Stack.isAlgebraicStack_iff_of_equivalence B S' hS' (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.equivalence g)).2
      (Stacks.AlgebraicGeometry.ProperFlatChangeOfBase.isAlgebraicStack_baseChangeBased g h))

/-- **A non-effective formal object over a smaller base shows that `Spaces'_{fp, flat, proper}` is
not algebraic.** If the stack `p'_{fp, flat, proper}` over the big fppf site of `S` has a formal
object (Stacks 07X3) which is not effective (Stacks 07X7), and `S ⟶ S'` is a morphism of the site,
then `p'_{fp, flat, proper}` over the big fppf site of `S'` is not an algebraic stack: otherwise
its base change to `S` would be (`isAlgebraicStack_cartesianProperFlatBasedCategory_of_changeBase`),
and every formal object of an algebraic stack is effective (Stacks 07X8). -/
theorem _root_.Stacks.AlgebraicGeometry.not_isAlgebraicStack_cartesianProperFlatBasedCategory_of_changeBase
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S S' : Scheme.{u}} {hS : B.Contains S} {hS' : B.Contains S'}
    (g : B.obj hS ⟶ B.obj hS')
    (ξ : Stacks.Deformation.Artin.FormalObject B S hS (Stacks.AlgebraicGeometry.cartesianProperFlatProjection B S hS))
    (hξ : ¬ Stacks.Deformation.Artin.FormalObject.IsEffective B S hS
      (Stacks.AlgebraicGeometry.cartesianProperFlatProjection B S hS)
      (Stacks.AlgebraicGeometry.cartesianProperFlatProjection_isFiberedInGroupoids B S hS) ξ) :
    ¬ Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, w} B S' hS' (Stacks.AlgebraicGeometry.cartesianProperFlatBasedCategory B S' hS') :=
  fun h => Stacks.AlgebraicGeometry.not_isAlgebraicStack_cartesianProperFlatProjection_of_not_isEffective.{u, w} B S hS ξ hξ
    (Stacks.AlgebraicGeometry.isAlgebraicStack_cartesianProperFlatBasedCategory_of_changeBase g h)

end AlgebraicGeometry

end
