module

public import StacksFrontier.AlgebraicGeometry.Quot.PicardAmpleLocus
public import StacksFrontier.AlgebraicGeometry.Quot.PicardStackOpenInCoherentStack
public import StacksFrontier.AlgebraicGeometry.Quot.PolarizedFamiliesForget
public import StacksFrontier.AlgebraicGeometry.Spaces.ChowTwistWitness
public import StacksFrontier.AlgebraicGeometry.Spaces.Descent.ModuleFiniteness
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeAmpleOverScheme
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedZariskiModulePullback

/-!
# The polarized family attached to a relatively ample object of a Picard stack

Let `X₀ ⟶ V₀` be a finitely presented, flat and proper family of algebraic spaces over a scheme
`V₀` of the big fppf site of `Spec(ℤ)`, that is an object of `Spaces'_{fp, flat, proper}`. An
object of `Picardstack_{X₀/V₀}` is a scheme `T` over `V₀` together with an invertible module `L`
on `X_T = X₀ ×_{V₀} T`. When `L` is ample on `X_T/T` (Stacks 0D31), `X_T` is a scheme `Z` by
Stacks 0D32, and the restriction of `L` to `Z` is an invertible module, relatively ample for the
morphism `Z ⟶ T`; the structure morphism is proper, flat and of finite presentation because it is
a base change of `X₀ ⟶ V₀`. So `(Z ⟶ T, L|_Z)` is a polarized family of Stacks 0D1M.

This is the object half of the comparison, in the proof of Stacks 0D41, of the 2-fibre product
`(Sch/V₀) ×_{Spaces'} Polarized` with the relatively ample locus of `Picardstack_{X₀/V₀}`.

## Main definitions

* `AlgebraicGeometry.properFlatCoherentSituation`: the standing data of Situation 08KB attached
  to an object of `Spaces'_{fp, flat, proper}`, and
  `AlgebraicGeometry.properFlatPicardSituation` the Picard situation it determines.
* `AlgebraicGeometry.integerNormIso`: an object of the big fppf site of the terminal scheme is
  the object `AlgebraicGeometry.schemeOverIntegers` attaches to its underlying scheme.
* `AlgebraicGeometry.ampleModel` and `AlgebraicGeometry.ampleModelIso`: the scheme `Z` with
  `yoneda Z ≅ X_T`, normalized to the form `AlgebraicGeometry.schemeOverIntegers` produces.
* `AlgebraicGeometry.ampleModelModule`: the module on `yoneda Z` of an ample object, and
  `AlgebraicGeometry.ampleModelLineBundle` its reading on the scheme `Z`.
* `AlgebraicGeometry.amplePolarizedFamily`: the polarized family `(Z ⟶ T, L|_Z)`.

## Main results

* `AlgebraicGeometry.isProper_toScheme_map_of_isProperFlat_yoneda_map` and its companions: a
  morphism of the site whose Yoneda image is proper, flat and of finite presentation is so as a
  morphism of schemes.

## References

* [Stacks Project, Tag 0D41](https://stacks.math.columbia.edu/tag/0D41)
* [Stacks Project, Tag 0D32](https://stacks.math.columbia.edu/tag/0D32)
* [Stacks Project, Tag 0D1M](https://stacks.math.columbia.edu/tag/0D1M)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}}

/-! ### Transferring properties from represented morphisms to morphisms of schemes -/

section Transfer

variable {S : Scheme.{u}} {hS : B.Contains S}

/-- A morphism of the site whose Yoneda image is of finite presentation and proper is of finite
presentation as a morphism of schemes: local finite presentation is a chart condition (Stacks
03MJ), and quasi-compactness and quasi-separatedness come from properness. -/
theorem _root_.Stacks.AlgebraicGeometry.finitePresentation_toScheme_map_of_yoneda_map {U V : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (m : U ⟶ V)
    (hfp : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B S hS (yoneda.map m))
    (hpr : Stacks.AlgebraicGeometry.Space.IsProper B S hS (yoneda.map m)) :
    Stacks.AlgebraicGeometry.FinitePresentation ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map m) := by
  have hp : _root_.AlgebraicGeometry.IsProper ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map m) :=
    Stacks.AlgebraicGeometry.Space.isProper_toScheme_map_of_isProper_yoneda_map B S hS m hpr
  exact Stacks.AlgebraicGeometry.FinitePresentation.mk
    ((Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      Stacks.AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget m).1 hfp.1)
    inferInstance inferInstance

end Transfer

/-! ### The Picard situation of a family of `Spaces'_{fp, flat, proper}` -/

section Situation

/-- An object of the big fppf site of the terminal scheme is the object
`AlgebraicGeometry.schemeOverIntegers` attaches to its underlying scheme: two morphisms to the
terminal scheme agree. -/
def _root_.Stacks.AlgebraicGeometry.integerNormIso (V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    (Stacks.AlgebraicGeometry.schemeOverIntegers B).obj V.left ≅ V :=
  Over.isoMk (Iso.refl _) (ObjectProperty.hom_ext _ (specULiftZIsTerminal.hom_ext _ _))

/-- The underlying morphism of `AlgebraicGeometry.integerNormIso` is the identity. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.integerNormIso_hom_left (V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    (Stacks.AlgebraicGeometry.integerNormIso V).hom.left = 𝟙 _ :=
  rfl

/-- The underlying morphism of the inverse of `AlgebraicGeometry.integerNormIso` is the
identity. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.integerNormIso_inv_left (V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    (Stacks.AlgebraicGeometry.integerNormIso V).inv.left = 𝟙 _ :=
  rfl

variable (X₀ : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)

/-- The standing data of Situation 08KB attached to an object `X₀ ⟶ V₀` of
`Spaces'_{fp, flat, proper}`: the morphism of algebraic spaces from `X₀` to the algebraic space
`V₀` represents. -/
def _root_.Stacks.AlgebraicGeometry.properFlatCoherentSituation : Stacks.AlgebraicGeometry.Space.CoherentSituation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase where
  X := X₀.obj.obj.left
  Y := Stacks.AlgebraicGeometry.schemeSpace X₀.obj.obj.right
  f := Stacks.AlgebraicGeometry.commaHomAsSpaceMap X₀.obj.obj
  finitePresentation := X₀.obj.property.1

/-- The structure morphism of the standing data is flat. -/
theorem _root_.Stacks.AlgebraicGeometry.properFlatCoherentSituation_isFlat :
    Stacks.AlgebraicGeometry.Space.IsFlat B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.properFlatCoherentSituation X₀).f.hom :=
  X₀.obj.property.2.1

/-- The structure morphism of the standing data is proper. -/
theorem _root_.Stacks.AlgebraicGeometry.properFlatCoherentSituation_isProper :
    Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.properFlatCoherentSituation X₀).f.hom :=
  X₀.obj.property.2.2

/-- The Picard situation of an object `X₀ ⟶ V₀` of `Spaces'_{fp, flat, proper}`. -/
abbrev _root_.Stacks.AlgebraicGeometry.properFlatPicardSituation : Stacks.AlgebraicGeometry.Space.PicardSituation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase :=
  (Stacks.AlgebraicGeometry.properFlatCoherentSituation X₀).toPicardSituation

end Situation

/-! ### The scheme model of a relatively ample object -/

section Model

variable {X₀ : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}

local notation "s₀" => Stacks.AlgebraicGeometry.properFlatPicardSituation X₀

/-- The base change `X_T ⟶ T` of the family along a test scheme is of finite presentation, flat
and proper. -/
theorem _root_.Stacks.AlgebraicGeometry.properFlat_baseChangeInclusion (T : (s₀).SchemesOver) :
    Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.Space.baseChangeInclusion (s₀).f T).hom ∧
      Stacks.AlgebraicGeometry.Space.IsFlat B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.Space.baseChangeInclusion (s₀).f T).hom ∧
      Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.Space.baseChangeInclusion (s₀).f T).hom := by
  have hsq := (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    (s₀).f ((Stacks.AlgebraicGeometry.Space.schemesOverToOver (s₀).base).obj T).hom)
  exact ⟨(Stacks.AlgebraicGeometry.Space.isFinitePresentation_isStableUnderBaseChange B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase).of_isPullback hsq (Stacks.AlgebraicGeometry.properFlatCoherentSituation X₀).finitePresentation,
    (Stacks.AlgebraicGeometry.Space.isFlat_isStableUnderBaseChange B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase).of_isPullback hsq (Stacks.AlgebraicGeometry.properFlatCoherentSituation_isFlat X₀),
    (Stacks.AlgebraicGeometry.Space.isProper_isStableUnderBaseChange B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase).of_isPullback hsq (Stacks.AlgebraicGeometry.properFlatCoherentSituation_isProper X₀)⟩

variable {hc : Stacks.AlgebraicGeometry.Space.ModulePushforwardCoherence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}

/-- The base change of a relatively ample object is representable. -/
theorem _root_.Stacks.AlgebraicGeometry.isRepresentable_baseChange_of_picardAmple {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀}
    (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) : ((s₀).baseChange A.T).obj.IsRepresentable :=
  have : ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).obj
      A.T.left).obj.IsRepresentable :=
    inferInstanceAs (yoneda.obj A.T.left).IsRepresentable
  hA.isRepresentable

/-- **The scheme model of a relatively ample object**: the scheme representing `X_T`, normalized
to the form `AlgebraicGeometry.schemeOverIntegers` produces. -/
def _root_.Stacks.AlgebraicGeometry.ampleModel {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀} (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) :
    Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase :=
  haveI := Stacks.AlgebraicGeometry.isRepresentable_baseChange_of_picardAmple hA
  (Stacks.AlgebraicGeometry.schemeOverIntegers B).obj ((s₀).baseChange A.T).obj.reprX.left

/-- The scheme model represents `X_T`. -/
def _root_.Stacks.AlgebraicGeometry.ampleModelIso {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀} (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) :
    yoneda.obj (Stacks.AlgebraicGeometry.ampleModel hA) ≅ ((s₀).baseChange A.T).obj :=
  haveI := Stacks.AlgebraicGeometry.isRepresentable_baseChange_of_picardAmple hA
  yoneda.mapIso (Stacks.AlgebraicGeometry.integerNormIso _) ≪≫ ((s₀).baseChange A.T).obj.reprW

/-- The scheme model represents `X_T`, as an isomorphism of algebraic spaces. -/
def _root_.Stacks.AlgebraicGeometry.ampleModelSpaceIso {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀} (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) :
    Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ampleModel hA) ≅ (s₀).baseChange A.T :=
  ObjectProperty.isoMk _ (Stacks.AlgebraicGeometry.ampleModelIso hA)

/-- The underlying morphism of presheaves of `AlgebraicGeometry.ampleModelSpaceIso`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.ampleModelSpaceIso_hom_hom {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀}
    (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) :
    (Stacks.AlgebraicGeometry.ampleModelSpaceIso hA).hom.hom = (Stacks.AlgebraicGeometry.ampleModelIso hA).hom :=
  rfl

/-- The underlying morphism of presheaves of the inverse of
`AlgebraicGeometry.ampleModelSpaceIso`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.ampleModelSpaceIso_inv_hom {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀}
    (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) :
    (Stacks.AlgebraicGeometry.ampleModelSpaceIso hA).inv.hom = (Stacks.AlgebraicGeometry.ampleModelIso hA).inv :=
  rfl

/-- The structure morphism `Z ⟶ T` of the scheme model, as a morphism of the site over the
terminal scheme. -/
def _root_.Stacks.AlgebraicGeometry.ampleModelHom {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀} (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) :
    Stacks.AlgebraicGeometry.ampleModel hA ⟶ (Stacks.AlgebraicGeometry.schemeOverIntegers B).obj A.T.left.left :=
  yoneda.preimage ((Stacks.AlgebraicGeometry.ampleModelIso hA).hom ≫ (Stacks.AlgebraicGeometry.Space.baseChangeInclusion (s₀).f A.T).hom ≫
    yoneda.map (Stacks.AlgebraicGeometry.integerNormIso A.T.left).inv)

/-- The Yoneda image of the structure morphism of the scheme model is the base change `X_T ⟶ T`
up to the two identifications. -/
theorem _root_.Stacks.AlgebraicGeometry.yoneda_map_ampleModelHom {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀}
    (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) :
    yoneda.map (Stacks.AlgebraicGeometry.ampleModelHom hA) = (Stacks.AlgebraicGeometry.ampleModelIso hA).hom ≫
      (Stacks.AlgebraicGeometry.Space.baseChangeInclusion (s₀).f A.T).hom ≫ yoneda.map (Stacks.AlgebraicGeometry.integerNormIso A.T.left).inv :=
  yoneda.map_preimage _

/-- The structure morphism of the scheme model is, as a morphism of algebraic spaces, the base
change `X_T ⟶ T` up to the two identifications. -/
theorem _root_.Stacks.AlgebraicGeometry.schemeSpaceMap_ampleModelHom {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀}
    (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) :
    Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ampleModelHom hA) = (Stacks.AlgebraicGeometry.ampleModelSpaceIso hA).hom ≫
      Stacks.AlgebraicGeometry.Space.baseChangeInclusion (s₀).f A.T ≫
        ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).mapIso
          (Stacks.AlgebraicGeometry.integerNormIso A.T.left)).inv :=
  ObjectProperty.hom_ext _ (Stacks.AlgebraicGeometry.yoneda_map_ampleModelHom hA)

/-- A property of morphisms of algebraic spaces which is stable under base change holds for the
structure morphism of the scheme model as soon as it holds for the base change `X_T ⟶ T`. -/
theorem _root_.Stacks.AlgebraicGeometry.prop_schemeSpaceMap_ampleModelHom
    {P : MorphismProperty (Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)}
    (hP : P.IsStableUnderBaseChange) {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀}
    (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) (h : P (Stacks.AlgebraicGeometry.Space.baseChangeInclusion (s₀).f A.T)) :
    P (Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ampleModelHom hA)) := by
  have := hP.respectsIso
  rw [Stacks.AlgebraicGeometry.schemeSpaceMap_ampleModelHom]
  exact (MorphismProperty.cancel_left_of_respectsIso P (Stacks.AlgebraicGeometry.ampleModelSpaceIso hA).hom _).2
    ((MorphismProperty.cancel_right_of_respectsIso P (Stacks.AlgebraicGeometry.Space.baseChangeInclusion (s₀).f A.T)
      ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).mapIso
        (Stacks.AlgebraicGeometry.integerNormIso A.T.left)).inv).2 h)

/-- The structure morphism of the scheme model is of finite presentation, flat and proper as a
morphism of algebraic spaces: it is the base change `X_T ⟶ T`, up to isomorphisms. -/
theorem _root_.Stacks.AlgebraicGeometry.properFlat_yoneda_map_ampleModelHom {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀}
    (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) :
    Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (yoneda.map (Stacks.AlgebraicGeometry.ampleModelHom hA)) ∧
      Stacks.AlgebraicGeometry.Space.IsFlat B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.map (Stacks.AlgebraicGeometry.ampleModelHom hA)) ∧
      Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.map (Stacks.AlgebraicGeometry.ampleModelHom hA)) := by
  obtain ⟨h1, h2, h3⟩ := Stacks.AlgebraicGeometry.properFlat_baseChangeInclusion A.T
  exact ⟨Stacks.AlgebraicGeometry.prop_schemeSpaceMap_ampleModelHom
      (Stacks.AlgebraicGeometry.Space.isFinitePresentation_isStableUnderBaseChange B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
      hA h1,
    Stacks.AlgebraicGeometry.prop_schemeSpaceMap_ampleModelHom
      (Stacks.AlgebraicGeometry.Space.isFlat_isStableUnderBaseChange B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) hA h2,
    Stacks.AlgebraicGeometry.prop_schemeSpaceMap_ampleModelHom
      (Stacks.AlgebraicGeometry.Space.isProper_isStableUnderBaseChange B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) hA h3⟩

/-! ### The polarization of the scheme model -/

/-- The module of a relatively ample object on the algebraic space represented by its scheme
model: the inverse image of `L` along `yoneda Z ≅ X_T`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ampleModelModule {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀} (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) :
    Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.obj (Stacks.AlgebraicGeometry.ampleModel hA))
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _) :=
  (Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ampleModelSpaceIso hA).hom).obj
    A.lineBundle

/-- The module of a relatively ample object on its scheme model is quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.isQuasicoherentOnSite_ampleModelModule {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀}
    (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) : (Stacks.SheafOfModules.IsQuasicoherentOnSite (Stacks.AlgebraicGeometry.ampleModelModule hA)) :=
  Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isInvertible _ A.lineBundle A.invertible

/-- **The polarization of the scheme model**: the module of a relatively ample object read on the
scheme `Z` with `yoneda Z ≅ X_T`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ampleModelLineBundle {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀}
    (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) :
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).obj (Stacks.AlgebraicGeometry.ampleModel hA)).Modules :=
  Stacks.AlgebraicGeometry.Space.representedZariskiModule B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ampleModel hA)
    (Stacks.AlgebraicGeometry.ampleModelModule hA)

/-- The module Stacks 0D31 reads on the scheme model is the polarization of the scheme model. -/
def _root_.Stacks.AlgebraicGeometry.baseChangeModuleIsoAmpleModelLineBundle {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀}
    (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) :
    Stacks.AlgebraicGeometry.Space.baseChangeModule B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase A.lineBundle (Stacks.AlgebraicGeometry.ampleModel hA)
        (Stacks.AlgebraicGeometry.ampleModelIso hA).hom ≅ Stacks.AlgebraicGeometry.ampleModelLineBundle hA :=
  Stacks.AlgebraicGeometry.Space.restrictToChartSchemeIdEtaleChartIso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    (Stacks.AlgebraicGeometry.ampleModel hA) (Stacks.AlgebraicGeometry.ampleModelModule hA)

/-- The square testing Stacks 0D31 at the scheme model: `yoneda Z ⟶ X_T` over the identification
of `T` with its normal form, two of whose sides are isomorphisms. -/
theorem _root_.Stacks.AlgebraicGeometry.isPullback_ampleModel {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀}
    (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) :
    IsPullback (Stacks.AlgebraicGeometry.ampleModelIso hA).hom (yoneda.map (Stacks.AlgebraicGeometry.ampleModelHom hA))
      (Stacks.AlgebraicGeometry.Space.baseChangeInclusion (s₀).f A.T).hom (yoneda.mapIso (Stacks.AlgebraicGeometry.integerNormIso A.T.left)).hom :=
  @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ (Iso.isIso_hom _) (Iso.isIso_hom _) ⟨by
    have e1 : yoneda.map (Stacks.AlgebraicGeometry.integerNormIso A.T.left).inv ≫ yoneda.map (Stacks.AlgebraicGeometry.integerNormIso A.T.left).hom =
        𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    rw [Stacks.AlgebraicGeometry.yoneda_map_ampleModelHom]
    exact ((Category.assoc _ _ _).trans (congrArg (fun k => (Stacks.AlgebraicGeometry.ampleModelIso hA).hom ≫ k)
      ((Category.assoc _ _ _).trans ((congrArg (fun k =>
        (Stacks.AlgebraicGeometry.Space.baseChangeInclusion (s₀).f A.T).hom ≫ k) e1).trans
          (Category.comp_id _))))).symm⟩

/-- The polarization of the scheme model is invertible and relatively ample for the structure
morphism of the scheme model: this is the clause of Stacks 0D31 at the square
`AlgebraicGeometry.isPullback_ampleModel`. -/
theorem _root_.Stacks.AlgebraicGeometry.exists_isRelativelyAmple_ampleModelLineBundle {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀}
    (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) :
    ∃ hL : Stacks.Ample.IsInvertibleModule
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).obj (Stacks.AlgebraicGeometry.ampleModel hA))
        (Stacks.AlgebraicGeometry.ampleModelLineBundle hA),
      @Stacks.RelativeAmple.IsRelativelyAmple _ _
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).map (Stacks.AlgebraicGeometry.ampleModelHom hA))
        (Stacks.AlgebraicGeometry.ampleModelLineBundle hA) hL := by
  obtain ⟨hL, hamp⟩ := hA.2 _ _ _ _ _ (Stacks.AlgebraicGeometry.isPullback_ampleModel hA)
  have := hL
  have hL' : Stacks.Ample.IsInvertibleModule
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).obj (Stacks.AlgebraicGeometry.ampleModel hA))
      (Stacks.AlgebraicGeometry.ampleModelLineBundle hA) :=
    Stacks.SheafOfModules.Invertible.isInvertible_of_iso _ _
      (Stacks.AlgebraicGeometry.baseChangeModuleIsoAmpleModelLineBundle hA)
  exact ⟨hL', (Stacks.RelativeVeryAmple.isRelativelyAmple_congr _ _ _
    (Stacks.AlgebraicGeometry.baseChangeModuleIsoAmpleModelLineBundle hA)).mp hamp⟩

/-- **The polarized family of a relatively ample object** of `Picardstack_{X₀/V₀}`: the scheme
model `Z ⟶ T` of `X_T ⟶ T`, polarized by the reading of `L` on `Z` (Stacks 0D1M). -/
def _root_.Stacks.AlgebraicGeometry.amplePolarizedFamily {A : Stacks.AlgebraicGeometry.Space.PicardObject s₀}
    (hA : Stacks.AlgebraicGeometry.Space.picardAmple hc s₀ A) : Stacks.AlgebraicGeometry.PolarizedFamily B where
  base := A.T.left.left
  total := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).obj (Stacks.AlgebraicGeometry.ampleModel hA)
  toBase := B.inclusion.map (Stacks.AlgebraicGeometry.ampleModelHom hA).left
  proper := Stacks.AlgebraicGeometry.Space.isProper_toScheme_map_of_isProper_yoneda_map B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase _ (Stacks.AlgebraicGeometry.properFlat_yoneda_map_ampleModelHom hA).2.2
  flat := Stacks.AlgebraicGeometry.Space.flat_of_isFlat_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ _ _
    (Stacks.AlgebraicGeometry.properFlat_yoneda_map_ampleModelHom hA).2.1
  finitePresentation := Stacks.AlgebraicGeometry.finitePresentation_toScheme_map_of_yoneda_map _
    (Stacks.AlgebraicGeometry.properFlat_yoneda_map_ampleModelHom hA).1 (Stacks.AlgebraicGeometry.properFlat_yoneda_map_ampleModelHom hA).2.2
  lineBundle := Stacks.AlgebraicGeometry.ampleModelLineBundle hA
  invertible := (Stacks.AlgebraicGeometry.exists_isRelativelyAmple_ampleModelLineBundle hA).1
  relativelyAmple := (Stacks.AlgebraicGeometry.exists_isRelativelyAmple_ampleModelLineBundle hA).2

end Model

end AlgebraicGeometry

end
