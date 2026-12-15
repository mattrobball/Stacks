module

public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ProperFlatDerivedPushforwardFieldFibre
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.BettiNumbersOnPointsPseudoCoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.CohomologyDegreeZero
public import StacksFrontier.AlgebraicGeometry.Quot.CurvesH01Inputs
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperGlobalFunctionsFiniteOverAffine
public import StacksFrontier.AlgebraicGeometry.Spaces.GlobalSectionsRingHomChartFormula

/-!
# `dim_k H⁰(X_k, 𝒪)` is upper semicontinuous (Stacks 0E0R at `i = 0`)

Let `f : X ⟶ U` be a proper, flat morphism of finite presentation from an algebraic space to a
scheme `U` of the site. For a field-valued point `Spec k ⟶ U` let
`AlgebraicGeometry.Space.h0FibreRank` be `dim_k H⁰(X_k, 𝒪_{X_k})`, the dimension of the global
regular functions on the fibre `X_k = X ×_U Spec k`. This file proves that it is the value at the
image point of one upper semicontinuous function on `U`: this is parts (1) and (2) of Stacks 0E0R
for `i = 0` and `𝓕 = 𝒪_X`, in the form that
`AlgebraicGeometry.CurveFamily.isOpenCurvesLocus_isH01CurveFamily_of_h0FibreRank` consumes.

## Main results

* `AlgebraicGeometry.Space.derivedFibreBettiAt_zero_eq_finrank_globalSectionRing`: the `0`-th
  derived-fibre Betti number of `Rf_*𝒪_X` at `Spec k ⟶ U` is `dim_k Γ(X_k, 𝒪)`.
* `AlgebraicGeometry.Space.moduleFinite_h0Fibre`: `Γ(X_k, 𝒪)` is finite over `k`.
* `AlgebraicGeometry.Space.h0FibreRank_eq_derivedFibreBettiAt`: `dim_k H⁰(X_k, 𝒪)` is that Betti
  number.
* `AlgebraicGeometry.Space.exists_upperSemicontinuous_h0FibreRank`: **Stacks 0E0R at `i = 0`**.

## Implementation notes

The proof is the source's. By cohomology and base change (Stacks 0CTM, part (1),
`AlgebraicGeometry.Space.isPerfect_derivedModulePushforward_and_isIso_baseChange_of_isFlat`)
`K = Rf_*𝒪_X` is perfect and `Lp^*K = Rf_{k,*}𝒪_{X_k}` at every field-valued point `p`; on
`Spec k` the Leray spectral sequence degenerates
(`AlgebraicGeometry.Space.finrank_globalSectionsHomologyDerivedModulePushforward_eq`), so the
degree-zero derived fibre of `K` is `H⁰(X_k, 𝒪) = Γ(X_k, 𝒪)`
(`Stacks.Cohomology.SiteModules.globalModuleCohomologyZeroIso`). The Betti numbers of the perfect
object `K` are upper semicontinuous (Stacks 0D1Y,
`AlgebraicGeometry.Space.upperSemicontinuous_geometricFibreBettiFunction`).

The derived-fibre Betti number reads the fibre on the identity chart of `Spec k`, while the Leray
comparison reads global sections; the identity chart is terminal, and
`Stacks.Cohomology.SiteModules.finrank_globalSections_eq_finrank_eval_of_isInitial` compares the
two, at the universes of the small étale site.

## References

* [Stacks Project, Tag 0E0R](https://stacks.math.columbia.edu/tag/0E0R)
* [Stacks Project, Tag 0CTM](https://stacks.math.columbia.edu/tag/0CTM)
* [Stacks Project, Tag 0D1Y](https://stacks.math.columbia.edu/tag/0D1Y)
* [Stacks Project, Tag 0DMY](https://stacks.math.columbia.edu/tag/0DMY)
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.modulePushforward_additive
attribute [local instance 10000] Stacks.AlgebraicGeometry.Space.modules_abelian
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_over
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasWeakSheafify_over
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective_over

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace Stacks.Cohomology.SiteModules

universe u' v' r' w'

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{r'})

/-- Evaluation at an initial object `X` of `Cᵒᵖ` is a bijection from the compatible families of
sections of an `O`-module to its sections at `X` (any universes). -/
def sectionsEquivEvalOfIsInitial (M : SheafOfModules.{w'} O) (X : Cᵒᵖ) (hX : IsInitial X) :
    M.sections ≃ M.val.obj X := by
  refine Equiv.ofBijective (fun s => s.eval X) ⟨fun s t hst => Subtype.ext <| funext fun Y =>
    (s.property (hX.to Y)).symm.trans
      ((congrArg (M.val.map (hX.to Y)) hst).trans (t.property (hX.to Y))),
    fun a => ⟨⟨fun Y => M.val.map (hX.to Y) a, ?_⟩, ?_⟩⟩
  · intro Y Z f
    change M.val.map f (M.val.map (hX.to Y) a) = _
    rw [← PresheafOfModules.map_comp_apply, hX.hom_ext (hX.to Y ≫ f) (hX.to Z)]
  · change M.val.map (hX.to X) a = a
    rw [hX.hom_ext (hX.to X) (𝟙 X)]
    simp only [PresheafOfModules.map_id]
    rfl

/-- **`dim Γ(C, M) = dim M(X)` at an initial object of `Cᵒᵖ`**, over a field `A` acting on the
compatible families through `ρ` and on the sections at `X` through `σ`, compatibly. -/
theorem finrank_globalSections_eq_finrank_eval_of_isInitial {A : Type*} [Field A]
    (M : SheafOfModules.{w'} O) (X : Cᵒᵖ) (hX : IsInitial X)
    (ρ : A →+* ↥(GlobalSectionRing O)) (σ : A →+* O.obj.obj X)
    (hρσ : (globalSectionEval O X).comp ρ = σ) :
    Module.finrank A ((ModuleCat.restrictScalars ρ).obj
        ((globalSectionsFunctor.{u', v', r', w'} O).obj M)) =
      Module.finrank A ((ModuleCat.restrictScalars σ).obj
        ((_root_.SheafOfModules.evaluation O X).obj M)) := by
  let e : (ModuleCat.restrictScalars ρ).obj ((globalSectionsFunctor.{u', v', r', w'} O).obj M) ≃ₗ[A]
      (ModuleCat.restrictScalars σ).obj ((_root_.SheafOfModules.evaluation O X).obj M) :=
    { (show ((globalSectionsFunctor.{u', v', r', w'} O).obj M : Type _) ≃ M.val.obj X from
        sectionsEquivEvalOfIsInitial O M X hX) with
      map_add' := fun _ _ => rfl
      map_smul' := fun a s => by
        change (ρ a • s).eval X = σ a • s.eval X
        rw [← hρσ]
        rfl }
  exact e.finrank_eq

end Stacks.Cohomology.SiteModules

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] Stacks.AlgebraicGeometry.Space.isGrothendieckAbelian_modules

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-- **The `0`-th derived-fibre Betti number of `Rf_*𝒪_X` at a field-valued point**, read through
cohomology and base change (Stacks 0CTM): it is the dimension over `k` of the global sections of
`H⁰(Rf_{k,*}𝒪_{X_k})` on `Spec k`, for the fibre `f_k : X_k ⟶ Spec k`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.derivedFibreBettiAt_zero_derivedModulePushforward_eq (f : X ⟶ Y)
    (hf : Stacks.AlgebraicGeometry.Space.IsProper B S hS f.hom) (hfl : Stacks.AlgebraicGeometry.Space.IsFlat B S hS f.hom)
    (hfp : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B S hS f.hom) (p : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B S hS Y.obj) :
    Stacks.AlgebraicGeometry.Space.derivedFibreBettiAt Y ((Stacks.AlgebraicGeometry.Space.derivedModulePushforward B S hS f).obj
        ((DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit _))) 0 p =
      Module.finrank p.carrier ((ModuleCat.restrictScalars
        ((Stacks.AlgebraicGeometry.Space.globalSectionsRingHom B S hS (Stacks.AlgebraicGeometry.schemeSpace p.siteObject).obj
            (Stacks.AlgebraicGeometry.schemeSpace p.siteObject).property
          (𝟙 _)).comp (Scheme.ΓSpecIso (.of p.carrier)).inv.hom)).obj
        ((Stacks.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
          (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS
            (Stacks.AlgebraicGeometry.schemeSpace p.siteObject).obj (Stacks.AlgebraicGeometry.schemeSpace p.siteObject).property).O)).obj
          ((DerivedCategory.homologyFunctor
            (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (Stacks.AlgebraicGeometry.schemeSpace p.siteObject).obj
                (Stacks.AlgebraicGeometry.schemeSpace p.siteObject).property) 0).obj
            ((Stacks.DerivedFunctor.totalRightDerived (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS
              (ObjectProperty.homMk (pullback.snd f.hom p.toSpace.hom) :
                Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B S hS f p.toSpace ⟶ Stacks.AlgebraicGeometry.schemeSpace p.siteObject))).obj
              ((DerivedCategory.singleFunctor _ 0).obj (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS
                (Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B S hS f p.toSpace))))))) := by
  let V := p.siteObject
  let g : Stacks.AlgebraicGeometry.schemeSpace V ⟶ Y := p.toSpace
  let X' := Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B S hS f g
  let f' : X' ⟶ Stacks.AlgebraicGeometry.schemeSpace V := ObjectProperty.homMk (pullback.snd f.hom g.hom)
  let g' : X' ⟶ X := ObjectProperty.homMk (pullback.fst f.hom g.hom)
  have sq : IsPullback g' f' f g := Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B S hS f g
  let E := (DerivedCategory.singleFunctor
    (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS X)) 0).obj (SheafOfModules.unit _)
  have hbc := (Stacks.AlgebraicGeometry.Space.isPerfect_derivedModulePushforward_and_isIso_baseChange_of_isFlat f hf hfl hfp E
    (Stacks.AlgebraicGeometry.Space.isPerfect_unit X)).2 g f' g' sq
  let e₁ := @asIso _ _ _ _ _ hbc ≪≫
    (Stacks.AlgebraicGeometry.Space.derivedModulePushforward B S hS f').mapIso (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackUnitIso g') ≪≫
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePushforwardIso B S hS f').app _
  have hρσ : (Stacks.Cohomology.SiteModules.globalSectionEval _ (op (Stacks.AlgebraicGeometry.Space.idChart B S hS V))).comp
      ((Stacks.AlgebraicGeometry.Space.globalSectionsRingHom B S hS (Stacks.AlgebraicGeometry.schemeSpace V).obj (Stacks.AlgebraicGeometry.schemeSpace V).property (𝟙 _)).comp
        (Scheme.ΓSpecIso (.of p.carrier)).inv.hom) = p.fieldToSections.hom := by
    ext a
    rfl
  have h1 := Stacks.Cohomology.SiteModules.finrank_globalSections_eq_finrank_eval_of_isInitial
    (A := p.carrier) (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace V))
    ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace V))) 0).obj
      ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS g).obj ((Stacks.AlgebraicGeometry.Space.derivedModulePushforward B S hS f).obj E)))
    (op (Stacks.AlgebraicGeometry.Space.idChart B S hS V)) (Stacks.AlgebraicGeometry.Space.isTerminal_idChart B S hS V).op _ p.fieldToSections.hom hρσ
  exact h1.symm.trans ((ModuleCat.restrictScalars _).mapIso
    ((Stacks.Cohomology.SiteModules.globalSectionsFunctor _).mapIso
      ((DerivedCategory.homologyFunctor _ 0).mapIso e₁))).toLinearEquiv.finrank_eq

/-- The global sections of the universe lift of the structure sheaf of an algebraic space are its
ring of global sections, as a module over itself. -/
def _root_.Stacks.AlgebraicGeometry.Space.uliftStructureSheafModuleSectionsLinearEquiv (Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    (Stacks.SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u + 1}
        (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS Z)).sections ≃ₗ[Stacks.Cohomology.SiteModules.GlobalSectionRing
          (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Z.obj Z.property).O)]
      Stacks.Cohomology.SiteModules.GlobalSectionRing
        (Stacks.SheafOfModules.Tensor.ringSheaf
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Z.obj Z.property).O) where
  toFun s := ⟨fun U => (s.eval U).down, by
    intro U V f
    exact congrArg ULift.down
      ((Stacks.SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u + 1}
        (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS Z)).val.sections_property s f)⟩
  invFun s := ⟨fun U => ULift.up (s.val U), by
    intro U V f
    exact ULift.ext (s.property f)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **`dim_k H⁰(Z, 𝒪_Z) = dim_k Γ(Z, 𝒪_Z)`**, for any ring map `k ⟶ Γ(Z, 𝒪_Z)` from a field. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.finrank_globalModuleCohomology_zero_structureSheafModule (Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    {A : Type*} [Field A] (ρ : A →+* Stacks.Cohomology.SiteModules.GlobalSectionRing
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Z.obj Z.property).O)) :
    Module.finrank A ((ModuleCat.restrictScalars ρ).obj
        ((Stacks.Cohomology.SiteModules.globalModuleCohomology.{u + 1, u, u, u + 1}
          (Stacks.SheafOfModules.Tensor.ringSheaf
              (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Z.obj Z.property).O) 0).obj
          (Stacks.SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u + 1}
            (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS Z)))) =
      (letI := ρ.toAlgebra; Module.finrank A (Stacks.Cohomology.SiteModules.GlobalSectionRing
        (Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Z.obj Z.property).O))) := by
  let := ρ.toAlgebra
  let e0 := ((ModuleCat.restrictScalars ρ).mapIso
    ((Stacks.Cohomology.SiteModules.globalModuleCohomologyZeroIso.{u + 1, u, u, u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Z.obj Z.property).O)).app
      (Stacks.SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u + 1}
        (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS Z)))).toLinearEquiv
  let e1 := Stacks.AlgebraicGeometry.Space.uliftStructureSheafModuleSectionsLinearEquiv (B := B) (S := S) (hS := hS) Z
  let e2 : ((ModuleCat.restrictScalars ρ).obj
      ((Stacks.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u + 1}
        (Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Z.obj Z.property).O)).obj
        (Stacks.SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u + 1}
          (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS Z))) : Type _) ≃ₗ[A]
      Stacks.Cohomology.SiteModules.GlobalSectionRing
        (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Z.obj Z.property).O) :=
    { e1.toAddEquiv with
      map_smul' := fun a s => e1.map_smul (ρ a) s }
  exact (e0.trans e2).finrank_eq

/-- **The `0`-th derived-fibre Betti number of `Rf_*𝒪_X` is `dim_k Γ(X_k, 𝒪)`**, for `f` proper,
flat and of finite presentation and a field-valued point `p : Spec k ⟶ Y`, with `k` acting on
`Γ(X_k, 𝒪)` by pullback along `X_k ⟶ Spec k`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.derivedFibreBettiAt_zero_eq_finrank_globalSectionRing (f : X ⟶ Y)
    (hf : Stacks.AlgebraicGeometry.Space.IsProper B S hS f.hom) (hfl : Stacks.AlgebraicGeometry.Space.IsFlat B S hS f.hom)
    (hfp : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B S hS f.hom) (p : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B S hS Y.obj) :
    Stacks.AlgebraicGeometry.Space.derivedFibreBettiAt Y ((Stacks.AlgebraicGeometry.Space.derivedModulePushforward B S hS f).obj
        ((DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit _))) 0 p =
      (letI := ((Stacks.AlgebraicGeometry.Space.globalSectionsRingHom B S hS (Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B S hS f p.toSpace).obj
          (Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B S hS f p.toSpace).property
          (pullback.snd f.hom p.toSpace.hom)).comp
            (Scheme.ΓSpecIso (.of p.carrier)).inv.hom).toAlgebra;
        Module.finrank p.carrier (Stacks.Cohomology.SiteModules.GlobalSectionRing
          (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS
            (Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B S hS f p.toSpace).obj
            (Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B S hS f p.toSpace).property).O))) :=
  by
  have h1 := Stacks.AlgebraicGeometry.Space.derivedFibreBettiAt_zero_derivedModulePushforward_eq f hf hfl hfp p
  have h2 := Stacks.AlgebraicGeometry.Space.finrank_globalSectionsHomologyDerivedModulePushforward_eq B S hS p.carrier
    (Iso.refl ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj p.siteObject))
    (Scheme.ΓSpecIso (.of p.carrier)).inv.hom
    (ObjectProperty.homMk (pullback.snd f.hom p.toSpace.hom) :
      Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B S hS f p.toSpace ⟶ Stacks.AlgebraicGeometry.schemeSpace p.siteObject)
    (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS (Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B S hS f p.toSpace)) 0
  have h3 := Stacks.AlgebraicGeometry.Space.finrank_globalModuleCohomology_zero_structureSheafModule
    (Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B S hS f p.toSpace)
    ((Stacks.AlgebraicGeometry.Space.globalSectionsRingHom B S hS (Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B S hS f p.toSpace).obj
      (Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B S hS f p.toSpace).property
      (pullback.snd f.hom p.toSpace.hom)).comp (Scheme.ΓSpecIso (.of p.carrier)).inv.hom)
  exact h1.trans (h2.trans h3)

section H0FibreRank

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

variable {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (f : X ⟶ Stacks.AlgebraicGeometry.schemeSpace U)
  (p : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B S hS (yoneda.obj U))

/-- The ring map `k ⟶ H⁰(X_k, 𝒪)` of `AlgebraicGeometry.Space.h0FibreAlgebraMap` is, chart by
chart, pullback along the chart of the fibre. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.h0FibreAlgebraMap_val (c : p.carrier) :
    (Stacks.AlgebraicGeometry.Space.h0FibreAlgebraMap B S hS f p c).val =
      (((Stacks.AlgebraicGeometry.Space.globalSectionsRingHom B S hS (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p).obj (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p).property
        (pullback.snd f.hom (Stacks.AlgebraicGeometry.schemeSpaceMap p.value).hom)).comp
          (Scheme.ΓSpecIso (.of p.carrier)).inv.hom) c).val := by
  funext W
  let a := (Scheme.ΓSpecIso (.of p.carrier)).inv.hom c
  let ψ := Stacks.AlgebraicGeometry.Space.chartToScheme B S hS (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p).obj
    (pullback.snd f.hom (Stacks.AlgebraicGeometry.schemeSpaceMap p.value).hom) W.unop
  have hψ : yoneda.map ψ ≫ ((Stacks.AlgebraicGeometry.Space.SmallEtale.inclusion B S hS (yoneda.obj p.siteObject)).obj
      (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS p.siteObject)).hom =
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.inclusion B S hS (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p).obj).obj W.unop).hom ≫
        (Stacks.AlgebraicGeometry.Space.h0FibreProj B S hS f p).hom := by
    change yoneda.map ψ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact Functor.FullyFaithful.map_preimage _ _
  have hs : ((Stacks.AlgebraicGeometry.Space.globalFunctionsYonedaRingEquiv B S hS p.siteObject).symm a).val
      (op (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS p.siteObject)) = a :=
    (Stacks.AlgebraicGeometry.Space.globalFunctionsYonedaRingEquiv B S hS p.siteObject).apply_symm_apply a
  have h := Stacks.AlgebraicGeometry.Space.globalFunctionsMap_val_chart B S hS (Stacks.AlgebraicGeometry.Space.h0FibreProj B S hS f p)
    (Stacks.AlgebraicGeometry.Space.idEtaleChart B S hS p.siteObject) W.unop ψ hψ
    ((Stacks.AlgebraicGeometry.Space.globalFunctionsYonedaRingEquiv B S hS p.siteObject).symm a)
  exact h.trans (congrArg (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ψ).op).hom hs)

/-- The ring map `k ⟶ H⁰(X_k, 𝒪)` is pullback of global functions along the proper morphism
`X_k ⟶ Spec k`, read through `k ≅ Γ(Spec k, 𝒪)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.h0FibreAlgebraMap_eq_pullbackToGlobalFunctions :
    Stacks.AlgebraicGeometry.Space.h0FibreAlgebraMap B S hS f p =
      (Stacks.AlgebraicGeometry.Space.pullbackToGlobalFunctions B S hS (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p) p.siteObject
        (Stacks.AlgebraicGeometry.Space.h0FibreProj B S hS f p)).comp (Scheme.ΓSpecIso (.of p.carrier)).inv.hom :=
  RingHom.ext fun c => Subtype.ext <| (Stacks.AlgebraicGeometry.Space.h0FibreAlgebraMap_val f p c).trans <| funext fun W => by
    have hc : Stacks.AlgebraicGeometry.Space.chartToScheme B S hS (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p).obj
        (pullback.snd f.hom (Stacks.AlgebraicGeometry.schemeSpaceMap p.value).hom) W.unop =
        yoneda.preimage (W.unop.obj.hom ≫ (Stacks.AlgebraicGeometry.Space.h0FibreProj B S hS f p).hom) :=
      yoneda.map_injective ((Functor.FullyFaithful.map_preimage _ _).trans
        (Functor.map_preimage _ _).symm)
    refine Eq.trans ?_ (Stacks.AlgebraicGeometry.Space.pullbackToGlobalFunctions_apply_chart B S hS _ _ _ W.unop _).symm
    change (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.chartToScheme B S hS
      (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p).obj (pullback.snd f.hom (Stacks.AlgebraicGeometry.schemeSpaceMap p.value).hom) W.unop)).op).hom
        _ = _
    rw [hc]
    rfl

/-- **`H⁰(X_k, 𝒪)` is finite dimensional over `k`** for `f` proper (Stacks 0DMY, part (1)). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleFinite_h0Fibre (hf : Stacks.AlgebraicGeometry.Space.IsProper B S hS f.hom) :
    letI := (Stacks.AlgebraicGeometry.Space.h0FibreAlgebraMap B S hS f p).toAlgebra
    Module.Finite p.carrier (Stacks.AlgebraicGeometry.Space.globalFunctions' B S hS (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p).obj) := by
  have hq : Stacks.AlgebraicGeometry.Space.IsProper B S hS (Stacks.AlgebraicGeometry.Space.h0FibreProj B S hS f p).hom :=
    (Stacks.AlgebraicGeometry.Space.isProper_isStableUnderBaseChange B S hS).of_isPullback
      (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B S hS f (Stacks.AlgebraicGeometry.schemeSpaceMap p.value)) hf
  have : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj p.siteObject) :=
    inferInstanceAs (IsAffine (Spec (.of p.carrier)))
  have : IsNoetherianRing Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj p.siteObject, ⊤) :=
    isNoetherianRing_of_ringEquiv p.carrier
      (Scheme.ΓSpecIso (.of p.carrier)).commRingCatIsoToRingEquiv.symm
  have hN := Stacks.AlgebraicGeometry.Space.isNoetherian_globalFunctions_of_isProper B S hS (Stacks.AlgebraicGeometry.Space.h0FibreProj B S hS f p) hq
  let iT := Stacks.AlgebraicGeometry.Space.globalFunctionsModuleOfHom B S hS (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p) p.siteObject
    (Stacks.AlgebraicGeometry.Space.h0FibreProj B S hS f p)
  have : Module.Finite Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj p.siteObject, ⊤)
      (Stacks.AlgebraicGeometry.Space.globalFunctions B S hS (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p).obj) := inferInstance
  let ψ : p.carrier →+* Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj p.siteObject, ⊤) :=
    (Scheme.ΓSpecIso (.of p.carrier)).inv.hom
  let iA : Algebra p.carrier Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj p.siteObject, ⊤) :=
    ψ.toAlgebra
  have hψ : Function.Surjective ψ :=
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).2
  have : Module.Finite p.carrier Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj p.siteObject, ⊤) :=
    RingHom.Finite.of_surjective ψ hψ
  let iK := (Stacks.AlgebraicGeometry.Space.h0FibreAlgebraMap B S hS f p).toAlgebra
  have : IsScalarTower p.carrier Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj p.siteObject, ⊤)
      (Stacks.AlgebraicGeometry.Space.globalFunctions' B S hS (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p).obj) := by
    refine ⟨fun c r m => ?_⟩
    change Stacks.AlgebraicGeometry.Space.pullbackToGlobalFunctions B S hS (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p) p.siteObject
        (Stacks.AlgebraicGeometry.Space.h0FibreProj B S hS f p) (ψ c * r) * m =
      Stacks.AlgebraicGeometry.Space.h0FibreAlgebraMap B S hS f p c * (Stacks.AlgebraicGeometry.Space.pullbackToGlobalFunctions B S hS (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p)
        p.siteObject (Stacks.AlgebraicGeometry.Space.h0FibreProj B S hS f p) r * m)
    rw [Stacks.AlgebraicGeometry.Space.h0FibreAlgebraMap_eq_pullbackToGlobalFunctions, RingHom.comp_apply, map_mul, mul_assoc]
  exact Module.Finite.trans Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj p.siteObject, ⊤) _

/-- The ring of global sections of the structure sheaf of an algebraic space is its ring of
global regular functions. -/
def _root_.Stacks.AlgebraicGeometry.Space.globalSectionRingEquivGlobalFunctions (Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    Stacks.Cohomology.SiteModules.GlobalSectionRing
        (Stacks.SheafOfModules.Tensor.ringSheaf
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Z.obj Z.property).O) ≃+*
      Stacks.AlgebraicGeometry.Space.globalFunctions' B S hS Z.obj where
  toFun b := ⟨b.val, b.property⟩
  invFun b := ⟨b.val, b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- **`dim_k H⁰(X_k, 𝒪)` is the `0`-th derived-fibre Betti number of `Rf_*𝒪_X`** at a
field-valued point `Spec k ⟶ U`, for `f : X ⟶ U` proper, flat and of finite presentation. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.h0FibreRank_eq_derivedFibreBettiAt (hf : Stacks.AlgebraicGeometry.Space.IsProper B S hS f.hom)
    (hfl : Stacks.AlgebraicGeometry.Space.IsFlat B S hS f.hom) (hfp : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B S hS f.hom) :
    Stacks.AlgebraicGeometry.Space.h0FibreRank B S hS f p = (Stacks.AlgebraicGeometry.Space.derivedFibreBettiAt (Stacks.AlgebraicGeometry.schemeSpace U)
      ((Stacks.AlgebraicGeometry.Space.derivedModulePushforward B S hS f).obj
        ((DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit _))) 0 p : ℕ∞) := by
  rw [Stacks.AlgebraicGeometry.Space.derivedFibreBettiAt_zero_eq_finrank_globalSectionRing f hf hfl hfp p]
  let := (Stacks.AlgebraicGeometry.Space.h0FibreAlgebraMap B S hS f p).toAlgebra
  have := Stacks.AlgebraicGeometry.Space.moduleFinite_h0Fibre f p hf
  unfold Stacks.AlgebraicGeometry.Space.h0FibreRank
  rw [← Module.finrank_eq_rank, Cardinal.toENat_nat]
  congr 1
  let τ := Stacks.AlgebraicGeometry.Space.globalSectionRingEquivGlobalFunctions (B := B) (S := S) (hS := hS) (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p)
  let ρ := (Stacks.AlgebraicGeometry.Space.globalSectionsRingHom B S hS (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p).obj (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p).property
    (pullback.snd f.hom (Stacks.AlgebraicGeometry.schemeSpaceMap p.value).hom)).comp
      (Scheme.ΓSpecIso (.of p.carrier)).inv.hom
  let := ρ.toAlgebra
  have hτ : ∀ c, τ (ρ c) = Stacks.AlgebraicGeometry.Space.h0FibreAlgebraMap B S hS f p c := fun c =>
    Subtype.ext (Stacks.AlgebraicGeometry.Space.h0FibreAlgebraMap_val f p c).symm
  let L : Stacks.Cohomology.SiteModules.GlobalSectionRing
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS
        (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p).obj (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p).property).O) ≃ₗ[p.carrier]
      Stacks.AlgebraicGeometry.Space.globalFunctions' B S hS (Stacks.AlgebraicGeometry.Space.h0Fibre B S hS f p).obj :=
    { τ.toAddEquiv with
      map_smul' := fun c x => by
        change τ (ρ c * x) = Stacks.AlgebraicGeometry.Space.h0FibreAlgebraMap B S hS f p c * τ x
        rw [map_mul, hτ] }
  exact L.finrank_eq.symm

/-- **Stacks 0E0R at `i = 0`, for the structure sheaf.** For `f : X ⟶ U` proper, flat and of finite
presentation over a scheme `U` of the site, `dim_k H⁰(X_k, 𝒪_{X_k})` is, at every field-valued
point `Spec k ⟶ U`, the value at its image point of one upper semicontinuous function on `U`:
the `0`-th Betti number of the perfect object `Rf_*𝒪_X` (Stacks 0CTM, 0D1Y). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_upperSemicontinuous_h0FibreRank (hf : Stacks.AlgebraicGeometry.Space.IsProper B S hS f.hom)
    (hfl : Stacks.AlgebraicGeometry.Space.IsFlat B S hS f.hom) (hfp : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B S hS f.hom) :
    ∃ b : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U → ℕ∞, UpperSemicontinuous b ∧
      ∀ p : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B S hS (yoneda.obj U),
        Stacks.AlgebraicGeometry.Space.h0FibreRank B S hS f p = b (Stacks.AlgebraicGeometry.Space.schemePoint B S hS U p) := by
  let E := (Stacks.AlgebraicGeometry.Space.derivedModulePushforward B S hS f).obj
    ((DerivedCategory.singleFunctor
      (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS X)) 0).obj (SheafOfModules.unit _))
  have hE := (Stacks.AlgebraicGeometry.Space.isPerfect_derivedModulePushforward_and_isIso_baseChange_of_isFlat f hf hfl hfp _
    (Stacks.AlgebraicGeometry.Space.isPerfect_unit X)).1
  have hEpc := Stacks.AlgebraicGeometry.RingedSite.isPseudoCoherent_of_isPerfect_general _ hE
  let β := Stacks.AlgebraicGeometry.Space.geometricFibreBettiFunction B S hS E 0
  have hβ : UpperSemicontinuous β := Stacks.AlgebraicGeometry.Space.upperSemicontinuous_geometricFibreBettiFunction B S hS E hEpc 0
  let e := Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B S hS U
  refine ⟨fun y => (β (e.symm y) : ℕ∞), ?_, fun q => ?_⟩
  · intro y n hn
    have hx := hβ (e.symm y) (β (e.symm y) + 1) (Nat.lt_succ_self _)
    have ht : Filter.Tendsto e.symm (nhds y) (nhds (e.symm y)) := e.symm.continuous.tendsto y
    filter_upwards [ht.eventually hx] with y' hy'
    exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hy')) hn
  · have hq : e.symm (Stacks.AlgebraicGeometry.Space.schemePoint B S hS U q) = q.class B S hS (yoneda.obj U) :=
      e.symm_apply_eq.2 (Stacks.AlgebraicGeometry.Space.pointsToScheme_class B S hS U q).symm
    change _ = ((β (e.symm (Stacks.AlgebraicGeometry.Space.schemePoint B S hS U q)) : ℕ) : ℕ∞)
    rw [hq, Stacks.AlgebraicGeometry.Space.h0FibreRank_eq_derivedFibreBettiAt f q hf hfl hfp]
    congr 1
    change _ = Stacks.AlgebraicGeometry.Space.geometricFibreBettiFunction B S hS E 0 (q.class B S hS (Stacks.AlgebraicGeometry.schemeSpace U).obj)
    rw [Stacks.AlgebraicGeometry.Space.geometricFibreBettiFunction_eq_derivedFibreBetti B S hS E hEpc 0]
    exact (Stacks.AlgebraicGeometry.Space.derivedFibreBetti_class B S hS (Stacks.AlgebraicGeometry.schemeSpace U) E
      (Stacks.AlgebraicGeometry.Space.derivedCategoryB_of_isPerfect B S hS _ E hE) 0 q).symm

end H0FibreRank

end AlgebraicGeometry.Space
