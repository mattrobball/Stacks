module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CokernelFinitePresentation
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartModuleSliceComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartRestrictionQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModulePullbackEtale
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSheafHom
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleModelFinitePresentation
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedHomSliceTransport
public import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorExact

/-!
# The derived internal Hom of an algebraic space and étale charts

Let `X` be an algebraic space and `A` an étale scheme chart of `X`, with structure morphism
`φ : U ⟶ X`. This file shows that the derived internal Hom
`AlgebraicGeometry.Space.smallEtaleDerivedSheafHom` commutes with restriction to the chart:

`Lφ^* R𝓗om(K, L) ≅ R𝓗om(Lφ^* K, Lφ^* L)`.

The derived internal Hom of an algebraic space is that of the equi-universe model of its small
étale site, read through `AlgebraicGeometry.Space.smallEtaleModelDerivedEquivalence`. The model of
the chart `U` is equivalent, as a ringed site, to the slice of the model of `X` at the object
corresponding to `A` (Stacks 04M0), and under this equivalence restriction to the chart becomes
restriction to that slice.

## Main definitions

* `AlgebraicGeometry.Space.chartModelSliceEquivalence`: the model of the chart is the slice of the
  model of `X`.
* `AlgebraicGeometry.Space.chartModelModuleIso`: restriction to the chart, read on the models.
* `AlgebraicGeometry.Space.smallEtaleDerivedSheafHomChartIso`: the derived internal Hom commutes
  with restriction to an étale chart.

## References

* [Stacks Project, Tag 08JB](https://stacks.math.columbia.edu/tag/08JB)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 08DH](https://stacks.math.columbia.edu/tag/08DH)
-/

attribute [local instance] Stacks.AlgebraicGeometry.RingedSite.sliceEquivTransport_additive
attribute [local instance]
  Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquivalence_functor_additive
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_functor_isContinuous
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_inverse_isContinuous
attribute [local instance]
  Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_isContinuous_smallEtalePostcomp
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace Stacks.SheafOfModules.ChartTransport

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {CU : Type u₁} [Category.{v₁} CU] {DU : Type u₂} [Category.{v₂} DU]
  {DX : Type u₃} [Category.{v₃} DX] {M : Type u₄} [Category.{v₄} M]
  {JCU : GrothendieckTopology CU} {KU : GrothendieckTopology DU}
  {KX : GrothendieckTopology DX} {JM : GrothendieckTopology M}
  (eU : CU ≌ DU) [hU : eU.functor.IsContinuous JCU KU] [hU' : eU.inverse.IsContinuous KU JCU]
  (p : DU ⥤ DX) [hp : p.IsContinuous KU KX]
  (eX : M ≌ DX) [hX : eX.functor.IsContinuous JM KX] [hX' : eX.inverse.IsContinuous KX JM]
  {RU : Sheaf KU RingCat.{w}} {RX : Sheaf KX RingCat.{w}}
  (ρ : RU ⟶ (p.sheafPushforwardContinuous RingCat.{w} KU KX).obj RX)
  (A' : M) (G : CU ⥤ Over A') [hG : G.IsContinuous JCU (JM.over A')]
  (τ : G ⋙ Over.forget A' ⋙ eX.functor ≅ eU.functor ⋙ p)

/-- The structure map comparing the transported ring sheaf on `CU` with the restriction to `A'` of
the transported ring sheaf on `M`, along `G`. -/
def ringMap :
    Stacks.SheafOfModules.reindexRing JCU eU RU ⟶
      (G.sheafPushforwardContinuous RingCat.{w} JCU (JM.over A')).obj
        ((Stacks.SheafOfModules.reindexRing JM eX RX).over A') :=
  haveI : (eU.functor ⋙ p).IsContinuous JCU KX := Functor.isContinuous_comp _ _ _ KU _
  haveI : (Over.forget A' ⋙ eX.functor).IsContinuous (JM.over A') KX :=
    Functor.isContinuous_comp _ _ _ JM _
  haveI : (G ⋙ Over.forget A' ⋙ eX.functor).IsContinuous JCU KX :=
    Functor.isContinuous_comp _ _ _ (JM.over A') _
  (eU.functor.sheafPushforwardContinuous RingCat.{w} JCU KU).map ρ ≫
    (Functor.sheafPushforwardContinuousNatTrans τ.hom RingCat.{w} JCU KX).app RX

variable [hGX : (Over.forget A' ⋙ eX.functor).IsContinuous (JM.over A') KX]

/-- The chart-side composite, as one direct image. -/
def chartSideIso :
    SheafOfModules.pushforward.{w} ρ ⋙
        (Stacks.SheafOfModules.reindexEquivalence (J' := JCU) eU RU).functor ≅
      haveI : (eU.functor ⋙ p).IsContinuous JCU KX := Functor.isContinuous_comp _ _ _ KU _
      SheafOfModules.pushforward.{w} (F := eU.functor ⋙ p)
        (𝟙 _ ≫ (eU.functor.sheafPushforwardContinuous RingCat.{w} JCU KU).map ρ) :=
  SheafOfModules.pushforwardComp _ _

/-- The slice-side composite, as one direct image. -/
def sliceSideIso :
    (Stacks.SheafOfModules.reindexEquivalence (J' := JM) eX RX).functor ⋙
        SheafOfModules.overFunctor (Stacks.SheafOfModules.reindexRing JM eX RX) A' ⋙
          SheafOfModules.pushforward.{w} (ringMap eU p eX ρ A' G τ) ≅
      haveI : (G ⋙ Over.forget A').IsContinuous JCU JM :=
        Functor.isContinuous_comp _ _ _ (JM.over A') _
      haveI : ((G ⋙ Over.forget A') ⋙ eX.functor).IsContinuous JCU KX :=
        Functor.isContinuous_comp _ _ _ JM _
      SheafOfModules.pushforward.{w} (F := (G ⋙ Over.forget A') ⋙ eX.functor)
        ((ringMap eU p eX ρ A' G τ ≫
          (G.sheafPushforwardContinuous RingCat.{w} JCU (JM.over A')).map
            (𝟙 ((Stacks.SheafOfModules.reindexRing JM eX RX).over A'))) ≫
          ((G ⋙ Over.forget A').sheafPushforwardContinuous RingCat.{w} JCU JM).map
            (𝟙 (Stacks.SheafOfModules.reindexRing JM eX RX))) :=
  haveI : (G ⋙ Over.forget A').IsContinuous JCU JM :=
    Functor.isContinuous_comp _ _ _ (JM.over A') _
  Functor.isoWhiskerLeft
      (SheafOfModules.pushforward.{w} (𝟙 (Stacks.SheafOfModules.reindexRing JM eX RX)))
      (SheafOfModules.pushforwardComp (ringMap eU p eX ρ A' G τ)
        (𝟙 ((Stacks.SheafOfModules.reindexRing JM eX RX).over A'))) ≪≫
    SheafOfModules.pushforwardComp _ _

/-- The two direct images agree, along `τ`. -/
def sideComparisonIso :
      haveI : (eU.functor ⋙ p).IsContinuous JCU KX := Functor.isContinuous_comp _ _ _ KU _
      SheafOfModules.pushforward.{w} (F := eU.functor ⋙ p)
        (𝟙 _ ≫ (eU.functor.sheafPushforwardContinuous RingCat.{w} JCU KU).map ρ) ≅
      haveI : (G ⋙ Over.forget A').IsContinuous JCU JM :=
        Functor.isContinuous_comp _ _ _ (JM.over A') _
      haveI : ((G ⋙ Over.forget A') ⋙ eX.functor).IsContinuous JCU KX :=
        Functor.isContinuous_comp _ _ _ JM _
      SheafOfModules.pushforward.{w} (F := (G ⋙ Over.forget A') ⋙ eX.functor)
        ((ringMap eU p eX ρ A' G τ ≫
          (G.sheafPushforwardContinuous RingCat.{w} JCU (JM.over A')).map
            (𝟙 ((Stacks.SheafOfModules.reindexRing JM eX RX).over A'))) ≫
          ((G ⋙ Over.forget A').sheafPushforwardContinuous RingCat.{w} JCU JM).map
            (𝟙 (Stacks.SheafOfModules.reindexRing JM eX RX))) :=
  haveI : (eU.functor ⋙ p).IsContinuous JCU KX := Functor.isContinuous_comp _ _ _ KU _
  haveI : (G ⋙ Over.forget A').IsContinuous JCU JM :=
    Functor.isContinuous_comp _ _ _ (JM.over A') _
  haveI : ((G ⋙ Over.forget A') ⋙ eX.functor).IsContinuous JCU KX :=
    Functor.isContinuous_comp _ _ _ JM _
  SheafOfModules.pushforwardCongr₂ _ τ (by
    ext : 3
    simp only [ringMap]
    rfl)

/-- **Reading a module through `p` and then on `CU` is restricting it on `M` to `A'` and then
reading it on `CU` along `G`.** -/
def moduleIso :
    SheafOfModules.pushforward.{w} ρ ⋙
        (Stacks.SheafOfModules.reindexEquivalence (J' := JCU) eU RU).functor ≅
      (Stacks.SheafOfModules.reindexEquivalence (J' := JM) eX RX).functor ⋙
        SheafOfModules.overFunctor (Stacks.SheafOfModules.reindexRing JM eX RX) A' ⋙
          SheafOfModules.pushforward.{w} (ringMap eU p eX ρ A' G τ) :=
  chartSideIso eU p ρ ≪≫ sideComparisonIso eU p eX ρ A' G τ ≪≫ (sliceSideIso eU p eX ρ A' G τ).symm

/-- The structure map is invertible when `ρ` is. -/
instance isIso_ringMap [hρ : IsIso ρ] :
    IsIso (ringMap (JCU := JCU) (JM := JM) eU p eX ρ A' G τ) := by
  have : (eU.functor ⋙ p).IsContinuous JCU KX := Functor.isContinuous_comp _ _ _ KU _
  have : (Over.forget A' ⋙ eX.functor).IsContinuous (JM.over A') KX :=
    Functor.isContinuous_comp _ _ _ JM _
  have : (G ⋙ Over.forget A' ⋙ eX.functor).IsContinuous JCU KX :=
    Functor.isContinuous_comp _ _ _ (JM.over A') _
  have : IsIso ((Functor.sheafPushforwardContinuousNatTrans τ.hom RingCat.{w} JCU KX).app RX) :=
    inferInstanceAs (IsIso ((Functor.sheafPushforwardContinuousIso τ.symm RingCat.{w} JCU KX).app
      RX).hom)
  exact IsIso.comp_isIso' (Functor.map_isIso _ ρ) this

end Stacks.SheafOfModules.ChartTransport

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
  (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)

/-- The slice of the small étale site of `X` at `A`, transported to the slice of the model. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.chartModelSlicePost :
    Over A ≌ Over ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A) :=
  Over.postEquiv A (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).symm

/-- The functor of `chartModelSlicePost` is a dense subsite. -/
instance _root_.Stacks.AlgebraicGeometry.Space.chartModelSlicePost_functor_isDenseSubsite :
    (Stacks.AlgebraicGeometry.Space.chartModelSlicePost B S hS X A).functor.IsDenseSubsite
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj).over A)
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj).over
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)) :=
  haveI : (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).symm.functor.IsDenseSubsite
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj) :=
    Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence_inverse_isDenseSubsite B S hS X.obj
  Stacks.SheafOfModules.ModelFinitePresentation.isDenseSubsite_overPost
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).symm A

/-- The inverse of `chartModelSlicePost` is a dense subsite. -/
instance _root_.Stacks.AlgebraicGeometry.Space.chartModelSlicePost_inverse_isDenseSubsite :
    (Stacks.AlgebraicGeometry.Space.chartModelSlicePost B S hS X A).inverse.IsDenseSubsite
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj).over
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A))
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj).over A) :=
  haveI : (Stacks.AlgebraicGeometry.Space.chartModelSlicePost B S hS X A).symm.inverse.IsDenseSubsite
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj).over A)
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj).over
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)) :=
    Stacks.AlgebraicGeometry.Space.chartModelSlicePost_functor_isDenseSubsite B S hS X A
  inferInstanceAs ((Stacks.AlgebraicGeometry.Space.chartModelSlicePost B S hS X A).symm.functor.IsDenseSubsite _ _)

/-- **The small étale site of a chart, read on the models, is the slice of the model of `X` at the
chart** (Stacks 04M0): the model of the chart is its small étale site, which is the slice of the
small étale site of `X` at the chart, which is the slice of the model of `X`. -/
def _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence :
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
        (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).C ≌
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)).C :=
  (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj).trans
    ((Stacks.AlgebraicGeometry.Space.SmallEtale.chartLocalizationEquivalence B S hS X.obj A).trans
        (Stacks.AlgebraicGeometry.Space.chartModelSlicePost B S hS X A))

/-- The comparison of Stacks 04M0 followed by the slice equivalence of the model. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTail :
    Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj ≌
      Over ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A) :=
  (Stacks.AlgebraicGeometry.Space.SmallEtale.chartLocalizationEquivalence B S hS X.obj A).trans (Stacks.AlgebraicGeometry.Space.chartModelSlicePost B S hS X A)

/-- The functor of `chartModelSliceTail` is continuous. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous :
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).functor.IsContinuous
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj).over
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)) :=
  @Functor.isContinuous_comp _ _ _ _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    ((Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj).over A)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj).over
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A))
    (Stacks.AlgebraicGeometry.Space.isContinuous_chartLocalization_chartSpace B S hS X A)
    (@Functor.IsDenseSubsite.instIsContinuous _ _ _ _ _ _ _
      (Stacks.AlgebraicGeometry.Space.chartModelSlicePost_functor_isDenseSubsite B S hS X A))

/-- The inverse of `chartModelSliceTail` is continuous. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTail_inverse_isContinuous :
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).inverse.IsContinuous
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj).over
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A))
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj) :=
  @Functor.isContinuous_comp _ _ _ _ _ _ _ _
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj).over
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A))
    ((Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj).over A)
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (@Functor.IsDenseSubsite.instIsContinuous _ _ _ _ _ _ _
      (Stacks.AlgebraicGeometry.Space.chartModelSlicePost_inverse_isDenseSubsite B S hS X A))
    (Stacks.AlgebraicGeometry.Space.isContinuous_chartLocalizationEquivalence_inverse_chartSpace B S hS X A)

/-- The functor of `chartModelSliceEquivalence` is continuous for the topology of the slice ringed
site. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence_functor_isContinuous :
    (Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A).functor.IsContinuous
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
          (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).J
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)).J :=
  @Functor.isContinuous_comp _ _ _ _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj).over
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A))
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence_functor_isContinuous B S hS _)
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous B S hS X A)

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence_functor_isContinuous

/-- The functor of `chartModelSliceEquivalence` is continuous for the slice topology of the model
of `X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence_functor_isContinuous' :
    (Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A).functor.IsContinuous
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
          (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).J
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).J.over
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)) :=
  Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence_functor_isContinuous B S hS X A

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence_functor_isContinuous'

/-- The inverse of `chartModelSliceEquivalence` is continuous. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence_inverse_isContinuous :
    (Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A).inverse.IsContinuous
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)).J
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
          (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).J :=
  @Functor.isContinuous_comp _ _ _ _ _ _ _ _
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj).over
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTail_inverse_isContinuous B S hS X A)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence_inverse_isContinuous B S hS _)

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence_inverse_isContinuous

/-- The chart site, read through the slice of the model, followed by the slice projection and the
model equivalence of `X`, is postcomposition with the chart, up to the counit of the model. -/
def _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceForgetIso :
    (Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A).functor ⋙
        Over.forget ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A) ⋙
          (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).functor ≅
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj).functor ⋙
        Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A) :=
  Functor.isoWhiskerLeft ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj).functor ⋙
      Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A))
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).counitIso ≪≫ Functor.rightUnitor _

/-- The functor of `chartModelSliceEquivalence`, followed by the slice projection and the model
equivalence of `X`, is continuous. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceForget_isContinuous :
    ((Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A).functor ⋙
        Over.forget ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A) ⋙
          (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).functor).IsContinuous
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
          (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).J
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).J :=
  @Functor.isContinuous_comp _ _ _ _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj).over
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence_functor_isContinuous B S hS X A)
    (@Functor.isContinuous_comp _ _ _ _ _ _ _ _ _ (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj) _
      inferInstance (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence_functor_isContinuous B S hS _))

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartModelSliceForget_isContinuous

/-- The model equivalence of the chart followed by postcomposition with the chart is continuous. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartSpaceModelPostcomp_isContinuous :
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj).functor ⋙
        Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A)
          (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A)).IsContinuous
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
          (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).J
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).J :=
  @Functor.isContinuous_comp _ _ _ _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence_functor_isContinuous B S hS _)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartSpaceModelPostcomp_isContinuous

/-- The structure map of the equivalence of ringed sites between the model of a chart and the slice
of the model of `X` at the chart: the counit of the model equivalence of `X` on functions. -/
def _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceRingMap :
    (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
          (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).O) ⟶
      ((Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A).functor.sheafPushforwardContinuous RingCat.{u}
        (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
            (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).J
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over
          ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)).J).obj
        (Stacks.SheafOfModules.Tensor.ringSheaf
            ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over
          ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)).O) :=
  Stacks.SheafOfModules.ChartTransport.ringMap
    (JCU := Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (KU := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
        (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).J)
    (KX := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).J)
    (JM := Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
    (RU := (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).O))
    (RX := (Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O))
    (hU := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_functor_isContinuous B S hS _ _)
    (hp := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_isContinuous_smallEtalePostcomp B S hS _ _)
    (hX := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_functor_isContinuous B S hS _ _)
    (hG := Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence_functor_isContinuous B S hS X A)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A))
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj)
    (𝟙 _)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)
    (Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A).functor
    (Stacks.AlgebraicGeometry.Space.chartModelSliceForgetIso B S hS X A)

/-- **Restriction to a chart, read on the models, is restriction to the slice of the model at the
chart followed by the equivalence of ringed sites.** -/
def _root_.Stacks.AlgebraicGeometry.Space.chartModelModuleIso :
    Stacks.AlgebraicGeometry.Space.etaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A) ⋙
        (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquivalence B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A)).functor ≅
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquivalence B S hS X).functor ⋙
        Stacks.AlgebraicGeometry.RingedSite.sliceEquivTransport (X := Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property)
          (Y := Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
            (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property)
          ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)
          (Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceRingMap B S hS X A) :=
  Stacks.SheafOfModules.ChartTransport.moduleIso
    (JCU := Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (KU := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
        (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).J)
    (KX := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).J)
    (JM := Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
    (RU := (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).O))
    (RX := (Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O))
    (hU := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_functor_isContinuous B S hS _ _)
    (hU' := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_inverse_isContinuous B S hS _ _)
    (hp := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_isContinuous_smallEtalePostcomp B S hS _ _)
    (hX := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_functor_isContinuous B S hS _ _)
    (hX' := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_inverse_isContinuous B S hS _ _)
    (hG := Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence_functor_isContinuous' B S hS X A)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A))
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj)
    (𝟙 _)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)
    (Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A).functor
    (Stacks.AlgebraicGeometry.Space.chartModelSliceForgetIso B S hS X A)

/-- The structure map of the chart slice is invertible. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_chartModelSliceRingMap : IsIso (Stacks.AlgebraicGeometry.Space.chartModelSliceRingMap B S hS X A) :=
  Stacks.SheafOfModules.ChartTransport.isIso_ringMap
    (JCU := Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (KU := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
        (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).J)
    (KX := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).J)
    (JM := Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
    (RU := (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).O))
    (RX := (Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O))
    (hU := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_functor_isContinuous B S hS _ _)
    (hp := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_isContinuous_smallEtalePostcomp B S hS _ _)
    (hX := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_functor_isContinuous B S hS _ _)
    (hG := Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence_functor_isContinuous' B S hS X A)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A))
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj)
    (𝟙 _)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)
    (Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A).functor
    (Stacks.AlgebraicGeometry.Space.chartModelSliceForgetIso B S hS X A) (hρ := IsIso.id _)

attribute [local instance] Stacks.AlgebraicGeometry.Space.isIso_chartModelSliceRingMap

/-- Restriction of `𝒪_X`-modules to the chart `A`, in the spelling of `D(𝒪_X)`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.chartModules :
    SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS X) ⥤
      SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A)) :=
  Stacks.AlgebraicGeometry.Space.etaleModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A)

/-- Restriction of modules to the chart is additive. -/
instance _root_.Stacks.AlgebraicGeometry.Space.chartModules_additive : (Stacks.AlgebraicGeometry.Space.chartModules B S hS X A).Additive :=
  Stacks.AlgebraicGeometry.Space.etaleModulePullback_additive B S hS _ _

/-- Restriction of modules to the chart preserves finite limits. -/
instance _root_.Stacks.AlgebraicGeometry.Space.chartModules_preservesFiniteLimits : PreservesFiniteLimits (Stacks.AlgebraicGeometry.Space.chartModules B S hS X A) :=
  Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_etaleModulePullback B S hS _ _

/-- Restriction of modules to the chart preserves finite colimits. -/
instance _root_.Stacks.AlgebraicGeometry.Space.chartModules_preservesFiniteColimits :
    PreservesFiniteColimits (Stacks.AlgebraicGeometry.Space.chartModules B S hS X A) :=
  Stacks.AlgebraicGeometry.Space.preservesFiniteColimits_etaleModulePullback B S hS _ _

/-- Restriction to the slice of the model at the chart, transported to the model of the chart. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.chartModelTransport :=
  Stacks.AlgebraicGeometry.RingedSite.sliceEquivTransport (X := Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property)
    (Y := Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
        (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)
    (Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceRingMap B S hS X A)

/-- `chartModelTransport` is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelTransport_additive : (Stacks.AlgebraicGeometry.Space.chartModelTransport B S hS X A).Additive :=
  Stacks.AlgebraicGeometry.RingedSite.sliceEquivTransport_additive (X := Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property)
    (Y := Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
        (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)
    (Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceRingMap B S hS X A)

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartModelTransport_additive

/-- `chartModelTransport` preserves finite limits. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelTransport_preservesFiniteLimits :
    PreservesFiniteLimits (Stacks.AlgebraicGeometry.Space.chartModelTransport B S hS X A) :=
  Stacks.AlgebraicGeometry.RingedSite.sliceEquivTransport_preservesFiniteLimits
    (X := Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property)
    (Y := Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
        (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)
    (Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceRingMap B S hS X A)
    (hl := Stacks.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits _)

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartModelTransport_preservesFiniteLimits

/-- `chartModelTransport` preserves finite colimits. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelTransport_preservesFiniteColimits :
    PreservesFiniteColimits (Stacks.AlgebraicGeometry.Space.chartModelTransport B S hS X A) :=
  Stacks.AlgebraicGeometry.RingedSite.sliceEquivTransport_preservesFiniteColimits
    (X := Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property)
    (Y := Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
        (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)
    (Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceRingMap B S hS X A)
    (hc := Stacks.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits.{u, u, u, u} _)

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartModelTransport_preservesFiniteColimits

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

/-- The module equivalence of the model of `X` followed by `chartModelTransport` is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelTransport_comp_additive :
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquivalence B S hS X).functor ⋙
      Stacks.AlgebraicGeometry.Space.chartModelTransport B S hS X A).Additive :=
  Functor.instAdditiveComp _ _

/-- **Restriction to a chart on derived categories, read on the models.** -/
def _root_.Stacks.AlgebraicGeometry.Space.chartModelDerivedIso :
    (Stacks.AlgebraicGeometry.Space.chartModules B S hS X A).mapDerivedCategory ⋙
        (Stacks.AlgebraicGeometry.Space.smallEtaleModelDerivedEquivalence B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A)).functor ≅
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelDerivedEquivalence B S hS X).functor ⋙
        (Stacks.AlgebraicGeometry.Space.chartModelTransport B S hS X A).mapDerivedCategory :=
  (Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).symm ≪≫
    @Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ _ _ _ _ _ _ _ _
      inferInstance inferInstance inferInstance
      (Stacks.AlgebraicGeometry.Space.chartModelTransport_comp_additive B S hS X A) inferInstance inferInstance
      (Stacks.AlgebraicGeometry.Space.chartModelModuleIso B S hS X A) ≪≫
    Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _

/-- **The derived internal Hom of an algebraic space commutes with restriction to an étale chart.**
For an étale chart `A` of `X`, with structure morphism `φ : U ⟶ X`, and `K`, `L` in `D(𝒪_X)`,
`Lφ^* R𝓗om(K, L) ≅ R𝓗om(Lφ^* K, Lφ^* L)`. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleDerivedSheafHomChartIso
    (K L : DerivedCategory (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS X))) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A)).obj
        (((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedSheafHom B S hS X).obj (op K)).obj L) ≅
      ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedSheafHom B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A)).obj
        (op ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A)).obj K))).obj
          ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A)).obj L) :=
  let P := Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackIsoEtale B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A)
    (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A)
  let eU := Stacks.AlgebraicGeometry.Space.smallEtaleModelDerivedEquivalence B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A)
  let eX := Stacks.AlgebraicGeometry.Space.smallEtaleModelDerivedEquivalence B S hS X
  let D := Stacks.AlgebraicGeometry.Space.chartModelDerivedIso B S hS X A
  let T := (Stacks.AlgebraicGeometry.Space.chartModelTransport B S hS X A).mapDerivedCategory
  P.app _ ≪≫ eU.unitIso.app _ ≪≫ eU.inverse.mapIso (D.app _) ≪≫
    eU.inverse.mapIso (T.mapIso (eX.counitIso.app _)) ≪≫
    eU.inverse.mapIso
      (Stacks.AlgebraicGeometry.RingedSite.sliceEquivTransportDerivedSheafHomIso
        (X := Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property)
        (Y := Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
            (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property)
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A)
        (Stacks.AlgebraicGeometry.Space.chartModelSliceEquivalence B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceRingMap B S hS X A)
        (hl := Stacks.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits _)
        (hc :=
          Stacks.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits.{u, u, u, u} _)
        (eX.functor.obj K) (eX.functor.obj L)) ≪≫
    eU.inverse.mapIso
      ((((Stacks.AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor _).mapIso
        (eU.functor.mapIso (P.app K) ≪≫ D.app K).op).app _) ≪≫
       ((Stacks.AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor _).obj _).mapIso
        ((D.app L).symm ≪≫ eU.functor.mapIso (P.app L).symm))

end AlgebraicGeometry.Space

end
