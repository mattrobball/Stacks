module

public import StacksFrontier.AlgebraicGeometry.Quot.ProperFlatObstructionBaseChangeGeometry
public import StacksFrontier.AlgebraicGeometry.Quot.ProperFlatChartConormalTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.BaseRingTensorModuleChangeOfRings
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleModulePullback
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPushforwardComp
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedToposModulesPullbackToposGeneral
public import StacksFrontier.AlgebraicGeometry.Quot.ProperFlatObstructionBaseChangeAdjunction

/-!
# The direct image of `𝒪_{X₀} ⊗_k I` along the special fibre of a deformation

Let `x = (X ⟶ Spec A)` be a deformation of `x₀ = (X₀ ⟶ Spec k)` over an object `A` of `𝒞_Λ`, and
let `I` be an `A`-module killed by `𝔪_A`, read as the `k`-vector space `I_k`
(`AlgebraicGeometry.ProperFlatSpaceDeformation.residueModule`). Along the closed immersion
`j : X₀ ⟶ X` of the special fibre, `j_*(𝒪_{X₀} ⊗_k I_k) ≅ 𝒪_X ⊗_A I`. This file proves it on the
small étale sites and on the `Type u` models `AlgebraicGeometry.Space.modelTopos`, for the
morphism of ringed topoi `j_m`
(`AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreModelHom`).
With the identification of `Ext` groups into a direct image along a morphism with exact direct
image, it turns `T²_{X/A}(I)` into `Hom(Lj_m^* L_{X/A}, (𝒪_{X₀} ⊗_k I_k)[2])`.

## Main results

* `AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibrePushforwardChartTensorIso`: on the
  small étale sites, `j_*(𝒪_{X₀} ⊗_k I_k) ≅ 𝒪_X ⊗_A I`.
* `AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreModelPushforwardTensorIso`: the same
  on the models, along `j_m`.
* `AlgebraicGeometry.ProperFlatSpaceDeformation.cotangentExtTwoSpecialFibreAddEquiv`:
  `T²_{X/A}(I) ≃+ Hom(Lj_m^* L_{X/A}, (𝒪_{X₀} ⊗_k I_k)[2])`.

## References

* [Stacks Project, Remark 0D1P](https://stacks.math.columbia.edu/tag/0D1P)
* [Stacks Project, Tag 0D3F](https://stacks.math.columbia.edu/tag/0D3F)
-/

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits _root_.Stacks.Deformation _root_.Stacks.Deformation.Artin

universe u

namespace CategoryTheory.Equivalence

variable {C D : Type*} [Category C] [Category D]

/-- Two equivalences with isomorphic functors have isomorphic inverses. -/
def _root_.Stacks.Root.CategoryTheory.Equivalence.inverseIsoOfFunctorIso (e₁ e₂ : C ≌ D) (α : e₁.functor ≅ e₂.functor) :
    e₁.inverse ≅ e₂.inverse :=
  e₁.inverse.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft e₁.inverse e₂.unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft e₁.inverse α.symm ≪≫ e₁.counitIso)
      e₂.inverse ≪≫ e₂.inverse.leftUnitor

end CategoryTheory.Equivalence

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)

/-- The two presentations of the Comparison Lemma for `𝒪_X`-modules and the model have the same
functor: restriction along the comparison of the model with the small étale site. -/
def _root_.Stacks.AlgebraicGeometry.Space.modulesEquivModelModulesFunctorIso :
    (Stacks.AlgebraicGeometry.Space.modulesEquivModelModules B S hS X.obj X.property).functor ≅
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor :=
  Iso.refl _

/-- The direct image of modules along `ρ_X : X_étale ⟶ model(X)` is the functor of the Comparison
Lemma. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleModelInversePushforwardModulesIso :
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelInverseRingedToposHom B S hS X).pushforwardModules ≅
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor :=
  (Stacks.AlgebraicGeometry.Space.smallEtaleModelInverseRingedSiteHom B S hS X).pushforwardToposIsoGeneral ≪≫ Iso.refl _

/-- The direct image of modules along `π_X : model(X) ⟶ X_étale` is the inverse of the
Comparison Lemma. -/
def _root_.Stacks.AlgebraicGeometry.Space.smallEtaleModelPushforwardModulesIso :
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedToposHom B S hS X).pushforwardModules ≅
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).inverse :=
  Stacks.AlgebraicGeometry.Space.smallEtaleModelPushforwardIso B S hS X ≪≫
    Stacks.Root.CategoryTheory.Equivalence.inverseIsoOfFunctorIso _ _ (Stacks.AlgebraicGeometry.Space.modulesEquivModelModulesFunctorIso B S hS X)

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.ProperFlatSpaceDeformation

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Λ k : Type u} [CommRing Λ] [Field k] [Algebra Λ k] {iΛ : Spec (.of Λ) ⟶ S}
  {x₀ : Stacks.AlgebraicGeometry.CartesianProperFlatSpaces B S hS}
  {hx₀ : (Stacks.AlgebraicGeometry.cartesianProperFlatProjection B S hS ⋙ Over.post B.inclusion).obj x₀ =
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Λ k)) ≫ iΛ)}
  (a : DeformationObject iΛ (Stacks.AlgebraicGeometry.cartesianProperFlatProjection B S hS ⋙ Over.post B.inclusion) x₀
    hx₀)

/-! ### Changing the base ring -/

/-- `Γ(Spec A) ≅ A`, as a ring map out of the base ring of the chart of a deformation. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartGammaHom : Stacks.AlgebraicGeometry.Space.baseRing B S hS (algebraOver a.algebra B S hS a.toS a.contains) →+*
    a.algebra :=
  (Scheme.ΓSpecIso (CommRingCat.of a.algebra)).hom.hom

/-- `Γ(Spec A) ⟶ Γ(Spec k) ≅ k` is the residue map, read through `Γ(Spec A) ≅ A`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartThickeningRingHom_closedPointMap :
    Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartThickeningRingHom (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.closedPointMap a) =
      (residueMap a.algebra).comp (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartGammaHom a) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (residueMap a.algebra))
  unfold Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartThickeningRingHom
  rw [Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.toScheme_map_closedPointMap]
  exact congrArg CommRingCat.Hom.hom h

/-- `Γ(Spec A) ⟶ k` is surjective. -/
theorem _root_.Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.surjective_chartThickeningRingHom_closedPointMap :
    Function.Surjective (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartThickeningRingHom (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.closedPointMap a)) := by
  rw [Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartThickeningRingHom_closedPointMap]
  exact (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.residueMap_surjective_of_artinian a.algebra).comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of a.algebra)).hom).2

/-- The base-ring datum of `X ⟶ Spec A`, read through `Γ(Spec A) ≅ A`, is that of the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartBaseRingHom_comp_chartGammaHom :
    (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartBaseRingHom a.point a.obj_eq).comp (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartGammaHom a) =
      Stacks.AlgebraicGeometry.Space.baseRingHomOfMap (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartStructureMap a.point a.obj_eq) :=
  RingHom.ext fun g => congrArg
    (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartStructureMap a.point a.obj_eq))
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of a.algebra)).hom_inv_id g)

variable (I : ModuleCat.{u} a.algebra)
  (hI : ∀ r ∈ IsLocalRing.maximalIdeal a.algebra, ∀ i : I, r • i = 0)

/-- **`I` as a `Γ(Spec A)`-module, in two ways**: through `Γ(Spec A) ≅ A`, and as the
`k`-vector space `I_k` through `Γ(Spec A) ⟶ k`. They agree, `𝔪_A` killing `I`. -/
def _root_.Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartGammaLinearEquiv :
    ((ModuleCat.restrictScalars.{u} (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartGammaHom a)).obj I) ≃ₗ[Stacks.AlgebraicGeometry.Space.baseRing B S hS
      (algebraOver a.algebra B S hS a.toS a.contains)]
      ((ModuleCat.restrictScalars.{u} (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartThickeningRingHom
        (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.closedPointMap a))).obj (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.residueModule I hI)) where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' g x := by
    change (show Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.residueModule I hI from (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartGammaHom a g • x)) =
      Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartThickeningRingHom (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.closedPointMap a) g •
        (show Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.residueModule I hI from x)
    rw [Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartThickeningRingHom_closedPointMap, RingHom.comp_apply]
    exact (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.residueModule_smul I hI _ x).symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- `chartGammaLinearEquiv` as an isomorphism of `Γ(Spec A)`-modules. -/
def _root_.Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartGammaModuleIso :
    (ModuleCat.restrictScalars.{u} (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartGammaHom a)).obj I ≅
      (ModuleCat.restrictScalars.{u} (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartThickeningRingHom
        (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.closedPointMap a))).obj (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.residueModule I hI) :=
  (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartGammaLinearEquiv a I hI).toModuleIso

/-- `𝔪_A` kills `I_k` read as a `Γ(Spec A)`-module. -/
theorem _root_.Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.smul_restrictScalars_residueModule_eq_zero
    (c : Stacks.AlgebraicGeometry.Space.baseRing B S hS (algebraOver a.algebra B S hS a.toS a.contains))
    (hc : c ∈ Stacks.AlgebraicGeometry.Space.siteMapKer B S hS (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.closedPointMap a))
    (i : (ModuleCat.restrictScalars.{u} (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartThickeningRingHom
      (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.closedPointMap a))).obj (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.residueModule I hI)) : c • i = 0 := by
  change Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartThickeningRingHom (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.closedPointMap a) c •
    (show Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.residueModule I hI from i) = 0
  have h0 : Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartThickeningRingHom (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.closedPointMap a) c = 0 := by
    exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom
      (RingHom.mem_ker.mp hc)).trans (map_zero _)
  rw [h0, zero_smul]

/-! ### The direct image on the small étale sites -/

/-- **`j_*(𝒪_{X₀} ⊗_k I_k) ≅ 𝒪_X ⊗_A I`** on the small étale sites, for an `A`-module `I` killed
by `𝔪_A`, the base rings acting through the charts `X₀ ⟶ Spec k` and `X ⟶ Spec A`. -/
def _root_.Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibrePushforwardChartTensorIso :
    (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreMap a)).obj
        ((Stacks.AlgebraicGeometry.Space.baseRingTensorModule B S hS x₀.obj.obj.left
          (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartBaseRingHom x₀ (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.obj_eq_specialFibre x₀ hx₀))).obj
            (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.residueModule I hI)) ≅
      (Stacks.AlgebraicGeometry.Space.baseRingTensorModule B S hS a.point.obj.obj.left
        (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartBaseRingHom a.point a.obj_eq)).obj I :=
  (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreMap a)).mapIso
      (((Stacks.AlgebraicGeometry.Space.baseRingTensorModuleRestrictScalarsIso B S hS x₀.obj.obj.left
          (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartThickeningRingHom (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.closedPointMap a))
          (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartBaseRingHom x₀ (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.obj_eq_specialFibre x₀ hx₀))
          (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.surjective_chartThickeningRingHom_closedPointMap a)).app (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.residueModule I hI)).symm ≪≫
        eqToIso (congrArg (fun φ => (Stacks.AlgebraicGeometry.Space.baseRingTensorModule B S hS x₀.obj.obj.left φ).obj
          ((ModuleCat.restrictScalars.{u} (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartThickeningRingHom
            (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.closedPointMap a))).obj (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.residueModule I hI)))
          (Stacks.AlgebraicGeometry.Space.ProperFlatLift.baseRingHomOfMap_chartStructureMap_comp x₀
            (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.obj_eq_specialFibre x₀ hx₀) (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.closedPointMap a)).symm)) ≪≫
    Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibrePushforwardTensorIso a _ (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.smul_restrictScalars_residueModule_eq_zero a I hI) ≪≫
    (Stacks.AlgebraicGeometry.Space.baseRingTensorModule B S hS a.point.obj.obj.left
      (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartStructureMap a.point a.obj_eq))).mapIso
        (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartGammaModuleIso a I hI).symm ≪≫
    eqToIso (congrArg (fun φ => (Stacks.AlgebraicGeometry.Space.baseRingTensorModule B S hS a.point.obj.obj.left φ).obj
      ((ModuleCat.restrictScalars.{u} (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartGammaHom a)).obj I))
      (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartBaseRingHom_comp_chartGammaHom a).symm) ≪≫
    (Stacks.AlgebraicGeometry.Space.baseRingTensorModuleRestrictScalarsIso B S hS a.point.obj.obj.left (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.chartGammaHom a)
      (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartBaseRingHom a.point a.obj_eq)
      (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of a.algebra)).hom).2).app I

/-! ### The direct image on the models -/

/-- **`j_{m*}(𝒪_{X₀} ⊗_k I_k) ≅ 𝒪_X ⊗_A I`** on the `Type u` models of the small étale ringed
topoi, for an `A`-module `I` killed by `𝔪_A`: `j_m = ρ_X ∘ j ∘ π_{X₀}`, the direct images along
`π_{X₀}` and `ρ_X` are the two halves of the Comparison Lemma, and on the small étale sites this
is `AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibrePushforwardChartTensorIso`. The
direct image of modules along `j_m` is `AlgebraicGeometry.RingedToposHom.pushforwardModules`,
which restricts scalars along the structure map of `j_m`. -/
def _root_.Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreModelPushforwardTensorIso :
    (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreModelHom a).pushforwardModules.obj
        ((Stacks.AlgebraicGeometry.Space.modelTensorFunctor (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartBaseRingHom x₀
          (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.obj_eq_specialFibre x₀ hx₀))).obj (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.residueModule I hI)) ≅
      (Stacks.AlgebraicGeometry.Space.modelTensorFunctor (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartBaseRingHom a.point a.obj_eq)).obj I :=
  let X₀ := x₀.obj.obj.left
  let X := a.point.obj.obj.left
  let φ₀ := Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartBaseRingHom x₀ (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.obj_eq_specialFibre x₀ hx₀)
  let φ := Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartBaseRingHom a.point a.obj_eq
  let N₀ := (Stacks.AlgebraicGeometry.Space.modelTensorFunctor φ₀).obj (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.residueModule I hI)
  let E₀ := Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X₀
  let E := Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X
  (Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso (Stacks.AlgebraicGeometry.Space.smallEtaleModelCompRingedToposHom
      (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreMap a)) (Stacks.AlgebraicGeometry.Space.smallEtaleModelInverseRingedToposHom B S hS X)).app N₀ ≪≫
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelInverseRingedToposHom B S hS X).pushforwardModules.mapIso
      ((Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso
          (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedToposHom B S hS X₀)
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreMap a))).app N₀ ≪≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreMap a)).pushforwardModules.mapIso
          ((Stacks.AlgebraicGeometry.Space.smallEtaleModelPushforwardModulesIso B S hS X₀).app N₀) ≪≫
        (Stacks.AlgebraicGeometry.Space.pushforwardModulesIsoModulePushforward B S hS (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreMap a)).app
          (E₀.inverse.obj N₀) ≪≫
        Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibrePushforwardChartTensorIso a I hI) ≪≫
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelInversePushforwardModulesIso B S hS X).app _ ≪≫
    E.counitIso.app ((Stacks.AlgebraicGeometry.Space.modelTensorFunctor φ).obj I)

/-! ### The obstruction groups, read on the special fibre -/

section ObstructionGroups

attribute [local instance 10000] HasDerivedCategory.standard

/-- The derived pullback along `j_m` exists (Stacks 06YY). -/
theorem _root_.Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.hasLeftDerivedFunctor_pullbackOnHomotopy_specialFibreModelHom :
    (Stacks.Cohomology.DerivedPullbackOfToposHom.pullbackOnHomotopy
      (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreModelHom a)).HasLeftDerivedFunctor
      (Stacks.Cohomology.DerivedPullbackOfToposHom.quasiIsoTarget
        (Y := Stacks.AlgebraicGeometry.Space.modelTopos a.point.obj.obj.left)) :=
  Stacks.Cohomology.DerivedPullbackOfToposHom.hasLeftDerivedFunctor_pullbackOnHomotopy
    (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreModelHom a)

attribute [local instance] Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.hasLeftDerivedFunctor_pullbackOnHomotopy_specialFibreModelHom

/-- **`T²_{X/A}(I) = Hom(Lj_m^* L_{X/A}, (𝒪_{X₀} ⊗_k I_k)[2])`** for an `A`-module `I` killed by
`𝔪_A`: `T²_{X/A}(I) = Ext²(L_{X/A}, 𝒪_X ⊗_A I)`
(`AlgebraicGeometry.Space.cotangentExtFunctorObjEquiv`), `𝒪_X ⊗_A I ≅ j_{m*}(𝒪_{X₀} ⊗_k I_k)`
(`AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreModelPushforwardTensorIso`), and
`Hom(K, (j_{m*}G)[2]) = Hom(Lj_m^* K, G[2])`, the direct image along `j_m` being exact
(`Stacks.Cohomology.DerivedPushforward.homShiftSingleAddEquivOfIsEquivalence`). The derived
categories are the standard ones. -/
def _root_.Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.cotangentExtTwoSpecialFibreAddEquiv :
    (Stacks.AlgebraicGeometry.Space.cotangentExtTwo (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartStructureMap a.point a.obj_eq)
        (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartBaseRingHom a.point a.obj_eq)).obj I ≃+
      ((Stacks.Cohomology.DerivedPullbackOfToposHom.derivedPullback (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreModelHom a)).obj
          (Stacks.AlgebraicGeometry.Space.modelRingedToposHom
            (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartStructureMap a.point a.obj_eq)).cotangentComplexDerived ⟶
        ((DerivedCategory.singleFunctor _ 0).obj ((Stacks.AlgebraicGeometry.Space.modelTensorFunctor
          (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartBaseRingHom x₀ (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.obj_eq_specialFibre x₀ hx₀))).obj
            (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.residueModule I hI)))⟦(2 : ℤ)⟧) :=
  (Stacks.AlgebraicGeometry.Space.cotangentExtFunctorObjEquiv (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartStructureMap a.point a.obj_eq)
      (Stacks.AlgebraicGeometry.Space.ProperFlatLift.chartBaseRingHom a.point a.obj_eq) 2 I).trans
    ((AddEquiv.mk ((Iso.refl _).homCongr ((shiftFunctor _ (2 : ℤ)).mapIso
        ((DerivedCategory.singleFunctor _ 0).mapIso
          (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreModelPushforwardTensorIso a I hI).symm)))
      (fun f g => by simp [Iso.homCongr_apply, Preadditive.add_comp])).trans
    (Stacks.Cohomology.DerivedPushforward.homShiftSingleAddEquivOfIsEquivalence
      (Stacks.AlgebraicGeometry.ProperFlatSpaceDeformation.specialFibreModelHom a) _ _ 2))

end ObstructionGroups

end AlgebraicGeometry.ProperFlatSpaceDeformation

end
