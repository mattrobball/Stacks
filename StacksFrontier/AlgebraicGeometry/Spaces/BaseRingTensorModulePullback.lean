module

public import StacksFrontier.AlgebraicGeometry.Spaces.BaseRingTensorModuleFlat
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartDiagramBaseChangeComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.RegularAlterationImpliedProperties
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedZariskiRestriction

/-!
# `𝒪_T ⊗_R -` commutes with pullback along `X ⟶ T`

Let `T` be an object of the big fppf site, read as an algebraic space, with ring of global
functions `R = Γ(T, 𝒪_T)`, and let `f : X ⟶ T` be a morphism of algebraic spaces.  For an
`R`-module `M` this file constructs the identification

`f^*(𝒪_T ⊗_R M) ≅ 𝒪_X ⊗_R M`,

natural in `M`, where `𝒪_X ⊗_R -` is `AlgebraicGeometry.Space.baseRingTensorModule` for the
base-ring datum `AlgebraicGeometry.Space.baseRingHomOfMap f` of `f`.

## Main definitions

* `AlgebraicGeometry.Space.modelSectionsHomEquiv`: global sections of an `𝒪_X`-module read on
  the model of the small étale site are the morphisms out of `𝒪_X`.
* `AlgebraicGeometry.Space.pushforwardGlobalSectionsIso`: `Γ(T, f_*F) ≅ Γ(X, F)` as
  `R`-modules, naturally in `F`.
* `AlgebraicGeometry.Space.baseRingTensorModulePullbackIso`: **`f^*(𝒪_T ⊗_R M) ≅ 𝒪_X ⊗_R M`**.

## Main results

* `AlgebraicGeometry.Space.modulePullbackUnitIso_inv_comp_map_unitModuleMul`: the identification
  `f^*𝒪_T ≅ 𝒪_X` is linear over pulling back global functions along `f`.

## References

* [Stacks Project, Tag 0D3X](https://stacks.math.columbia.edu/tag/0D3X)
* [Stacks Project, Tag 0D3F](https://stacks.math.columbia.edu/tag/0D3F)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.modulePushforward_additive

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Stacks.Cohomology.SiteModules

universe u

/-- A morphism out of the free module of rank one is determined by its value on `1`. -/
private theorem _root_.Stacks.unit_hom_val_app_eq_smul {C : Type*} [Category C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] {R : Sheaf J RingCat.{u}}
    {M : SheafOfModules.{u} R} (v : SheafOfModules.unit R ⟶ M) (W : Cᵒᵖ) (c : R.obj.obj W) :
    v.val.app W c = c • v.val.app W (1 : R.obj.obj W) := by
  have h : v.val.app W (c • (1 : R.obj.obj W)) = c • v.val.app W (1 : R.obj.obj W) :=
    map_smul _ _ _
  rwa [smul_eq_mul, mul_one] at h

namespace Stacks.Cohomology.SiteModules

variable {C : Type*} [Category C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})] {R : Sheaf J RingCat.{u}}

/-- A global section of a sheaf of rings, as a global section of the free module of rank one. -/
def unitSection (a : RingCat.sectionsSubring R.obj) : (SheafOfModules.unit R).sections :=
  ⟨a.val, a.property⟩

/-- **Multiplication by a global section, as a morphism out of the free module of rank one.**
The morphism `𝒪 ⟶ M` attached to `a • s` is multiplication by `a` on `𝒪` followed by the morphism
attached to `s`. -/
theorem unitHomEquiv_symm_smul (M : SheafOfModules.{u} R) (a : RingCat.sectionsSubring R.obj)
    (s : M.sections) :
    (SheafOfModules.unitHomEquiv M).symm (a • s) =
      (SheafOfModules.unitHomEquiv _).symm (unitSection a) ≫
        (SheafOfModules.unitHomEquiv M).symm s := by
  refine (SheafOfModules.unitHomEquiv M).injective ?_
  rw [Equiv.apply_symm_apply, SheafOfModules.unitHomEquiv_comp_apply, Equiv.apply_symm_apply]
  refine Subtype.ext (funext fun W => ?_)
  change a.val W • s.eval W = ((SheafOfModules.unitHomEquiv M).symm s).val.app W (a.val W)
  rw [unit_hom_val_app_eq_smul, CategoryTheory.Sheaf.unitHomEquiv_symm_val_app_one]

end Stacks.Cohomology.SiteModules

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Model

variable (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) {R : Type u} [CommRing R]
  (φ : R →+* Stacks.AlgebraicGeometry.Space.modelGlobalFunctions B S hS X)

/-- **Global sections read on the model are the morphisms out of `𝒪_X`.** -/
def _root_.Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    (Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS X φ).obj F ≃ (Stacks.AlgebraicGeometry.Space.unitModule B S hS X.property ⟶ F) where
  toFun s := (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).fullyFaithfulFunctor.preimage
    ((SheafOfModules.unitHomEquiv ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.obj F)).symm s)
  invFun v := SheafOfModules.unitHomEquiv ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.obj F)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.map v)
  left_inv _ :=
    (congrArg (SheafOfModules.unitHomEquiv _)
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).fullyFaithfulFunctor.map_preimage _)).trans
      (Equiv.apply_symm_apply _ _)
  right_inv v :=
    (congrArg (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).fullyFaithfulFunctor.preimage
      (Equiv.symm_apply_apply _ _)).trans
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).fullyFaithfulFunctor.preimage_map v)

/-- A morphism out of `𝒪_X` is multiplication of its value on the unit section. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.unitModule_hom_val_app {F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} (v : Stacks.AlgebraicGeometry.Space.unitModule B S hS
    X.property ⟶ F)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) (c : Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property W) :
    v.val.app (op W) c = c • v.val.app (op W) (1 : Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property W) :=
  Stacks.unit_hom_val_app_eq_smul v (op W) c

/-- The inverse of `AlgebraicGeometry.Space.modelSectionsHomEquiv` is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_symm_add (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (v w : Stacks.AlgebraicGeometry.Space.unitModule B S hS X.property ⟶ F) :
    (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ F).symm (v + w) =
      (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ F).symm v + (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ F).symm w :=
  Subtype.ext (funext fun _ => rfl)

/-- `AlgebraicGeometry.Space.modelSectionsHomEquiv` is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_add (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (s t : (Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS X φ).obj F) :
    Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ F (s + t) =
      Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ F s + Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ F t := by
  refine (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ F).symm.injective ?_
  rw [Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_symm_add, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

/-- Multiplication by a global function, as an endomorphism of `𝒪_X`. -/
def _root_.Stacks.AlgebraicGeometry.Space.unitModuleMul (a : GlobalFunctionRing (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property)) :
    Stacks.AlgebraicGeometry.Space.unitModule B S hS X.property ⟶ Stacks.AlgebraicGeometry.Space.unitModule B S hS X.property :=
  (SheafOfModules.unitHomEquiv _).symm (unitSection a)

/-- Multiplication by `a` sends the unit function to `a`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.unitModuleMul_val_app_one (a : GlobalFunctionRing (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property))
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    (Stacks.AlgebraicGeometry.Space.unitModuleMul B S hS X a).val.app (op W) (1 : Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property
        W) = a.val (op W) :=
  Stacks.CategoryTheory.Sheaf.unitHomEquiv_symm_val_app_one _ (unitSection a) (op W)

/-- The inverse of `AlgebraicGeometry.Space.modelSectionsHomEquiv` is restriction to the model
followed by `SheafOfModules.unitHomEquiv`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_symm_apply (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (v : Stacks.AlgebraicGeometry.Space.unitModule B S hS X.property ⟶ F) :
    (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ F).symm v =
      SheafOfModules.unitHomEquiv ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.obj F)
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.map v) :=
  rfl

/-- The value over an object of the model of the global section attached to `v : 𝒪_X ⟶ F` is the
value of `v` on the unit function there. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_symm_val (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (v : Stacks.AlgebraicGeometry.Space.unitModule B S hS X.property ⟶ F) (V : (SmallModel.{u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj))ᵒᵖ) :
    ((Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ F).symm v).val V =
      v.val.app (op ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquiv B S hS X).inverse.obj V.unop))
        (1 : Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property
            ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquiv B S hS X).inverse.obj V.unop)) :=
  rfl

/-- Restricted to the model, multiplication by a global function of `X` is multiplication by its
restriction. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.functor_map_unitModuleMul (a : GlobalFunctionRing
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property)) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.map (Stacks.AlgebraicGeometry.Space.unitModuleMul B S hS X a) =
      (SheafOfModules.unitHomEquiv
        (SheafOfModules.unit
          (ringSheafOfSite.{u, u, u} (Stacks.AlgebraicGeometry.Space.smallEtaleModelStructureSheaf B S hS X)))).symm
        (unitSection (Stacks.AlgebraicGeometry.Space.modelGlobalFunctionsHom B S hS X a)) :=
  (SheafOfModules.unitHomEquiv _).injective (Subtype.ext (funext fun V =>
    (Stacks.AlgebraicGeometry.Space.unitModuleMul_val_app_one B S hS X a _).trans
      (Stacks.CategoryTheory.Sheaf.unitHomEquiv_symm_val_app_one _
        (unitSection (Stacks.AlgebraicGeometry.Space.modelGlobalFunctionsHom B S hS X a)) V).symm))

/-- **The inverse of `AlgebraicGeometry.Space.modelSectionsHomEquiv` is `Γ(T, 𝒪_T)`-linear** for
the base-ring datum of `f : X ⟶ T`: precomposing with multiplication by the pullback of `r` is
multiplication by `r`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_symm_comp {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (f : X ⟶ Stacks.AlgebraicGeometry.schemeSpace T)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (r : Stacks.AlgebraicGeometry.Space.baseRing B S hS T) (v : Stacks.AlgebraicGeometry.Space.unitModule B S hS
        X.property ⟶ F) :
    (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap f) F).symm
        (Stacks.AlgebraicGeometry.Space.unitModuleMul B S hS X (Stacks.AlgebraicGeometry.Space.globalFunctionsOfMap f r) ≫ v) =
      r • (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap f) F).symm v := by
  refine Eq.trans ?_ (ModuleCat.restrictScalars.smul_def (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap f)
    (M := (globalSectionsFunctor (ringSheafOfSite.{u, u, u}
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelStructureSheaf B S hS X))).obj
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.obj F)) r _).symm
  refine (SheafOfModules.unitHomEquiv
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.obj F)).symm.injective ?_
  refine Eq.trans ?_ (unitHomEquiv_symm_smul
    (R := ringSheafOfSite.{u, u, u} (Stacks.AlgebraicGeometry.Space.smallEtaleModelStructureSheaf B S hS X))
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.obj F) _ _).symm
  have h1 := (Equiv.symm_apply_apply (SheafOfModules.unitHomEquiv
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.obj F))
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.map
        (Stacks.AlgebraicGeometry.Space.unitModuleMul B S hS X (Stacks.AlgebraicGeometry.Space.globalFunctionsOfMap f r) ≫ v))).trans
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.map_comp _ _)
  have h2 := Equiv.symm_apply_apply (SheafOfModules.unitHomEquiv
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.obj F))
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B S hS X).functor.map v)
  exact h1.trans (congrArg₂ (· ≫ ·)
    (Stacks.AlgebraicGeometry.Space.functor_map_unitModuleMul B S hS X (Stacks.AlgebraicGeometry.Space.globalFunctionsOfMap f r)) h2.symm)

/-- `AlgebraicGeometry.Space.modelSectionsHomEquiv` carries multiplication by `r` to precomposition
with multiplication by the pullback of `r`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_smul {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (f : X ⟶ Stacks.AlgebraicGeometry.schemeSpace T)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (r : Stacks.AlgebraicGeometry.Space.baseRing B S hS T)
    (s : (Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS X (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap f)).obj F) :
    Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap f) F (r • s) =
      Stacks.AlgebraicGeometry.Space.unitModuleMul B S hS X (Stacks.AlgebraicGeometry.Space.globalFunctionsOfMap f r) ≫
        Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap f) F s := by
  refine (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap f) F).symm.injective ?_
  rw [Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_symm_comp B S hS X f F r, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

/-- The inverse of `AlgebraicGeometry.Space.modelSectionsHomEquiv` is natural in the module. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_symm_naturality {F G : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property}
    (g : F ⟶ G) (v : Stacks.AlgebraicGeometry.Space.unitModule B S hS X.property ⟶ F) :
    (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ G).symm (v ≫ g) =
      (Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS X φ).map g
        ((Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ F).symm v) :=
  Subtype.ext (funext fun _ => rfl)

/-- `AlgebraicGeometry.Space.modelSectionsHomEquiv` is natural in the module. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_naturality {F G : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} (g : F ⟶ G)
    (s : (Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS X φ).obj F) :
    Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ G ((Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS X φ).map g s) =
      Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ F s ≫ g := by
  refine (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X φ G).symm.injective ?_
  rw [Equiv.symm_apply_apply, Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_symm_naturality, Equiv.symm_apply_apply]

end Model

section Pullback

variable {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (f : X ⟶ Stacks.AlgebraicGeometry.schemeSpace T)

/-- The commutative square of étale charts given by an étale chart `U` of `X` above the identity
chart of `T`, joined by the morphism `U ⟶ T` that `f` induces. -/
def _root_.Stacks.AlgebraicGeometry.Space.chartDiagramToBase (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    Stacks.AlgebraicGeometry.Space.ChartDiagram B S hS X.obj (Stacks.AlgebraicGeometry.schemeSpace T).obj f.hom where
  U := U
  V := Stacks.AlgebraicGeometry.Space.selfChart B S hS T
  g := Stacks.AlgebraicGeometry.Space.chartToBaseOfMap f U
  comm := (Stacks.AlgebraicGeometry.Space.yoneda_map_chartToBaseOfMap f U).symm.trans (Category.comp_id _).symm

/-- The identity of `T` induces the identity on the identity chart of `T`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartToBase_id_selfChart :
    Stacks.AlgebraicGeometry.Space.chartToBaseOfMap (𝟙 (Stacks.AlgebraicGeometry.schemeSpace T)) (Stacks.AlgebraicGeometry.Space.selfChart B S hS T) = 𝟙 T :=
  yoneda.map_injective ((Stacks.AlgebraicGeometry.Space.yoneda_map_chartToBaseOfMap _ _).trans
    ((Category.id_comp _).trans (yoneda.map_id T).symm))

/-- Pulling back the global function `r` of `T` along the chart square of `U` gives its pullback
along `f`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartDiagramRestrict_globalFunctionsOfMap_id (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (r : Stacks.AlgebraicGeometry.Space.baseRing B S hS T) :
    Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f (Stacks.AlgebraicGeometry.Space.chartDiagramToBase B S hS f U)
        (show Stacks.AlgebraicGeometry.Space.chartRing B S hS (Stacks.AlgebraicGeometry.schemeSpace T).obj (Stacks.AlgebraicGeometry.schemeSpace T).property
            (Stacks.AlgebraicGeometry.Space.selfChart B S hS T) from
          (Stacks.AlgebraicGeometry.Space.globalFunctionsOfMap (𝟙 (Stacks.AlgebraicGeometry.schemeSpace T)) r).val (op (Stacks.AlgebraicGeometry.Space.selfChart B S hS T))) =
      (show Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property U from (Stacks.AlgebraicGeometry.Space.globalFunctionsOfMap f r).val (op U)) := by
  have h := Stacks.AlgebraicGeometry.Space.chartToBase_id_selfChart B S hS (T := T)
  dsimp only [Stacks.AlgebraicGeometry.Space.chartDiagramRestrict, Stacks.AlgebraicGeometry.Space.chartDiagramPullback, Stacks.AlgebraicGeometry.Space.globalFunctionsOfMap, Stacks.AlgebraicGeometry.Space.chartDiagramToBase,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have h2 : ∀ x, (CommRingCat.Hom.hom (Scheme.Γ.map
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (𝟙 T)).op)) x = x := fun x => by
    simp only [op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply]
  rw [h]
  exact congrArg (RingCat.Hom.hom ((forget₂ CommRingCat RingCat).map
    (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.chartToBaseOfMap f U)).op))) (h2 r)

/-- **The identification `f^*𝒪_T ≅ 𝒪_X` is linear over pulling back global functions.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso_inv_comp_map_unitModuleMul (r : Stacks.AlgebraicGeometry.Space.baseRing B S hS T) :
    (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS f).inv ≫ (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).map
        (Stacks.AlgebraicGeometry.Space.unitModuleMul B S hS (Stacks.AlgebraicGeometry.schemeSpace T) (Stacks.AlgebraicGeometry.Space.globalFunctionsOfMap (𝟙 (Stacks.AlgebraicGeometry.schemeSpace T)) r)) =
      Stacks.AlgebraicGeometry.Space.unitModuleMul B S hS X (Stacks.AlgebraicGeometry.Space.globalFunctionsOfMap f r) ≫ (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS f).inv := by
  refine (SheafOfModules.unitHomEquiv _).injective (Subtype.ext (funext fun W => ?_))
  obtain ⟨U⟩ := W
  let d := Stacks.AlgebraicGeometry.Space.chartDiagramToBase B S hS f U
  let a := Stacks.AlgebraicGeometry.Space.globalFunctionsOfMap (𝟙 (Stacks.AlgebraicGeometry.schemeSpace T)) r
  have hL : ((Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS f).inv ≫ (Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).map
      (Stacks.AlgebraicGeometry.Space.unitModuleMul B S hS (Stacks.AlgebraicGeometry.schemeSpace T) a)).val.app (op d.U) (1 : Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj
          X.property U) =
      Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS f d (show Stacks.AlgebraicGeometry.Space.chartRing B S hS (Stacks.AlgebraicGeometry.schemeSpace T).obj
          (Stacks.AlgebraicGeometry.schemeSpace T).property d.V
        from a.val (op d.V)) •
        (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS f).inv.val.app (op d.U) (1 : Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj
            X.property U) := by
    refine (Stacks.AlgebraicGeometry.Space.comp_val_app_apply B S hS _ _ (op d.U) _).trans ?_
    refine (congrArg (fun z => ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).map
      (Stacks.AlgebraicGeometry.Space.unitModuleMul B S hS (Stacks.AlgebraicGeometry.schemeSpace T) a)).val.app (op d.U) z)
      (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso_inv_val_app_one B S hS f d)).trans ?_
    refine (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_map B S hS f _ _ d _).trans ?_
    refine (congrArg (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS f _ d)
      (Stacks.AlgebraicGeometry.Space.unitModuleMul_val_app_one B S hS (Stacks.AlgebraicGeometry.schemeSpace T) a d.V)).trans ?_
    exact Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_unit B S hS f d _
  have hR : (Stacks.AlgebraicGeometry.Space.unitModuleMul B S hS X (Stacks.AlgebraicGeometry.Space.globalFunctionsOfMap f r) ≫
      (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS f).inv).val.app (op U) (1 : Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj
          X.property U) =
      (show Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property U from (Stacks.AlgebraicGeometry.Space.globalFunctionsOfMap f r).val (op U)) •
        (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS f).inv.val.app (op U) (1 : Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj
            X.property U) := by
    refine (Stacks.AlgebraicGeometry.Space.comp_val_app_apply B S hS _ _ (op U) _).trans ?_
    refine (congrArg (fun z => (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS f).inv.val.app (op U) z)
      (Stacks.AlgebraicGeometry.Space.unitModuleMul_val_app_one B S hS X (Stacks.AlgebraicGeometry.Space.globalFunctionsOfMap f r) U)).trans ?_
    exact Stacks.AlgebraicGeometry.Space.unitModule_hom_val_app B S hS X (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS f).inv U _
  exact hL.trans ((congrArg (· • _)
    (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict_globalFunctionsOfMap_id B S hS f U r)).trans hR.symm)

/-- Global sections of the direct image `f_*F`, read on the model of `T` as a
`Γ(T, 𝒪_T)`-module, are the morphisms `𝒪_X ⟶ F`. -/
def _root_.Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    (Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS (Stacks.AlgebraicGeometry.schemeSpace T)
        (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap (𝟙 (Stacks.AlgebraicGeometry.schemeSpace T)))).obj ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F) ≃
      (Stacks.AlgebraicGeometry.Space.unitModule B S hS X.property ⟶ F) :=
  (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS (Stacks.AlgebraicGeometry.schemeSpace T) _ _).trans
    (((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f).homEquiv _ _).symm.trans
      ((Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS f).homCongr (Iso.refl F)))

/-- `AlgebraicGeometry.Space.pushforwardSectionsHomEquiv`, unfolded. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv_apply (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (s : (Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS (Stacks.AlgebraicGeometry.schemeSpace T)
        (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap (𝟙 (Stacks.AlgebraicGeometry.schemeSpace T)))).obj ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F)) :
    Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv B S hS f F s =
      (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS f).inv ≫ ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f).homEquiv _ _).symm
        (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS (Stacks.AlgebraicGeometry.schemeSpace T) _ _ s) := by
  simp only [Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom,
    Category.comp_id]

/-- `AlgebraicGeometry.Space.pushforwardSectionsHomEquiv` is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv_add (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (s t : (Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS (Stacks.AlgebraicGeometry.schemeSpace T)
        (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap (𝟙 (Stacks.AlgebraicGeometry.schemeSpace T)))).obj ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F)) :
    Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv B S hS f F (s + t) =
      Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv B S hS f F s + Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv B S hS f F t := by
  have := (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f).left_adjoint_additive
  rw [Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv_apply, Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv_apply,
    Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv_apply, Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_add,
    Adjunction.homAddEquiv_symm_add, Preadditive.comp_add]

/-- `AlgebraicGeometry.Space.pushforwardSectionsHomEquiv` carries multiplication by `r` to
precomposition with multiplication by the pullback of `r` to `X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv_smul (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (r : Stacks.AlgebraicGeometry.Space.baseRing B S hS T)
    (s : (Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS (Stacks.AlgebraicGeometry.schemeSpace T)
        (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap (𝟙 (Stacks.AlgebraicGeometry.schemeSpace T)))).obj ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F)) :
    Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv B S hS f F (r • s) =
      Stacks.AlgebraicGeometry.Space.unitModuleMul B S hS X (Stacks.AlgebraicGeometry.Space.globalFunctionsOfMap f r) ≫
        Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv B S hS f F s := by
  have hT := Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_smul B S hS (Stacks.AlgebraicGeometry.schemeSpace T) (𝟙 _)
    ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F) r s
  refine (Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv_apply B S hS f F (r • s)).trans ?_
  refine (congrArg (fun v => (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS f).inv ≫
    ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f).homEquiv _ _).symm v) hT).trans ?_
  refine (congrArg (fun v => (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B S hS f).inv ≫ v)
    ((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f).homEquiv_naturality_left_symm _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso_inv_comp_map_unitModuleMul B S hS f r)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (_ ≫ ·) (Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv_apply B S hS f F s).symm

/-- `AlgebraicGeometry.Space.pushforwardSectionsHomEquiv` is natural in the module. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv_naturality {F G : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property}
    (g : F ⟶ G) (s : (Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS (Stacks.AlgebraicGeometry.schemeSpace T)
        (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap (𝟙 (Stacks.AlgebraicGeometry.schemeSpace T)))).obj ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F)) :
    Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv B S hS f G
        ((Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS (Stacks.AlgebraicGeometry.schemeSpace T)
          (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap (𝟙 (Stacks.AlgebraicGeometry.schemeSpace T)))).map ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).map g) s) =
      Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv B S hS f F s ≫ g := by
  rw [Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv_apply, Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv_apply,
    Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_naturality, Adjunction.homEquiv_naturality_right_symm, Category.assoc]

/-- Global sections of `f_*F` over `T` are global sections of `F` over `X`, as
`Γ(T, 𝒪_T)`-modules. -/
def _root_.Stacks.AlgebraicGeometry.Space.pushforwardSectionsLinearEquiv (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    (Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS (Stacks.AlgebraicGeometry.schemeSpace T)
        (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap (𝟙 (Stacks.AlgebraicGeometry.schemeSpace T)))).obj ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F)
      ≃ₗ[Stacks.AlgebraicGeometry.Space.baseRing B S hS T] (Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS X (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap f)).obj F where
  toEquiv := (Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv B S hS f F).trans
    (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap f) F).symm
  map_add' s t := by
    simp only [Equiv.toFun_as_coe, Equiv.trans_apply, Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv_add,
      Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_symm_add]
  map_smul' r s := by
    simp only [Equiv.toFun_as_coe, Equiv.trans_apply, Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv_smul,
      Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_symm_comp, RingHom.id_apply]

/-- **Global sections of a direct image.** For `f : X ⟶ T`, global sections of `f_*F` over `T`
and global sections of `F` over `X`, both read as `Γ(T, 𝒪_T)`-modules, agree naturally in `F`. -/
def _root_.Stacks.AlgebraicGeometry.Space.pushforwardGlobalSectionsIso :
    Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f ⋙ Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS (Stacks.AlgebraicGeometry.schemeSpace T)
        (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap (𝟙 (Stacks.AlgebraicGeometry.schemeSpace T))) ≅
      Stacks.AlgebraicGeometry.Space.baseRingGlobalSectionsModule B S hS X (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap f) :=
  NatIso.ofComponents (fun F => (Stacks.AlgebraicGeometry.Space.pushforwardSectionsLinearEquiv B S hS f F).toModuleIso)
    (fun {F G} g => by
      ext s
      exact (congrArg (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap f) G).symm
        (Stacks.AlgebraicGeometry.Space.pushforwardSectionsHomEquiv_naturality B S hS f g s)).trans
        (Stacks.AlgebraicGeometry.Space.modelSectionsHomEquiv_symm_naturality B S hS X _ g _))

/-- **`𝒪_T ⊗_R -` commutes with pullback along `f : X ⟶ T`**, `R = Γ(T, 𝒪_T)`:
`f^*(𝒪_T ⊗_R M) ≅ 𝒪_X ⊗_R M`, naturally in the `R`-module `M`. -/
def _root_.Stacks.AlgebraicGeometry.Space.baseRingTensorModulePullbackIso :
    Stacks.AlgebraicGeometry.Space.baseRingTensorModule B S hS (Stacks.AlgebraicGeometry.schemeSpace T) (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap (𝟙 (Stacks.AlgebraicGeometry.schemeSpace T))) ⋙
        Stacks.AlgebraicGeometry.Space.modulePullback B S hS f ≅
      Stacks.AlgebraicGeometry.Space.baseRingTensorModule B S hS X (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap f) :=
  ((Stacks.AlgebraicGeometry.Space.baseRingTensorModuleAdjunction B S hS (Stacks.AlgebraicGeometry.schemeSpace T) _).comp
      (Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f)).leftAdjointUniq
    ((Stacks.AlgebraicGeometry.Space.baseRingTensorModuleAdjunction B S hS X (Stacks.AlgebraicGeometry.Space.baseRingHomOfMap f)).ofNatIsoRight
      (Stacks.AlgebraicGeometry.Space.pushforwardGlobalSectionsIso B S hS f).symm)

end Pullback

end AlgebraicGeometry.Space
