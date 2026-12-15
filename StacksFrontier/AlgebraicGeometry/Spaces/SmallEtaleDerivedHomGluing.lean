module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomSiteEquivalenceAnyUniverse
public import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowCoreflection
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence
public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SectionsComponents
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSheafHomChart
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedHomGluingTransport
public import StacksFrontier.CategoryTheory.Sites.QuasiCompact.CoveringSetTransport

/-!
# Restriction to an étale chart through the slice of the model

Let `X` be an algebraic space and `A` an étale chart of `X`. Restriction of `𝒪_X`-modules to
`A` is restriction to the slice of the equi-universe model of the small étale site of `X` at the
object corresponding to `A`, read on the small étale site of the chart along the comparison of
Stacks 04M0. For a morphism of charts `c : C ⟶ A`, reading the slice at `A` and then restricting
along `c` is restricting along the corresponding morphism of slices and then reading the slice
at `C`.

## Main definitions

* `Stacks.SheafOfModules.ChartSliceTransport.moduleIso`: for a functor `G : C_A ⥤ M/A'` and
  `τ : G ⋙ forget ⋙ e ≅ p`, restriction to the slice at `A'` read along `G` is the direct image
  along `p`.
* `Stacks.SheafOfModules.ChartSliceTransport.transportRestrictIso`: the compatibility of these
  readings with a morphism of charts, given a 2-cell between the site functors.
* `AlgebraicGeometry.Space.chartModelSliceTransport`,
  `AlgebraicGeometry.Space.chartModelSliceTransportIso`:
  the case of an étale chart of an algebraic space.

## References

* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquivalence_functor_additive

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace Stacks.SheafOfModules.ChartSliceTransport

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {CA : Type u₁} [Category.{v₁} CA] {DX : Type u₂} [Category.{v₂} DX]
  {M : Type u₃} [Category.{v₃} M]
  {JA : GrothendieckTopology CA} {KX : GrothendieckTopology DX} {JM : GrothendieckTopology M}
  (eX : M ≌ DX) [hX : eX.functor.IsContinuous JM KX] [hX' : eX.inverse.IsContinuous KX JM]
  (RX : Sheaf KX RingCat.{w})
  (pA : CA ⥤ DX) [hpA : pA.IsContinuous JA KX]
  (A' : M) (GA : CA ⥤ Over A') [hGA : GA.IsContinuous JA (JM.over A')]
  (τA : GA ⋙ Over.forget A' ⋙ eX.functor ≅ pA)

/-- The structure map of the reading of the slice at `A'` on `CA` along `GA`. -/
def ringMap :
    (pA.sheafPushforwardContinuous RingCat.{w} JA KX).obj RX ⟶
      (GA.sheafPushforwardContinuous RingCat.{w} JA (JM.over A')).obj
        ((Stacks.SheafOfModules.reindexRing JM eX RX).over A') :=
  haveI : (Over.forget A' ⋙ eX.functor).IsContinuous (JM.over A') KX :=
    Functor.isContinuous_comp _ _ _ JM _
  haveI : (GA ⋙ Over.forget A' ⋙ eX.functor).IsContinuous JA KX :=
    Functor.isContinuous_comp _ _ _ (JM.over A') _
  (Functor.sheafPushforwardContinuousNatTrans τA.hom RingCat.{w} JA KX).app RX

/-- Modules on the slice at `A'`, read on `CA` along `GA`. -/
abbrev transport :
    SheafOfModules.{w} ((Stacks.SheafOfModules.reindexRing JM eX RX).over A') ⥤
      SheafOfModules.{w} ((pA.sheafPushforwardContinuous RingCat.{w} JA KX).obj RX) :=
  SheafOfModules.pushforward.{w} (ringMap eX RX pA A' GA τA)

/-- The slice-side composite, as one direct image. -/
def sliceSideIso :
    (Stacks.SheafOfModules.reindexEquivalence (J' := JM) eX RX).functor ⋙
        SheafOfModules.overFunctor (Stacks.SheafOfModules.reindexRing JM eX RX) A' ⋙
          transport eX RX pA A' GA τA ≅
      haveI : (GA ⋙ Over.forget A').IsContinuous JA JM :=
        Functor.isContinuous_comp _ _ _ (JM.over A') _
      haveI : ((GA ⋙ Over.forget A') ⋙ eX.functor).IsContinuous JA KX :=
        Functor.isContinuous_comp _ _ _ JM _
      SheafOfModules.pushforward.{w} (F := (GA ⋙ Over.forget A') ⋙ eX.functor)
        ((ringMap eX RX pA A' GA τA ≫
          (GA.sheafPushforwardContinuous RingCat.{w} JA (JM.over A')).map
            (𝟙 ((Stacks.SheafOfModules.reindexRing JM eX RX).over A'))) ≫
          ((GA ⋙ Over.forget A').sheafPushforwardContinuous RingCat.{w} JA JM).map
            (𝟙 (Stacks.SheafOfModules.reindexRing JM eX RX))) :=
  haveI : (GA ⋙ Over.forget A').IsContinuous JA JM :=
    Functor.isContinuous_comp _ _ _ (JM.over A') _
  Functor.isoWhiskerLeft
      (SheafOfModules.pushforward.{w} (𝟙 (Stacks.SheafOfModules.reindexRing JM eX RX)))
      (SheafOfModules.pushforwardComp (ringMap eX RX pA A' GA τA)
        (𝟙 ((Stacks.SheafOfModules.reindexRing JM eX RX).over A'))) ≪≫
    SheafOfModules.pushforwardComp _ _

/-- **Restriction to the slice at `A'` read on `CA` is the direct image along `pA`.** -/
def moduleIso :
    (Stacks.SheafOfModules.reindexEquivalence (J' := JM) eX RX).functor ⋙
        SheafOfModules.overFunctor (Stacks.SheafOfModules.reindexRing JM eX RX) A' ⋙
          transport eX RX pA A' GA τA ≅
      SheafOfModules.pushforward.{w}
        (𝟙 ((pA.sheafPushforwardContinuous RingCat.{w} JA KX).obj RX)) :=
  haveI : (GA ⋙ Over.forget A').IsContinuous JA JM :=
    Functor.isContinuous_comp _ _ _ (JM.over A') _
  haveI : ((GA ⋙ Over.forget A') ⋙ eX.functor).IsContinuous JA KX :=
    Functor.isContinuous_comp _ _ _ JM _
  sliceSideIso eX RX pA A' GA τA ≪≫
    SheafOfModules.pushforwardCongr₂ _ τA.symm (by
      ext W : 3
      simp only [ringMap, CategoryTheory.Functor.map_id]
      change RX.obj.map (τA.hom.app W.unop).op ≫ RX.obj.map (τA.inv.app W.unop).op = 𝟙 _
      rw [← RX.obj.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id, RX.obj.map_id])

/-- The structure map of the reading of the slice is invertible. -/
instance isIso_ringMap : IsIso (ringMap (JA := JA) (JM := JM) (KX := KX) eX RX pA A' GA τA) := by
  have : (Over.forget A' ⋙ eX.functor).IsContinuous (JM.over A') KX :=
    Functor.isContinuous_comp _ _ _ JM _
  have : (GA ⋙ Over.forget A' ⋙ eX.functor).IsContinuous JA KX :=
    Functor.isContinuous_comp _ _ _ (JM.over A') _
  exact inferInstanceAs
    (IsIso ((Functor.sheafPushforwardContinuousIso τA.symm RingCat.{w} JA KX).app RX).hom)

section Restrict

variable {CC : Type u₁} [Category.{v₁} CC] {JC : GrothendieckTopology CC}
  (pC : CC ⥤ DX) [hpC : pC.IsContinuous JC KX]
  (C' : M) (GC : CC ⥤ Over C') [hGC : GC.IsContinuous JC (JM.over C')]
  (τC : GC ⋙ Over.forget C' ⋙ eX.functor ≅ pC)
  (pc : CC ⥤ CA) [hpc : pc.IsContinuous JC JA] (κ : pc ⋙ pA ≅ pC)
  (a : C' ⟶ A') (σ : GC ⋙ Over.map a ≅ pc ⋙ GA)

/-- The structure map of the direct image along `pc`, read through `κ`. -/
def restrictRingMap :
    (pC.sheafPushforwardContinuous RingCat.{w} JC KX).obj RX ⟶
      (pc.sheafPushforwardContinuous RingCat.{w} JC JA).obj
        ((pA.sheafPushforwardContinuous RingCat.{w} JA KX).obj RX) :=
  haveI : (pc ⋙ pA).IsContinuous JC KX := Functor.isContinuous_comp _ _ _ JA _
  (Functor.sheafPushforwardContinuousNatTrans κ.hom RingCat.{w} JC KX).app RX

/-- The direct image along `pc`. -/
abbrev restrict :
    SheafOfModules.{w} ((pA.sheafPushforwardContinuous RingCat.{w} JA KX).obj RX) ⥤
      SheafOfModules.{w} ((pC.sheafPushforwardContinuous RingCat.{w} JC KX).obj RX) :=
  SheafOfModules.pushforward.{w} (restrictRingMap (JA := JA) (JC := JC) (KX := KX) RX pA pC pc κ)

/-- The direct image along `pA` followed by the direct image along `pc` is the direct image
along `pC`. -/
def restrictIso :
    SheafOfModules.pushforward.{w} (𝟙 ((pA.sheafPushforwardContinuous RingCat.{w} JA KX).obj RX)) ⋙
        restrict (JA := JA) (JC := JC) (KX := KX) RX pA pC pc κ ≅
      SheafOfModules.pushforward.{w}
        (𝟙 ((pC.sheafPushforwardContinuous RingCat.{w} JC KX).obj RX)) :=
  haveI : (pc ⋙ pA).IsContinuous JC KX := Functor.isContinuous_comp _ _ _ JA _
  SheafOfModules.pushforwardComp _ _ ≪≫
    SheafOfModules.pushforwardCongr₂ _ κ.symm (by
      ext W : 3
      simp only [restrictRingMap, CategoryTheory.Functor.map_id]
      change RX.obj.map (κ.hom.app W.unop).op ≫ RX.obj.map (κ.inv.app W.unop).op = 𝟙 _
      rw [← RX.obj.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id, RX.obj.map_id])

variable (H : ∀ W : CC, eX.functor.map (σ.hom.app W).left ≫ τA.hom.app (pc.obj W) ≫
  κ.hom.app W = τC.hom.app W)

include H in
/-- **Reading the slice at `A'` on `CA` and then restricting along `pc` is restricting along
`a` and then reading the slice at `C'` on `CC`.** -/
def transportRestrictIso :
    transport eX RX pA A' GA τA ⋙ restrict (JA := JA) (JC := JC) (KX := KX) RX pA pC pc κ ≅
      SheafOfModules.overMap.{w} (Stacks.SheafOfModules.reindexRing JM eX RX) a ⋙
        transport eX RX pC C' GC τC :=
  haveI : (pc ⋙ GA).IsContinuous JC (JM.over A') := Functor.isContinuous_comp _ _ _ JA _
  haveI : (GC ⋙ Over.map a).IsContinuous JC (JM.over A') :=
    Functor.isContinuous_comp _ _ _ (JM.over C') _
  SheafOfModules.pushforwardComp _ _ ≪≫
    SheafOfModules.pushforwardCongr₂ _ σ (by
      ext W : 3
      simp only [restrictRingMap, ringMap]
      change RX.obj.map (κ.hom.app W.unop).op ≫ RX.obj.map (τA.hom.app (pc.obj W.unop)).op ≫
          RX.obj.map (eX.functor.map (σ.hom.app W.unop).left).op =
        RX.obj.map (τC.hom.app W.unop).op ≫ 𝟙 _
      rw [Category.comp_id, ← RX.obj.map_comp, ← RX.obj.map_comp, ← op_comp, ← op_comp,
        Category.assoc, H]) ≪≫
    (SheafOfModules.pushforwardComp _ _).symm

/-- The component of `moduleIso` at `Mmod` acts on sections over `W` as restriction along
`τA.inv.app W`. -/
theorem moduleIso_hom_app_val_app (Mmod : SheafOfModules.{w} RX) (W : CA)
    (y : (Mmod.val.obj (op ((GA ⋙ Over.forget A' ⋙ eX.functor).obj W)))) :
    ModuleCat.Hom.hom (((moduleIso (JA := JA) (JM := JM) (KX := KX) eX RX pA A' GA τA).hom.app
      Mmod).val.app (op W)) y =
      ModuleCat.Hom.hom (Mmod.val.map (τA.inv.app W).op) y := rfl

/-- The component of `restrictIso` at `Mmod` acts on sections over `W` as restriction along
`κ.inv.app W`. -/
theorem restrictIso_hom_app_val_app (Mmod : SheafOfModules.{w} RX) (W : CC)
    (y : (Mmod.val.obj (op ((pc ⋙ pA).obj W)))) :
    ModuleCat.Hom.hom (((restrictIso (JA := JA) (JC := JC) (KX := KX) RX pA pC pc κ).hom.app
      Mmod).val.app (op W)) y =
      ModuleCat.Hom.hom (Mmod.val.map (κ.inv.app W).op) y := rfl

omit hX' in
include H in
/-- The component of `transportRestrictIso` at `N` acts on sections over `W` as restriction
along `σ.hom.app W`. -/
theorem transportRestrictIso_hom_app_val_app
    (N : SheafOfModules.{w} ((Stacks.SheafOfModules.reindexRing JM eX RX).over A')) (W : CC)
    (y : (N.val.obj (op ((pc ⋙ GA).obj W)))) :
    ModuleCat.Hom.hom (((transportRestrictIso (JA := JA) (JC := JC) (JM := JM) (KX := KX)
      eX RX pA A' GA τA pC C' GC τC pc κ a σ H).hom.app N).val.app (op W)) y =
      ModuleCat.Hom.hom (N.val.map (σ.hom.app W).op) y := rfl

/-- The direct image along `pc` of a morphism `f` acts on sections over `W` as `f` acts on
sections over `pc.obj W`. -/
theorem restrict_map_val_app {N N' : SheafOfModules.{w}
      ((pA.sheafPushforwardContinuous RingCat.{w} JA KX).obj RX)} (f : N ⟶ N') (W : CC)
    (y : N.val.obj (op (pc.obj W))) :
    ModuleCat.Hom.hom (((restrict (JA := JA) (JC := JC) (KX := KX) RX pA pC pc κ).map f).val.app
      (op W)) y = ModuleCat.Hom.hom (f.val.app (op (pc.obj W))) y := rfl

/-- Read on `CC` along `GC`, the component of `SheafOfModules.overFunctorMap` along `a` acts as
the identity on sections. -/
theorem transport_map_overFunctorMap_hom_app_val_app (Mmod : SheafOfModules.{w} RX) (W : CC)
    (y : ((transport eX RX pC C' GC τC).obj ((SheafOfModules.overFunctor
      (Stacks.SheafOfModules.reindexRing JM eX RX) C').obj
        ((Stacks.SheafOfModules.reindexEquivalence (J' := JM) eX RX).functor.obj Mmod))).val.obj
          (op W)) :
    ModuleCat.Hom.hom (((transport (JA := JC) (JM := JM) (KX := KX) eX RX pC C' GC τC).map
      ((SheafOfModules.overFunctorMap (Stacks.SheafOfModules.reindexRing JM eX RX) a).hom.app
        ((Stacks.SheafOfModules.reindexEquivalence eX RX).functor.obj Mmod))).val.app (op W)) y =
      y := rfl

/-- The identity morphism of a sheaf of modules acts as the identity on sections. -/
theorem sheafOfModules_id_val_app_apply {R : Sheaf JC RingCat.{w}} (N : SheafOfModules.{w} R)
    (W : CC) (y : N.val.obj (op W)) :
    ModuleCat.Hom.hom ((𝟙 N : N ⟶ N).val.app (op W)) y = y := rfl

include H in
/-- The element form of the chart-map compatibility. -/
theorem transportRestrictIso_compat_aux (Mmod : SheafOfModules.{w} RX) (W : CC)
    (y : Mmod.val.obj (op (eX.functor.obj ((pc ⋙ GA).obj W).left))) :
    ModuleCat.Hom.hom (Mmod.val.map (τC.inv.app W).op)
        (ModuleCat.Hom.hom (Mmod.val.map (eX.functor.map (σ.hom.app W).left).op) y) =
      ModuleCat.Hom.hom (Mmod.val.map (κ.inv.app W).op)
        (ModuleCat.Hom.hom (Mmod.val.map (τA.inv.app (pc.obj W) :
          pA.obj (pc.obj W) ⟶ eX.functor.obj ((pc ⋙ GA).obj W).left).op) y) := by
  have key : τC.inv.app W ≫ eX.functor.map (σ.hom.app W).left =
      κ.inv.app W ≫ τA.inv.app (pc.obj W) := by
    rw [← cancel_mono (τA.hom.app (pc.obj W) ≫ κ.hom.app W), Category.assoc, H]
    simp
  have hcomp : ∀ {P Q R' : DXᵒᵖ} (f : P ⟶ Q) (g : Q ⟶ R') (z : Mmod.val.obj P),
      ModuleCat.Hom.hom (Mmod.val.map g) (ModuleCat.Hom.hom (Mmod.val.map f) z) =
        ModuleCat.Hom.hom (Mmod.val.map (f ≫ g)) z := by
    intros
    rw [Mmod.val.map_comp]
    rfl
  have k2 : (eX.functor.map (σ.hom.app W).left).op ≫ (τC.inv.app W).op =
      (τA.inv.app (pc.obj W) : pA.obj (pc.obj W) ⟶ eX.functor.obj ((pc ⋙ GA).obj W).left).op ≫
        (κ.inv.app W).op := by
    rw [← op_comp, ← op_comp, key]
  have hmap : ∀ {P Q : DXᵒᵖ} {f g : P ⟶ Q} (_ : f = g) (z : Mmod.val.obj P),
      ModuleCat.Hom.hom (Mmod.val.map f) z = ModuleCat.Hom.hom (Mmod.val.map g) z := by
    intro P Q f g h z
    rw [h]
  exact (hcomp _ _ y).trans ((hmap k2 y).trans (hcomp
    (τA.inv.app (pc.obj W) : pA.obj (pc.obj W) ⟶ eX.functor.obj ((pc ⋙ GA).obj W).left).op
    (κ.inv.app W).op y).symm)

include H in
/-- **The chart-map compatibility**, on modules: the two identifications of the restriction of
`𝒪_X`-modules along `pA` and then `pc` with the restriction along `pC` agree. -/
theorem transportRestrictIso_compat :
    Functor.isoWhiskerLeft
        ((Stacks.SheafOfModules.reindexEquivalence (J' := JM) eX RX).functor ⋙
          SheafOfModules.overFunctor (Stacks.SheafOfModules.reindexRing JM eX RX) A')
        (transportRestrictIso eX RX pA A' GA τA pC C' GC τC pc κ a σ H) ≪≫
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (Functor.isoWhiskerLeft
            (Stacks.SheafOfModules.reindexEquivalence (J' := JM) eX RX).functor
            (SheafOfModules.overFunctorMap (Stacks.SheafOfModules.reindexRing JM eX RX) a))
          (transport eX RX pC C' GC τC) ≪≫ moduleIso eX RX pC C' GC τC) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (moduleIso eX RX pA A' GA τA)
        (restrict (JA := JA) (JC := JC) (KX := KX) RX pA pC pc κ) ≪≫
      restrictIso (JA := JA) (JC := JC) (KX := KX) RX pA pC pc κ := by
  apply Iso.ext
  ext Mmod ⟨W⟩ x
  dsimp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Iso.symm_hom, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply, sheafOfModules_id_val_app_apply,
    moduleIso_hom_app_val_app, restrictIso_hom_app_val_app, transportRestrictIso_hom_app_val_app,
    restrict_map_val_app, transport_map_overFunctorMap_hom_app_val_app]
  exact transportRestrictIso_compat_aux eX RX pA A' GA τA pC C' GC τC pc κ a σ H Mmod W x

end Restrict

/-- Conjugating an inverse pair `m ≫ k = 𝟙` by the counit of an equivalence. -/
theorem equivalence_counit_compat {M D : Type*} [Category M] [Category D] (e : M ≌ D) {P Q : D}
    (m : P ⟶ Q) (k : Q ⟶ P) (h : m ≫ k = 𝟙 P) :
    e.functor.map (e.inverse.map m) ≫ (e.counitIso.hom.app Q ≫ 𝟙 Q) ≫ k =
      e.counitIso.hom.app P ≫ 𝟙 P := by
  have : e.functor.map (e.inverse.map m) ≫ e.counit.app Q = e.counit.app P ≫ m :=
    e.counit.naturality m
  have hQ : e.counitIso.hom.app Q ≫ 𝟙 Q = e.counit.app Q := Category.comp_id _
  have hP : e.counitIso.hom.app P ≫ 𝟙 P = e.counit.app P := Category.comp_id _
  rw [hQ, hP, ← Category.assoc, this, Category.assoc, h]
  exact Category.comp_id _

end Stacks.SheafOfModules.ChartSliceTransport

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)

/-- The object of the model of the small étale site of `X` attached to a chart `A`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.chartModelObj (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) : Stacks.AlgebraicGeometry.Space.SmallEtaleModel B S hS X.obj :=
  (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.obj A

/-- The functor of `chartModelSliceTail` from the small étale site of a chart to the slice of
the model at that chart is continuous. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous' (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).functor.IsContinuous
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A)).J :=
  Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous B S hS X A

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous'

/-- The functor of `chartModelSliceTail` is continuous for the topology of the small étale
ringed site of the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous'' (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).functor.IsContinuous
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).J
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A)).J :=
  Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous B S hS X A

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous''

/-- The comparison of Stacks 04M0 into the slice of the model, followed by the slice projection
and the model equivalence, is postcomposition with the chart. -/
def _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTailForgetIso (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).functor ⋙ Over.forget (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A) ⋙
        (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).functor ≅
      Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A) :=
  Functor.isoWhiskerLeft
      (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A))
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).counitIso ≪≫ Functor.rightUnitor _

/-- The functor of `chartModelSliceTail`, followed by the slice projection and the model
equivalence, is continuous. -/
instance _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTailForget_isContinuous (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    ((Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).functor ⋙ Over.forget (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A) ⋙
        (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).functor).IsContinuous
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) :=
  @Functor.isContinuous_comp _ _ _ _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj).over (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) inferInstance
    (@Functor.isContinuous_comp _ _ _ _ _ _ _ _ _ (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj) _
      inferInstance (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence_functor_isContinuous B S hS _))

/-- Modules on the slice of the model of `X` at a chart, read on the small étale site of the
chart. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTransport (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    SheafOfModules.{u}
        (Stacks.SheafOfModules.Tensor.ringSheaf
          ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A)).O) ⥤
      SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A)) :=
  Stacks.SheafOfModules.ChartSliceTransport.transport
    (JA := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (JM := Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
    (hX := Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence_functor_isContinuous B S hS _)
    (hpA := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
    (hGA := Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous B S hS X A)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj)
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A))
    (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).functor
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTailForgetIso B S hS X A)

/-- **Restriction of `𝒪_X`-modules to the slice of the model at a chart, read on the chart, is
restriction to the chart.** -/
def _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTransportIso (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquivalence B S hS X).functor ⋙
        SheafOfModules.overFunctor.{u}
          (Stacks.SheafOfModules.Tensor.ringSheaf
              (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).O)
          (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A) ⋙ Stacks.AlgebraicGeometry.Space.chartModelSliceTransport B S hS X A ≅
      Stacks.AlgebraicGeometry.Space.chartModules B S hS X A :=
  Stacks.SheafOfModules.ChartSliceTransport.moduleIso
    (JA := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (JM := Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
    (hX := Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence_functor_isContinuous B S hS _)
    (hX' := Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence_inverse_isContinuous B S hS _)
    (hpA := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
    (hGA := Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous B S hS X A)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj)
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A))
    (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).functor
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTailForgetIso B S hS X A)

variable {X} in
/-- Postcomposition with a morphism of charts `c : C ⟶ A`, followed by postcomposition with the
chart `A`, is postcomposition with the chart `C`. -/
def _root_.Stacks.AlgebraicGeometry.Space.chartPostcompIso {C A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (c : C ⟶ A) :
    Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartMap B S hS X c) (Stacks.AlgebraicGeometry.Space.isEtale_chartMap B S hS X c) ⋙
        Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A) ≅
      Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X C) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X C) :=
  Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Space.chartLocalizationPostcompIso B S hS X c)
    (Over.forget A)

variable {X} in
/-- The comparisons of Stacks 04M0 into the slices of the model at two charts `C ⟶ A` turn
postcomposition with the morphism of charts into `Over.map` along the corresponding morphism of
the model. -/
def _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTailMapIso {C A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (c : C ⟶ A) :
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X C).functor ⋙
        Over.map ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.map c) ≅
      Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartMap B S hS X c) (Stacks.AlgebraicGeometry.Space.isEtale_chartMap B S hS X c) ⋙
        (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).functor :=
  NatIso.ofComponents
    (fun W => Over.isoMk ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.mapIso
      ((Over.forget A).mapIso ((Stacks.AlgebraicGeometry.Space.chartLocalizationPostcompIso B S hS X c).app W)).symm)
      (((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.map_comp _ _).symm.trans
        ((congrArg (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.map
          (Over.w ((Stacks.AlgebraicGeometry.Space.chartLocalizationPostcompIso B S hS X c).inv.app W))).trans
          ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.map_comp _ _))))
    (fun {_W _W'} g => Over.OverMorphism.ext
      (((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.map_comp _ _).symm.trans
        ((congrArg (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.map
          (congrArg CommaMorphism.left
            ((Stacks.AlgebraicGeometry.Space.chartLocalizationPostcompIso B S hS X c).inv.naturality g))).trans
          ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.map_comp _ _))))

variable {X} in
/-- The underlying morphism of a component of `chartModelSliceTailMapIso` is the image under the
inverse of the model equivalence of the corresponding component of the inverse of
`chartLocalizationPostcompIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTailMapIso_hom_app_left {C A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (c : C ⟶ A)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X C).obj) :
    ((Stacks.AlgebraicGeometry.Space.chartModelSliceTailMapIso B S hS c).hom.app W).left =
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.map
        ((Stacks.AlgebraicGeometry.Space.chartLocalizationPostcompIso B S hS X c).inv.app W).left := rfl

variable {X} in
/-- The 2-cell between the readings of the slices of the model at two charts `C ⟶ A`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTailMapIso_compat {C A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (c : C ⟶ A)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X C).obj) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).functor.map
        ((Stacks.AlgebraicGeometry.Space.chartModelSliceTailMapIso B S hS c).hom.app W).left ≫
      (Stacks.AlgebraicGeometry.Space.chartModelSliceTailForgetIso B S hS X A).hom.app
        ((Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartMap B S hS X c) (Stacks.AlgebraicGeometry.Space.isEtale_chartMap B S hS X c)).obj W) ≫
        (Stacks.AlgebraicGeometry.Space.chartPostcompIso B S hS c).hom.app W =
      (Stacks.AlgebraicGeometry.Space.chartModelSliceTailForgetIso B S hS X C).hom.app W := by
  have h2 : ((Stacks.AlgebraicGeometry.Space.chartLocalizationPostcompIso B S hS X c).inv.app W).left ≫
      ((Stacks.AlgebraicGeometry.Space.chartLocalizationPostcompIso B S hS X c).hom.app W).left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.inv_hom_id_app]
    rfl
  exact Stacks.SheafOfModules.ChartSliceTransport.equivalence_counit_compat
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj) _ _ h2

variable {X} in
/-- Restriction of modules along a morphism of charts `c : C ⟶ A`: the direct image along
postcomposition with `c`, read through `AlgebraicGeometry.Space.chartPostcompIso`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.chartRestrictModules {C A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (c : C ⟶ A) :
    SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A)) ⥤
      SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X C)) :=
  Stacks.SheafOfModules.ChartSliceTransport.restrict
    (JA := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (JC := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X C).obj)
    (KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (hpc := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A))
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X C) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X C))
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartMap B S hS X c) (Stacks.AlgebraicGeometry.Space.isEtale_chartMap B S hS X c))
    (Stacks.AlgebraicGeometry.Space.chartPostcompIso B S hS c)

variable {X} in
/-- Restricting to the chart `A` and then along `c : C ⟶ A` is restricting to the chart `C`. -/
def _root_.Stacks.AlgebraicGeometry.Space.chartRestrictModulesIso {C A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (c : C ⟶ A) :
    Stacks.AlgebraicGeometry.Space.chartModules B S hS X A ⋙ Stacks.AlgebraicGeometry.Space.chartRestrictModules B S hS c ≅ Stacks.AlgebraicGeometry.Space.chartModules B S hS X C :=
  Stacks.SheafOfModules.ChartSliceTransport.restrictIso
    (JA := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (JC := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X C).obj)
    (KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (hpA := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
    (hpC := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
    (hpc := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A))
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X C) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X C))
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartMap B S hS X c) (Stacks.AlgebraicGeometry.Space.isEtale_chartMap B S hS X c))
    (Stacks.AlgebraicGeometry.Space.chartPostcompIso B S hS c)

variable {X} in
/-- Reading the slice of the model at `A` on the chart `A` and then restricting along
`c : C ⟶ A` is restricting along the corresponding morphism of the model and then reading the
slice at `C`. -/
def _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTransportRestrictIso {C A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (c : C ⟶ A) :
    Stacks.AlgebraicGeometry.Space.chartModelSliceTransport B S hS X A ⋙ Stacks.AlgebraicGeometry.Space.chartRestrictModules B S hS c ≅
      SheafOfModules.overMap.{u}
          (Stacks.SheafOfModules.Tensor.ringSheaf
              (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).O)
          ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.map c) ⋙
        Stacks.AlgebraicGeometry.Space.chartModelSliceTransport B S hS X C :=
  Stacks.SheafOfModules.ChartSliceTransport.transportRestrictIso
    (JA := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (JC := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X C).obj)
    (KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (JM := Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
    (hX := Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence_functor_isContinuous B S hS _)
    (hpA := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
    (hGA := Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous B S hS X A)
    (hpC := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
    (hGC := Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous B S hS X C)
    (hpc := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj)
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A))
    (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).functor
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTailForgetIso B S hS X A)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X C) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X C))
    (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X C) (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X C).functor
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTailForgetIso B S hS X C)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartMap B S hS X c) (Stacks.AlgebraicGeometry.Space.isEtale_chartMap B S hS X c))
    (Stacks.AlgebraicGeometry.Space.chartPostcompIso B S hS c) ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.map c)
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTailMapIso B S hS c) (Stacks.AlgebraicGeometry.Space.chartModelSliceTailMapIso_compat B S hS c)

variable {X} in
/-- **The chart-map compatibility for an algebraic space**, on modules. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTransportIso_compat {C A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (c : C ⟶ A) :
    Functor.isoWhiskerLeft
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquivalence B S hS X).functor ⋙
          SheafOfModules.overFunctor.{u}
            (Stacks.SheafOfModules.Tensor.ringSheaf
                (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).O)
            (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A))
        (Stacks.AlgebraicGeometry.Space.chartModelSliceTransportRestrictIso B S hS c) ≪≫
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquivalence B S hS X).functor
            (SheafOfModules.overFunctorMap
              (Stacks.SheafOfModules.Tensor.ringSheaf
                (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).O)
              ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.map c)))
          (Stacks.AlgebraicGeometry.Space.chartModelSliceTransport B S hS X C) ≪≫ Stacks.AlgebraicGeometry.Space.chartModelSliceTransportIso B S hS X C) =
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Space.chartModelSliceTransportIso B S hS X A)
        (Stacks.AlgebraicGeometry.Space.chartRestrictModules B S hS c) ≪≫
      Stacks.AlgebraicGeometry.Space.chartRestrictModulesIso B S hS c :=
  Stacks.SheafOfModules.ChartSliceTransport.transportRestrictIso_compat
    (JA := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (JC := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X C).obj)
    (KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (JM := Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
    (hX := Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence_functor_isContinuous B S hS _)
    (hX' := Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence_inverse_isContinuous B S hS _)
    (hpA := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
    (hGA := Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous B S hS X A)
    (hpC := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
    (hGC := Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous B S hS X C)
    (hpc := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj)
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A))
    (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).functor
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTailForgetIso B S hS X A)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X C) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X C))
    (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X C) (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X C).functor
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTailForgetIso B S hS X C)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartMap B S hS X c) (Stacks.AlgebraicGeometry.Space.isEtale_chartMap B S hS X c))
    (Stacks.AlgebraicGeometry.Space.chartPostcompIso B S hS c) ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).inverse.map c)
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTailMapIso B S hS c) (Stacks.AlgebraicGeometry.Space.chartModelSliceTailMapIso_compat B S hS c)

variable {X} in
/-- The structure map of `AlgebraicGeometry.Space.chartRestrictModules` is the identity. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartRestrictModules_ringMap_eq {C A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (c : C ⟶ A) :
    Stacks.SheafOfModules.ChartSliceTransport.restrictRingMap
      (JA := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
      (JC := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X C).obj)
      (KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (hpA := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
      (hpC := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
      (hpc := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)
      (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A))
      (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X C) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X C))
      (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartMap B S hS X c) (Stacks.AlgebraicGeometry.Space.isEtale_chartMap B S hS X c))
      (Stacks.AlgebraicGeometry.Space.chartPostcompIso B S hS c) =
    𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X C).obj
          (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X C).property).O) :=
  rfl

/-- The inverse of the equivalence `chartModelSliceTail` is continuous for the topologies of the
two ringed sites. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTail_inverse_isContinuous' (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).inverse.IsContinuous
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A)).J
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj
          (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).J :=
  Stacks.AlgebraicGeometry.Space.chartModelSliceTail_inverse_isContinuous B S hS X A

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartModelSliceTail_inverse_isContinuous'

/-- The structure map of `AlgebraicGeometry.Space.chartModelSliceTransport`, in the spelling of the
two ringed sites. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTransportRingMap (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    (Stacks.SheafOfModules.Tensor.ringSheaf
  (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).O) ⟶
      ((Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).functor.sheafPushforwardContinuous RingCat.{u}
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).J
        ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A)).J).obj
        (Stacks.SheafOfModules.Tensor.ringSheaf
          ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over
              (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A)).O) :=
  Stacks.SheafOfModules.ChartSliceTransport.ringMap
    (JA := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (JM := Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
    (hX := Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence_functor_isContinuous B S hS _)
    (hpA := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
    (hGA := Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous B S hS X A)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj)
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A))
    (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).functor
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTailForgetIso B S hS X A)

/-- The structure map `chartModelSliceTransportRingMap` is an isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_chartModelSliceTransportRingMap (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    IsIso (Stacks.AlgebraicGeometry.Space.chartModelSliceTransportRingMap B S hS X A) :=
  Stacks.SheafOfModules.ChartSliceTransport.isIso_ringMap
    (JA := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj)
    (KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (JM := Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
    (hX := Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence_functor_isContinuous B S hS _)
    (hpA := Stacks.AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous B S hS _ _)
    (hGA := Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous B S hS X A)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj)
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)
    (Stacks.AlgebraicGeometry.Space.smallEtalePostcomp B S hS (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X A) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X A))
    (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A).functor
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTailForgetIso B S hS X A)

attribute [local instance] Stacks.AlgebraicGeometry.Space.isIso_chartModelSliceTransportRingMap

/-- Reading modules on the slice of the model at a chart on the chart is an equivalence. -/
def _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTransportEquivalence (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    SheafOfModules.{u}
        (Stacks.SheafOfModules.Tensor.ringSheaf
          ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A)).O) ≌
      SheafOfModules.{u}
        (Stacks.SheafOfModules.Tensor.ringSheaf
  (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).O) :=
  @SheafOfModules.pushforwardPushforwardEquivalence _ _ _ _
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property).J
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A)).J
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A) _ _
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous'' B S hS X A)
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTail_inverse_isContinuous' B S hS X A)
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTransportRingMap B S hS X A)
    (@Stacks.SheafOfModules.InternalHom.AnyUniverse.psiOfIso
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A))
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property)
      (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous'' B S hS X A)
      (Stacks.AlgebraicGeometry.Space.chartModelSliceTail_inverse_isContinuous' B S hS X A)
      (Stacks.AlgebraicGeometry.Space.chartModelSliceTransportRingMap B S hS X A)
      (Stacks.AlgebraicGeometry.Space.isIso_chartModelSliceTransportRingMap B S hS X A))
    (@Stacks.SheafOfModules.InternalHom.AnyUniverse.psiOfIso_counit
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A))
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property)
      (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous'' B S hS X A)
      (Stacks.AlgebraicGeometry.Space.chartModelSliceTail_inverse_isContinuous' B S hS X A)
      (Stacks.AlgebraicGeometry.Space.chartModelSliceTransportRingMap B S hS X A)
      (Stacks.AlgebraicGeometry.Space.isIso_chartModelSliceTransportRingMap B S hS X A))
    (@Stacks.SheafOfModules.InternalHom.AnyUniverse.psiOfIso_unit
      ((Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).over (Stacks.AlgebraicGeometry.Space.chartModelObj B S hS X A))
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).obj (Stacks.AlgebraicGeometry.Space.chartSpace B S hS X A).property)
      (Stacks.AlgebraicGeometry.Space.chartModelSliceTail B S hS X A) (Stacks.AlgebraicGeometry.Space.chartModelSliceTail_functor_isContinuous'' B S hS X A)
      (Stacks.AlgebraicGeometry.Space.chartModelSliceTail_inverse_isContinuous' B S hS X A)
      (Stacks.AlgebraicGeometry.Space.chartModelSliceTransportRingMap B S hS X A)
      (Stacks.AlgebraicGeometry.Space.isIso_chartModelSliceTransportRingMap B S hS X A))

/-- Reading modules on the slice of the model at a chart on the chart is an equivalence. -/
instance _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTransport_isEquivalence (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTransport B S hS X A).IsEquivalence :=
  (Stacks.AlgebraicGeometry.Space.chartModelSliceTransportEquivalence B S hS X A).isEquivalence_functor

section Derived

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

variable {X}

/-- Restriction of modules along a morphism of charts is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartRestrictModules_additive {C A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (c : C ⟶ A) :
    (Stacks.AlgebraicGeometry.Space.chartRestrictModules B S hS c).Additive :=
  Stacks.AlgebraicGeometry.Space.etaleModulePullback_additive B S hS _ _

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartRestrictModules_additive

/-- Restriction of modules along a morphism of charts preserves finite limits. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartRestrictModules_preservesFiniteLimits {C A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (c : C ⟶ A) :
    PreservesFiniteLimits (Stacks.AlgebraicGeometry.Space.chartRestrictModules B S hS c) :=
  Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_etaleModulePullback B S hS _ _

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartRestrictModules_preservesFiniteLimits

/-- Restriction of modules along a morphism of charts preserves finite colimits. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartRestrictModules_preservesFiniteColimits {C A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (c : C ⟶ A) :
    PreservesFiniteColimits (Stacks.AlgebraicGeometry.Space.chartRestrictModules B S hS c) :=
  Stacks.AlgebraicGeometry.Space.preservesFiniteColimits_etaleModulePullback B S hS _ _

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartRestrictModules_preservesFiniteColimits

/-- Reading modules on the slice of the model at a chart on the chart is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTransport_additive (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTransport B S hS X A).Additive :=
  Stacks.Root.SheafOfModules.pushforward_additive _

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartModelSliceTransport_additive

/-- Reading modules on the slice of the model at a chart on the chart preserves finite limits. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTransport_preservesFiniteLimits (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    PreservesFiniteLimits (Stacks.AlgebraicGeometry.Space.chartModelSliceTransport B S hS X A) :=
  PreservesLimitsOfSize.preservesFiniteLimits.{u, u} _

/-- Reading modules on the slice of the model at a chart on the chart preserves finite
colimits. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTransport_preservesFiniteColimits (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    PreservesFiniteColimits (Stacks.AlgebraicGeometry.Space.chartModelSliceTransport B S hS X A) :=
  PreservesColimitsOfSize.preservesFiniteColimits.{u, u} _

end Derived

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartModelSliceTransport_additive

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartRestrictModules_additive

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartRestrictModules_preservesFiniteColimits

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartRestrictModules_preservesFiniteLimits

section Gluing

/-- Sheaves of modules on the small étale ringed topos of an algebraic space form an abelian
category. -/
local instance (priority := 5000) _root_.Stacks.AlgebraicGeometry.Space.instAbelianSpaceModules (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    Abelian (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS Y)) :=
  SheafOfModules.instAbelian _

variable {X}

/-- The functor induced on derived categories by reading modules on the slice of the model at a
chart on the chart is an equivalence. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartModelSliceTransport_mapDerivedCategory_isEquivalence (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    (Stacks.AlgebraicGeometry.Space.chartModelSliceTransport B S hS X A).mapDerivedCategory.IsEquivalence :=
  Stacks.Injectives.mapDerivedCategory_isEquivalence _

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.chartModelSliceTransport_mapDerivedCategory_isEquivalence

/-- If `R𝓗om(P, I)` lies in `D^{≥ 0}` on `X`, then so does the derived internal Hom of the images
of `P` and `I` on the model of the small étale site. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isGEDerivedSheafHomMap_of_isGE
    {P I : CochainComplex (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS X)) ℤ}
    (h : (((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedSheafHom B S hS X).obj (op (DerivedCategory.Q.obj P))).obj
      (DerivedCategory.Q.obj I)).IsGE 0) :
    Stacks.AlgebraicGeometry.RingedSite.IsGEDerivedSheafHomMap (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property)
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquivalence B S hS X).functor P I := by
  let E := Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquivalence B S hS X
  let H := Stacks.AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property)
  let M := (H.obj (op (E.functor.mapDerivedCategory.obj (DerivedCategory.Q.obj P)))).obj
    (E.functor.mapDerivedCategory.obj (DerivedCategory.Q.obj I))
  have : (((Stacks.AlgebraicGeometry.Space.smallEtaleModelDerivedEquivalence B S hS X).inverse ⋙
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelDerivedEquivalence B S hS X).functor).obj M).IsGE 0 :=
    (Stacks.CategoryTheory.Functor.isGE_obj_mapDerivedCategory E.functor _ 0 h)
  have : M.IsGE 0 := DerivedCategory.TStructure.t.isGE_of_iso
    ((Stacks.AlgebraicGeometry.Space.smallEtaleModelDerivedEquivalence B S hS X).counitIso.app M) 0
  exact DerivedCategory.TStructure.t.isGE_of_iso (X := M)
    ((H.mapIso (E.functor.mapDerivedCategoryFactors.app P).symm.op).app _ ≪≫
      (H.obj _).mapIso (E.functor.mapDerivedCategoryFactors.app I)) 0

/-- **Gluing morphisms of `D(𝒪_X)` along étale charts.** Let `P`, `I` be complexes of
`𝒪_X`-modules with `R𝓗om(P, I)` in `D^{≥ 0}`, and let `A i` be étale charts covering `X`. A family
of morphisms `P|_{A i} ⟶ I|_{A i}` of the `D(𝒪_{A i})` whose restrictions along any two morphisms
of charts `C ⟶ A i`, `C ⟶ A j` agree is the family of restrictions of a unique morphism
`P ⟶ I` of `D(𝒪_X)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.existsUnique_restrictQMap_chartModules_eq
    {P I : CochainComplex (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS X)) ℤ}
    (hPI : (((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedSheafHom B S hS X).obj (op (DerivedCategory.Q.obj P))).obj
      (DerivedCategory.Q.obj I)).IsGE 0)
    {ι : Type*} {A : ι → Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (hA : (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS
        X.obj).CoversTop A)
    (α : ∀ i, DerivedCategory.Q.obj
        (((Stacks.AlgebraicGeometry.Space.chartModules B S hS X (A i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ⟶
      DerivedCategory.Q.obj
        (((Stacks.AlgebraicGeometry.Space.chartModules B S hS X (A i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
    (hα : ∀ (C : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) (i j : ι) (c : C ⟶ A i) (c' : C ⟶ A j),
      Stacks.DerivedCategoryComparisons.transportQMap (Stacks.AlgebraicGeometry.Space.chartRestrictModulesIso B S hS c) (α i) =
        Stacks.DerivedCategoryComparisons.transportQMap (Stacks.AlgebraicGeometry.Space.chartRestrictModulesIso B S hS c') (α j)) :
    ∃! d : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj I,
      ∀ i, Stacks.DerivedCategoryComparisons.restrictQMap (Stacks.AlgebraicGeometry.Space.chartModules B S hS X (A i)) d = α i :=
  -- The equi-universe model is a ringed site at its diagonal universe, where Mathlib's plus
  -- construction applies: its two hypotheses are named here, so that the instance arguments of
  -- the gluing statement on the model are found in one step.
  haveI := Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).J
  haveI := Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj X.property).J
  Stacks.AlgebraicGeometry.RingedSite.existsUnique_restrictQMap_eq_of_transport (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS X.obj
      X.property)
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquivalence B S hS X).functor
    (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj).symm
    (fun A => Stacks.AlgebraicGeometry.Space.chartModelSliceTransport B S hS X A) (fun A => Stacks.AlgebraicGeometry.Space.chartModules B S hS X A)
    (fun A => Stacks.AlgebraicGeometry.Space.chartModelSliceTransportIso B S hS X A) (fun c => Stacks.AlgebraicGeometry.Space.chartRestrictModules B S hS c)
    (fun c => Stacks.AlgebraicGeometry.Space.chartRestrictModulesIso B S hS c)
    (fun c => Stacks.AlgebraicGeometry.Space.chartModelSliceTransportRestrictIso B S hS c)
    (fun c => Stacks.AlgebraicGeometry.Space.chartModelSliceTransportIso_compat B S hS c)
    (hEadd := Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquivalence_functor_additive B S hS X)
    (hTadd := fun A => Stacks.AlgebraicGeometry.Space.chartModelSliceTransport_additive B S hS A)
    (hRadd := fun A => Stacks.AlgebraicGeometry.Space.chartModules_additive B S hS X A)
    (hρadd := fun c => Stacks.AlgebraicGeometry.Space.chartRestrictModules_additive B S hS c)
    (hTpfl := fun A => Stacks.AlgebraicGeometry.Space.chartModelSliceTransport_preservesFiniteLimits B S hS A)
    (hTpfc := fun A => Stacks.AlgebraicGeometry.Space.chartModelSliceTransport_preservesFiniteColimits B S hS A)
    (hTfull := fun A => (Stacks.AlgebraicGeometry.Space.chartModelSliceTransport_mapDerivedCategory_isEquivalence B S hS A).full)
    (hTfaith := fun A =>
      (Stacks.AlgebraicGeometry.Space.chartModelSliceTransport_mapDerivedCategory_isEquivalence B S hS A).faithful)
    (Stacks.AlgebraicGeometry.Space.isGEDerivedSheafHomMap_of_isGE B S hS hPI)
    (Stacks.CategoryTheory.GrothendieckTopology.coversTop_inverse_obj (J' := Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS X.obj) hA) α hα

end Gluing

end AlgebraicGeometry.Space

end
