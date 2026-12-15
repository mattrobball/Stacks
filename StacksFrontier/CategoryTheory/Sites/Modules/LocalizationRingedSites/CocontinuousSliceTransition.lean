module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SliceRestrictionColimits
public import StacksFrontier.AlgebraicGeometry.QcohRestrictEquiv.IsoLocality
public import StacksFrontier.AlgebraicGeometry.Topologies.GlobalPresentationIsIso
public import StacksFrontier.CategoryTheory.Adjunction.MateCompatibility
public import StacksFrontier.CategoryTheory.Sites.Modules.LocalizationRingedSites.CocontinuousLocalizedMate
public import StacksFrontier.CategoryTheory.Sites.Modules.LocalizationRingedSites.SliceTransition

/-!
# Transitions of restrictions along a cocontinuous functor, localized at a slice

Let `v : X.C ⥤ Y.C` be a cocontinuous functor between the sites of two ringed sites, let `T` be a
site with a sheaf of rings `R`, and let `G : X.C ⥤ T`, `G' : Y.C ⥤ T` be continuous functors with
a transformation `τ : G ⟶ v ⋙ G'`. Restriction of sheaves along `G` and `G'` is related by a
transition `ρ_{G'} ⟶ ρ_G ⋙ v_*` into the direct image along `v` (the right Kan extension): it is
the transpose of restriction along `τ`.

For `V : X.C` the same data localize: `q = Over.post G' : Y.C/v(V) ⥤ T/G'(v(V))` and
`p = Over.post G ⋙ Over.map τ_V : X.C/V ⥤ T/G'(v(V))`, with the transformation
`p ⟶ Over.post v ⋙ q` given by `τ`. The localized transition at the restriction of `P` to
`T/G'(v(V))` is the restriction of the transition at `P` followed by the base change map of
Stacks 03EG.

## Main definitions

All declarations below are in the namespace `AlgebraicGeometry.RingedSite`.

* `cocontinuousTransitionSetCocontinuousSliceTransition`: the transition of sheaves of sets.
* `cocontinuousSiteTransitionCocontinuousSliceTransition`: the transition of modules
  `ρ_{G'} ⟶ ρ_G ⋙ f_*`, and `cocontinuousSiteTransitionPullbackCocontinuousSliceTransition` its
  transpose `f^*ρ_{G'} ⟶ ρ_G`.
* `cocontinuousSliceTransitionPullbackCocontinuousSliceTransition`: the localized transposed
  transition on the slice `T/G'(v(V))`.

## Main results

* `cocontinuousTransitionSet_slice_cocontinuousSliceTransition`: the localized transition is the
  restricted transition followed by the base change map.
* `cocontinuousLocalizedPullbackMate_comp_siteTransition_cocontinuousSliceTransition`: the
  transposed transition commutes with localization through the invertible localization mate.
* `isIso_cocontinuousSliceTransitionPullback_app_iff_cocontinuousSliceTransition`,
  `isIso_cocontinuousSiteTransitionPullback_app_of_locally_cocontinuousSliceTransition` and
  `isIso_cocontinuousSliceRight_map_of_isIso_cocontinuousSliceTransition`: the local-to-global
  steps of Stacks 0D7M, together with the case of a module with a global presentation.

## References

* [Stacks Project, Tag 03EG](https://stacks.math.columbia.edu/tag/03EG)
* [Stacks Project, Tag 0D7M](https://stacks.math.columbia.edu/tag/0D7M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Stacks.Sheaves.RingedToposModules
  Stacks.Sheaves.ToposPullback Stacks.Sheaves.ToposPushforward

universe u

namespace Stacks.Sheaves.RingedToposModules

section PushforwardOperations

universe w v u' v'

variable {C : Type u'} [Category.{v} C] {D : Type u} [Category.{v'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
  (G : C ⥤ D) [G.IsContinuous J K] (O : Sheaf K RingCat.{w}) {S : Sheaf J RingCat.{w}}
  (φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{w} J K).obj O) (M : SheafOfModules.{w} O)
  (P : Sheaf J (Type w) ⥤ Type w) [PreservesFiniteProducts P]

omit [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})] in
/-- The addition of a module transported along `G^s ⋙ P` is the addition of its pushforward
along `G` and a ring map `φ`, transported along `P`. -/
theorem moduleAddObj_sheafOfModulesPushforward_cocontinuousSliceTransition
    (a b : P.obj (CategoryTheory.Sheaf.moduleSheaf S ((SheafOfModules.pushforward.{w} φ).obj M))) :
    CategoryTheory.Sheaf.moduleAddObj O M (G.sheafPushforwardContinuous (Type w) J K ⋙ P) a b =
      CategoryTheory.Sheaf.moduleAddObj S ((SheafOfModules.pushforward.{w} φ).obj M) P a b := by
  change _ = CategoryTheory.Sheaf.moduleAddObj S
    ((SheafOfModules.restrictScalars φ).obj ((restrictionModules J K G O).obj M)) P a b
  exact moduleAddObj_restrictionModules J K G O M P _ _

/-- The scalar action of a module transported along `G^s ⋙ P`, at a scalar coming from `S`
along `φ`, is the action of its pushforward along `G` and `φ`, transported along `P`. -/
theorem moduleSMulObj_sheafOfModulesPushforward_cocontinuousSliceTransition
    (r : P.obj (CategoryTheory.Sheaf.ringSheaf S))
    (a : P.obj (CategoryTheory.Sheaf.moduleSheaf S ((SheafOfModules.pushforward.{w} φ).obj M))) :
    CategoryTheory.Sheaf.moduleSMulObj O M (G.sheafPushforwardContinuous (Type w) J K ⋙ P)
        (P.map ((sheafCompose J (forget RingCat.{w})).map φ) r) a =
      CategoryTheory.Sheaf.moduleSMulObj S ((SheafOfModules.pushforward.{w} φ).obj M) P r a := by
  change _ = CategoryTheory.Sheaf.moduleSMulObj S
    ((SheafOfModules.restrictScalars φ).obj ((restrictionModules J K G O).obj M)) P r a
  exact (moduleSMulObj_restrictionModules J K G O M P _ _).trans
    (moduleSMulObj_restrictScalars φ ((restrictionModules J K G O).obj M) P r a).symm

end PushforwardOperations

end Stacks.Sheaves.RingedToposModules

namespace AlgebraicGeometry.RingedSite

attribute [local instance] Stacks.CategoryTheory.Functor.isContinuous_overPost_of_isContinuous

section SetTransition

variable {T : Type u} [SmallCategory T] {JT : GrothendieckTopology T}
  {X Y : Stacks.AlgebraicGeometry.RingedSite.{u, u, u}} (v : X.C ⥤ Y.C) [hv : v.IsCocontinuous X.J Y.J]
  {G : X.C ⥤ T} {G' : Y.C ⥤ T} [hG : G.IsContinuous X.J JT] [hG' : G'.IsContinuous Y.J JT]
  (τ : G ⟶ v ⋙ G')

/-- **The transition of restrictions along a cocontinuous functor**, for sheaves of sets:
`G'^s P ⟶ v_*(G^s P)`, the transpose under `v^p ⊣ v_*` of restriction of `P` along `τ`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSetCocontinuousSliceTransition :
    G'.sheafPushforwardContinuous (Type u) Y.J JT ⟶
      G.sheafPushforwardContinuous (Type u) X.J JT ⋙
        (Stacks.AlgebraicGeometry.RingedSite.cocontinuousToposHomCocontinuousMorphism v hv).pushforward where
  app P := ⟨(v.op.ranAdjunction (Type u)).homEquiv _ _
    (Functor.whiskerRight (NatTrans.op τ) P.obj)⟩
  naturality P Q f := by
    apply (sheafToPresheaf _ _).map_injective
    change Functor.whiskerLeft G'.op f.hom ≫ _ =
      _ ≫ v.op.ran.map (Functor.whiskerLeft G.op f.hom)
    apply Adjunction.homEquiv_naturality_left_square
    exact NatTrans.ext (funext fun _ => (f.hom.naturality _).symm)

/-- On underlying presheaves the transition is the transpose of restriction along `τ`. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSet_app_hom_cocontinuousSliceTransition (P : Sheaf JT (Type u)) :
    ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSetCocontinuousSliceTransition v τ).app P).hom =
      (v.op.ranAdjunction (Type u)).homEquiv _ _ (Functor.whiskerRight (NatTrans.op τ) P.obj) :=
  rfl

variable (V : X.C)

/-- The transformation `p ⟶ Over.post v ⋙ q` of functors `X.C/V ⥤ T/G'(v(V))` induced by
`τ : G ⟶ v ⋙ G'`, where `p = Over.post G ⋙ Over.map τ_V` and `q = Over.post G'`. -/
@[simps]
def _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceNatTransCocontinuousSliceTransition :
    Over.post (X := V) G ⋙ Over.map (Y := G'.obj (v.obj V)) (τ.app V) ⟶
      Over.post (X := V) v ⋙ Over.post (X := v.obj V) G' where
  app Z := Over.homMk (τ.app Z.left) (τ.naturality Z.hom).symm
  naturality _ _ g := Over.OverMorphism.ext (τ.naturality g.left)

omit hv hG' in
/-- `p = Over.post G ⋙ Over.map τ_V` is continuous for the localized topologies. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.isContinuous_cocontinuousSliceRight_cocontinuousSliceTransition :
    (Over.post (X := V) G ⋙ Over.map (Y := G'.obj (v.obj V)) (τ.app V)).IsContinuous (X.over V).J
      (JT.over (G'.obj (v.obj V))) :=
  have := Stacks.CategoryTheory.Functor.isContinuous_overPost_of_isContinuous X.J JT G V
  Functor.isContinuous_comp _ _ (X.J.over V) (JT.over (G.obj V)) (JT.over (G'.obj (v.obj V)))

/-- **The localized transition is the restricted transition followed by base change.** At the
restriction of a sheaf `P` to `T/G'(v(V))`, the transition of the localized data is the
restriction to `Y.C/v(V)` of the transition at `P` followed by the base change map
`j_{v(V)}^{-1}(v_* G^s P) ⟶ v'_*(j_V^{-1} G^s P)` of Stacks 03EG. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSet_slice_cocontinuousSliceTransition (P : Sheaf JT (Type u)) :
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSetCocontinuousSliceTransition (X := X.over V) (Y := Y.over (v.obj V))
        (Over.post (X := V) v)
        (hv := Stacks.AlgebraicGeometry.RingedSite.isCocontinuous_overPost_over_cocontinuousMorphism v V)
        (hG := Stacks.AlgebraicGeometry.RingedSite.isContinuous_cocontinuousSliceRight_cocontinuousSliceTransition v τ V)
        (hG' := Stacks.AlgebraicGeometry.RingedSite.Hom.isContinuous_sliceLeft (v.obj V))
        (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceNatTransCocontinuousSliceTransition v τ V)).app
        (((Over.forget (G'.obj (v.obj V))).sheafPushforwardContinuous (Type u)
          (JT.over (G'.obj (v.obj V))) JT).obj P) =
      ((Over.forget (v.obj V)).sheafPushforwardContinuous (Type u) (Y.J.over (v.obj V)) Y.J).map
          ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSetCocontinuousSliceTransition v τ).app P) ≫
        (Stacks.CategoryTheory.Functor.overPostSheafBaseChangeCocontinuousBaseChange v V (J := X.J) (K := Y.J)).app
          ((G.sheafPushforwardContinuous (Type u) X.J JT).obj P) := by
  refine Sheaf.hom_ext ((Equiv.injective (((Over.post (X := V) v).op.ranAdjunction
    (Type u)).homEquiv _ _).symm) ?_)
  refine ((Equiv.symm_apply_apply _ _).trans ?_).trans
    (Stacks.CategoryTheory.Functor.overPostRanBaseChange_homEquiv_symm_cocontinuousBaseChange v V
      ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSetCocontinuousSliceTransition v τ).app P).hom).symm
  rw [Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSet_app_hom_cocontinuousSliceTransition]
  exact (congrArg ((Functor.whiskeringLeft (Over V)ᵒᵖ X.Cᵒᵖ (Type u)).obj (Over.forget V).op).map
    (((v.op.ranAdjunction (Type u)).homEquiv
      ((G'.sheafPushforwardContinuous (Type u) Y.J JT).obj P).obj
      ((sheafToPresheaf X.J (Type u)).obj ((G.sheafPushforwardContinuous (Type u) X.J JT).obj
        P))).symm_apply_apply (Functor.whiskerRight (NatTrans.op τ) P.obj))).symm

end SetTransition

section ModuleTransition

variable {T : Type u} [SmallCategory T] {JT : GrothendieckTopology T} (R : Sheaf JT RingCat.{u})
  {X Y : Stacks.AlgebraicGeometry.RingedSite.{u, u, u}} (v : X.C ⥤ Y.C) [hv : v.IsCocontinuous X.J Y.J]
  (fsharp : Y.O ⟶
    (pushforwardCommRingFunctor (Stacks.AlgebraicGeometry.RingedSite.cocontinuousToposHomCocontinuousMorphism v hv)).obj X.O)
  {G : X.C ⥤ T} {G' : Y.C ⥤ T} [hG : G.IsContinuous X.J JT] [hG' : G'.IsContinuous Y.J JT]
  (τ : G ⟶ v ⋙ G')
  (ψ : (Stacks.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O) ⟶
    (G.sheafPushforwardContinuous RingCat.{u} X.J JT).obj R)
  (ψ' : (Stacks.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O) ⟶
    (G'.sheafPushforwardContinuous RingCat.{u} Y.J JT).obj R)

/-- The compatibility of the ring maps `O_X ⟶ G^s R`, `O_Y ⟶ G'^s R` with the structure map
`O_Y ⟶ v_* O_X` and with `τ`, on underlying sheaves of sets: both ways of mapping `O_Y` to
`v_*(G^s R)` agree. -/
abbrev _root_.Stacks.AlgebraicGeometry.RingedSite.CocontinuousRingCompatibleCocontinuousSliceTransition : Prop :=
  (sheafCompose Y.J (forget RingCat.{u})).map ψ' ≫
      (Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSetCocontinuousSliceTransition v τ).app (Stacks.CategoryTheory.Sheaf.ringSheaf.{u, u, u} R) =
    (sheafCompose Y.J (forget RingCat.{u})).map
        (Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingedToposHomCocontinuousMorphism v hv fsharp).fSharpRing ≫
      (pushforwardRingSheafIso (Stacks.AlgebraicGeometry.RingedSite.cocontinuousToposHomCocontinuousMorphism v hv)
          ((Stacks.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))).hom ≫
        (Stacks.AlgebraicGeometry.RingedSite.cocontinuousToposHomCocontinuousMorphism v hv).pushforward.map
          ((sheafCompose X.J (forget RingCat.{u})).map ψ)

/-- **The transition of restrictions of modules along a cocontinuous functor**, at one module:
`ρ_{G'}M ⟶ f_*(ρ_G M)`, `f` the morphism of ringed topoi given by `v` and `fsharp`. On
underlying sheaves of sets it is the transition of sheaves of sets. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionAppCocontinuousSliceTransition
    (hτ : Stacks.AlgebraicGeometry.RingedSite.CocontinuousRingCompatibleCocontinuousSliceTransition R v fsharp τ ψ ψ')
    (M : SheafOfModules.{u} R) :
    (SheafOfModules.pushforward.{u} (F := G') ψ').obj M ⟶
      (Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModules
          (Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingedToposHomCocontinuousMorphism v hv fsharp)).obj
        ((SheafOfModules.pushforward.{u} (F := G) ψ).obj M) :=
  ofSheafHom.{u, u, u} ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSetCocontinuousSliceTransition v τ).app
      (Stacks.CategoryTheory.Sheaf.moduleSheaf.{u, u, u} R M))
    (fun Z x y => by
      have h1 : Stacks.CategoryTheory.Sheaf.moduleAddObj R M
          (G'.sheafPushforwardContinuous (Type u) Y.J JT ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J Z) x y =
            x + y :=
        Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_moduleAddHom R M _ x y
      have key := Stacks.CategoryTheory.Sheaf.moduleAddObj_naturality R M
        (Functor.whiskerRight (Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSetCocontinuousSliceTransition v τ)
          (Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J Z)) x y
      rw [h1] at key
      refine key.trans (Eq.trans
        (moduleAddObj_sheafOfModulesPushforward_cocontinuousSliceTransition X.J JT G R ψ M
          ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousToposHomCocontinuousMorphism v hv).pushforward ⋙
            Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J Z) _ _) ?_)
      exact ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingedToposHomCocontinuousMorphism v hv fsharp).pushforwardModules_add
        ((SheafOfModules.pushforward.{u} (F := G) ψ).obj M) Z _ _).symm)
    (fun Z r x => by
      have h1 : Stacks.CategoryTheory.Sheaf.moduleSMulObj R M
          (G'.sheafPushforwardContinuous (Type u) Y.J JT ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J Z)
          ((Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J Z).map ((sheafCompose Y.J (forget RingCat.{u})).map ψ') r)
            x = r • x :=
        (moduleSMulObj_sheafOfModulesPushforward_cocontinuousSliceTransition Y.J JT G' R ψ' M
          (Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J Z) r x).trans
          (Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_moduleSMulHom _ _ Z r x)
      have key := Stacks.CategoryTheory.Sheaf.moduleSMulObj_naturality R M
        (Functor.whiskerRight (Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSetCocontinuousSliceTransition v τ)
          (Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J Z))
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J Z).map ((sheafCompose Y.J (forget RingCat.{u})).map ψ') r) x
      rw [h1] at key
      have hr := congrArg (fun m => (Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J Z).map m r) hτ
      refine key.trans ?_
      refine (congrArg (fun s => Stacks.CategoryTheory.Sheaf.moduleSMulObj R M
        ((G.sheafPushforwardContinuous (Type u) X.J JT ⋙
          (Stacks.AlgebraicGeometry.RingedSite.cocontinuousToposHomCocontinuousMorphism v hv).pushforward) ⋙
          Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J Z) s
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J Z).map
          ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSetCocontinuousSliceTransition v τ).app
          (Stacks.CategoryTheory.Sheaf.moduleSheaf.{u, u, u} R M)) x)) hr).trans ?_
      refine (moduleSMulObj_sheafOfModulesPushforward_cocontinuousSliceTransition X.J JT G R ψ M
        ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousToposHomCocontinuousMorphism v hv).pushforward ⋙
          Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J Z) _ _).trans ?_
      exact ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingedToposHomCocontinuousMorphism v hv
          fsharp).pushforwardModules_smul_pushforward
        ((SheafOfModules.pushforward.{u} (F := G) ψ).obj M) Z r _).symm)

/-- **The transition of restrictions of modules along a cocontinuous functor**:
`ρ_{G'} ⟶ ρ_G ⋙ f_*`, `f` the morphism of ringed topoi given by `v` and `fsharp`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionCocontinuousSliceTransition
    (hτ : Stacks.AlgebraicGeometry.RingedSite.CocontinuousRingCompatibleCocontinuousSliceTransition R v fsharp τ ψ ψ') :
    SheafOfModules.pushforward.{u} (F := G') ψ' ⟶
      SheafOfModules.pushforward.{u} (F := G) ψ ⋙
        Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModules.{u, u, u, u, u, u}
          (Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingedToposHomCocontinuousMorphism v hv fsharp) where
  app M := Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionAppCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ M
  naturality M N g := by
    refine hom_ext_moduleSheafFunctor
      (R := (Stacks.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O)) ?_
    refine Stacks.CategoryTheory.Sheaf.hom_ext_sections (J := Y.J) fun Z x => ?_
    exact congrArg (fun t => (Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J Z).map t x)
      ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSetCocontinuousSliceTransition v τ).naturality
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor.{u, u, u} R).map g))

section Pullback

variable [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The transpose of the transition along `f^* ⊣ f_*`: the transformation
`f^*(ρ_{G'}M) ⟶ ρ_G M`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionPullbackCocontinuousSliceTransition
    (hτ : Stacks.AlgebraicGeometry.RingedSite.CocontinuousRingCompatibleCocontinuousSliceTransition R v fsharp τ ψ ψ') :
    SheafOfModules.pushforward.{u} (F := G') ψ' ⋙
        Stacks.Sheaves.RingedToposModules.RingedToposHom.pullbackModules.{u, u, u, u, u, u}
          (Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingedToposHomCocontinuousMorphism v hv fsharp).toModulesHom ⟶
      SheafOfModules.pushforward.{u} (F := G) ψ :=
  Functor.whiskerRight
      (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ) _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules.{u, u, u, u, u, u}
      (Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingedToposHomCocontinuousMorphism v hv fsharp)).counit ≫
    (Functor.rightUnitor _).hom

/-- The component of the transposed transition is the transpose of the component. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionPullback_app_cocontinuousSliceTransition
    (hτ : Stacks.AlgebraicGeometry.RingedSite.CocontinuousRingCompatibleCocontinuousSliceTransition R v fsharp τ ψ ψ')
    (M : SheafOfModules.{u} R) :
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ).app M =
      ((Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules.{u, u, u, u, u, u}
        (Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingedToposHomCocontinuousMorphism v hv fsharp)).homEquiv _ _).symm
          ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ).app M) := by
  rw [Adjunction.homEquiv_counit]
  simp [Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionPullbackCocontinuousSliceTransition]

end Pullback

section Slice

variable (V : X.C)

/-- The ring map `O_{X/V} ⟶ p^s(R|_{G'(v(V))})` obtained by restricting `ψ`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceRingMapRightCocontinuousSliceTransition :
    haveI := Stacks.AlgebraicGeometry.RingedSite.isContinuous_cocontinuousSliceRight_cocontinuousSliceTransition (JT := JT) v τ V
    (Stacks.SheafOfModules.Tensor.ringSheaf (J := (X.over V).J) (X.over V).O) ⟶
      ((Over.post (X := V) G ⋙
          Over.map (Y := G'.obj (v.obj V)) (τ.app V)).sheafPushforwardContinuous
        RingCat.{u} (X.over V).J (JT.over (G'.obj (v.obj V)))).obj
          (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRing (G' := G') R (v.obj V)) :=
  (X.J.overPullback RingCat.{u} V).map ψ

/-- The ring compatibility localizes: the restricted ring maps are compatible with the localized
morphism of ringed topoi and the localized transformation induced by `τ`. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingCompatible_localized_cocontinuousSliceTransition
    (hτ : Stacks.AlgebraicGeometry.RingedSite.CocontinuousRingCompatibleCocontinuousSliceTransition R v fsharp τ ψ ψ') :
    Stacks.AlgebraicGeometry.RingedSite.CocontinuousRingCompatibleCocontinuousSliceTransition (X := X.over V) (Y := Y.over (v.obj V))
      (hv := Stacks.AlgebraicGeometry.RingedSite.isCocontinuous_overPost_over_cocontinuousMorphism v V)
      (hG := Stacks.AlgebraicGeometry.RingedSite.isContinuous_cocontinuousSliceRight_cocontinuousSliceTransition v τ V)
      (hG' := Stacks.AlgebraicGeometry.RingedSite.Hom.isContinuous_sliceLeft (v.obj V)) (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRing (G' := G') R (v.obj V))
      (Over.post (X := V) v) (Stacks.AlgebraicGeometry.RingedSite.localizedCocontinuousFSharpCocontinuousMorphism v V fsharp)
      (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceNatTransCocontinuousSliceTransition v τ V)
      (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceRingMapRightCocontinuousSliceTransition R v τ ψ V)
      (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRingMapLeft (G' := G') R (v.obj V) ψ') := by
  refine Stacks.CategoryTheory.Sheaf.hom_ext_sections fun Z r => ?_
  have h1 := congrArg (fun m => (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ Z).map m
      ((Stacks.CategoryTheory.Sheaf.sectionsFunctor _ Z).map ((sheafCompose _ (forget RingCat.{u})).map
        (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRingMapLeft (G' := G') R (v.obj V) ψ')) r))
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSet_slice_cocontinuousSliceTransition v τ V
      (Stacks.CategoryTheory.Sheaf.ringSheaf.{u, u, u} R))
  have h2 := congrArg (fun m => (Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J (Opposite.op Z.unop.left)).map m r) hτ
  have h3 := congrArg (fun m => (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ Z).map m r)
    (Stacks.AlgebraicGeometry.RingedSite.forgetFSharp_localizedCocontinuousRingedToposHom_cocontinuousMorphism v V fsharp)
  have h4 := congrArg (fun m => (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ Z).map m
      ((Stacks.CategoryTheory.Sheaf.sectionsFunctor Y.J (Opposite.op Z.unop.left)).map
        ((sheafCompose Y.J (forget CommRingCat.{u})).map fsharp) r))
    ((Stacks.CategoryTheory.Functor.overPostSheafBaseChangeCocontinuousBaseChange v V (J := X.J)
      (K := Y.J)).naturality
      ((sheafCompose X.J (forget RingCat.{u})).map ψ))
  refine h1.trans ?_
  refine (congrArg (fun y => (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ Z).map
    ((Stacks.CategoryTheory.Functor.overPostSheafBaseChangeCocontinuousBaseChange v V (J := X.J) (K := Y.J)).app
      ((G.sheafPushforwardContinuous (Type u) X.J JT).obj (Stacks.CategoryTheory.Sheaf.ringSheaf.{u, u, u} R))) y)
    h2).trans ?_
  refine h4.trans ?_
  exact congrArg (fun y => (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ Z).map
    ((Over.post (X := V) v).sheafPushforwardCocontinuous (Type u) (X.J.over V)
      (Y.J.over (v.obj V)) |>.map ((X.J.overPullback (Type u) V).map
        ((sheafCompose X.J (forget RingCat.{u})).map ψ))) y) h3.symm

/-- **The localized transition** `q^*N ⟶ f'_*(p^*N)` of modules on the slice `T/G'(v(V))`,
`f'` the localized morphism of ringed topoi. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransitionCocontinuousSliceTransition
    (hτ : Stacks.AlgebraicGeometry.RingedSite.CocontinuousRingCompatibleCocontinuousSliceTransition R v fsharp τ ψ ψ') :=
  Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionCocontinuousSliceTransition (X := X.over V) (Y := Y.over (v.obj V))
    (hv := Stacks.AlgebraicGeometry.RingedSite.isCocontinuous_overPost_over_cocontinuousMorphism v V)
    (hG := Stacks.AlgebraicGeometry.RingedSite.isContinuous_cocontinuousSliceRight_cocontinuousSliceTransition v τ V)
    (hG' := Stacks.AlgebraicGeometry.RingedSite.Hom.isContinuous_sliceLeft (v.obj V)) (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRing (G' := G') R (v.obj V))
    (Over.post (X := V) v) (Stacks.AlgebraicGeometry.RingedSite.localizedCocontinuousFSharpCocontinuousMorphism v V fsharp)
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceNatTransCocontinuousSliceTransition v τ V)
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceRingMapRightCocontinuousSliceTransition R v τ ψ V)
    (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRingMapLeft (G' := G') R (v.obj V) ψ')
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingCompatible_localized_cocontinuousSliceTransition R v fsharp τ ψ ψ' V hτ)

omit hv hG' in
/-- Restricting `ρ_G M` to `X.C/V` is restricting `M|_{G'(v(V))}` along `p`, on the nose. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceRight_obj_restriction_cocontinuousSliceTransition
    (M : SheafOfModules.{u} R) :
    haveI := Stacks.AlgebraicGeometry.RingedSite.isContinuous_cocontinuousSliceRight_cocontinuousSliceTransition (JT := JT) v τ V
    (SheafOfModules.pushforward.{u}
        (F := Over.post (X := V) G ⋙ Over.map (Y := G'.obj (v.obj V)) (τ.app V))
        (J := (X.over V).J) (K := JT.over (G'.obj (v.obj V)))
        (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceRingMapRightCocontinuousSliceTransition R v τ ψ V)).obj
      ((restrictionModules (JT.over (G'.obj (v.obj V))) JT (Over.forget (G'.obj (v.obj V))) R).obj
        M) =
    (X.overRestrictionModules V).obj ((SheafOfModules.pushforward.{u} (F := G) ψ).obj M) :=
  rfl

/-- The base change square of sheaves of modules for the localization at `V` of the morphism
of ringed topoi given by `v`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousBaseChangeModulesCocontinuousSliceTransition :=
  Stacks.AlgebraicGeometry.RingedSite.baseChangeModulesCocontinuousLocalizedMate V (v.obj V)
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingedToposHomCocontinuousMorphism v hv fsharp)
    (Stacks.AlgebraicGeometry.RingedSite.localizedCocontinuousRingedToposHomCocontinuousMorphism v V fsharp)
    (Stacks.CategoryTheory.Functor.overPostSheafBaseChangeCocontinuousBaseChange v V (J := X.J) (K := Y.J))
    (Stacks.AlgebraicGeometry.RingedSite.forgetFSharp_localizedCocontinuousRingedToposHom_cocontinuousMorphism v V fsharp)

/-- On sections, the localized transition at `M|_{G'(v(V))}` is the restriction of the
transition at `M` followed by the base change map. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransition_app_restriction_cocontinuousSliceTransition
    (hτ : Stacks.AlgebraicGeometry.RingedSite.CocontinuousRingCompatibleCocontinuousSliceTransition R v fsharp τ ψ ψ')
    (M : SheafOfModules.{u} R) :
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransitionCocontinuousSliceTransition R v fsharp τ ψ ψ' V hτ).app
          ((restrictionModules (JT.over (G'.obj (v.obj V))) JT (Over.forget (G'.obj (v.obj V)))
            R).obj M) ≫
        (Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModules.{u, u, u, u, u, u}
          (Stacks.AlgebraicGeometry.RingedSite.localizedCocontinuousRingedToposHomCocontinuousMorphism v V fsharp)).map
          (eqToHom
            (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceRight_obj_restriction_cocontinuousSliceTransition R v τ ψ V M)) =
      eqToHom (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceLeft_obj_restriction (G' := G') R (v.obj V) ψ' M) ≫
        (Y.overRestrictionModules (v.obj V)).map
          ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ).app M) ≫
        (Stacks.AlgebraicGeometry.RingedSite.cocontinuousBaseChangeModulesCocontinuousSliceTransition v fsharp V).app
          ((SheafOfModules.pushforward.{u} (F := G) ψ).obj M) := by
  rw [eqToHom_map]
  apply hom_ext_moduleSheafFunctor
  refine Stacks.CategoryTheory.Sheaf.hom_ext_sections fun W x => ?_
  exact congrArg (fun m => (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ W).map m x)
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousTransitionSet_slice_cocontinuousSliceTransition v τ V
      (Stacks.CategoryTheory.Sheaf.moduleSheaf.{u, u, u} R M))

section Pullback

variable [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (X.J.over V) AddCommGrpCat.{u}]
  [(X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The localization mate `f'^*(N|_{v(V)}) ⟶ (f^*N)|_V` of the morphism of ringed topoi given by
`v`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousLocalizedPullbackMateCocontinuousSliceTransition :=
  Stacks.AlgebraicGeometry.RingedSite.baseChangePullbackMateCocontinuousLocalizedMate V (v.obj V)
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingedToposHomCocontinuousMorphism v hv fsharp)
    (Stacks.AlgebraicGeometry.RingedSite.localizedCocontinuousRingedToposHomCocontinuousMorphism v V fsharp)
    (Stacks.CategoryTheory.Functor.overPostSheafBaseChangeCocontinuousBaseChange v V (J := X.J) (K := Y.J))
    (Stacks.AlgebraicGeometry.RingedSite.forgetFSharp_localizedCocontinuousRingedToposHom_cocontinuousMorphism v V fsharp)

omit [HasWeakSheafify (X.J.over V) AddCommGrpCat.{u}]
  [(X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- **The localization mate of the morphism given by a cocontinuous functor is invertible.** -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.isIso_cocontinuousLocalizedPullbackMate_cocontinuousSliceTransition :
    IsIso (Stacks.AlgebraicGeometry.RingedSite.cocontinuousLocalizedPullbackMateCocontinuousSliceTransition v fsharp V) :=
  Stacks.AlgebraicGeometry.RingedSite.isIso_baseChangePullbackMate_cocontinuousLocalizedMate _ _ _ _ _ _
    (Stacks.CategoryTheory.Functor.isIso_mateEquiv_overPostSheafBaseChange_cocontinuousBaseChange v V)

omit [HasWeakSheafify (X.J.over V) AddCommGrpCat.{u}]
  [(X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- **The transition commutes with localization** (the compatibility in the proof of
Stacks 0D7M, case of a cocontinuous functor). The localization mate followed by the restriction
of the transposed transition is the transposed localized transition. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousLocalizedPullbackMate_comp_siteTransition_cocontinuousSliceTransition
    (hτ : Stacks.AlgebraicGeometry.RingedSite.CocontinuousRingCompatibleCocontinuousSliceTransition R v fsharp τ ψ ψ')
    (M : SheafOfModules.{u} R) :
    (Stacks.Sheaves.RingedToposModules.RingedToposHom.pullbackModules.{u, u, u, u, u, u}
          (Stacks.AlgebraicGeometry.RingedSite.localizedCocontinuousRingedToposHomCocontinuousMorphism v V fsharp).toModulesHom).map
        (eqToHom (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceLeft_obj_restriction (G' := G') R (v.obj V) ψ' M)) ≫
      (Stacks.AlgebraicGeometry.RingedSite.cocontinuousLocalizedPullbackMateCocontinuousSliceTransition v fsharp V).app
          ((SheafOfModules.pushforward.{u} (F := G') ψ').obj M) ≫
        (X.overRestrictionModules V).map
          (((Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules.{u, u, u, u, u, u}
            (Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingedToposHomCocontinuousMorphism v hv fsharp)).homEquiv _ _).symm
              ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ).app
                M)) =
      ((Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules.{u, u, u, u, u, u}
        (Stacks.AlgebraicGeometry.RingedSite.localizedCocontinuousRingedToposHomCocontinuousMorphism v V fsharp)).homEquiv _ _).symm
          ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransitionCocontinuousSliceTransition R v fsharp τ ψ ψ' V hτ).app
            ((restrictionModules (JT.over (G'.obj (v.obj V))) JT (Over.forget (G'.obj (v.obj V)))
              R).obj M)) ≫
        eqToHom
          (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceRight_obj_restriction_cocontinuousSliceTransition R v τ ψ V M) := by
  have h := Stacks.CategoryTheory.mate_compat
    (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules.{u, u, u, u, u, u}
      (Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingedToposHomCocontinuousMorphism v hv fsharp))
    (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules.{u, u, u, u, u, u}
      (Stacks.AlgebraicGeometry.RingedSite.localizedCocontinuousRingedToposHomCocontinuousMorphism v V fsharp))
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousBaseChangeModulesCocontinuousSliceTransition v fsharp V)
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ)
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransitionCocontinuousSliceTransition R v fsharp τ ψ ψ' V hτ)
    (restrictionModules (JT.over (G'.obj (v.obj V))) JT (Over.forget (G'.obj (v.obj V))) R) M
    (eqToIso (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceLeft_obj_restriction (G' := G') R (v.obj V) ψ' M))
    (eqToIso (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceRight_obj_restriction_cocontinuousSliceTransition R v τ ψ V M))
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransition_app_restriction_cocontinuousSliceTransition R v fsharp τ ψ ψ' V
      hτ M)
  refine Eq.trans ?a (Eq.trans h ?b)
  case a => rfl
  case b => rfl

end Pullback

end Slice

end ModuleTransition

section SliceIso

open Opposite

variable {T : Type u} [SmallCategory T] {JT : GrothendieckTopology T} (R : Sheaf JT RingCat.{u})
  {X Y : Stacks.AlgebraicGeometry.RingedSite.{u, u, u}} (v : X.C ⥤ Y.C) [hv : v.IsCocontinuous X.J Y.J]
  (fsharp : Y.O ⟶
    (pushforwardCommRingFunctor (Stacks.AlgebraicGeometry.RingedSite.cocontinuousToposHomCocontinuousMorphism v hv)).obj X.O)
  {G : X.C ⥤ T} {G' : Y.C ⥤ T} [hG : G.IsContinuous X.J JT] [hG' : G'.IsContinuous Y.J JT]
  (τ : G ⟶ v ⋙ G')
  (ψ : (Stacks.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O) ⟶
    (G.sheafPushforwardContinuous RingCat.{u} X.J JT).obj R)
  (ψ' : (Stacks.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O) ⟶
    (G'.sheafPushforwardContinuous RingCat.{u} Y.J JT).obj R)
  (hτ : Stacks.AlgebraicGeometry.RingedSite.CocontinuousRingCompatibleCocontinuousSliceTransition R v fsharp τ ψ ψ')
  [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

section Slice

variable (V : X.C)

/-- **The localized transposed transition** `f'^*(q^*N) ⟶ p^*N` of modules on the slice
`T/G'(v(V))`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransitionPullbackCocontinuousSliceTransition :=
  Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionPullbackCocontinuousSliceTransition (X := X.over V)
    (Y := Y.over (v.obj V))
    (hv := Stacks.AlgebraicGeometry.RingedSite.isCocontinuous_overPost_over_cocontinuousMorphism v V)
    (hG := Stacks.AlgebraicGeometry.RingedSite.isContinuous_cocontinuousSliceRight_cocontinuousSliceTransition v τ V)
    (hG' := Stacks.AlgebraicGeometry.RingedSite.Hom.isContinuous_sliceLeft (v.obj V)) (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRing (G' := G') R (v.obj V))
    (Over.post (X := V) v) (Stacks.AlgebraicGeometry.RingedSite.localizedCocontinuousFSharpCocontinuousMorphism v V fsharp)
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceNatTransCocontinuousSliceTransition v τ V)
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceRingMapRightCocontinuousSliceTransition R v τ ψ V)
    (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRingMapLeft (G' := G') R (v.obj V) ψ')
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingCompatible_localized_cocontinuousSliceTransition R v fsharp τ ψ ψ' V hτ)

/-- **Invertibility of the transition is local on slices.** The restriction to `X.C/V` of the
transposed transition at `M` is invertible exactly when the localized transition is invertible
at `M|_{G'(v(V))}`: the two differ by the invertible localization mate. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.isIso_cocontinuousSliceTransitionPullback_app_iff_cocontinuousSliceTransition
    (M : SheafOfModules.{u} R) :
    IsIso
      ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ V).app
        ((restrictionModules (JT.over (G'.obj (v.obj V))) JT (Over.forget (G'.obj (v.obj V))) R).obj
          M)) ↔
      IsIso ((X.overRestrictionModules V).map
        ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ).app
          M)) := by
  have h := Stacks.AlgebraicGeometry.RingedSite.cocontinuousLocalizedPullbackMate_comp_siteTransition_cocontinuousSliceTransition R v
    fsharp τ ψ ψ' V hτ M
  have e₁ := Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionPullback_app_cocontinuousSliceTransition (X := X.over V)
    (Y := Y.over (v.obj V))
    (hv := Stacks.AlgebraicGeometry.RingedSite.isCocontinuous_overPost_over_cocontinuousMorphism v V)
    (hG := Stacks.AlgebraicGeometry.RingedSite.isContinuous_cocontinuousSliceRight_cocontinuousSliceTransition v τ V)
    (hG' := Stacks.AlgebraicGeometry.RingedSite.Hom.isContinuous_sliceLeft (v.obj V)) (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRing (G' := G') R (v.obj V))
    (Over.post (X := V) v) (Stacks.AlgebraicGeometry.RingedSite.localizedCocontinuousFSharpCocontinuousMorphism v V fsharp)
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceNatTransCocontinuousSliceTransition v τ V)
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceRingMapRightCocontinuousSliceTransition R v τ ψ V)
    (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRingMapLeft (G' := G') R (v.obj V) ψ')
    (Stacks.AlgebraicGeometry.RingedSite.cocontinuousRingCompatible_localized_cocontinuousSliceTransition R v fsharp τ ψ ψ' V hτ)
    ((restrictionModules (JT.over (G'.obj (v.obj V))) JT (Over.forget (G'.obj (v.obj V))) R).obj M)
  have e₂ :=
    Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionPullback_app_cocontinuousSliceTransition R v fsharp τ ψ ψ' hτ M
  rw [← e₂] at h
  have := Stacks.AlgebraicGeometry.RingedSite.isIso_cocontinuousLocalizedPullbackMate_cocontinuousSliceTransition v fsharp V
  have : IsIso ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousLocalizedPullbackMateCocontinuousSliceTransition v fsharp V).app
      ((SheafOfModules.pushforward.{u} (F := G') ψ').obj M)) :=
    inferInstanceAs (IsIso
      ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousLocalizedPullbackMateCocontinuousSliceTransition v fsharp V).app _))
  rw [e₁, ← isIso_comp_right_iff _
      (eqToHom (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceRight_obj_restriction_cocontinuousSliceTransition R v τ ψ V M)),
    ← h, isIso_comp_left_iff, isIso_comp_left_iff]

/-- The localized transition is invertible at the structure sheaf of the slice as soon as the
transition is invertible at the structure sheaf. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.isIso_cocontinuousSliceTransitionPullback_app_unit_cocontinuousSliceTransition
    (hunit : IsIso
      ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ).app
        (SheafOfModules.unit R))) :
    IsIso
      ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ V).app
        (SheafOfModules.unit (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRing (G' := G') R (v.obj V)))) := by
  have hA : (restrictionModules (JT.over (G'.obj (v.obj V))) JT (Over.forget (G'.obj (v.obj V)))
      R).obj (SheafOfModules.unit R) = SheafOfModules.unit (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRing (G' := G') R (v.obj V)) :=
    rfl
  have h := (Stacks.AlgebraicGeometry.RingedSite.isIso_cocontinuousSliceTransitionPullback_app_iff_cocontinuousSliceTransition R v
    fsharp τ ψ ψ' hτ V (SheafOfModules.unit R)).mpr inferInstance
  exact Eq.mp (congrArg (fun A ↦ IsIso
    ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ V).app
      A)) hA) h

omit [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- **The localized transition carries invertibility from `q^*` to `p^*`.** For a morphism
`c : P ⟶ N` of modules on `T/G'(v(V))` at whose ends the localized transition is invertible, if
the restriction `q^*c` is invertible then so is `p^*c`. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.isIso_cocontinuousSliceRight_map_of_isIso_cocontinuousSliceTransition
    {P N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRing (G' := G') R (v.obj V))} (c : P ⟶ N)
    (hc : haveI := Stacks.AlgebraicGeometry.RingedSite.Hom.isContinuous_sliceLeft (G' := G') (hG' := hG') (v.obj V)
      IsIso ((SheafOfModules.pushforward.{u} (F := Over.post (X := v.obj V) G')
        (J := (Y.over (v.obj V)).J) (K := JT.over (G'.obj (v.obj V)))
        (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRingMapLeft (G' := G') R (v.obj V) ψ')).map c))
    (hP : IsIso
      ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ V).app
        P))
    (hN : IsIso
      ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ V).app
        N)) :
    haveI := Stacks.AlgebraicGeometry.RingedSite.isContinuous_cocontinuousSliceRight_cocontinuousSliceTransition (JT := JT) v τ V
    IsIso ((SheafOfModules.pushforward.{u}
        (F := Over.post (X := V) G ⋙ Over.map (Y := G'.obj (v.obj V)) (τ.app V))
        (J := (X.over V).J) (K := JT.over (G'.obj (v.obj V)))
        (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceRingMapRightCocontinuousSliceTransition R v τ ψ V)).map c) := by
  have := Stacks.AlgebraicGeometry.RingedSite.Hom.isContinuous_sliceLeft (G' := G') (hG' := hG') (v.obj V)
  have := Stacks.AlgebraicGeometry.RingedSite.isContinuous_cocontinuousSliceRight_cocontinuousSliceTransition (JT := JT) v τ V
  have e := (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ
    V).naturality c
  have : IsIso ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ
      V).app P ≫
      (SheafOfModules.pushforward.{u}
        (F := Over.post (X := V) G ⋙ Over.map (Y := G'.obj (v.obj V)) (τ.app V))
        (J := (X.over V).J) (K := JT.over (G'.obj (v.obj V)))
        (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceRingMapRightCocontinuousSliceTransition R v τ ψ V)).map c) := by
    rw [← e]
    exact inferInstanceAs (IsIso
      ((Stacks.Sheaves.RingedToposModules.RingedToposHom.pullbackModules.{u, u, u, u, u, u}
        (Stacks.AlgebraicGeometry.RingedSite.localizedCocontinuousRingedToposHomCocontinuousMorphism v V fsharp).toModulesHom).map _ ≫
          _))
  exact IsIso.of_isIso_comp_left
    ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ V).app
      P) _

variable [hGc : G.IsCocontinuous X.J JT] [hG'c : G'.IsCocontinuous Y.J JT]

/-- **The localized transition is invertible on globally presented modules**, once the
transition is invertible at the structure sheaf and `G`, `G'` are cocontinuous. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.isIso_cocontinuousSliceTransitionPullback_app_of_hasGlobalPresentation
    (hunit : IsIso
      ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ).app
        (SheafOfModules.unit R)))
    {N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRing (G' := G') R (v.obj V))}
    (hN : (Stacks.SheafOfModules.HasGlobalPresentation N)) :
    IsIso
      ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ V).app
        N) := by
  have := Stacks.AlgebraicGeometry.RingedSite.Hom.isContinuous_sliceLeft (G' := G') (hG' := hG') (v.obj V)
  have := Stacks.AlgebraicGeometry.RingedSite.isContinuous_cocontinuousSliceRight_cocontinuousSliceTransition (JT := JT) v τ V
  have : (Over.post (X := v.obj V) G').IsCocontinuous (Y.over (v.obj V)).J
      (JT.over (G'.obj (v.obj V))) :=
    inferInstanceAs ((Over.post (X := v.obj V) G').IsCocontinuous (Y.J.over (v.obj V))
      (JT.over (G'.obj (v.obj V))))
  have : (Over.post (X := V) G ⋙ Over.map (Y := G'.obj (v.obj V)) (τ.app V)).IsCocontinuous
      (X.over V).J (JT.over (G'.obj (v.obj V))) :=
    isCocontinuous_comp (Over.post (X := V) G) (Over.map (Y := G'.obj (v.obj V)) (τ.app V))
      (X.J.over V) (JT.over (G.obj V)) (L := JT.over (G'.obj (v.obj V)))
  have h₁ : PreservesColimitsOfSize.{u, u}
      (SheafOfModules.pushforward.{u} (F := Over.post (X := v.obj V) G')
        (J := (Y.over (v.obj V)).J) (K := JT.over (G'.obj (v.obj V)))
        (Stacks.AlgebraicGeometry.RingedSite.Hom.sliceRingMapLeft (G' := G') R (v.obj V) ψ')) :=
    Stacks.SheafOfModules.pushforward_preservesColimits _ _
  have h₂ : PreservesColimitsOfSize.{u, u}
      (SheafOfModules.pushforward.{u}
        (F := Over.post (X := V) G ⋙ Over.map (Y := G'.obj (v.obj V)) (τ.app V))
        (J := (X.over V).J) (K := JT.over (G'.obj (v.obj V)))
        (Stacks.AlgebraicGeometry.RingedSite.cocontinuousSliceRingMapRightCocontinuousSliceTransition R v τ ψ V)) :=
    Stacks.SheafOfModules.pushforward_preservesColimits _ _
  have h₃ : PreservesColimitsOfSize.{u, u}
      (Stacks.Sheaves.RingedToposModules.RingedToposHom.pullbackModules.{u, u, u, u, u, u}
        (Stacks.AlgebraicGeometry.RingedSite.localizedCocontinuousRingedToposHomCocontinuousMorphism v V fsharp).toModulesHom) :=
    (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules.{u, u, u, u, u, u}
      (Stacks.AlgebraicGeometry.RingedSite.localizedCocontinuousRingedToposHomCocontinuousMorphism v V
        fsharp)).leftAdjoint_preservesColimits
  exact Stacks.SheafOfModules.isIso_app_of_hasGlobalPresentation _
    (Stacks.AlgebraicGeometry.RingedSite.isIso_cocontinuousSliceTransitionPullback_app_unit_cocontinuousSliceTransition R v fsharp τ ψ
      ψ' hτ V hunit) hN

end Slice

variable [hGc : G.IsCocontinuous X.J JT] [hG'c : G'.IsCocontinuous Y.J JT]

/-- **The transition is invertible once it is on a covering by globally presented slices.** If
the transposed transition is invertible at the structure sheaf and the objects `V i` of `X.C`, for
which `M|_{G'(v(V i))}` has a global presentation, cover the final object of `X.C`, then the
transposed transition is invertible at `M`. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.isIso_cocontinuousSiteTransitionPullback_app_of_coversTop_cocontinuousSliceTransition
    (hunit : IsIso
      ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ).app
        (SheafOfModules.unit R)))
    (M : SheafOfModules.{u} R) {ι : Type*} {V : ι → X.C} (hV : X.J.CoversTop V)
    (hM : ∀ i, (Stacks.SheafOfModules.HasGlobalPresentation ((restrictionModules (JT.over (G'.obj (v.obj (V i)))) JT
      (Over.forget (G'.obj (v.obj (V i)))) R).obj M))) :
    IsIso ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ).app
      M) := by
  refine Stacks.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_coversTop hV _ fun i W g ↦ ?_
  have h := (Stacks.AlgebraicGeometry.RingedSite.isIso_cocontinuousSliceTransitionPullback_app_iff_cocontinuousSliceTransition R v
    fsharp τ ψ ψ' hτ (V i) M).mp
    (Stacks.AlgebraicGeometry.RingedSite.isIso_cocontinuousSliceTransitionPullback_app_of_hasGlobalPresentation
      R v fsharp τ ψ ψ' hτ (V i) hunit (hM i))
  exact Stacks.AlgebraicGeometry.QcohRestrictEquiv.isIso_val_app_of_isIso_pushforward _ _ h
    (op (Over.mk g))

/-- **The transition is invertible once the module is locally globally presented.** If the
transposed transition is invertible at the structure sheaf and every object `U` of `X.C` has a
covering family by objects `W` with `M|_{G'(v(W))}` globally presented, then the transposed
transition is invertible at `M`. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.isIso_cocontinuousSiteTransitionPullback_app_of_locally_cocontinuousSliceTransition
    (hunit : IsIso
      ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ).app
        (SheafOfModules.unit R)))
    (M : SheafOfModules.{u} R)
    (hM : ∀ U : X.C, ∃ S : Presieve U, Sieve.generate S ∈ X.J U ∧ ∀ ⦃W : X.C⦄ (g : W ⟶ U), S g →
      (Stacks.SheafOfModules.HasGlobalPresentation ((restrictionModules (JT.over (G'.obj (v.obj W))) JT (Over.forget (G'.obj (v.obj W)))
        R).obj M))) :
    IsIso ((Stacks.AlgebraicGeometry.RingedSite.cocontinuousSiteTransitionPullbackCocontinuousSliceTransition R v fsharp τ ψ ψ' hτ).app
      M) := by
  refine Stacks.AlgebraicGeometry.RingedSite.isIso_cocontinuousSiteTransitionPullback_app_of_coversTop_cocontinuousSliceTransition R v
    fsharp τ ψ ψ' hτ hunit M
    (V := fun W : {W : X.C // (Stacks.SheafOfModules.HasGlobalPresentation ((restrictionModules (JT.over (G'.obj (v.obj W))) JT
      (Over.forget (G'.obj (v.obj W))) R).obj M))} ↦ W.val)
    (fun U ↦ ?_) (fun W ↦ W.property)
  obtain ⟨S, hS, hpres⟩ := hM U
  refine X.J.superset_covering ?_ hS
  rintro Z g ⟨W, h, s, hs, rfl⟩
  exact ⟨⟨W, hpres s hs⟩, ⟨h⟩⟩

end SliceIso

end AlgebraicGeometry.RingedSite
