module

public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedQuasicoherentDerivedSquare
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.PullbackModulesIsoDerivedPullback
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.CompositionOfToposHomSquare
public import StacksFrontier.Homology.DerivedCategory.ModelComparisonTransportApp
public meta import StacksFrontier.Tactic.HEqCongr

/-!
# The squares of Stacks 08GH on complexes

The first square of Stacks 08GH,
`AlgebraicGeometry.Space.representedDerivedPullbackSquareIso`, is assembled from the composition
isomorphisms of Stacks 0D6D, the comparison of the derived pullback along a morphism of schemes
read on Zariski ringed topoi and on ringed spaces, and the comparison of the standard and the
locally small model. This file computes it on complexes: after the comparisons of the derived
pullbacks with degreewise pullback it is the class of a degreewise isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso_hom_app_comparison`
* `AlgebraicGeometry.Space.representedZariskiToposDerivedPullbackCompIso_hom_app_comparison`
-/

open _root_.Stacks.AlgebraicGeometry.Space in
attribute [local instance]
  hasLeftDerivedFunctor_pullbackOnHomotopy_representedZariskiCompSmallEtaleHom
  hasLeftDerivedFunctor_pullbackOnHomotopy_zariskiCompRepresentedZariskiHom
  hasLeftDerivedFunctor_representedZariskiPullbackOnHomotopy

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `StacksFrontier.Homology.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] Stacks.SheafOfModules.hasDerivedCategory
attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open Stacks.Cohomology.DerivedPullbackOfToposHom
open Stacks.Cohomology.DerivedPullbackCompositionOfToposHom

universe u

namespace Stacks.Duality

variable {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)

/-- The comparison of `Lf^*` of Stacks 08DW with degreewise pullback, in the scheme spelling. -/
abbrev derivedPullbackComparison :
    (DerivedCategory.Qh : HomotopyCategory Y.Modules (ComplexShape.up ℤ) ⥤
        DerivedCategory Y.Modules) ⋙ derivedPullback f ⟶
      (AlgebraicGeometry.Scheme.Modules.pullback f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh :=
  Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f.toLRSHom.toShHom

/-- **Stacks 0D5S on complexes, at the locally small model**: the composition isomorphism of
derived pullbacks, followed by the comparison for the composite, is the comparison for `f₂`,
then the one for `f₁`, then the degreewise composition isomorphism. -/
theorem derivedPullbackCompIso_hom_app_comparison {Z : AlgebraicGeometry.Scheme.{u}} (f₂ : Y ⟶ Z)
    (W : HomotopyCategory Z.Modules (ComplexShape.up ℤ)) :
    (derivedPullbackCompIso f f₂).hom.app (DerivedCategory.Qh.obj W) ≫
        (derivedPullbackComparison (f ≫ f₂)).app W =
      (derivedPullback f).map ((derivedPullbackComparison f₂).app W) ≫
        (derivedPullbackComparison f).app
          (((AlgebraicGeometry.Scheme.Modules.pullback f₂).mapHomotopyCategory
            (ComplexShape.up ℤ)).obj W) ≫
        DerivedCategory.Qh.map ((Stacks.DerivedPullback.Composition.pullbackOnHomotopyCompIso
          f.toLRSHom.toShHom f₂.toLRSHom.toShHom).hom.app W) := by
  have : (derivedPullback (f ≫ f₂)).IsLeftDerivedFunctor (derivedPullbackComparison (f ≫ f₂))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    inferInstanceAs ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      (f ≫ f₂).toLRSHom.toShHom).IsLeftDerivedFunctor
      (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison _)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace))
        (ComplexShape.up ℤ)))
  exact (Functor.leftDerived_fac_app (derivedPullback (f ≫ f₂)) (derivedPullbackComparison (f ≫ f₂))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
      (derivedPullback f₂ ⋙ derivedPullback f)
      (Stacks.DerivedPullback.Composition.derivedPullbackCompCounit f.toLRSHom.toShHom
        f₂.toLRSHom.toShHom (derivedPullback f) (derivedPullback f₂)
        (derivedPullbackComparison f) (derivedPullbackComparison f₂)) W).trans
    (Stacks.DerivedPullback.Composition.derivedPullbackCompCounit_app f.toLRSHom.toShHom
      f₂.toLRSHom.toShHom (derivedPullback f) (derivedPullback f₂)
      (derivedPullbackComparison f) (derivedPullbackComparison f₂) W)

end Stacks.Duality

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

section

attribute [local instance 10000] HasDerivedCategory.standard

/-- The component of `zariskiDerivedPullbackModelIso` at `E` is the comparison
`zariskiDerivedPullbackIso` at `E`, transported along `schemeModulesComparison`, followed by
`derivedPullbackModelIso` at `E`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso_hom_app
    (E : DerivedCategory (SheafOfModules.{u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf (J := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos Y).J)
        (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos Y).O)))) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso f).hom.app E =
      (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).functor.map
          ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackIso f).hom.app E) ≫
        (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).hom.app E :=
  rfl

/-- `zariskiDerivedPullbackModelIso` on complexes. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso_hom_app_comparison
    (K : HomotopyCategory (SheafOfModules.{u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf (J := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos Y).J)
        (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos Y).O))) (ComplexShape.up ℤ)) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso f).hom.app (DerivedCategory.Qh.obj K) ≫
        (Stacks.Duality.derivedPullback f).map
          ((Stacks.StacksDraft.DerivedModel.shrinkComparisonQhIso Y.Modules).inv.app K) ≫
        (Stacks.Duality.derivedPullbackComparison f).app K =
      (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).functor.map
          ((derivedPullbackComparison (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos X)) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos Y))
            (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom f)).app K ≫ ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackOnHomotopyIso f)).hom.app K) ≫
        (Stacks.StacksDraft.DerivedModel.shrinkComparisonQhIso X.Modules).inv.app
          (((Scheme.Modules.pullback f).mapHomotopyCategory (ComplexShape.up ℤ)).obj K) := by
  have h₁ : (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackIso f).hom.app (DerivedCategory.Qh.obj K) ≫
      (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
        f.toLRSHom.toShHom).app K =
      (derivedPullbackComparison (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos X)) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos Y))
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom f)).app K ≫ ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackOnHomotopyIso f)).hom.app K :=
    @Functor.leftDerivedNatTrans_app _ _ _ _ _ _ _ _ _ _ _ _ _
      (quasiIsoTarget (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos Y))) (Stacks.AlgebraicGeometry.Scheme.Hom.isLocalization_zariskiQh Y)
      (Stacks.AlgebraicGeometry.Scheme.Hom.isLeftDerivedFunctor_derivedPullback_zariski f) _ K
  have h₂ := Stacks.StacksDraft.DerivedModel.leftDerivedModelIso_hom_app_comparison_whiskerLeft
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (Stacks.structureSheafRing Y.toRingedSpace))
      (ComplexShape.up ℤ)) _
    (@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison _ _
      f.toLRSHom.toShHom (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)
      inferInstance)
    (@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison _ _
      f.toLRSHom.toShHom
      (Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)
      (Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _) inferInstance)
    (Stacks.StacksDraft.DerivedModel.shrinkComparisonQhIso
      (SheafOfModules.{u} (Stacks.structureSheafRing Y.toRingedSpace))).symm
    (Stacks.StacksDraft.DerivedModel.shrinkComparisonQhIso
        (SheafOfModules.{u} (Stacks.structureSheafRing X.toRingedSpace))).symm K
  refine (eq_whisker (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso_hom_app f _) _).trans
    ((Category.assoc _ _ _).trans ((whisker_eq _ h₂).trans ?_))
  exact (Functor.map_comp_assoc _ _ _ _).symm.trans
    (eq_whisker (congrArg (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).functor.map h₁) _)

end

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Space

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance 5000] Stacks.AlgebraicGeometry.Space.SmallEtale.instHasSheafify Stacks.AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {T' T : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
  (g : T' ⟶ T)

section

attribute [local instance 10000] HasDerivedCategory.standard

/-- `representedZariskiToposDerivedPullbackCompIso` is the composition isomorphism of derived
pullbacks through the small étale topos of `T`, followed by the isomorphism of derived pullbacks
induced by `representedZariskiPullbackModulesCompIso`, followed by the inverse of the composition
isomorphism through the Zariski topos of `T'`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedZariskiToposDerivedPullbackCompIso_eq :
    Stacks.AlgebraicGeometry.Space.representedZariskiToposDerivedPullbackCompIso B S hS g =
      derivedPullbackCompIso (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace T'))
          (Y := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace T))
          (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T)))
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
          (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS T) ≪≫
        derivedPullbackIsoOfPullbackModulesIso
          (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace T'))
          (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T)))
          (Stacks.AlgebraicGeometry.Space.representedZariskiPullbackModulesCompIso B S hS g) ≪≫
        (derivedPullbackCompIso (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace T'))
          (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T')))
          (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T)))
          (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS T')
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom (B.inclusion.map g.left))).symm :=
  rfl

/-- **The first square of Stacks 08GH at the Zariski topos, on complexes.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedZariskiToposDerivedPullbackCompIso_hom_app_comparison
    (K : HomotopyCategory (SheafOfModules.{u} ((Stacks.SheafOfModules.Tensor.ringSheaf
      (J := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T)).J)
      (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T)).O)))
      (ComplexShape.up ℤ)) :
    (Stacks.AlgebraicGeometry.Space.representedZariskiToposDerivedPullbackCompIso B S hS g).hom.app (DerivedCategory.Qh.obj K) ≫
        (Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullback B S hS T').map
          ((derivedPullbackComparison
            (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T')))
            (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T)))
            (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom (B.inclusion.map g.left))).app K) ≫
        (derivedPullbackComparison (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace T'))
          (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T')))
          (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS T')).app
          ((Stacks.Cohomology.DerivedPushforward.pullbackMapHomotopy
            (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T')))
            (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T)))
            (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom (B.inclusion.map g.left))).obj K) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).map
          ((derivedPullbackComparison (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace T))
          (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T)))
          (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS T)).app K) ≫
        (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackComparison B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).app
          ((Stacks.Cohomology.DerivedPushforward.pullbackMapHomotopy
            (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace T))
            (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T)))
            (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS T)).obj K) ≫
        DerivedCategory.Qh.map ((pullbackMapHomotopySquareIso
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
          (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS T)
          (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS T')
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom (B.inclusion.map g.left))
          (Stacks.AlgebraicGeometry.Space.representedZariskiPullbackModulesCompIso B S hS g)).hom.app K) :=
  eq_of_heq (HEq.trans (by heq_congr) (HEq.trans (heq_of_eq
    (derivedPullbackSquareIso_hom_app_comparison
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
      (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS T)
      (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS T')
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom (B.inclusion.map g.left))
      (Stacks.AlgebraicGeometry.Space.representedZariskiPullbackModulesCompIso B S hS g) K)) (by heq_congr)))

/-- The first square of Stacks 08GH at the locally small model, at an object coming from the
standard model, is the square at the Zariski topos followed by the comparison of the derived
pullbacks along the underlying morphism of schemes. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedDerivedPullbackSquareIso_hom_app_functor_obj
    (Y : DerivedCategory (SheafOfModules.{u} ((Stacks.SheafOfModules.Tensor.ringSheaf
      (J := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T)).J)
      (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T)).O)))) :
    (Stacks.AlgebraicGeometry.Space.representedDerivedPullbackSquareIso g).hom.app
        ((Stacks.StacksDraft.DerivedModel.schemeModulesComparison
          (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T)).functor.obj Y) ≫
      (Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullback B S hS T').map
        ((Stacks.StacksDraft.DerivedModel.schemeModulesComparison
          (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T')).inverse.map
          ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso (B.inclusion.map g.left)).inv.app Y)) ≫
      (Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullback B S hS T').map
        ((Stacks.StacksDraft.DerivedModel.schemeModulesComparison
          (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T')).unitInv.app
          ((derivedPullback
            (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T')))
            (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T)))
            (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom (B.inclusion.map g.left))).obj Y)) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).map
          ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullback B S hS T).map
            ((Stacks.StacksDraft.DerivedModel.schemeModulesComparison
              (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS T)).unitInv.app Y)) ≫
        (Stacks.AlgebraicGeometry.Space.representedZariskiToposDerivedPullbackCompIso B S hS g).hom.app Y :=
  Stacks.StacksDraft.DerivedModel.hInv_paste_hom_app _ _ _ _
    ⟨((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso (B.inclusion.map g.left))).symm⟩ _ _ _ _ Y

end

end AlgebraicGeometry.Space
