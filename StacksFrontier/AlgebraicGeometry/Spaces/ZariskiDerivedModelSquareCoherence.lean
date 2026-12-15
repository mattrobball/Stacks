module

public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedQuasicoherentDerivedSquareComparison
public import StacksFrontier.CategoryTheory.CatCommSqHInvCube
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.PullbackModulesIsoDerivedPullback
public import StacksFrontier.Homology.DerivedCategory.ModelComparisonCube
public meta import StacksFrontier.Tactic.HEqCongr
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.CompositionComplexLevel

/-!
# The comparison of models along a commutative square of schemes

For a morphism of schemes `f`, `AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso`
identifies the derived pullback along `f` read on Zariski ringed topoi at the standard model with
`Lf^*` of Stacks 08DW at the locally small model. This file sets up, along a commutative square
`p ≫ q = r ≫ s` of schemes, the 2-cell of Stacks 0D6D on Zariski ringed topoi attached to the
square, and identifies it on modules and on complexes with the composition isomorphisms of
pullbacks of modules of ringed spaces.

## Main definitions

* `AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso`: the 2-cell of the square on
  pullbacks of modules.
* `AlgebraicGeometry.Scheme.zariskiSquareDerivedPullbackIso`: its derived counterpart.
* `AlgebraicGeometry.Scheme.zariskiModelInverseSquare`: the model square read through the
  inverses of the comparisons of models.

## Main results

* `AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso_hom_app_modulePullbackComp`: the 2-cell
  on pullbacks of modules through the identifications with pullbacks along ringed spaces.
* `AlgebraicGeometry.Scheme.zariskiSquare_mapHomotopyCategory_comp`: the same on degreewise
  pullbacks of complexes.
* `AlgebraicGeometry.Scheme.zariskiDerivedPullbackModelIso_cube`: the comparisons of models
  carry the 2-cell `zariskiSquareDerivedPullbackIso` to the composition isomorphisms of 0D5S.
* `AlgebraicGeometry.Scheme.zariskiModelInverseSquare_cube`: the same through the inverses of the
  comparisons of models.
-/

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

namespace AlgebraicGeometry.Scheme

variable {W' W T' T : Scheme.{u}} (p : W' ⟶ W) (q : W ⟶ T) (r : W' ⟶ T') (s : T' ⟶ T)
  (w₀ : p ≫ q = r ≫ s)

/-- The comparison of `Lf^*` with degreewise pullback, transported along an equality of
morphisms of schemes. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.derivedPullbackComparison_eqToIso {X Y : Scheme.{u}} {t₁ t₂ : X ⟶ Y} (h : t₁ = t₂)
    (K : HomotopyCategory Y.Modules (ComplexShape.up ℤ)) :
    (eqToIso (congrArg Stacks.Duality.derivedPullback h)).hom.app (DerivedCategory.Qh.obj K) ≫
        (Stacks.Duality.derivedPullbackComparison t₂).app K =
      (Stacks.Duality.derivedPullbackComparison t₁).app K ≫
        DerivedCategory.Qh.map ((Stacks.Homology.mapHomotopyCategoryIso
          (Scheme.Modules.pullbackCongr h) (ComplexShape.up ℤ)).hom.app K) := by
  subst h
  simp [Stacks.Homology.mapHomotopyCategoryIso, Scheme.Modules.pullbackCongr]

/-- The composite of the composition isomorphisms of Stacks 0D5S along a commutative square,
at an object. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.derivedPullbackCompIso_square_app (X : DerivedCategory T.Modules) :
    ((Stacks.Duality.derivedPullbackCompIso p q).hom ≫
      eqToHom (congrArg Stacks.Duality.derivedPullback w₀) ≫
      (Stacks.Duality.derivedPullbackCompIso r s).inv).app X =
      (Stacks.Duality.derivedPullbackCompIso p q).hom.app X ≫
        eqToHom (congrArg (fun t => (Stacks.Duality.derivedPullback t).obj X) w₀) ≫
        (Stacks.Duality.derivedPullbackCompIso r s).inv.app X := by
  simp only [NatTrans.comp_app, eqToHom_app]

end AlgebraicGeometry.Scheme

namespace Stacks.Duality

/-- `Lf^*` of Stacks 08DW is a left derived functor of degreewise pullback, in the scheme
spelling. -/
theorem isLeftDerivedFunctor_derivedPullback {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) :
    (derivedPullback f).IsLeftDerivedFunctor (derivedPullbackComparison f)
      (HomotopyCategory.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
  inferInstanceAs ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
    f.toLRSHom.toShHom).IsLeftDerivedFunctor
    (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison _)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
      (ComplexShape.up ℤ)))

end Stacks.Duality

namespace AlgebraicGeometry.Scheme

variable {W' W T' T : Scheme.{u}} (p : W' ⟶ W) (q : W ⟶ T) (r : W' ⟶ T') (s : T' ⟶ T)
  (w₀ : p ≫ q = r ≫ s)

section

attribute [local instance 10000] HasDerivedCategory.standard

/-- **The Zariski 2-cell of a commutative square of schemes**, on pullbacks of modules of
Zariski ringed topoi: `q^* ⋙ p^* ≅ s^* ⋙ r^*` read through
`zariskiPullbackModulesIsoSchemeModules` and the composition isomorphisms of
`Scheme.Modules.pullback`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso :
    (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q).toModulesHom.pullbackModules ⋙
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p).toModulesHom.pullbackModules ≅
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s).toModulesHom.pullbackModules ⋙
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r).toModulesHom.pullbackModules :=
  Functor.isoWhiskerLeft _ (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoSchemeModules p) ≪≫
    Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoSchemeModules q) (Scheme.Modules.pullback p) ≪≫
    Scheme.Modules.pullbackComp p q ≪≫ Scheme.Modules.pullbackCongr w₀ ≪≫
    (Scheme.Modules.pullbackComp r s).symm ≪≫
    Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoSchemeModules s).symm
      (Scheme.Modules.pullback r) ≪≫
    Functor.isoWhiskerLeft _ (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoSchemeModules r).symm

/-- **The Zariski 2-cell on derived categories**: `Lq^* ⋙ Lp^* ≅ Ls^* ⋙ Lr^*` for the
derived pullbacks of Zariski ringed topoi (standard model), the left derived isomorphism of
`zariskiSquarePullbackModulesIso` between the two composites (Stacks 0D6D). -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.zariskiSquareDerivedPullbackIso :
    derivedPullback (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W)) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q) ⋙
      derivedPullback (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W))
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p) ≅
    derivedPullback (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s) ⋙
      derivedPullback (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T'))
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r) :=
  derivedPullbackCompIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W))
      (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T)) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q) ≪≫
    derivedPullbackIsoOfPullbackModulesIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
          (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W)) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q) ≪≫
        Stacks.AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso p q r s w₀ ≪≫
        (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
          (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s)).symm) ≪≫
    (derivedPullbackCompIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T'))
      (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T)) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s)).symm

/-- The model square of `f` for the inverses of the comparisons of models:
`C_Y⁻¹ ⋙ Lf^*_{Zar} ≅ Lf^* ⋙ C_X⁻¹`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.zariskiModelInverseSquare {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Stacks.StacksDraft.DerivedModel.schemeModulesComparison Y).inverse ⋙
        derivedPullback (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos X)) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos Y))
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom f) ≅
      Stacks.Duality.derivedPullback f ⋙
        (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).inverse :=
  (CatCommSq.hInv (Stacks.StacksDraft.DerivedModel.schemeModulesComparison Y)
    (derivedPullback (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos X)) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos Y))
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom f))
    (Stacks.Duality.derivedPullback f) (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X)
    ⟨(Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso f).symm⟩).iso

/-- Whiskering `e.symm` and then `e` on the left is the identity, at an object. -/
private theorem _root_.Stacks.AlgebraicGeometry.Scheme.isoWhiskerLeft_symm_hom_app_comp_hom_app {C D E : Type*} [Category C]
    [Category D] [Category E] (G : C ⥤ D) {F F' : D ⥤ E} (e : F ≅ F') (N : C) :
    (Functor.isoWhiskerLeft G e.symm).hom.app N ≫ (Functor.isoWhiskerLeft G e).hom.app N =
      𝟙 ((G ⋙ F').obj N) :=
  Iso.inv_hom_id_app e (G.obj N)

section Factors

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
  (M : SheafOfModules.{u}
    ((Stacks.SheafOfModules.Tensor.ringSheaf (J := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos Z).J) (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos Z).O)))

/-- The whiskered inverse and direct comparisons of `zariskiPullbackModulesIsoSchemeModules`
cancel. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.isoWhiskerLeft_zariskiPullbackModulesIso_symm_hom_app_comp :
    (Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom g).toModulesHom.pullbackModules
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoSchemeModules f).symm).hom.app M ≫
      (Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom g).toModulesHom.pullbackModules
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoSchemeModules f)).hom.app M =
      𝟙 (((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom g).toModulesHom.pullbackModules ⋙
        Scheme.Modules.pullback f).obj M) :=
  Stacks.AlgebraicGeometry.Scheme.isoWhiskerLeft_symm_hom_app_comp_hom_app _ _ M

/-- Naturality of `zariskiPullbackModulesIsoModulePullback` at the comparison for `g`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.zariskiPullbackModulesIsoModulePullback_hom_app_naturality :
    (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom f).toModulesHom.pullbackModules.map
        ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback g).hom.app M) ≫
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback f).hom.app
        ((Stacks.RingedSpaceModuleAdjunction.modulePullback g.toLRSHom.toShHom).obj M) =
      (Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom g).toModulesHom.pullbackModules
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoSchemeModules f)).hom.app M ≫
      (Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback g)
        (Stacks.RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom)).hom.app M :=
  (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback f).hom.naturality
    ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback g).hom.app M)

/-- The whiskered inverse of `zariskiPullbackModulesIsoSchemeModules` and its ringed-space
spelling cancel. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.isoWhiskerRight_zariskiPullbackModulesIso_symm_hom_app_comp :
    (Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoSchemeModules g).symm
        (Scheme.Modules.pullback f)).hom.app M ≫
      (Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback g)
        (Stacks.RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom)).hom.app M =
      𝟙 ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f).obj M) :=
  ((Scheme.Modules.pullback f).map_comp _ _).symm.trans
    ((congrArg (Scheme.Modules.pullback f).map
      (Iso.inv_hom_id_app (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoSchemeModules g) M)).trans
      (CategoryTheory.Functor.map_id _ _))

/-- The inverse of `Scheme.Modules.pullbackComp` cancels its ringed-space spelling. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.pullbackComp_inv_app_comp_modulePullbackComp_hom_app :
    (Scheme.Modules.pullbackComp f g).inv.app M ≫
      (Stacks.DerivedPullback.Composition.modulePullbackComp f.toLRSHom.toShHom
        g.toLRSHom.toShHom).hom.app M = 𝟙 _ := by
  rw [Stacks.Scheme.Modules.pullbackComp_eq_modulePullbackComp f g]
  exact Iso.inv_hom_id_app _ M

end Factors

include w₀ in
/-- A commutative square of schemes is a commutative square of ringed spaces. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.toShHom_comp_eq :
    p.toLRSHom.toShHom ≫ q.toLRSHom.toShHom = r.toLRSHom.toShHom ≫ s.toLRSHom.toShHom :=
  congrArg (fun t : W' ⟶ T => t.toLRSHom.toShHom) w₀

include w₀ in
/-- `pullbackComp` followed by `pullbackCongr w₀`, in the ringed-space spelling. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.pullbackComp_hom_app_comp_pullbackCongr_hom_app
    (M : SheafOfModules.{u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf (J := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T).J)
        (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T).O))) :
    (Scheme.Modules.pullbackComp p q).hom.app M ≫
    (Scheme.Modules.pullbackCongr w₀).hom.app M =
    (Stacks.DerivedPullback.Composition.modulePullbackComp p.toLRSHom.toShHom
      q.toLRSHom.toShHom).hom.app M ≫
    (eqToIso (congrArg Stacks.RingedSpaceModuleAdjunction.modulePullback
      (Stacks.AlgebraicGeometry.Scheme.toShHom_comp_eq p q r s w₀))).hom.app M := by
  rw [Stacks.Scheme.Modules.pullbackComp_eq_modulePullbackComp p q]
  rfl

/-- The 2-cell `zariskiSquarePullbackModulesIso` at a module, as the composite of its factors. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso_hom_app_eq
    (M : SheafOfModules.{u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf (J := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T).J)
        (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T).O))) :
    (Stacks.AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso p q r s w₀).hom.app M =
      (Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q).toModulesHom.pullbackModules
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoSchemeModules p)).hom.app M ≫
        (Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback q)
          (Stacks.RingedSpaceModuleAdjunction.modulePullback p.toLRSHom.toShHom)).hom.app M ≫
        (Scheme.Modules.pullbackComp p q).hom.app M ≫
        (Scheme.Modules.pullbackCongr w₀).hom.app M ≫
        (Scheme.Modules.pullbackComp r s).inv.app M ≫
        (Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoSchemeModules s).symm
          (Scheme.Modules.pullback r)).hom.app M ≫
        (Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s).toModulesHom.pullbackModules
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoSchemeModules r).symm).hom.app M :=
  rfl

/-- The 2-cell `zariskiSquarePullbackModulesIso`, read through the identifications of the
pullbacks of modules of Zariski ringed topoi with those of ringed spaces, is the composite of the
composition isomorphisms of pullbacks of modules of ringed spaces along the square. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso_hom_app_modulePullbackComp
    (M : SheafOfModules.{u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf (J := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T).J)
        (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T).O))) :
    (Stacks.AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso p q r s w₀).hom.app M ≫
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r).toModulesHom.pullbackModules.map
          ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback s).hom.app M) ≫
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback r).hom.app
          ((Stacks.RingedSpaceModuleAdjunction.modulePullback s.toLRSHom.toShHom).obj M) ≫
        (Stacks.DerivedPullback.Composition.modulePullbackComp r.toLRSHom.toShHom
          s.toLRSHom.toShHom).hom.app M =
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p).toModulesHom.pullbackModules.map
          ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback q).hom.app M) ≫
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback p).hom.app
          ((Stacks.RingedSpaceModuleAdjunction.modulePullback q.toLRSHom.toShHom).obj M) ≫
        (Stacks.DerivedPullback.Composition.modulePullbackComp p.toLRSHom.toShHom
          q.toLRSHom.toShHom).hom.app M ≫
        (eqToIso (congrArg Stacks.RingedSpaceModuleAdjunction.modulePullback
          (Stacks.AlgebraicGeometry.Scheme.toShHom_comp_eq p q r s w₀))).hom.app M := by
  have e := Stacks.AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso_hom_app_eq p q r s w₀ M
  have hl := Stacks.AlgebraicGeometry.Scheme.isoWhiskerLeft_zariskiPullbackModulesIso_symm_hom_app_comp r s M
  have hr := Stacks.AlgebraicGeometry.Scheme.zariskiPullbackModulesIsoModulePullback_hom_app_naturality r s M
  have hm := Stacks.AlgebraicGeometry.Scheme.isoWhiskerRight_zariskiPullbackModulesIso_symm_hom_app_comp r s M
  have hcrs := Stacks.AlgebraicGeometry.Scheme.pullbackComp_inv_app_comp_modulePullbackComp_hom_app r s M
  have hcpq := Stacks.AlgebraicGeometry.Scheme.pullbackComp_hom_app_comp_pullbackCongr_hom_app p q r s w₀ M
  have hp := Stacks.AlgebraicGeometry.Scheme.zariskiPullbackModulesIsoModulePullback_hom_app_naturality p q M
  have hjZ := (whisker_eq _ ((reassoc_of% hm) _)).trans
    ((whisker_eq _ (Category.id_comp _)).trans hcrs)
  have hR1 := whisker_eq
    ((Functor.isoWhiskerLeft (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q).toModulesHom.pullbackModules
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoSchemeModules p)).hom.app M)
    (whisker_eq ((Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback q)
      (Stacks.RingedSpaceModuleAdjunction.modulePullback p.toLRSHom.toShHom)).hom.app M)
      ((whisker_eq _ (Category.comp_id _)).trans hcpq))
  have hR2 := (reassoc_of% hp) ((Stacks.DerivedPullback.Composition.modulePullbackComp
        p.toLRSHom.toShHom q.toLRSHom.toShHom).hom.app M ≫
        (eqToIso (congrArg Stacks.RingedSpaceModuleAdjunction.modulePullback
          (Stacks.AlgebraicGeometry.Scheme.toShHom_comp_eq p q r s w₀))).hom.app M)
  have hR := hR1.trans hR2.symm
  exact Stacks.StacksDraft.DerivedModel.comp_chase_square _ _ _ _ _ _ _ _ _ _ _ _ _
    (𝟙 ((Scheme.Modules.pullback (r ≫ s)).obj M)) _ e hl hr hjZ hR

/-- The transport of degreewise pullback along `w₀`, in the scheme and in the ringed-space
spelling. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.mapHomotopyCategoryIso_pullbackCongr
    (K : HomotopyCategory T.Modules (ComplexShape.up ℤ)) :
    (Stacks.Homology.mapHomotopyCategoryIso (Scheme.Modules.pullbackCongr w₀)
      (ComplexShape.up ℤ)).hom.app K =
    (Stacks.Homology.mapHomotopyCategoryIso
      (eqToIso (congrArg Stacks.RingedSpaceModuleAdjunction.modulePullback
        (Stacks.AlgebraicGeometry.Scheme.toShHom_comp_eq p q r s w₀)))
      (ComplexShape.up ℤ)).hom.app K :=
  eq_of_heq (by heq_congr_full)

end

/-- `derivedPullbackComparison_eqToIso` along `w₀`, with the transport of degreewise pullback in
the ringed-space spelling. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.derivedPullbackComparison_eqToIso_square
    (K : HomotopyCategory T.Modules (ComplexShape.up ℤ)) :
    (eqToIso (congrArg Stacks.Duality.derivedPullback w₀)).hom.app (DerivedCategory.Qh.obj K) ≫
        (Stacks.Duality.derivedPullbackComparison (r ≫ s)).app K =
      (Stacks.Duality.derivedPullbackComparison (p ≫ q)).app K ≫
        DerivedCategory.Qh.map ((Stacks.Homology.mapHomotopyCategoryIso
          (eqToIso (congrArg Stacks.RingedSpaceModuleAdjunction.modulePullback
            (Stacks.AlgebraicGeometry.Scheme.toShHom_comp_eq p q r s w₀))) (ComplexShape.up ℤ)).hom.app K) :=
  (Stacks.AlgebraicGeometry.Scheme.derivedPullbackComparison_eqToIso w₀ K).trans
    (whisker_eq _ (Functor.congr_map _ (Stacks.AlgebraicGeometry.Scheme.mapHomotopyCategoryIso_pullbackCongr p q r s w₀ K)))

/-- Transport of an equation through two heterogeneous equalities. -/
private theorem _root_.Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq {α β : Sort _} {a b : α} {c d : β} (h₁ : HEq a c)
    (h₂ : c = d) (h₃ : HEq d b) : a = b :=
  eq_of_heq (h₁.trans ((heq_of_eq h₂).trans h₃))

section

attribute [local instance 10000] HasDerivedCategory.standard

/-- The 2-cell of the square on degreewise pullbacks of complexes, read through the
identifications with pullbacks of modules of ringed spaces, is the composite of the composition
isomorphisms of degreewise pullback. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.zariskiSquare_mapHomotopyCategory_comp
    (K : HomotopyCategory (SheafOfModules.{u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf (J := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T).J)
        (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T).O))) (ComplexShape.up ℤ)) :
    (pullbackMapHomotopySquareIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W))
        (Y' := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T)) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p)
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s)
        (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
            (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W)) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
            (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q) ≪≫
          Stacks.AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso p q r s w₀ ≪≫
          (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
            (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
            (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s)).symm)).hom.app K ≫
      (Stacks.Cohomology.DerivedPushforward.pullbackMapHomotopy (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
        (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r)).map
        ((@Stacks.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
        (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s))
        (Stacks.RingedSpaceModuleAdjunction.modulePullback_additive s.toLRSHom.toShHom)
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback s) (ComplexShape.up ℤ)).hom.app K) ≫
      (@Stacks.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
        (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r))
        (Stacks.RingedSpaceModuleAdjunction.modulePullback_additive r.toLRSHom.toShHom)
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback r) (ComplexShape.up ℤ)).hom.app
        (((Stacks.RingedSpaceModuleAdjunction.modulePullback s.toLRSHom.toShHom).mapHomotopyCategory
          (ComplexShape.up ℤ)).obj K) ≫
      (Stacks.DerivedPullback.Composition.pullbackOnHomotopyCompIso r.toLRSHom.toShHom
        s.toLRSHom.toShHom).hom.app K =
    (Stacks.Cohomology.DerivedPushforward.pullbackMapHomotopy (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
        (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W)) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p)).map
        ((@Stacks.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
        (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q))
        (Stacks.RingedSpaceModuleAdjunction.modulePullback_additive q.toLRSHom.toShHom)
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback q) (ComplexShape.up ℤ)).hom.app K) ≫
      (@Stacks.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
        (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p))
        (Stacks.RingedSpaceModuleAdjunction.modulePullback_additive p.toLRSHom.toShHom)
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback p) (ComplexShape.up ℤ)).hom.app
        (((Stacks.RingedSpaceModuleAdjunction.modulePullback q.toLRSHom.toShHom).mapHomotopyCategory
          (ComplexShape.up ℤ)).obj K) ≫
      (Stacks.DerivedPullback.Composition.pullbackOnHomotopyCompIso p.toLRSHom.toShHom
        q.toLRSHom.toShHom).hom.app K ≫
      (Stacks.Homology.mapHomotopyCategoryIso
        (eqToIso (congrArg Stacks.RingedSpaceModuleAdjunction.modulePullback
          (Stacks.AlgebraicGeometry.Scheme.toShHom_comp_eq p q r s w₀)))
        (ComplexShape.up ℤ)).hom.app K := by
  have key := Stacks.StacksDraft.DerivedModel.mapHomotopyCategory_square_comp' (ComplexShape.up ℤ)
    (hFzq := Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q))
    (hFzp := Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p))
    (hFzs := Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s))
    (hFzr := Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r))
    (hFq := Stacks.RingedSpaceModuleAdjunction.modulePullback_additive q.toLRSHom.toShHom)
    (hFp := Stacks.RingedSpaceModuleAdjunction.modulePullback_additive p.toLRSHom.toShHom)
    (hFs := Stacks.RingedSpaceModuleAdjunction.modulePullback_additive s.toLRSHom.toShHom)
    (hFr := Stacks.RingedSpaceModuleAdjunction.modulePullback_additive r.toLRSHom.toShHom)
    (hFzpq := Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive
      (Stacks.AlgebraicGeometry.RingedToposHom.comp (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W))
        (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T)) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p)))
    (hFzrs := Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive
      (Stacks.AlgebraicGeometry.RingedToposHom.comp (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T'))
        (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T)) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r)))
    (hFpq := Stacks.RingedSpaceModuleAdjunction.modulePullback_additive
      (p.toLRSHom.toShHom ≫ q.toLRSHom.toShHom))
    (hFrs := Stacks.RingedSpaceModuleAdjunction.modulePullback_additive
      (r.toLRSHom.toShHom ≫ s.toLRSHom.toShHom))
    (zq := (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback q))
    (zp := (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback p))
    (zs := (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback s))
    (zr := (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback r))
    (γpq := Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
        (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W)) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q))
    (γrs := Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
        (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s))
    (bpq := Stacks.DerivedPullback.Composition.modulePullbackComp p.toLRSHom.toShHom
      q.toLRSHom.toShHom)
    (brs := Stacks.DerivedPullback.Composition.modulePullbackComp r.toLRSHom.toShHom
      s.toLRSHom.toShHom)
    (k := eqToIso (congrArg Stacks.RingedSpaceModuleAdjunction.modulePullback
      (Stacks.AlgebraicGeometry.Scheme.toShHom_comp_eq p q r s w₀)))
    (ψ := Stacks.AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso p q r s w₀)
    (hψ := fun M => Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq (by heq_congr)
      (Stacks.AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso_hom_app_modulePullbackComp p q r s w₀ M) (by heq_congr))
    (σz := pullbackMapHomotopySquareIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W))
      (Y' := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T)) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p)
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s)
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
          (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W)) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q) ≪≫
        Stacks.AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso p q r s w₀ ≪≫
        (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
          (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s)).symm)) (hσ := rfl)
    (zHq := @Stacks.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q))
      (Stacks.RingedSpaceModuleAdjunction.modulePullback_additive q.toLRSHom.toShHom)
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback q) (ComplexShape.up ℤ))
    (zHp := @Stacks.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p))
      (Stacks.RingedSpaceModuleAdjunction.modulePullback_additive p.toLRSHom.toShHom)
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback p) (ComplexShape.up ℤ))
    (zHs := @Stacks.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s))
      (Stacks.RingedSpaceModuleAdjunction.modulePullback_additive s.toLRSHom.toShHom)
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback s) (ComplexShape.up ℤ))
    (zHr := @Stacks.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r))
      (Stacks.RingedSpaceModuleAdjunction.modulePullback_additive r.toLRSHom.toShHom)
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback r) (ComplexShape.up ℤ))
    (βpq := Stacks.DerivedPullback.Composition.pullbackOnHomotopyCompIso p.toLRSHom.toShHom
      q.toLRSHom.toShHom)
    (βrs := Stacks.DerivedPullback.Composition.pullbackOnHomotopyCompIso r.toLRSHom.toShHom
      s.toLRSHom.toShHom)
    (κH := Stacks.Homology.mapHomotopyCategoryIso
      (eqToIso (congrArg Stacks.RingedSpaceModuleAdjunction.modulePullback
        (Stacks.AlgebraicGeometry.Scheme.toShHom_comp_eq p q r s w₀)))
      (ComplexShape.up ℤ))
    (hzq := rfl) (hzp := rfl) (hzs := rfl) (hzr := rfl)
    (hβpq := rfl) (hβrs := rfl) (hκH := rfl) (K := K)
  exact Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq (by heq_congr) key (by heq_congr)


/-- **The cube for the model squares**: along a commutative square `p ≫ q = r ≫ s` of
schemes, the comparisons of models of the derived pullbacks carry the 2-cell
`zariskiSquareDerivedPullbackIso` to the composition isomorphisms of Stacks 0D5S. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.zariskiDerivedPullbackModelIso_cube
    (Y : DerivedCategory (SheafOfModules.{u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf (J := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T).J)
        (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T).O)))) :
    (Stacks.StacksDraft.DerivedModel.schemeModulesComparison W').functor.map
        ((Stacks.AlgebraicGeometry.Scheme.zariskiSquareDerivedPullbackIso p q r s w₀).hom.app Y) ≫
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso r).hom.app
        ((derivedPullback (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s)).obj Y) ≫
      (Stacks.Duality.derivedPullback r).map ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso s).hom.app Y) =
    (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso p).hom.app
        ((derivedPullback (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W)) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q)).obj Y) ≫
      (Stacks.Duality.derivedPullback p).map ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso q).hom.app Y) ≫
      (Stacks.Duality.derivedPullbackCompIso p q).hom.app
        ((Stacks.StacksDraft.DerivedModel.schemeModulesComparison T).functor.obj Y) ≫
      (eqToIso (congrArg Stacks.Duality.derivedPullback w₀)).hom.app
        ((Stacks.StacksDraft.DerivedModel.schemeModulesComparison T).functor.obj Y) ≫
      (Stacks.Duality.derivedPullbackCompIso r s).inv.app
        ((Stacks.StacksDraft.DerivedModel.schemeModulesComparison T).functor.obj Y) := by
  have hcube := Stacks.StacksDraft.DerivedModel.modelIso_cube
    (Pzq := Stacks.Cohomology.DerivedPushforward.pullbackMapHomotopy (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W))
      (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T)) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q))
    (Pzp := Stacks.Cohomology.DerivedPushforward.pullbackMapHomotopy (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
      (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W)) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p))
    (Pzs := Stacks.Cohomology.DerivedPushforward.pullbackMapHomotopy (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T'))
      (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T)) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s))
    (Pzr := Stacks.Cohomology.DerivedPushforward.pullbackMapHomotopy (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
      (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r))
    (sh₁ := Stacks.StacksDraft.DerivedModel.shrinkComparisonQhIso T.Modules)
    (sh₂ := Stacks.StacksDraft.DerivedModel.shrinkComparisonQhIso W.Modules)
    (sh₃ := Stacks.StacksDraft.DerivedModel.shrinkComparisonQhIso T'.Modules)
    (sh₄ := Stacks.StacksDraft.DerivedModel.shrinkComparisonQhIso W'.Modules)
    (cmpZq := derivedPullbackComparison (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W)) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q))
    (cmpZp := derivedPullbackComparison (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W))
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p))
    (cmpZs := derivedPullbackComparison (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s))
    (cmpZr := derivedPullbackComparison (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
      (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r))
    (cmpLSq := Stacks.Duality.derivedPullbackComparison q)
    (cmpLSp := Stacks.Duality.derivedPullbackComparison p)
    (cmpLSs := Stacks.Duality.derivedPullbackComparison s)
    (cmpLSr := Stacks.Duality.derivedPullbackComparison r)
    (cmpLSpq := Stacks.Duality.derivedPullbackComparison (p ≫ q))
    (cmpLSrs := Stacks.Duality.derivedPullbackComparison (r ≫ s))
    (zpq := @Stacks.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q))
      (Stacks.RingedSpaceModuleAdjunction.modulePullback_additive q.toLRSHom.toShHom)
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback q) (ComplexShape.up ℤ))
    (zpp := @Stacks.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p))
      (Stacks.RingedSpaceModuleAdjunction.modulePullback_additive p.toLRSHom.toShHom)
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback p) (ComplexShape.up ℤ))
    (zps := @Stacks.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s))
      (Stacks.RingedSpaceModuleAdjunction.modulePullback_additive s.toLRSHom.toShHom)
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback s) (ComplexShape.up ℤ))
    (zpr := @Stacks.Homology.mapHomotopyCategoryIso _ _ _ _ _ _ _ _
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r))
      (Stacks.RingedSpaceModuleAdjunction.modulePullback_additive r.toLRSHom.toShHom)
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIsoModulePullback r) (ComplexShape.up ℤ))
    (Mq := (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso q)) (Mp := (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso p))
    (Ms := (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso s)) (Mr := (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso r))
    (cpq := Stacks.Duality.derivedPullbackCompIso p q)
    (crs := Stacks.Duality.derivedPullbackCompIso r s)
    (βpq := Stacks.DerivedPullback.Composition.pullbackOnHomotopyCompIso p.toLRSHom.toShHom
      q.toLRSHom.toShHom)
    (βrs := Stacks.DerivedPullback.Composition.pullbackOnHomotopyCompIso r.toLRSHom.toShHom
      s.toLRSHom.toShHom)
    (Θ := Stacks.AlgebraicGeometry.Scheme.zariskiSquareDerivedPullbackIso p q r s w₀)
    (σz := pullbackMapHomotopySquareIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W))
      (Y' := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T)) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p)
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s)
      (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
          (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W)) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q) ≪≫
        Stacks.AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso p q r s w₀ ≪≫
        (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
          (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s)).symm))
    (κ := eqToIso (congrArg Stacks.Duality.derivedPullback w₀))
    (κH := Stacks.Homology.mapHomotopyCategoryIso
      (eqToIso (congrArg Stacks.RingedSpaceModuleAdjunction.modulePullback
        (Stacks.AlgebraicGeometry.Scheme.toShHom_comp_eq p q r s w₀)))
      (ComplexShape.up ℤ))
    (W := quasiIsoTarget (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T)))
    (hQ₁ := Stacks.AlgebraicGeometry.Scheme.Hom.isLocalization_zariskiQh T)
    (hQ'₁ := inferInstanceAs
      (Functor.IsLocalization _ (HomotopyCategory.quasiIso T.Modules (ComplexShape.up ℤ))))
    (hLS := Stacks.Duality.isLeftDerivedFunctor_derivedPullback (r ≫ s))
    (hMq := fun K => Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq (by heq_congr)
      ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso_hom_app_comparison q K)) (by heq_congr))
    (hMp := fun K => Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq (by heq_congr)
      ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso_hom_app_comparison p K)) (by heq_congr))
    (hMs := fun K => Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq (by heq_congr)
      ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso_hom_app_comparison s K)) (by heq_congr))
    (hMr := fun K => Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq (by heq_congr)
      ((Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso_hom_app_comparison r K)) (by heq_congr))
    (hcpq := fun K => Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq (by heq_congr)
      (Stacks.Duality.derivedPullbackCompIso_hom_app_comparison p q K) (by heq_congr))
    (hcrs := fun K => Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq (by heq_congr)
      (Stacks.Duality.derivedPullbackCompIso_hom_app_comparison r s K) (by heq_congr))
    (hΘ := fun K => Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq (by heq_congr)
      (derivedPullbackSquareIso_hom_app_comparison (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
        (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W)) (Y' := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r)
        (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s)
        (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
            (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W)) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
            (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q) ≪≫
          Stacks.AlgebraicGeometry.Scheme.zariskiSquarePullbackModulesIso p q r s w₀ ≪≫
          (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W'))
            (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Z := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
            (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r) (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s)).symm) K) (by heq_congr))
    (hκ := fun K => Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq (by heq_congr)
      (Stacks.AlgebraicGeometry.Scheme.derivedPullbackComparison_eqToIso_square p q r s w₀ K) (by heq_congr))
    (hH := fun K => Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq (by heq_congr)
      (Stacks.AlgebraicGeometry.Scheme.zariskiSquare_mapHomotopyCategory_comp p q r s w₀ K) (by heq_congr))
    (Y := Y)
  exact Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq (by heq_congr) hcube (by heq_congr)

/-- **The Zariski 2-cell through the inverses of the comparisons of models**: along a
commutative square `p ≫ q = r ≫ s` of schemes, the composition isomorphisms of Stacks 0D5S at
the locally small model correspond, through the model squares, to the Zariski 2-cell
`zariskiSquareDerivedPullbackIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.zariskiModelInverseSquare_cube (X : DerivedCategory T.Modules) :
    (Stacks.AlgebraicGeometry.Scheme.zariskiModelInverseSquare p).inv.app ((Stacks.Duality.derivedPullback q).obj X) ≫
      (derivedPullback (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W))
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p)).map ((Stacks.AlgebraicGeometry.Scheme.zariskiModelInverseSquare q).inv.app X) ≫
      (Stacks.AlgebraicGeometry.Scheme.zariskiSquareDerivedPullbackIso p q r s w₀).hom.app
        ((Stacks.StacksDraft.DerivedModel.schemeModulesComparison T).inverse.obj X) =
    (Stacks.StacksDraft.DerivedModel.schemeModulesComparison W').inverse.map
        ((Stacks.Duality.derivedPullbackCompIso p q).hom.app X ≫
          eqToHom (congrArg (fun t => (Stacks.Duality.derivedPullback t).obj X) w₀) ≫
          (Stacks.Duality.derivedPullbackCompIso r s).inv.app X) ≫
      (Stacks.AlgebraicGeometry.Scheme.zariskiModelInverseSquare r).inv.app ((Stacks.Duality.derivedPullback s).obj X) ≫
      (derivedPullback (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T'))
          (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r)).map ((Stacks.AlgebraicGeometry.Scheme.zariskiModelInverseSquare s).inv.app X) := by
  have h := Stacks.CategoryTheory.CatCommSq.hInv_cube (Stacks.StacksDraft.DerivedModel.schemeModulesComparison T)
    (Stacks.StacksDraft.DerivedModel.schemeModulesComparison W)
    (Stacks.StacksDraft.DerivedModel.schemeModulesComparison T')
    (Stacks.StacksDraft.DerivedModel.schemeModulesComparison W')
    (derivedPullback (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W)) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom q))
    (derivedPullback (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W))
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom p))
    (derivedPullback (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T))
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom s))
    (derivedPullback (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos W')) (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos T'))
      (Stacks.AlgebraicGeometry.Scheme.Hom.zariskiRingedToposHom r))
    (Stacks.Duality.derivedPullback q) (Stacks.Duality.derivedPullback p)
    (Stacks.Duality.derivedPullback s) (Stacks.Duality.derivedPullback r)
    ⟨(Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso q).symm⟩ ⟨(Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso p).symm⟩
    ⟨(Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso s).symm⟩ ⟨(Stacks.AlgebraicGeometry.Scheme.Hom.zariskiDerivedPullbackModelIso r).symm⟩
    (Stacks.AlgebraicGeometry.Scheme.zariskiSquareDerivedPullbackIso p q r s w₀).hom.app
    ((Stacks.Duality.derivedPullbackCompIso p q).hom ≫
      eqToHom (congrArg Stacks.Duality.derivedPullback w₀) ≫
      (Stacks.Duality.derivedPullbackCompIso r s).inv)
    (fun Y => by
      refine Eq.trans ?_ (whisker_eq _ (whisker_eq _
        (Stacks.AlgebraicGeometry.Scheme.derivedPullbackCompIso_square_app p q r s w₀ _).symm))
      refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ (whisker_eq _ (eq_whisker
        (eqToHom_app (congrArg Stacks.Duality.derivedPullback w₀) _) _))))
      exact Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq (by heq_congr)
        (Stacks.AlgebraicGeometry.Scheme.zariskiDerivedPullbackModelIso_cube p q r s w₀ Y) (by heq_congr)) X
  have h' := h.trans (eq_whisker (Functor.congr_map
    (Stacks.StacksDraft.DerivedModel.schemeModulesComparison W').inverse
    (Stacks.AlgebraicGeometry.Scheme.derivedPullbackCompIso_square_app p q r s w₀ X)) _)
  exact Stacks.AlgebraicGeometry.Scheme.eq_of_heq_of_eq_of_heq (by heq_congr) h' (by heq_congr)

end

end AlgebraicGeometry.Scheme
