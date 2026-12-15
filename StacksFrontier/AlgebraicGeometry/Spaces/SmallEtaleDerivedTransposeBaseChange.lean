module

public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedModulePushforwardSingle
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardPullbackTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineQuasicoherentDerivedBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedBaseChangeUnderived
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleModuleBaseChangeComparison

/-!
# The base change map at the structure sheaf along an affine morphism

Let
```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```
be a commutative square of algebraic spaces with `g` and `g'` affine.  The base change map of the
transposed square, `Lf^*Rg_*𝒪_{Y'} ⟶ Rg'_*L(f')^*𝒪_{Y'}`, is computed by the underived base
change map `f^*g_*𝒪_{Y'} ⟶ g'_*(f')^*𝒪_{Y'}`: the derived direct images along the affine
morphisms are computed by the underived ones on quasi-coherent modules placed in degree `0`, and
`L(f')^*𝒪_{Y'} = (f')^*𝒪_{Y'}` because `𝒪_{Y'}` is flat.  The one remaining derived pullback,
`Lf^*(g_*𝒪_{Y'})`, is computed by `f^*` exactly when `X` and `Y'` are Tor independent over `Y`,
which is the input of the proof of Stacks 08IR.

## Main results

* `AlgebraicGeometry.Space.isIso_transposeBaseChangeMap_structure_of_isIso`: the transposed
  base change map at `𝒪_{Y'}` is invertible as soon as `Lf^*(g_*𝒪_{Y'}) ⟶ f^*g_*𝒪_{Y'}` and the
  underived base change map at `𝒪_{Y'}` are.

## References

* [Stacks Project, Tag 08IR](https://stacks.math.columbia.edu/tag/08IR)
-/

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.additive_smallEtaleRingedToposHom_pushforwardModules
attribute [local instance] Stacks.AlgebraicGeometry.Space.modulePushforward_additive
attribute [local instance] Stacks.AlgebraicGeometry.Space.pullbackModules_smallEtale_additive
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open Stacks.Cohomology.DerivedPushforward (derivedPushforward pushforwardOnHomotopy
  sourceQuasiIso)

namespace Stacks.CategoryTheory.BaseChange

variable {A B A' B' : Type*} [Category A] [Category B] [Category A'] [Category B']
  {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'} {Rf' : B' ⥤ A'}
  {Lg : A ⥤ A'} {Lg' : B ⥤ B'} {Lc Lc' : A ⥤ B'}

/-- The base change map only depends on the comparison `eg.hom ≫ ef.inv`: an isomorphism
composed onto the identification of one composite may be moved onto the other. -/
theorem map_trans_left (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc)
    (ef : Lf ⋙ Lg' ≅ Lc') (τ : Lc ≅ Lc') (K : B) :
    map adjf adjf' (eg ≪≫ τ) ef K = map adjf adjf' eg (ef ≪≫ τ.symm) K := by
  simp only [map, twoSquare, pullbackComparison, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv,
    Category.assoc]

/-- A transport of the identification of one composite along an equality in a family of functors
may be moved, reversed, onto the identification of the other composite. -/
theorem isIso_map_eqToIso_left {T : Sort*} (Λ : T → (A ⥤ B')) {t₁ t₂ : T} (h : t₁ = t₂)
    (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Λ t₂) (ef : Lf ⋙ Lg' ≅ Λ t₁) (K : B)
    (hK : IsIso (map adjf adjf' eg (ef ≪≫ eqToIso (congrArg Λ h)) K)) :
    IsIso (map adjf adjf' (eg ≪≫ eqToIso (congrArg Λ h.symm)) ef K) := by
  subst h
  simpa using hK

end Stacks.CategoryTheory.BaseChange

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y X' Y' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)

/-- The second factor of a fourfold composite is invertible when the composite and the three
other factors are. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_of_isIso_comp₄ {C : Type*} [Category C] {P Q R T V : C} (a : P ⟶ Q)
    (b : Q ⟶ R) (c : R ⟶ T) (d : T ⟶ V) (ha : IsIso a) (hc : IsIso c) (hd : IsIso d)
    (h : IsIso (a ≫ b ≫ c ≫ d)) : IsIso b := by
  have h₁ : IsIso (b ≫ c ≫ d) := IsIso.of_isIso_comp_left a _
  have h₂ : IsIso ((b ≫ c) ≫ d) := by rw [Category.assoc]; exact h₁
  have h₃ : IsIso (b ≫ c) := IsIso.of_isIso_comp_right (b ≫ c) d
  exact IsIso.of_isIso_comp_right b c

/-- A component of a natural transformation is invertible when its composite with `eqToHom` of
an equality of functors is. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_app_of_isIso_eqToHom_comp_app {C D : Type*} [Category C] [Category D]
    {F F' G : C ⥤ D} (h : F = F') (α : F' ⟶ G) (X : C) (hh : IsIso ((eqToHom h ≫ α).app X)) :
    IsIso (α.app X) := by
  subst h
  simpa using hh

/-- The unit of a right derived functor of the direct image at `M[0]` is invertible as soon as
the canonical map `(g_*M)[0] ⟶ RF(M[0])` built from it is. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_app_single_of_isIso_modulePushforwardSingleToRightDerived
    (RF : DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y'.obj Y'.property) ⥤
      DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property))
    (α : (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF) (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y'.obj Y'.property)
    (h : IsIso ((Stacks.AlgebraicGeometry.Space.modulePushforwardSingleToRightDerived B S hS g RF α).app M)) :
    IsIso (α.app ((HomotopyCategory.singleFunctor _ 0).obj M)) := by
  rw [Stacks.AlgebraicGeometry.Space.modulePushforwardSingleToRightDerived] at h
  exact Stacks.AlgebraicGeometry.Space.isIso_of_isIso_comp₄ _ _ _ _ inferInstance inferInstance inferInstance h

/-- The unit `(g_*M)[0] ⟶ Rg_*(M[0])` of the derived direct image is invertible for an affine
morphism `g` and a quasi-coherent module `M`, read on the homotopy category. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_derivedModulePushforwardUnit_app_single_of_isAffineHom
    (hg : Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS g.hom) (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y'.obj Y'.property)
    (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M)) :
    IsIso ((Stacks.AlgebraicGeometry.Space.derivedModulePushforwardUnit B S hS g).app
      ((HomotopyCategory.singleFunctor _ 0).obj M)) :=
  Stacks.AlgebraicGeometry.Space.isIso_app_single_of_isIso_modulePushforwardSingleToRightDerived B S hS g _
    (Stacks.AlgebraicGeometry.Space.derivedModulePushforwardUnit B S hS g) M
    (Stacks.AlgebraicGeometry.Space.isIso_modulePushforwardSingleToDerived_app_of_isAffineHom B S hS g hg M hM)

/-- The structure sheaf of `Y'` placed in degree `0` of the homotopy category. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.structureHomotopy (Y' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    HomotopyCategory (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS Y'))
      (ComplexShape.up ℤ) :=
  (HomotopyCategory.singleFunctor _ 0).obj
    (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS Y'))

/-- The degree-`0` complex of a flat module is K-flat for the derived pullback. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smallEtaleModuleKFlat_structureHomotopy (Y' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    Stacks.AlgebraicGeometry.Space.smallEtaleModuleKFlat B S hS Y' (Stacks.AlgebraicGeometry.Space.structureHomotopy B S hS Y') := by
  refine @Stacks.AlgebraicGeometry.Space.smallEtaleModuleKFlat_of_isStrictlyLE B S hS Y'
    ((CochainComplex.singleFunctor _ 0).obj
      (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS Y'))) 0 inferInstance
    (fun i => ?_)
  by_cases h : i = 0
  · subst h
    exact Stacks.SheafOfModules.FlatRetract.isFlat_of_iso _
      (HomologicalComplex.singleObjXSelf _ _ _).symm
      (Stacks.SheafOfModules.DerivedTensorProduct.isFlat_unit
        (Y := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y'.obj Y'.property))
  · exact Stacks.AlgebraicGeometry.Space.isFlat_of_isZero B S hS (HomologicalComplex.isZero_single_obj_X _ _ _ _ h)

/-- The unit of `AlgebraicGeometry.Space.derivedModulePushforward` is the unit of the total right
derived direct image, read through the identification of the two spellings of the direct image. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.derivedModulePushforwardUnit_eq_totalRightDerivedUnit :
    Stacks.AlgebraicGeometry.Space.derivedModulePushforwardUnit B S hS g =
      eqToHom (Stacks.AlgebraicGeometry.Space.mapHomotopyCategory_modulePushforward_comp_Qh_eq B S hS g) ≫
    (pushforwardOnHomotopy (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y')
      (Y := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y)
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)).totalRightDerivedUnit
        DerivedCategory.Qh (sourceQuasiIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y')) := rfl

/-- The unit of the total right derived direct image along an affine morphism is invertible at
the degree-`0` complex of a quasi-coherent module. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_totalRightDerivedUnit_app_single (hg : Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS g.hom)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y'.obj Y'.property) (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M)) :
    IsIso (((pushforwardOnHomotopy (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y')
      (Y := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y)
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)).totalRightDerivedUnit
        DerivedCategory.Qh (sourceQuasiIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y'))).app
          ((HomotopyCategory.singleFunctor (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y'.obj Y'.property) 0).obj
              M)) := by
  have h := Stacks.AlgebraicGeometry.Space.isIso_derivedModulePushforwardUnit_app_single_of_isAffineHom B S hS g hg M hM
  rw [Stacks.AlgebraicGeometry.Space.derivedModulePushforwardUnit_eq_totalRightDerivedUnit] at h
  have h' := Stacks.AlgebraicGeometry.Space.isIso_app_of_isIso_eqToHom_comp_app _ _ _ h
  exact @Stacks.AlgebraicGeometry.Space.isIso_app_of_iso_of_isIso_app _ _ _ _ _ _ _ _ _ (Iso.refl _) h'

/-- For an affine morphism `g : Y' ⟶ Y`, the unit `g_*𝒪_{Y'} ⟶ Rg_*𝒪_{Y'}` of the total right
derived direct image is invertible at `𝒪_{Y'}[0]`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_totalRightDerivedUnit_app_structureHomotopy (hg : Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS g.hom) :
    IsIso (((pushforwardOnHomotopy (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y')
      (Y := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y)
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)).totalRightDerivedUnit
        DerivedCategory.Qh (sourceQuasiIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y'))).app
          (Stacks.AlgebraicGeometry.Space.structureHomotopy B S hS Y')) := by
  exact Stacks.AlgebraicGeometry.Space.isIso_totalRightDerivedUnit_app_single B S hS g hg _
    (Stacks.Root.SheafOfModules.isQuasicoherentOnSite_unit _)

/-- The base change map of the transposed square at `𝒪_{Y'}[0]`, read on the homotopy category,
through the underived one.  For
a commutative square `g' ≫ f = f' ≫ g` with `g` and `g'` affine, the base change map
`Lf^*Rg_*𝒪_{Y'} ⟶ Rg'_*L(f')^*𝒪_{Y'}` is invertible as soon as the comparison
`Lf^*(g_*𝒪_{Y'}) ⟶ f^*(g_*𝒪_{Y'})` (`h₃`) and the underived base change map
`f^*g_*𝒪_{Y'} ⟶ g'_*(f')^*𝒪_{Y'}` (`h₄`) are. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_transposeBaseChangeMap_structureHomotopy_of_isIso (w : g' ≫ f = f' ≫ g)
    (hg : Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS g.hom) (hg' : Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS g'.hom)
    (h₃ : IsIso ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackComparison B S hS f).app
      ((Stacks.AlgebraicGeometry.Space.smallEtalePushforwardMapHomotopy B S hS g).obj (Stacks.AlgebraicGeometry.Space.structureHomotopy B S hS Y'))))
    (h₄ : IsIso (Stacks.AlgebraicGeometry.Space.smallEtaleUnderivedBaseChangeMap B S hS g f g' f' w.symm
      (Stacks.AlgebraicGeometry.Space.structureHomotopy B S hS Y'))) :
    IsIso (Stacks.CategoryTheory.BaseChange.map (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS g)
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS g')
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS g' f)
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS f' g ≪≫
        eqToIso (congrArg (fun f ↦ Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS f) w.symm))
      (DerivedCategory.Qh.obj (Stacks.AlgebraicGeometry.Space.structureHomotopy B S hS Y'))) := by
  let uf := (pushforwardOnHomotopy (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y')
    (Y := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)).totalRightDerivedUnit
      DerivedCategory.Qh (sourceQuasiIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y'))
  let uf' := (pushforwardOnHomotopy (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X')
    (Y := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g')).totalRightDerivedUnit
      DerivedCategory.Qh (sourceQuasiIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X'))
  let O' : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y'.obj Y'.property :=
    SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS Y')
  have hO' : (Stacks.SheafOfModules.IsQuasicoherentOnSite O') := Stacks.Root.SheafOfModules.isQuasicoherentOnSite_unit _
  have h₁ : IsIso (uf.app (Stacks.AlgebraicGeometry.Space.structureHomotopy B S hS Y')) :=
    Stacks.AlgebraicGeometry.Space.isIso_totalRightDerivedUnit_app_structureHomotopy B S hS g hg
  have h₂ := Stacks.AlgebraicGeometry.Space.isIso_smallEtaleDerivedModulePullbackComparison_app B S hS f'
    (Stacks.AlgebraicGeometry.Space.structureHomotopy B S hS Y') (Stacks.AlgebraicGeometry.Space.smallEtaleModuleKFlat_structureHomotopy B S hS Y')
  let F' := Stacks.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
    (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X')
    (Y := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y') (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f').toModulesHom
  let P : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X'.obj X'.property := F'.obj O'
  have hP : (Stacks.SheafOfModules.IsQuasicoherentOnSite P) :=
    Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((Stacks.AlgebraicGeometry.Space.pullbackModulesIsoModulePullback B S hS f').app O').symm
      (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS f' O' hO')
  have h₅ : IsIso (uf'.app ((Stacks.AlgebraicGeometry.Space.smallEtalePullbackMapHomotopy B S hS f').obj
      (Stacks.AlgebraicGeometry.Space.structureHomotopy B S hS Y'))) := by
    have h' := Stacks.AlgebraicGeometry.Space.isIso_totalRightDerivedUnit_app_single B S hS g' hg' P hP
    let e : (Stacks.AlgebraicGeometry.Space.smallEtalePullbackMapHomotopy B S hS f').obj (Stacks.AlgebraicGeometry.Space.structureHomotopy B S hS Y') ≅
        (HomotopyCategory.singleFunctor (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X'.obj X'.property) 0).obj P :=
      (HomotopyCategory.quotient _ _).mapIso
        ((HomologicalComplex.singleMapHomologicalComplex F' (ComplexShape.up ℤ) 0).app O')
    exact @Stacks.AlgebraicGeometry.Space.isIso_app_of_iso_of_isIso_app _ _ _ _ _ _ uf' _ _ e h'
  have h₄' := h₄
  unfold Stacks.AlgebraicGeometry.Space.smallEtaleUnderivedBaseChangeMap at h₄'
  rw [Stacks.AlgebraicGeometry.Space.smallEtaleUnderivedPullbackSquareIso_eq, Stacks.AlgebraicGeometry.Space.smallEtaleUnderivedPullbackCongr] at h₄'
  have key := Stacks.CategoryTheory.BaseChange.isIso_map_of_isIso_twoSquare_eq
    (Stacks.AlgebraicGeometry.Space.smallEtaleMapHomotopyAdjunction B S hS g) (Stacks.AlgebraicGeometry.Space.smallEtaleMapHomotopyAdjunction B S hS g')
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS g) (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS g')
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackComparison B S hS g)
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackComparison B S hS g')
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackComparison B S hS f)
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackComparison B S hS f') uf uf'
    (fun f ↦ Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS f) (Stacks.AlgebraicGeometry.Space.smallEtalePullbackMapHomotopy B S hS)
    (fun f ↦ Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackComparison B S hS f) w.symm
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS g' f)
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (Stacks.AlgebraicGeometry.Space.smallEtaleUnderivedPullbackCompIso B S hS g' f)
    (Stacks.AlgebraicGeometry.Space.smallEtaleUnderivedPullbackCompIso B S hS f' g)
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction_counit_fac B S hS g)
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction_counit_fac B S hS g')
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_hom_app_comparison B S hS g' f)
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_hom_app_comparison B S hS f' g)
    (Stacks.AlgebraicGeometry.Space.structureHomotopy B S hS Y') h₁ h₂ h₃ h₄' h₅
  exact key

/-- **The base change map of the transposed square at `𝒪_{Y'}` through the underived one.**  For
a commutative square `g' ≫ f = f' ≫ g` with `g` and `g'` affine, the base change map
`Lf^*Rg_*𝒪_{Y'} ⟶ Rg'_*L(f')^*𝒪_{Y'}` is invertible as soon as the comparison
`Lf^*(g_*𝒪_{Y'}) ⟶ f^*(g_*𝒪_{Y'})` (`h₃`) and the underived base change map
`f^*g_*𝒪_{Y'} ⟶ g'_*(f')^*𝒪_{Y'}` (`h₄`) are. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_transposeBaseChangeMap_structure_of_isIso (w : g' ≫ f = f' ≫ g)
    (hg : Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS g.hom) (hg' : Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS g'.hom)
    (h₃ : IsIso ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackComparison B S hS f).app
      ((Stacks.AlgebraicGeometry.Space.smallEtalePushforwardMapHomotopy B S hS g).obj (Stacks.AlgebraicGeometry.Space.structureHomotopy B S hS Y'))))
    (h₄ : IsIso (Stacks.AlgebraicGeometry.Space.smallEtaleUnderivedBaseChangeMap B S hS g f g' f' w.symm
      (Stacks.AlgebraicGeometry.Space.structureHomotopy B S hS Y'))) :
    IsIso (Stacks.CategoryTheory.BaseChange.map (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS g)
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS g')
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' w)
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS f' g) (Stacks.AlgebraicGeometry.Space.structureDerived Y')) := by
  have key := Stacks.CategoryTheory.BaseChange.isIso_map_eqToIso_left
    (fun f ↦ Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS f) w.symm _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.isIso_transposeBaseChangeMap_structureHomotopy_of_isIso B S hS f g f' g' w hg hg' h₃ h₄)
  have e : Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' w =
      Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS g' f ≪≫
        eqToIso (congrArg (fun f ↦ Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS f) w.symm.symm) := rfl
  rw [e]
  exact (@Stacks.CategoryTheory.BaseChange.isIso_map_iff_of_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ ((DerivedCategory.singleFunctorIsoCompQh _ 0).app
      (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS Y'))).symm).1 key

/-- The underived base change map of a commutative square at `𝒪_{Y'}[0]` is invertible as soon
as the base change map of modules of Stacks 03LU is invertible at `𝒪_{Y'}`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_smallEtaleUnderivedBaseChangeMap_structureHomotopy (w : g' ≫ f = f' ≫ g)
    (h : IsIso ((Stacks.AlgebraicGeometry.Space.moduleBaseChangeMap f g f' g' w).app
      (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS X)))) :
    IsIso (Stacks.AlgebraicGeometry.Space.smallEtaleUnderivedBaseChangeMap B S hS f g f' g' w (Stacks.AlgebraicGeometry.Space.structureHomotopy B S hS X)) := by
  have := Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHomComp B S hS f' g)
  have := Stacks.AlgebraicGeometry.RingedToposHom.pullbackModules_additive (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHomComp B S hS g' f)
  have hK := Stacks.CategoryTheory.BaseChange.isIso_map_mapHomotopyCategory_quotient_obj
    (fun k : X' ⟶ Y => Stacks.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X') (Y := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y)
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS k).toModulesHom) w
    (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X)
      (Y := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y) (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f))
    (Stacks.AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS X')
      (Y := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS Y') (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f'))
    (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f')
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g)).symm (Stacks.AlgebraicGeometry.Space.pullbackModulesCompTransport B S hS f' g)
    (Stacks.AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS g')
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom B S hS f)).symm (Stacks.AlgebraicGeometry.Space.pullbackModulesCompTransport B S hS g' f)
    ((CochainComplex.singleFunctor _ 0).obj
      (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS X))) (fun n => by
        by_cases hn : n = 0
        · subst hn
          have h' := Stacks.AlgebraicGeometry.Space.isIso_smallEtaleModuleBaseChangeMap_of_isIso_moduleBaseChangeMap_app
            B S hS f g f' g' w _ h
          exact (@Stacks.CategoryTheory.BaseChange.isIso_map_iff_of_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ (HomologicalComplex.singleObjXSelf _ _ _).symm).1 h'
        · exact Stacks.CategoryTheory.BaseChange.isIso_map_of_isZero _ _ _ _
            (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn))
  exact (@Stacks.CategoryTheory.BaseChange.isIso_map_iff_of_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ ((HomotopyCategory.singleFunctorPostcompQuotientIso _ 0).app _).symm).1 hK

end AlgebraicGeometry.Space

end
