module

public import StacksFrontier.AlgebraicGeometry.Descent.AffineHomFpqcLocal
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.InterfaceUnitNaturality
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardPullbackTensorIso
public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPushforwardReflectsIso
public import StacksFrontier.AlgebraicGeometry.Spaces.ModuleBaseChangeAffineSpaceChart
public import StacksFrontier.AlgebraicGeometry.Spaces.QcqsOverAffine
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedBaseChangeCompLocal
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackComparisonTorIndependent
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTransposeBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleProjectionFormulaSnd
public import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependenceEtaleLocal
public import StacksFrontier.CategoryTheory.Adjunction.KunnethBaseChange

/-!
# Tor independent base change for algebraic spaces

Let
```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```
be a cartesian square of algebraic spaces with `f` quasi-compact and quasi-separated.  Stacks
08IR asserts that the base change map `Lg^*Rf_*E ⟶ Rf'_*L(g')^*E` is an isomorphism for
`E ∈ D_QCoh(𝒪_X)` when `X` and `Y'` are Tor independent over `Y`.

This file carries the step of the source's proof that runs over an affine `Y'`: through the two
factorizations of the Künneth map
`Rf_*E ⊗^L Rg_*𝒪_{Y'} ⟶ R(f ∘ g')_*(L(g')^*E ⊗^L L(f')^*𝒪_{Y'})`, the four projection formulas
of Stacks 08IN reduce the invertibility of `Rg_*` of the base change map at `E` to that of the
base change map of the transposed square at `𝒪_{Y'}`, and `Rg_*` reflects isomorphisms of
`D_QCoh(𝒪_{Y'})`.

It also carries the two reductions of the source's proof: to affine `Y` and `Y'`, through the
étale locality of the composite of Stacks 0DKH on both bases, and, over affine bases, to the
comparison `Lf^* ⟶ f^*` at `g_*𝒪_{Y'}`, through the five-isomorphism argument and affine base
change of modules for the transposed square at `𝒪_{Y'}`.

## Main results

* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`: **Stacks
  08IR**.
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isIso_transpose`
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isAffineSpace_of_isIso`
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeComp_of_isIso_chartBaseChangeMap`

## References

* [Stacks Project, Tag 08IR](https://stacks.math.columbia.edu/tag/08IR)
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Prod
open Stacks.Cohomology.DerivedPushforward (derivedPushforward)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y X' Y' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)

/-- The base change `f'` of a quasi-compact quasi-separated morphism `f` is again so. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.isQuasiCompact_and_isQuasiSeparated_of_isPullback (sq : IsPullback g' f' f g)
    (hfqc : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B S hS f.hom) (hfqs : Stacks.AlgebraicGeometry.Space.IsQuasiSeparated B S hS f.hom) :
    Stacks.AlgebraicGeometry.Space.IsQuasiCompact B S hS f'.hom ∧ Stacks.AlgebraicGeometry.Space.IsQuasiSeparated B S hS f'.hom :=
  have sqh := Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_hom B S hS sq
  ⟨Stacks.AlgebraicGeometry.Space.isQuasiCompact_of_isPullback B S hS sqh hfqc, Stacks.AlgebraicGeometry.Space.isQuasiSeparated_of_isPullback B S hS sqh hfqs⟩

/-- **Base change over an affine `Y'` from base change of the structure sheaf of `Y'`.**  For a
cartesian square with `f` and `g` quasi-compact and quasi-separated and `Y'` affine, the base
change map `Lg^*Rf_*E ⟶ Rf'_*L(g')^*E` is invertible at every `E ∈ D_QCoh(𝒪_X)` as soon as the
base change map `Lf^*Rg_*𝒪_{Y'} ⟶ Rg'_*L(f')^*𝒪_{Y'}` of the transposed square is. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isIso_transpose (sq : IsPullback g' f' f g)
    (hfqc : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B S hS f.hom) (hfqs : Stacks.AlgebraicGeometry.Space.IsQuasiSeparated B S hS f.hom)
    (hgqc : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B S hS g.hom) (hgqs : Stacks.AlgebraicGeometry.Space.IsQuasiSeparated B S hS g.hom)
    (hY' : Stacks.AlgebraicGeometry.Space.IsAffineSpace B S hS Y'.obj)
    (hT : IsIso (Stacks.CategoryTheory.BaseChange.map (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS g)
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS g')
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w)
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS f' g) (Stacks.AlgebraicGeometry.Space.structureDerived Y')))
    (E : DerivedCategory (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS X)))
    (hE : Stacks.AlgebraicGeometry.Space.QcohDerived B S hS X E) :
    IsIso (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E) := by
  obtain ⟨hf'qc, hf'qs⟩ := Stacks.AlgebraicGeometry.Space.isQuasiCompact_and_isQuasiSeparated_of_isPullback B S hS f g f' g' sq
    hfqc hfqs
  obtain ⟨hg'qc, hg'qs⟩ := Stacks.AlgebraicGeometry.Space.isQuasiCompact_and_isQuasiSeparated_of_isPullback B S hS g f g' f'
    sq.flip hgqc hgqs
  let O' := Stacks.AlgebraicGeometry.Space.structureDerived Y'
  have hO' : Stacks.AlgebraicGeometry.Space.QcohDerived B S hS Y' O' :=
    Stacks.AlgebraicGeometry.Space.qcohDerived_singleFunctor_structureModule (X := Y'.obj) (hX := Y'.property)
  let Rf := Stacks.AlgebraicGeometry.Space.derivedModulePushforward B S hS f
  let Rg := Stacks.AlgebraicGeometry.Space.derivedModulePushforward B S hS g
  let Lg := Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS g
  let Lg' := Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS g'
  let Lf' := Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS f'
  have hRf : Stacks.AlgebraicGeometry.Space.QcohDerived B S hS Y (Rf.obj E) :=
    Stacks.AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs E hE
  have hRg : Stacks.AlgebraicGeometry.Space.QcohDerived B S hS Y (Rg.obj O') :=
    Stacks.AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS g hgqc hgqs O' hO'
  have hLg' : Stacks.AlgebraicGeometry.Space.QcohDerived B S hS X' (Lg'.obj E) :=
    Stacks.AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ g' E hE
  have hLf' : Stacks.AlgebraicGeometry.Space.QcohDerived B S hS X' (Lf'.obj O') :=
    Stacks.AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ f' O' hO'
  have key := Stacks.CategoryTheory.KunnethBaseChange.isIso_map_tensor_baseChange_of_isIso
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS f) (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS g)
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS f') (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS g')
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w)
    (Functor.uncurry.obj (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensor B S hS Y))
    (Functor.uncurry.obj (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensor B S hS Y'))
    (Functor.uncurry.obj (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensor B S hS X))
    (Functor.uncurry.obj (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensor B S hS X'))
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso f).hom (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso f').hom
    (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso g).hom (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso g').hom E O'
    (Stacks.AlgebraicGeometry.Space.tensorComparisonCompatible_smallEtaleDerivedPullbackTensorIso f g f' g' sq.w _ _)
    (Stacks.AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap B S hS f hfqc hfqs E hE _ hRg) hT
    (Stacks.AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMapSnd B S hS g' hg'qc hg'qs E hE _ hLf')
    (Stacks.AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMapSnd B S hS g hgqc hgqs _ hRf O' hO')
    (Stacks.AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap B S hS f' hf'qc hf'qs _ hLg' O' hO')
  have hsrc : Stacks.AlgebraicGeometry.Space.QcohDerived B S hS Y'
      (((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensor B S hS Y').obj (Lg.obj (Rf.obj E))).obj O') :=
    Stacks.AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor Y' _ _
      (Stacks.AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ g _ hRf) hO'
  have htgt : Stacks.AlgebraicGeometry.Space.QcohDerived B S hS Y'
      (((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensor B S hS Y').obj
        ((Stacks.AlgebraicGeometry.Space.derivedModulePushforward B S hS f').obj (Lg'.obj E))).obj O') :=
    Stacks.AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor Y' _ _
      (Stacks.AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS f' hf'qc hf'qs _ hLg') hO'
  have h₁ := Stacks.AlgebraicGeometry.Space.isIso_of_isIso_derivedModulePushforward_map g hY' hsrc htgt _ key
  have h₂ : IsIso (((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensor B S hS Y').flip.obj O').map
      (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E)) := by
    have e : (Functor.uncurry.obj (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensor B S hS Y')).map
        (Stacks.CategoryTheory.BaseChange.map (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS f)
          (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction B S hS f')
          (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS f' g)
          (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w) E ×ₘ 𝟙 O') =
        ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensor B S hS Y').flip.obj O').map
          (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E) := by
      simp [Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleBaseChangeMap]
    rw [← e]
    exact h₁
  exact (NatIso.isIso_map_iff (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedTensorProduct B S hS Y').unitComplexNatIso _).1 h₂

section Main

variable {X Y X' Y' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X}

/-- The composite of Stacks 0DKH attached to an isomorphism `φ` is invertible as soon as the base
change map is. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeComp_of_isIso (w : g' ≫ f = f' ≫ g) (K : _) (K' : _)
    (φ : (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS g').obj K ⟶ K') [IsIso φ]
    (hBC : IsIso (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w K)) :
    IsIso (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedBaseChangeComp B S hS f g f' g' w K K' φ) :=
  IsIso.comp_isIso

/-- **Base change over affine bases, from a statement on `X`.**  For a cartesian square with
`f` quasi-compact and quasi-separated and `Y`, `Y'` affine, the base change map is invertible at
every `E ∈ D_QCoh(𝒪_X)` as soon as the comparison `Lf^*(g_*𝒪_{Y'}) ⟶ f^*(g_*𝒪_{Y'})` is: the
base change map `f^*g_*𝒪_{Y'} ⟶ g'_*(f')^*𝒪_{Y'}` of modules of the transposed square is
invertible by affine base change. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isAffineSpace_of_isIso
    (sq : IsPullback g' f' f g)
    (hfqc : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B S hS f.hom) (hfqs : Stacks.AlgebraicGeometry.Space.IsQuasiSeparated B S hS f.hom)
    (hY : Stacks.AlgebraicGeometry.Space.IsAffineSpace B S hS Y.obj) (hY' : Stacks.AlgebraicGeometry.Space.IsAffineSpace B S hS Y'.obj)
    (h₃ : IsIso ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackComparison B S hS f).app
      ((Stacks.AlgebraicGeometry.Space.smallEtalePushforwardMapHomotopy B S hS g).obj (Stacks.AlgebraicGeometry.Space.structureHomotopy B S hS Y'))))
    (E : DerivedCategory (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS X)))
    (hE : Stacks.AlgebraicGeometry.Space.QcohDerived B S hS X E) :
    IsIso (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E) := by
  have hg : Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS g.hom := Stacks.AlgebraicGeometry.Space.isAffineHom_of_isAffineSpace B S hS g.hom hY' hY
  have hg' : Stacks.AlgebraicGeometry.Space.IsAffineHom B S hS g'.hom :=
    Stacks.AlgebraicGeometry.Space.isAffineHom_of_isPullback (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_hom B S hS sq).flip hg
  have h₅ : IsIso ((Stacks.AlgebraicGeometry.Space.moduleBaseChangeMap g f g' f' sq.w.symm).app
      (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS Y'))) :=
    Stacks.AlgebraicGeometry.Space.isIso_moduleBaseChangeMap_app_of_isAffineSpace f g f' g' sq hY hY' _
      (Stacks.Root.SheafOfModules.isQuasicoherentOnSite_unit _)
  exact Stacks.AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isIso_transpose B S hS f g f' g' sq hfqc hfqs
    (Stacks.AlgebraicGeometry.Space.isQuasiCompact_of_isAffineHom_hom g hg) (Stacks.AlgebraicGeometry.Space.isQuasiSeparated_of_isAffineHom_hom g hg)
    hY' (Stacks.AlgebraicGeometry.Space.isIso_transposeBaseChangeMap_structure_of_isIso B S hS f g f' g' sq.w hg hg' h₃
      (Stacks.AlgebraicGeometry.Space.isIso_smallEtaleUnderivedBaseChangeMap_structureHomotopy B S hS g f g' f' sq.w.symm h₅))
    E hE

/-- **Stacks 08IR over affine bases.**  For a cartesian square with `f` quasi-compact and
quasi-separated, `Y` and `Y'` affine and `X`, `Y'` Tor independent over `Y`, the base change map
`Lg^*Rf_*E ⟶ Rf'_*L(g')^*E` is invertible at every `E ∈ D_QCoh(𝒪_X)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent_of_isAffineSpace
    (sq : IsPullback g' f' f g)
    (hfqc : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B S hS f.hom) (hfqs : Stacks.AlgebraicGeometry.Space.IsQuasiSeparated B S hS f.hom)
    (hY : Stacks.AlgebraicGeometry.Space.IsAffineSpace B S hS Y.obj) (hY' : Stacks.AlgebraicGeometry.Space.IsAffineSpace B S hS Y'.obj)
    (hTor : Stacks.AlgebraicGeometry.Space.TorIndependent X.property Y'.property Y.property f.hom g.hom)
    (E : DerivedCategory (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS X)))
    (hE : Stacks.AlgebraicGeometry.Space.QcohDerived B S hS X E) :
    IsIso (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E) :=
  Stacks.AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isAffineSpace_of_isIso B S hS sq hfqc hfqs hY hY'
    (Stacks.AlgebraicGeometry.Space.isIso_smallEtaleDerivedModulePullbackComparison_app_pushforwardStructure B S hS f g hY hY'
      hTor) E hE

/-- **Reduction of the base change map to squares of affine charts.**  For a cartesian square
and an isomorphism `φ : L(g')^*K ⟶ K'`, the composite of Stacks 0DKH is invertible as soon as the
base change map of every square of affine étale charts is invertible at the restriction of `K`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeComp_of_isIso_chartBaseChangeMap
    (sq : IsPullback g' f' f g) (K : _) (K' : _)
    (φ : (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS g').obj K ⟶ K') [IsIso φ]
    (h : ∀ (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y'.obj) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
        (q : W.obj.left ⟶ V.obj.left)
      (hq : yoneda.map q ≫ V.obj.hom = W.obj.hom ≫ g.hom),
      IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W.obj.left) →
      IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V.obj.left) →
      IsIso (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleBaseChangeMap B S hS (Stacks.AlgebraicGeometry.Space.chartBaseChangeProjection B S hS f V)
        (Stacks.AlgebraicGeometry.Space.chartSpaceMapOver B S hS q) (Stacks.AlgebraicGeometry.Space.chartBaseChangeProjection B S hS f' W)
        (Stacks.AlgebraicGeometry.Space.chartBaseChangeSquareMap B S hS f g f' g' sq.w W V q hq)
        (Stacks.AlgebraicGeometry.Space.isPullback_chartBaseChangeSquareMap B S hS f g f' g' sq W V q hq).w
        ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS (Stacks.AlgebraicGeometry.Space.chartBaseChangeInclusion B S hS f V)).obj K))) :
    IsIso (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedBaseChangeComp B S hS f g f' g' sq.w K K' φ) :=
  Stacks.AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeComp_of_affineCharts B S hS f g f' g' sq K K' φ
    fun W V q hq hW hV => by
      have h1 : IsIso ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS
            (Stacks.AlgebraicGeometry.Space.chartBaseChangeSquareMap B S hS f g f' g' sq.w W V q hq)
            (Stacks.AlgebraicGeometry.Space.chartBaseChangeInclusion B S hS f V)).hom.app K) := inferInstance
      have h2 : IsIso ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCongr B S hS
            (Stacks.AlgebraicGeometry.Space.chartBaseChangeSquareMap_inclusion B S hS f g f' g' sq.w W V q hq)).hom.app K) :=
        inferInstance
      have h3 : IsIso ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso B S hS
            (Stacks.AlgebraicGeometry.Space.chartBaseChangeInclusion B S hS f' W) g').inv.app K) := inferInstance
      have h4 : IsIso ((Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModulePullback B S hS
        (Stacks.AlgebraicGeometry.Space.chartBaseChangeInclusion B S hS f' W)).map φ) := inferInstance
      have := IsIso.comp_isIso' h1 (IsIso.comp_isIso' h2 (IsIso.comp_isIso' h3 h4))
      exact Stacks.AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeComp_of_isIso B S hS _ _ _ _ (h W V q hq hW hV)

end Main

/-- **Stacks 08IR.**  Let `g : Y' ⟶ Y` be a morphism of algebraic spaces and `f : X ⟶ Y` a
quasi-compact and quasi-separated one, with base change `f' : X' ⟶ Y'`, `g' : X' ⟶ X`.  If `X`
and `Y'` are Tor independent over `Y`, then the base change map
`Lg^*Rf_*E ⟶ Rf'_*L(g')^*E` is an isomorphism for every `E ∈ D_QCoh(𝒪_X)`. -/
@[stacks 08IR]
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent (sq : IsPullback g' f' f g)
    (hfqc : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B S hS f.hom) (hfqs : Stacks.AlgebraicGeometry.Space.IsQuasiSeparated B S hS f.hom)
    (hTor : Stacks.AlgebraicGeometry.Space.TorIndependent X.property Y'.property Y.property f.hom g.hom)
    (E : DerivedCategory (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS X)))
    (hE : Stacks.AlgebraicGeometry.Space.QcohDerived B S hS X E) :
    IsIso (Stacks.AlgebraicGeometry.Space.smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E) := by
  rw [← Stacks.AlgebraicGeometry.Space.smallEtaleDerivedBaseChangeComp_id B S hS f g f' g' sq.w E]
  refine Stacks.AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeComp_of_isIso_chartBaseChangeMap B S hS sq E _ (𝟙 _)
    fun W V q hq hW hV => ?_
  have sqV := Stacks.AlgebraicGeometry.Space.isPullback_chartBaseChangeInclusion B S hS f V
  have sqc := Stacks.AlgebraicGeometry.Space.isPullback_chartBaseChangeSquareMap B S hS f g f' g' sq W V q hq
  obtain ⟨hqc, hqs⟩ := Stacks.AlgebraicGeometry.Space.isQuasiCompact_and_isQuasiSeparated_of_isPullback B S hS f _ _ _ sqV hfqc
    hfqs
  have hT₀ := Stacks.AlgebraicGeometry.Space.torIndependent_comp_of_isEtale_source B S hS f.hom g.hom
    (Stacks.AlgebraicGeometry.Space.isEtale_chartBaseChangeInclusion B S hS f V) (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y' W) hTor
  have hT : Stacks.AlgebraicGeometry.Space.TorIndependent (Stacks.AlgebraicGeometry.Space.chartBaseChangeSpace B S hS f V).property (Stacks.AlgebraicGeometry.Space.chartSpace B S hS Y'
      W).property
      (Stacks.AlgebraicGeometry.Space.chartSpace B S hS Y V).property (Stacks.AlgebraicGeometry.Space.chartBaseChangeProjection B S hS f V).hom
      (Stacks.AlgebraicGeometry.Space.chartSpaceMapOver B S hS q).hom := by
    refine Stacks.AlgebraicGeometry.Space.torIndependent_of_comp_isEtale_base B S hS (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS Y V) _ _ ?_
    have e₁ := (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_hom B S hS sqV).w
    have e₂ : (Stacks.AlgebraicGeometry.Space.chartSpaceMapOver B S hS q).hom ≫ (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y V).hom =
        (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS Y' W).hom ≫ g.hom :=
      congrArg (fun k => k.hom) (Stacks.AlgebraicGeometry.Space.chartSpaceMapOver_comp_chartToSpace B S hS g q hq)
    exact e₂.symm ▸ e₁ ▸ hT₀
  exact Stacks.AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent_of_isAffineSpace B S hS sqc
    hqc hqs (Stacks.AlgebraicGeometry.Space.isAffineSpace_chartSpace B S hS Y V hV) (Stacks.AlgebraicGeometry.Space.isAffineSpace_chartSpace B S hS Y' W hW)
    hT _ (Stacks.AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _
      (Stacks.AlgebraicGeometry.Space.chartBaseChangeInclusion B S hS f V) E hE)

end AlgebraicGeometry.Space

end
