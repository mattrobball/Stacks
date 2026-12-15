module

public import StacksFrontier.Deformation.ToposThickening.DerivedReductionTransport
public import StacksFrontier.Deformation.ToposThickening.DerivedTensorExtensionOfScalars
public import StacksFrontier.Deformation.ToposThickening.DerivedTensorUnit
public import StacksFrontier.Deformation.ToposThickening.ExtensionUnitTensor
public import StacksFrontier.Deformation.ToposThickening.IdealTensorProjection

/-!
# The reduction sequence of a flat module over a square-zero thickening

Let `f : O ⟶ O₀` be a morphism of sheaves of commutative rings on a site and let `I₀` be a sheaf
of `O₀`-modules together with a short exact sequence of sheaves of `O`-modules

`0 ⟶ I₀|_O ⟶ O ⟶ O₀|_O ⟶ 0`

whose second map is the structure map: the square-zero ideal sequence of a thickening, with the
ideal read through its `O₀`-module structure. For a flat sheaf of `O`-modules `M` tensoring that
sequence with `M` and reading the three terms through the projection formula, the unit law and
the identification of `(O₀ ⊗_O M)|_O` with `M ⊗_O O₀|_O` gives the short exact sequence

`0 ⟶ ((O₀ ⊗_O M) ⊗_{O₀} I₀)|_O ⟶ M ⟶ (O₀ ⊗_O M)|_O ⟶ 0`

whose second map is the unit of the adjunction between extension and restriction of scalars.
Applied degreewise to a complex with flat terms it is a short exact sequence of complexes of
`O`-modules, natural in the complex: the *reduction sequence*. Its distinguished triangle in
the derived category is what the reduction triangle of a square-zero thickening is built from.

## Main definitions

* `Deformation.ComplexLift.idealPart` and `Deformation.ComplexLift.reductionPart`: the functors
  `M ↦ ((O₀ ⊗_O M) ⊗_{O₀} I₀)|_O` and `M ↦ (O₀ ⊗_O M)|_O`.
* `Deformation.ComplexLift.idealPartIncl`: the inclusion `((O₀ ⊗_O M) ⊗_{O₀} I₀)|_O ⟶ M` of the
  ideal part, a natural transformation.
* `Deformation.ComplexLift.reductionSequence`: the reduction sequence of a complex of
  `O`-modules, a short complex of complexes.

## Main results

* `Deformation.ComplexLift.shortExact_reductionSequenceModule`: the reduction sequence of a
  flat module is short exact.
* `Deformation.ComplexLift.shortExact_reductionSequence`: the reduction sequence of a complex
  with flat terms is short exact.

## References

* [Stacks Project, Tag 0DIZ](https://stacks.math.columbia.edu/tag/0DIZ)
* [Stacks Project, Tag 0DIY](https://stacks.math.columbia.edu/tag/0DIY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v' u u'

namespace Deformation.ComplexLift

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {O O₀ : Sheaf J CommRingCat.{u}} (f : O ⟶ O₀)
variable (I₀ : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O₀))

/-! ### The three functors -/

/-- The ideal part of the reduction of an `O`-module: `M ↦ ((O₀ ⊗_O M) ⊗_{O₀} I₀)|_O`. -/
abbrev _root_.Stacks.Deformation.ComplexLift.idealPart :
    SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O) ⥤
      SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O) :=
  Stacks.Deformation.ComplexLift.extensionOfScalars f ⋙ Stacks.Deformation.ComplexLift.tensorRight O₀ I₀ ⋙ SheafOfModules.restrictScalars (Stacks.Deformation.ComplexLift.ringSheafMapOf J f)

/-- The reduction of an `O`-module, read over `O`: `M ↦ (O₀ ⊗_O M)|_O`. -/
abbrev _root_.Stacks.Deformation.ComplexLift.reductionPart :
    SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O) ⥤
      SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O) :=
  Stacks.Deformation.ComplexLift.extensionOfScalars f ⋙ SheafOfModules.restrictScalars (Stacks.Deformation.ComplexLift.ringSheafMapOf J f)

variable {I₀}

/-- The inclusion of the ideal part, `((O₀ ⊗_O M) ⊗_{O₀} I₀)|_O ⟶ M`: the projection formula
`M ⊗_O I ≅ ((O₀ ⊗_O M) ⊗_{O₀} I₀)|_O`, then `M` tensored with the inclusion `ι : I ⟶ O` of the
ideal, then the unit law `M ⊗_O O ≅ M`. -/
def _root_.Stacks.Deformation.ComplexLift.idealPartIncl
    (ι : Stacks.Deformation.ComplexLift.restrictIdeal f I₀ ⟶ SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf O)) :
    Stacks.Deformation.ComplexLift.idealPart f I₀ ⟶ 𝟭 _ :=
  (Stacks.Deformation.ComplexLift.idealTensorRightIso f I₀).inv ≫
    (Stacks.SheafOfModules.Tensor.sheafTensor.{u', v', u, u, u} O).flip.map ι ≫
      (Stacks.Deformation.ComplexLift.tensorRightUnitIso O).hom

/-- The structure map of the reduction, `M ⟶ (O₀ ⊗_O M)|_O`: the unit of the adjunction between
extension and restriction of scalars. -/
abbrev _root_.Stacks.Deformation.ComplexLift.reductionMap : 𝟭 _ ⟶ Stacks.Deformation.ComplexLift.reductionPart f := (Stacks.Deformation.ComplexLift.extendRestrictAdjunction f).unit

variable {f}

/-! ### The reduction sequence of a flat module -/

section Module

variable (ι : Stacks.Deformation.ComplexLift.restrictIdeal f I₀ ⟶ SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf O))
  (hι : ι ≫ Stacks.SheafOfModules.ChangeOfRings.unitToRestrictScalarsUnit (Stacks.Deformation.ComplexLift.ringSheafMapOf J f) = 0)

/-- `M ⊗_O -` applied to the ideal sequence. -/
abbrev _root_.Stacks.Deformation.ComplexLift.tensoredIdealSequence (M : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) :
    ShortComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) :=
  (Stacks.Deformation.ComplexLift.idealSequenceOf f I₀ ι hι).map
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u', v', u, u, u} O).obj M)

include hι in
/-- The inclusion of the ideal part followed by the structure map of the reduction is zero. -/
theorem _root_.Stacks.Deformation.ComplexLift.idealPartIncl_app_comp_reductionMap_app
    (M : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) :
    (Stacks.Deformation.ComplexLift.idealPartIncl f ι).app M ≫ (Stacks.Deformation.ComplexLift.reductionMap f).app M = 0 := by
  have hθ := Stacks.Deformation.ComplexLift.unit_comp_restrictExtensionIsoTensorRight f M
  have h0 : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u', v', u, u, u} O).obj M).map ι ≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u', v', u, u, u} O).obj M).map
        (Stacks.SheafOfModules.ChangeOfRings.unitToRestrictScalarsUnit
          (Stacks.Deformation.ComplexLift.ringSheafMapOf J f)) = 0 := by
    rw [← Functor.map_comp, hι, Functor.map_zero]
  rw [← cancel_mono ((Stacks.Deformation.ComplexLift.restrictExtensionIsoTensorRight f).hom.app M), Category.assoc, hθ,
    zero_comp]
  simp only [Stacks.Deformation.ComplexLift.idealPartIncl, NatTrans.comp_app, Category.assoc]
  change _ ≫ _ ≫ (Stacks.Deformation.ComplexLift.tensorRightUnitIso O).hom.app M ≫
    ((Stacks.SheafOfModules.sheafTensorUnitNatIsoOfSize.{u, v', u'} O).inv.app M ≫ _) = 0
  have hu : (Stacks.Deformation.ComplexLift.tensorRightUnitIso O).hom.app M ≫
      (Stacks.SheafOfModules.sheafTensorUnitNatIsoOfSize.{u, v', u'} O).inv.app M = 𝟙 _ :=
    (Stacks.SheafOfModules.sheafTensorUnitNatIsoOfSize.{u, v', u'} O).hom_inv_id_app M
  rw [reassoc_of% hu]
  change _ ≫ ((Stacks.SheafOfModules.Tensor.sheafTensor.{u', v', u, u, u} O).obj M).map ι ≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u', v', u, u, u} O).obj M).map
        (Stacks.SheafOfModules.ChangeOfRings.unitToRestrictScalarsUnit (Stacks.Deformation.ComplexLift.ringSheafMapOf J f)) = 0
  rw [h0, comp_zero]

/-- The reduction sequence `((O₀ ⊗_O M) ⊗_{O₀} I₀)|_O ⟶ M ⟶ (O₀ ⊗_O M)|_O` of an `O`-module. -/
abbrev _root_.Stacks.Deformation.ComplexLift.reductionSequenceModule (M : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) :
    ShortComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) :=
  ShortComplex.mk ((Stacks.Deformation.ComplexLift.idealPartIncl f ι).app M) ((Stacks.Deformation.ComplexLift.reductionMap f).app M)
    (Stacks.Deformation.ComplexLift.idealPartIncl_app_comp_reductionMap_app ι hι M)

/-- The reduction sequence of `M` is `M ⊗_O -` applied to the ideal sequence, read through the
projection formula, the unit law and `(O₀ ⊗_O M)|_O ≅ M ⊗_O O₀|_O`. -/
def _root_.Stacks.Deformation.ComplexLift.reductionSequenceModuleIso
    (M : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) :
    Stacks.Deformation.ComplexLift.tensoredIdealSequence ι hι M ≅ Stacks.Deformation.ComplexLift.reductionSequenceModule ι hι M :=
  ShortComplex.isoMk ((Stacks.Deformation.ComplexLift.idealTensorRightIso f I₀).app M) ((Stacks.Deformation.ComplexLift.tensorRightUnitIso O).app M)
    ((Stacks.Deformation.ComplexLift.restrictExtensionIsoTensorRight f).app M).symm
    (by
      simp only [Iso.app_hom, Stacks.Deformation.ComplexLift.idealPartIncl, NatTrans.comp_app, Iso.hom_inv_id_app_assoc]
      rfl)
    (by
      have hθ := Stacks.Deformation.ComplexLift.unit_comp_restrictExtensionIsoTensorRight f M
      have hu : (Stacks.Deformation.ComplexLift.tensorRightUnitIso O).hom.app M ≫
          (Stacks.SheafOfModules.sheafTensorUnitNatIsoOfSize.{u, v', u'} O).inv.app M = 𝟙 _ :=
        (Stacks.SheafOfModules.sheafTensorUnitNatIsoOfSize.{u, v', u'} O).hom_inv_id_app M
      change (Stacks.Deformation.ComplexLift.tensorRightUnitIso O).hom.app M ≫ (Stacks.Deformation.ComplexLift.reductionMap f).app M =
        ((Stacks.SheafOfModules.Tensor.sheafTensor.{u', v', u, u, u} O).obj M).map
          (Stacks.SheafOfModules.ChangeOfRings.unitToRestrictScalarsUnit (Stacks.Deformation.ComplexLift.ringSheafMapOf J f)) ≫
          (Stacks.Deformation.ComplexLift.restrictExtensionIsoTensorRight f).inv.app M
      rw [← cancel_mono ((Stacks.Deformation.ComplexLift.restrictExtensionIsoTensorRight f).hom.app M), Category.assoc,
        Category.assoc, Iso.inv_hom_id_app]
      exact (congrArg (fun k ↦ (Stacks.Deformation.ComplexLift.tensorRightUnitIso O).hom.app M ≫ k) hθ).trans
        ((reassoc_of% hu) _ |>.trans (Category.comp_id _).symm))

variable (hS : (Stacks.Deformation.ComplexLift.idealSequenceOf f I₀ ι hι).ShortExact)
include hS

/-- **The reduction sequence of a flat module is short exact**: tensoring the ideal sequence
with a flat module keeps it short exact. -/
theorem _root_.Stacks.Deformation.ComplexLift.shortExact_reductionSequenceModule
    (M : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) (hM : Stacks.Deformation.ComplexLift.flatObjects O M) :
    (Stacks.Deformation.ComplexLift.reductionSequenceModule ι hι M).ShortExact := by
  have hex : exactFunctor _ _
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u', v', u, u, u} O).obj M) :=
    (exactFunctor _ _).prop_of_iso
      (((Stacks.SheafOfModules.Tensor.sheafTensorBraiding.{u', v', u} O).app M).symm) hM
  have : PreservesFiniteLimits
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u', v', u, u, u} O).obj M) := hex.1
  have : PreservesFiniteColimits
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u', v', u, u, u} O).obj M) := hex.2
  exact ShortComplex.shortExact_of_iso (Stacks.Deformation.ComplexLift.reductionSequenceModuleIso ι hι M)
    (hS.map_of_exact _)

end Module

/-! ### The reduction sequence of a complex -/

section Complex

variable (ι : Stacks.Deformation.ComplexLift.restrictIdeal f I₀ ⟶ SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf O))
  (hι : ι ≫ Stacks.SheafOfModules.ChangeOfRings.unitToRestrictScalarsUnit (Stacks.Deformation.ComplexLift.ringSheafMapOf J f) = 0)

/-- The inclusion of the ideal part of a complex of `O`-modules, degreewise. -/
def _root_.Stacks.Deformation.ComplexLift.idealPartInclComplex
    (P : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) ℤ) :
    ((Stacks.Deformation.ComplexLift.idealPart f I₀).mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶ P where
  f n := (Stacks.Deformation.ComplexLift.idealPartIncl f ι).app (P.X n)
  comm' i j _ := ((Stacks.Deformation.ComplexLift.idealPartIncl f ι).naturality (P.d i j)).symm

/-- The structure map of the reduction of a complex of `O`-modules, degreewise. -/
def _root_.Stacks.Deformation.ComplexLift.reductionMapComplex
    (P : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) ℤ) :
    P ⟶ ((Stacks.Deformation.ComplexLift.reductionPart f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P where
  f n := (Stacks.Deformation.ComplexLift.reductionMap f).app (P.X n)
  comm' i j _ := ((Stacks.Deformation.ComplexLift.reductionMap f).naturality (P.d i j)).symm

/-- The degreewise inclusion of the ideal part of a complex is natural in the complex. -/
@[reassoc]
theorem _root_.Stacks.Deformation.ComplexLift.idealPartInclComplex_naturality
    {P P' : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) ℤ}
    (g : P ⟶ P') :
    ((Stacks.Deformation.ComplexLift.idealPart f I₀).mapHomologicalComplex (ComplexShape.up ℤ)).map g ≫
        Stacks.Deformation.ComplexLift.idealPartInclComplex ι P' = Stacks.Deformation.ComplexLift.idealPartInclComplex ι P ≫ g :=
  HomologicalComplex.hom_ext _ _ fun n ↦ (Stacks.Deformation.ComplexLift.idealPartIncl f ι).naturality (g.f n)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The degreewise structure map of the reduction of a complex is natural in the complex. -/
@[reassoc]
theorem _root_.Stacks.Deformation.ComplexLift.reductionMapComplex_naturality
    {P P' : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) ℤ}
    (g : P ⟶ P') :
    g ≫ Stacks.Deformation.ComplexLift.reductionMapComplex P' =
      Stacks.Deformation.ComplexLift.reductionMapComplex (f := f) P ≫
        ((Stacks.Deformation.ComplexLift.reductionPart f).mapHomologicalComplex (ComplexShape.up ℤ)).map g :=
  HomologicalComplex.hom_ext _ _ fun n ↦ (Stacks.Deformation.ComplexLift.reductionMap f).naturality (g.f n)

/-- **The reduction sequence of a complex of `O`-modules**
`((O₀ ⊗_O P) ⊗_{O₀} I₀)|_O ⟶ P ⟶ (O₀ ⊗_O P)|_O`, degreewise. -/
abbrev _root_.Stacks.Deformation.ComplexLift.reductionSequence
    (P : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) ℤ) :
    ShortComplex
      (CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) ℤ) :=
  ShortComplex.mk (Stacks.Deformation.ComplexLift.idealPartInclComplex ι P) (Stacks.Deformation.ComplexLift.reductionMapComplex (f := f) P)
    (HomologicalComplex.hom_ext _ _ fun n ↦ Stacks.Deformation.ComplexLift.idealPartIncl_app_comp_reductionMap_app ι hι (P.X n))

/-- The reduction sequence is natural in the complex. -/
def _root_.Stacks.Deformation.ComplexLift.reductionSequenceMap
    {P P' : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) ℤ}
    (g : P ⟶ P') : Stacks.Deformation.ComplexLift.reductionSequence ι hι P ⟶ Stacks.Deformation.ComplexLift.reductionSequence ι hι P' where
  τ₁ := ((Stacks.Deformation.ComplexLift.idealPart f I₀).mapHomologicalComplex (ComplexShape.up ℤ)).map g
  τ₂ := g
  τ₃ := ((Stacks.Deformation.ComplexLift.reductionPart f).mapHomologicalComplex (ComplexShape.up ℤ)).map g
  comm₁₂ := Stacks.Deformation.ComplexLift.idealPartInclComplex_naturality ι g
  comm₂₃ := Stacks.Deformation.ComplexLift.reductionMapComplex_naturality g

/-- **The reduction sequence of a complex with flat terms is short exact.** -/
theorem _root_.Stacks.Deformation.ComplexLift.shortExact_reductionSequence (hS : (Stacks.Deformation.ComplexLift.idealSequenceOf f I₀ ι hι).ShortExact)
    (P : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) ℤ)
    (hP : ∀ n, Stacks.Deformation.ComplexLift.flatObjects O (P.X n)) :
    (Stacks.Deformation.ComplexLift.reductionSequence ι hι P).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    Stacks.Deformation.ComplexLift.shortExact_reductionSequenceModule ι hι hS (P.X n) (hP n)

end Complex

end Deformation.ComplexLift

end
