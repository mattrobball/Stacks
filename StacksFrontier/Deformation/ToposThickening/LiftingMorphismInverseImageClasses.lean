module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryExtOne
public import StacksFrontier.Deformation.ToposThickening.LiftingMorphismDerivedClasses

/-!
# The classes of `𝒪'₁` and `𝒪'₂` of Stacks 0GQ8 through canonical complexes

Let `f : (Sh(𝒞), 𝒪_𝒞) ⟶ (Sh(ℬ), 𝒪_ℬ)` and `g : (Sh(𝒟), 𝒪_𝒟) ⟶ (Sh(𝒞), 𝒪_𝒞)` be morphisms of
ringed topoi and `𝒪_{𝒞'}`, `𝒪_{𝒟'}`, `c : g^*ℱ ⟶ 𝒢` as in **Stacks 0GQ7**. **Stacks 0GQ8**
builds two extensions `𝒪'₁` (pushout of `g⁻¹𝒪_{𝒞'}` along `c`) and `𝒪'₂` (pullback of `𝒪_{𝒟'}`
along `g^♯`) of `g⁻¹𝒪_𝒞` by `𝒢` over `g⁻¹f⁻¹𝒪_ℬ`. This file writes their classes of
**Stacks 0GQ5** through the canonical naive cotangent complexes, by the formula
`squareZeroExtensionClassesEquiv_mk_eq_canonical` and the naturality of its ingredients along the
maps `g⁻¹𝒪_{𝒞'} ⟶ 𝒪'₁` and `𝒪'₂ ⟶ 𝒪_{𝒟'}`.

## Main results

* `Deformation.ToposThickening.LiftingMorphismDerived.pullbackSolution_class`: the class of `𝒪'₂`
  is the map of naive cotangent complexes of the square `(f ∘ g)⁻¹𝒪_ℬ ⟶ 𝒪_{𝒟'}` over `g^♯`,
  followed by the restriction of scalars of the formula for the class of `𝒪_{𝒟'}`.

## References

* [Stacks Project, Tag 0GQ8](https://stacks.math.columbia.edu/tag/0GQ8)
* [Stacks Project, Tag 0GQ5](https://stacks.math.columbia.edu/tag/0GQ5)
* [Stacks Project, Tag 08TX](https://stacks.math.columbia.edu/tag/08TX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open _root_.Stacks.AlgebraicGeometry (RingedSite RingedToposHom)
open Stacks.Sheaves.ToposPushforward (inverseImageCommRingFunctor)
open _root_.Stacks.Deformation.ToposThickening.InverseImageExtension
open _root_.Stacks.Deformation.ToposThickening.RingedToposExtensionProblem (ofTrivialBase)
open _root_.Stacks.AlgebraicGeometry.SheafOfModules (underlyingRingHomOfSite)
open Stacks.Sites.Conormal (conormalSheaf conormalSheafMapOfSquare conormalDesc kernelIdeal
  conormalClass)
open Stacks.Sites.SqZeroPullback (fibreSheaf fibreFst fibreSnd fibreLift fibreVal fibreMk
  fibreInr)

universe u v' u' w'

attribute [local instance 10000] HasDerivedCategory.standard

namespace Deformation.ToposThickening.LiftingMorphismDerived

variable {Y X : RingedSite.{u, u, u}} {B : RingedSite.{u', v', w'}}
  [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget RingCat.{u})]
  [B.J.HasSheafCompose (forget RingCat.{w'})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [B.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasWeakSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [Y.J.HasSheafCompose (forget CommRingCat.{u})]
  [HasWeakSheafify Y.J CommRingCat.{u}] [Y.J.WEqualsLocallyBijective CommRingCat.{u}]
  {f : RingedToposHom X B} (g : RingedToposHom Y X)
  {F : SheafOfModules.{u} ((sheafCompose X.J (forget₂ CommRingCat.{u} RingCat.{u})).obj X.O)}
  {G : SheafOfModules.{u} ((sheafCompose Y.J (forget₂ CommRingCat.{u} RingCat.{u})).obj Y.O)}
  (QC : (ofTrivialBase f F).CompatibleFirstOrderThickening)
  (QD : (ofTrivialBase (f.comp g) G).CompatibleFirstOrderThickening)
  (c : g.toRingedToposModulesHom.pullbackModules.obj F ⟶ G)

/-! ### The pullback `𝒪'₂ = 𝒪_{𝒟'} ×_{𝒪_𝒟} g⁻¹𝒪_𝒞` -/

section Pullback

/-- The first projection `𝒪'₂ ⟶ 𝒪_{𝒟'}`. -/
abbrev _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst : (pullbackSolution g QC QD c).extension ⟶ QD.extension :=
  fibreFst QD.reduction g.fSharpInverseImage

omit [HasWeakSheafify Y.J CommRingCat] [Y.J.WEqualsLocallyBijective CommRingCat] in
/-- The square `𝒪'₂ ⟶ 𝒪_{𝒟'}` over `g^♯ : g⁻¹𝒪_𝒞 ⟶ 𝒪_𝒟`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst_comp_reduction :
    (pullbackSolution g QC QD c).reduction ≫ g.fSharpInverseImage =
      Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst g QC QD c ≫ QD.reduction :=
  (Stacks.Sites.SqZeroPullback.fibreFst_comp_eq QD.reduction g.fSharpInverseImage).symm

omit [HasWeakSheafify Y.J CommRingCat] [Y.J.WEqualsLocallyBijective CommRingCat] in
/-- The structure map of `𝒪'₂` followed by the first projection is that of `𝒪_{𝒟'}`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.baseMap_comp_pullbackFst :
    (pullbackSolution g QC QD c).baseMap ≫ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst g QC QD c = QD.baseMap :=
  (Category.assoc _ _ _).trans ((congrArg ((baseIso f g).symm.hom ≫ ·)
    (Stacks.Sites.SqZeroPullback.fibreLift_comp_fst QD.reduction g.fSharpInverseImage
      ((baseIso f g).hom ≫ QD.baseMap) _ (Data.ofSolutions g QC QD c).toData.base_comm)).trans
    (Iso.inv_hom_id_assoc (baseIso f g) QD.baseMap))

omit [HasWeakSheafify Y.J CommRingCat.{u}] [Y.J.WEqualsLocallyBijective CommRingCat.{u}] in
/-- The reduction map `𝒪'₂ ⟶ g⁻¹𝒪_𝒞` of the pullback solution is locally surjective. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.isLocallySurjective_pullbackSolution_reduction :
    Presheaf.IsLocallySurjective Y.J (pullbackSolution g QC QD c).reduction.hom :=
  (pullbackSolution g QC QD c).locallySurjective

attribute [local instance]
  Stacks.Deformation.ToposThickening.LiftingMorphismDerived.isLocallySurjective_pullbackSolution_reduction

/-- The reduction map `𝒪_{𝒟'} ⟶ 𝒪_𝒟` is locally surjective. -/
instance _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.isLocallySurjective_QD_reduction :
    Presheaf.IsLocallySurjective Y.J QD.reduction.hom :=
  QD.locallySurjective

omit [HasWeakSheafify Y.J CommRingCat] [Y.J.WEqualsLocallyBijective CommRingCat] in
/-- The first projection of `𝒪'₂` carries its square-zero ideal `𝒢` identically onto the
square-zero ideal `𝒢` of `𝒪_{𝒟'}`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst_incl {U : Y.Cᵒᵖ} (n : G.val.obj U) :
    (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst g QC QD c).hom.app U ((pullbackSolution g QC QD c).incl n) = QD.incl n :=
  rfl

/-- The map of conormal sheaves along a square over `Q.reduction`, followed by the identification
`Ker/Ker² ⟶ 𝒢` of `Q`, sends a conormal class to the preimage under `Q.incl` of its image. -/
private theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.incl_kernelConormalToModule_conormalMap {S : RingedSite.{u, u, u}}
    [S.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    {f' : RingedToposHom S B}
    {G' : SheafOfModules.{u} ((sheafCompose S.J (forget₂ CommRingCat.{u} RingCat.{u})).obj S.O)}
    (Q : (ofTrivialBase f' G').CompatibleFirstOrderThickening) {A₁ B₁ : Sheaf S.J CommRingCat.{u}}
    (φ : A₁ ⟶ B₁) [Presheaf.IsLocallySurjective S.J φ.hom] (ψ : A₁ ⟶ Q.extension) (β : B₁ ⟶ S.O)
    (hsq : ψ ≫ Q.reduction = φ ≫ β) (U : S.Cᵒᵖ) (x : kernelIdeal φ.hom U) :
    Q.incl (Q.kernelConormalToModule.val.app U
      ((conormalSheafMapOfSquare.{u, u, u, u} S.J _ _ _ _ φ Q.reduction ψ β hsq).val.app U
        (Stacks.Sites.Conormal.conormalClass S.J _ _ _ (𝟙 _) φ U x))) = ψ.hom.app U x.val := by
  have e₁ := Stacks.Sites.Conormal.conormalSheafMapOfSquare_conormalClass.{u, u, u, u} S.J _ _
    _ _ _ _ (𝟙 _) (𝟙 _) φ Q.reduction ψ β hsq U x
  have e₂ := Stacks.Sites.Conormal.conormalDesc_toAssociatedModule Q.reduction
    (ofTrivialBase f' G').G Q.kernelIdentification U
    ⟨ψ.hom.app U x.val, Stacks.Sites.Conormal.kernelIdeal_le_comap_square _ _ _ _
      (Stacks.Sites.Conormal.hom_of_square hsq) U x.property⟩
  exact (congrArg Q.incl ((congrArg (fun t ↦ Q.kernelConormalToModule.val.app U t) e₁).trans
    e₂)).trans (Q.incl_kernelPreimage _)

omit [HasWeakSheafify Y.J CommRingCat] [Y.J.WEqualsLocallyBijective CommRingCat] in
/-- **The identification of the conormal sheaf of `𝒪'₂ ⟶ g⁻¹𝒪_𝒞` with `𝒢` factors through that
of `𝒪_{𝒟'} ⟶ 𝒪_𝒟`**: the map of conormal sheaves induced by the first projection, followed by
the identification for `𝒪_{𝒟'}`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.conormalMap_comp_kernelConormalToModule :
    conormalSheafMapOfSquare.{u, u, u, u} Y.J _ _ _ _ (pullbackSolution g QC QD c).reduction
        QD.reduction (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst g QC QD c) g.fSharpInverseImage
        (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst_comp_reduction g QC QD c).symm ≫
      (SheafOfModules.restrictScalars (underlyingRingHomOfSite g.fSharpInverseImage)).map
        QD.kernelConormalToModule =
      (pullbackSolution g QC QD c).kernelConormalToModule := by
  refine Stacks.Sites.Conormal.conormal_hom_ext _ _ (fun U x ↦ ?_)
  have e₃ := Stacks.Sites.Conormal.conormalDesc_toAssociatedModule
    (pullbackSolution g QC QD c).reduction _ (pullbackSolution g QC QD c).kernelIdentification U x
  refine QD.incl_injective ((Stacks.Deformation.ToposThickening.LiftingMorphismDerived.incl_kernelConormalToModule_conormalMap QD _ _ _
    (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst_comp_reduction g QC QD c).symm U x).trans ?_)
  refine Eq.trans ?_ (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst_incl g QC QD c _)
  exact congrArg ((Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst g QC QD c).hom.app U)
    (((pullbackSolution g QC QD c).incl_kernelPreimage x).symm.trans (congrArg _ e₃.symm))

omit [Y.J.HasSheafCompose (forget AddCommGrpCat)] [X.J.HasSheafCompose (forget AddCommGrpCat)]
  [HasWeakSheafify Y.J AddCommGrpCat] [Y.J.WEqualsLocallyBijective AddCommGrpCat]
  [HasWeakSheafify Y.J CommRingCat] [Y.J.WEqualsLocallyBijective CommRingCat] in
/-- The structure maps of `(Sh(𝒟), g⁻¹𝒪_𝒞)` and `(Sh(𝒟), 𝒪_𝒟)` over `(Sh(ℬ), 𝒪_ℬ)` form a
square over `g^♯`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.fSharp_comp_fSharp_eq :
    (f.comp (toInverseImage g)).fSharpInverseImage ≫ g.fSharpInverseImage =
      𝟙 _ ≫ (f.comp g).fSharpInverseImage := by
  rw [Category.id_comp, comp_fSharpInverseImage_eq f g, ← baseIso_inv_comp_invImage_map f g]
  exact Category.assoc _ _ _

/-- The map `NL_{g⁻¹𝒪_𝒞/(f ∘ g)⁻¹𝒪_ℬ} ⟶ NL_{𝒪_𝒟/(f ∘ g)⁻¹𝒪_ℬ}` of **Stacks 08TX** attached to
`g^♯`, read through restriction of scalars along `g^♯`. -/
abbrev _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.structureSquareMap :
    Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} Y.J
        ((inverseImageCommRingFunctor (f.comp (toInverseImage g)).toToposHom).obj B.O)
        ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O) (f.comp (toInverseImage g)).fSharpInverseImage ⟶
      ((SheafOfModules.restrictScalars
            (underlyingRingHomOfSite g.fSharpInverseImage)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        (Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} Y.J
          ((inverseImageCommRingFunctor (f.comp g).toToposHom).obj B.O) Y.O
          (f.comp g).fSharpInverseImage) :=
  Stacks.SheafOfModules.naiveCotangentComplexMapOfSquare.{u, u, u, u} Y.J _ _
    (f.comp (toInverseImage g)).fSharpInverseImage _ Y.O (f.comp g).fSharpInverseImage (𝟙 _)
    g.fSharpInverseImage (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.fSharp_comp_fSharp_eq g)

omit [Y.J.WEqualsLocallyBijective CommRingCat] in
/-- The base change of `𝒪'₂` followed by the map along `𝒪'₂ ⟶ 𝒪_{𝒟'}` over `g^♯` is the map along
`g^♯` followed by the base change of `𝒪_{𝒟'}` (the rectangle of Stacks 08TX maps). -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackSolution_baseChange_rectangle :
    (pullbackSolution g QC QD c).naiveCotangentBaseChange ≫
        Stacks.SheafOfModules.naiveCotangentComplexMapOfSquare.{u, u, u, u} Y.J _ _
          (pullbackSolution g QC QD c).reduction _ Y.O QD.reduction (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst g QC QD c)
          g.fSharpInverseImage (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst_comp_reduction g QC QD c) =
      Stacks.Deformation.ToposThickening.LiftingMorphismDerived.structureSquareMap g ≫
        ((SheafOfModules.restrictScalars
              (underlyingRingHomOfSite g.fSharpInverseImage)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map QD.naiveCotangentBaseChange :=
  Stacks.SheafOfModules.naiveCotangentComplexMap_rectangle Y.J
    (A := (inverseImageCommRingFunctor (f.comp (toInverseImage g)).toToposHom).obj B.O)
    (O := (Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O) (B := Y.O)
    (A'' := (inverseImageCommRingFunctor (f.comp g).toToposHom).obj B.O)
    (E' := QD.extension) (E₂ := (pullbackSolution g QC QD c).extension)
    (f.comp (toInverseImage g)).fSharpInverseImage g.fSharpInverseImage (𝟙 _)
    (f.comp g).fSharpInverseImage
    (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.fSharp_comp_fSharp_eq g) QD.reduction QD.baseMap
    (Stacks.Deformation.ToposThickening.RingedToposExtensionProblem.baseMap_comp_reduction_ofTrivialBase QD).symm
    (pullbackSolution g QC QD c).reduction (pullbackSolution g QC QD c).baseMap
    (Stacks.Deformation.ToposThickening.RingedToposExtensionProblem.baseMap_comp_reduction_ofTrivialBase
      (pullbackSolution g QC QD c)).symm
    (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst g QC QD c) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst_comp_reduction g QC QD c)
    ((Stacks.Deformation.ToposThickening.LiftingMorphismDerived.baseMap_comp_pullbackFst g QC QD c).trans (Category.id_comp _).symm)

/-- The map of conormal sheaves along `𝒪'₂ ⟶ 𝒪_{𝒟'}` over `g^♯`. -/
abbrev _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackConormalMap :
    conormalSheaf.{u, u, u, u} Y.J (pullbackSolution g QC QD c).extension ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O)
        (pullbackSolution g QC QD c).reduction ⟶
      (SheafOfModules.restrictScalars (underlyingRingHomOfSite g.fSharpInverseImage)).obj
        (conormalSheaf.{u, u, u, u} Y.J QD.extension Y.O QD.reduction) :=
  conormalSheafMapOfSquare.{u, u, u, u} Y.J _ _ _ _ (pullbackSolution g QC QD c).reduction
    QD.reduction (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst g QC QD c) g.fSharpInverseImage
    (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst_comp_reduction g QC QD c).symm

omit [Y.J.WEqualsLocallyBijective CommRingCat] in
/-- `η` along `𝒪'₂ ⟶ 𝒪_{𝒟'}`, in the derived category. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.inv_Q_map_eta_comp_pullbackConormalMap :
    haveI := Stacks.CategoryTheory.Functor.isIso_Q_map_mapHomologicalComplex_map
      (SheafOfModules.restrictScalars (underlyingRingHomOfSite g.fSharpInverseImage))
      (Stacks.SheafOfModules.conormalToNaiveCotangentComplex Y.J QD.extension Y.O QD.reduction)
    inv (DerivedCategory.Q.map (Stacks.SheafOfModules.conormalToNaiveCotangentComplex Y.J
        (pullbackSolution g QC QD c).extension ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O)
        (pullbackSolution g QC QD c).reduction)) ≫
      DerivedCategory.Q.map ((CochainComplex.singleFunctor
        (SheafOfModules.{u}
          (Stacks.SheafOfModules.Tensor.ringSheaf ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O))) (-1)).map
        (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackConormalMap g QC QD c)) =
      DerivedCategory.Q.map (Stacks.SheafOfModules.naiveCotangentComplexMapOfSquare.{u, u, u, u}
          Y.J _ _ (pullbackSolution g QC QD c).reduction _ Y.O QD.reduction
          (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst g QC QD c) g.fSharpInverseImage (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst_comp_reduction g QC QD c)) ≫
        inv (DerivedCategory.Q.map (((SheafOfModules.restrictScalars
          (underlyingRingHomOfSite g.fSharpInverseImage)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
          (Stacks.SheafOfModules.conormalToNaiveCotangentComplex Y.J QD.extension Y.O
            QD.reduction))) ≫
        DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex
          (SheafOfModules.restrictScalars (underlyingRingHomOfSite g.fSharpInverseImage))
          (ComplexShape.up ℤ) (-1)).hom.app _) := by
  have h := Stacks.SheafOfModules.conormalToNaiveCotangentComplex_comp_mapOfSquare Y.J _ _
    (pullbackSolution g QC QD c).reduction _ _ QD.reduction (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst g QC QD c)
    g.fSharpInverseImage (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackFst_comp_reduction g QC QD c)
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← Functor.map_comp, h]
  simp only [Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Functor.map_comp, Iso.inv_hom_id_app]
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (DerivedCategory.Q.map_id _).symm)

omit [Y.J.HasSheafCompose (forget AddCommGrpCat)] [X.J.HasSheafCompose (forget AddCommGrpCat)]
  [Y.J.HasSheafCompose (forget CommRingCat)] [Y.J.WEqualsLocallyBijective CommRingCat] in
/-- Restriction of scalars along `g^♯` of the formula for the class of `𝒪_{𝒟'}`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.mapExtOne_canonical :
    haveI := Stacks.CategoryTheory.Functor.isIso_Q_map_mapHomologicalComplex_map
      (SheafOfModules.restrictScalars (underlyingRingHomOfSite g.fSharpInverseImage))
      (Stacks.SheafOfModules.conormalToNaiveCotangentComplex Y.J QD.extension Y.O QD.reduction)
    (Stacks.CategoryTheory.Functor.mapExtOne (SheafOfModules.restrictScalars (underlyingRingHomOfSite g.fSharpInverseImage)))
        (DerivedCategory.Q.map QD.naiveCotangentBaseChange ≫
          inv (DerivedCategory.Q.map
            (Stacks.SheafOfModules.conormalToNaiveCotangentComplex Y.J QD.extension Y.O
              QD.reduction)) ≫
          DerivedCategory.Q.map ((CochainComplex.singleFunctor
            (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)) (-1)).map
            QD.kernelConormalToModule) ≫
          ((DerivedCategory.singleFunctors
            (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))).shiftIso
            (1 : ℤ) (-1) 0 (by decide)).inv.app G) =
      DerivedCategory.Q.map (((SheafOfModules.restrictScalars
          (underlyingRingHomOfSite g.fSharpInverseImage)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map QD.naiveCotangentBaseChange) ≫
        inv (DerivedCategory.Q.map (((SheafOfModules.restrictScalars
          (underlyingRingHomOfSite g.fSharpInverseImage)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
          (Stacks.SheafOfModules.conormalToNaiveCotangentComplex Y.J QD.extension Y.O
            QD.reduction))) ≫
        DerivedCategory.Q.map (((SheafOfModules.restrictScalars
            (underlyingRingHomOfSite g.fSharpInverseImage)).mapHomologicalComplex
              (ComplexShape.up ℤ)).map ((CochainComplex.singleFunctor
            (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)) (-1)).map
            QD.kernelConormalToModule) ≫
          (HomologicalComplex.singleMapHomologicalComplex
            (SheafOfModules.restrictScalars (underlyingRingHomOfSite g.fSharpInverseImage))
            (ComplexShape.up ℤ) (-1)).hom.app G) ≫
        ((DerivedCategory.singleFunctors _).shiftIso (1 : ℤ) (-1) 0 (by decide)).inv.app
          ((SheafOfModules.restrictScalars (underlyingRingHomOfSite g.fSharpInverseImage)).obj G) :=
  (Stacks.CategoryTheory.Functor.mapExtOne_Q_map_comp _ _ _).trans (congrArg (_ ≫ ·)
    ((Stacks.CategoryTheory.Functor.mapExtOne_inv_Q_map_comp _ _ _).trans (congrArg (_ ≫ ·)
      (Stacks.CategoryTheory.Functor.mapExtOne_Q_map_shiftIso _ _))))

omit [Y.J.WEqualsLocallyBijective CommRingCat] in
/-- The composite of the base change of `𝒪'₂`, the inverse of its conormal comparison and the map
of conormal sheaves to `𝒢` equals the structure square map followed by the restriction of
scalars along `g^♯` of the corresponding composite for `𝒪_{𝒟'}`, in the derived category. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackSolution_class_aux :
    haveI := Stacks.CategoryTheory.Functor.isIso_Q_map_mapHomologicalComplex_map
      (SheafOfModules.restrictScalars (underlyingRingHomOfSite g.fSharpInverseImage))
      (Stacks.SheafOfModules.conormalToNaiveCotangentComplex Y.J QD.extension Y.O QD.reduction)
    ((DerivedCategory.Q.map (pullbackSolution g QC QD c).naiveCotangentBaseChange ≫
        inv (DerivedCategory.Q.map (Stacks.SheafOfModules.conormalToNaiveCotangentComplex Y.J _ _
          (pullbackSolution g QC QD c).reduction))) ≫
      DerivedCategory.Q.map ((CochainComplex.singleFunctor
        (SheafOfModules.{u}
          (Stacks.SheafOfModules.Tensor.ringSheaf ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O))) (-1)).map
        (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackConormalMap g QC QD c ≫
          (SheafOfModules.restrictScalars (underlyingRingHomOfSite g.fSharpInverseImage)).map
            QD.kernelConormalToModule))) =
      ((DerivedCategory.Q.map (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.structureSquareMap g) ≫
        DerivedCategory.Q.map (((SheafOfModules.restrictScalars
          (underlyingRingHomOfSite g.fSharpInverseImage)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map QD.naiveCotangentBaseChange)) ≫
        inv (DerivedCategory.Q.map (((SheafOfModules.restrictScalars
          (underlyingRingHomOfSite g.fSharpInverseImage)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
          (Stacks.SheafOfModules.conormalToNaiveCotangentComplex Y.J QD.extension Y.O
            QD.reduction)))) ≫
        DerivedCategory.Q.map (((SheafOfModules.restrictScalars
            (underlyingRingHomOfSite g.fSharpInverseImage)).mapHomologicalComplex
              (ComplexShape.up ℤ)).map ((CochainComplex.singleFunctor
            (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)) (-1)).map
            QD.kernelConormalToModule) ≫
          (HomologicalComplex.singleMapHomologicalComplex
            (SheafOfModules.restrictScalars (underlyingRingHomOfSite g.fSharpInverseImage))
            (ComplexShape.up ℤ) (-1)).hom.app G) := by
  have hnat := (HomologicalComplex.singleMapHomologicalComplex
    (SheafOfModules.restrictScalars (underlyingRingHomOfSite g.fSharpInverseImage))
    (ComplexShape.up ℤ) (-1)).hom.naturality QD.kernelConormalToModule
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, reassoc_of%
    Stacks.Deformation.ToposThickening.LiftingMorphismDerived.inv_Q_map_eta_comp_pullbackConormalMap g QC QD c, ← Functor.map_comp_assoc,
    Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackSolution_baseChange_rectangle g QC QD c, Functor.map_comp]
  simp only [Category.assoc]
  congr 3
  exact (Functor.map_comp _ _ _).symm.trans (congrArg DerivedCategory.Q.map hnat.symm)

omit [Y.J.HasSheafCompose (forget RingCat.{u})] [X.J.HasSheafCompose (forget RingCat.{u})]
  [B.J.HasSheafCompose (forget RingCat.{w'})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [B.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})] [X.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasWeakSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [Y.J.HasSheafCompose (forget CommRingCat.{u})] [HasWeakSheafify Y.J CommRingCat.{u}]
  [Y.J.WEqualsLocallyBijective CommRingCat.{u}] in
/-- Reassociation of an equality of composites followed by one more morphism. -/
private theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.comp_eq_of_assoc {𝒞 : Type*} [Category 𝒞] {V W X Y Z X' Y' Z' : 𝒞}
    {a : V ⟶ W} {b : W ⟶ X} {c : X ⟶ Y} {a' : V ⟶ X'} {b' : X' ⟶ Y'} {c' : Y' ⟶ Z'}
    {d' : Z' ⟶ Y} (h : (a ≫ b) ≫ c = ((a' ≫ b') ≫ c') ≫ d') (s : Y ⟶ Z) :
    a ≫ b ≫ c ≫ s = a' ≫ b' ≫ c' ≫ d' ≫ s := by
  rw [← Category.assoc, ← Category.assoc, h]
  simp only [Category.assoc]

omit [Y.J.WEqualsLocallyBijective CommRingCat] in
/-- **The class of `𝒪'₂` is the image of the class of `𝒪_{𝒟'}`** under restriction of scalars
along `g^♯`, precomposed with the map `NL_{g⁻¹𝒪_𝒞/(f ∘ g)⁻¹𝒪_ℬ} ⟶ NL_{𝒪_𝒟/(f ∘ g)⁻¹𝒪_ℬ}` of
Stacks 08TX attached to `g^♯`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackSolution_class :
    Stacks.Deformation.ToposThickening.RingedToposExtensionProblem.squareZeroExtensionClassesEquiv (f.comp (toInverseImage g))
        (restrictedIdeal g G)
        (Quotient.mk (Stacks.Deformation.ToposThickening.RingedToposExtensionProblem.CompatibleFirstOrderThickening.isomorphicSetoid _)
          (pullbackSolution g QC QD c)) =
      DerivedCategory.Q.map (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.structureSquareMap g) ≫
        (Stacks.CategoryTheory.Functor.mapExtOne (SheafOfModules.restrictScalars (underlyingRingHomOfSite g.fSharpInverseImage))
          (Stacks.Deformation.ToposThickening.RingedToposExtensionProblem.squareZeroExtensionClassesEquiv (f.comp g) G
            (Quotient.mk
              (Stacks.Deformation.ToposThickening.RingedToposExtensionProblem.CompatibleFirstOrderThickening.isomorphicSetoid _)
              QD))) := by
  open _root_.Stacks.Deformation.ToposThickening.RingedToposExtensionProblem in
  rw [CompatibleFirstOrderThickening.squareZeroExtensionClassesEquiv_mk_eq_canonical,
    CompatibleFirstOrderThickening.squareZeroExtensionClassesEquiv_mk_eq_canonical]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.mapExtOne_canonical g QD).symm)
  rw [← Stacks.Deformation.ToposThickening.LiftingMorphismDerived.conormalMap_comp_kernelConormalToModule g QC QD c]
  exact Stacks.Deformation.ToposThickening.LiftingMorphismDerived.comp_eq_of_assoc (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackSolution_class_aux g QC QD c) _

end Pullback

attribute [local instance]
  Stacks.Deformation.ToposThickening.LiftingMorphismDerived.isLocallySurjective_pullbackSolution_reduction

/-! ### The pushout `𝒪'₁` of `g⁻¹𝒪_{𝒞'}` along `c` -/

section Pushout

/-- The map `g⁻¹𝒪_{𝒞'} ⟶ 𝒪'₁` of the first displayed diagram of Stacks 0GQ8. -/
abbrev _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutIncl : (Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj QC.extension ⟶ (pushoutSolution g QC QD c).extension :=
  (Data.ofSolutions g QC QD c).toData.pushoutMap

/-- `g⁻¹𝒪_{𝒞'} ⟶ 𝒪'₁` lies over `g⁻¹𝒪_𝒞`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutIncl_comp_reduction :
    Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutIncl g QC QD c ≫ (pushoutSolution g QC QD c).reduction = (Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction :=
  (Data.ofSolutions g QC QD c).toData.pushoutMap_comp_pushoutProj

/-- The map `g⁻¹𝒪_{𝒞'} ⟶ g⁻¹𝒪_𝒞`, the inverse image of the reduction, is locally surjective. -/
instance _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.isLocallySurjective_invImage_reduction :
    Presheaf.IsLocallySurjective Y.J ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction).hom :=
  isLocallySurjective_invImage_map g QC.reduction QC.locallySurjective

/-- The reduction map `𝒪'₁ ⟶ g⁻¹𝒪_𝒞` of the pushout solution is locally surjective. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.isLocallySurjective_pushoutSolution_reduction :
    Presheaf.IsLocallySurjective Y.J (pushoutSolution g QC QD c).reduction.hom :=
  (pushoutSolution g QC QD c).locallySurjective

attribute [local instance]
  Stacks.Deformation.ToposThickening.LiftingMorphismDerived.isLocallySurjective_pushoutSolution_reduction

/-- The map `Ker/Ker² ⟶ 𝒢` of the pushout datum: a local section of the kernel of
`g⁻¹`(reduction) is a section of `g⁻¹ℱ`, to which the adjoint of `c` is applied. -/
abbrev _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutConormalToModule :
    conormalSheaf.{u, u, u, u} Y.J ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj QC.extension) ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O)
        ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction) ⟶ restrictedIdeal g G :=
  conormalDesc.{u, u, u, u} ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction) (restrictedIdeal g G)
    (prescribedRestriction QC g c)

/-- **The identification of the conormal sheaf of `𝒪'₁ ⟶ g⁻¹𝒪_𝒞` with `𝒢` restricts to the
pushout datum** along `g⁻¹𝒪_{𝒞'} ⟶ 𝒪'₁`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.conormalMapOfFac_comp_kernelConormalToModule :
    Stacks.SheafOfModules.conormalMapOfFac Y.J ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj QC.extension)
        ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutIncl g QC QD c)
        (pushoutSolution g QC QD c).reduction (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutIncl_comp_reduction g QC QD c).symm ≫
      (pushoutSolution g QC QD c).kernelConormalToModule = Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutConormalToModule g QC c := by
  refine Stacks.Sites.Conormal.conormal_hom_ext _ _ (fun U x ↦ ?_)
  have e₃ := Stacks.Sites.Conormal.conormalDesc_toAssociatedModule
    ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction) (restrictedIdeal g G) (prescribedRestriction QC g c) U x
  have : Presheaf.IsLocallySurjective (Stacks.Deformation.ToposThickening.inverseImageRingedTopos g).J
      ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction).hom := Stacks.Deformation.ToposThickening.LiftingMorphismDerived.isLocallySurjective_invImage_reduction g QC
  refine (pushoutSolution g QC QD c).incl_injective
    ((Stacks.Deformation.ToposThickening.LiftingMorphismDerived.incl_kernelConormalToModule_conormalMap (pushoutSolution g QC QD c)
      ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutIncl g QC QD c) (𝟙 _)
      (Stacks.SheafOfModules.comp_id_eq_comp_of_fac Y.J _ _ ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction) _
        (pushoutSolution g QC QD c).reduction (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutIncl g QC QD c)
        (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutIncl_comp_reduction g QC QD c).symm).symm U x).trans ?_)
  refine Eq.trans ?_ (congrArg (pushoutSolution g QC QD c).incl e₃.symm)
  exact (Data.ofSolutions g QC QD c).toData.pushoutMap_app_kernel U x

end Pushout

attribute [local instance]
  Stacks.Deformation.ToposThickening.LiftingMorphismDerived.isLocallySurjective_pushoutSolution_reduction

/-- `g⁻¹` of the structure map `f⁻¹𝒪_ℬ ⟶ 𝒪_{𝒞'}` of the extension `𝒪_{𝒞'}`. -/
abbrev _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invBaseMap :
    (Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj ((inverseImageCommRingFunctor f.toToposHom).obj B.O) ⟶
      (Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj QC.extension :=
  (Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.baseMap

omit [Y.J.HasSheafCompose (forget AddCommGrpCat)] [X.J.HasSheafCompose (forget AddCommGrpCat)]
  [HasWeakSheafify Y.J AddCommGrpCat] [Y.J.WEqualsLocallyBijective AddCommGrpCat]
  [HasWeakSheafify Y.J CommRingCat] [Y.J.WEqualsLocallyBijective CommRingCat] in
/-- The structure map `(f ∘ g)⁻¹𝒪_ℬ ⟶ g⁻¹f⁻¹𝒪_ℬ ⟶ g⁻¹𝒪_𝒞` of `(Sh(𝒟), g⁻¹𝒪_𝒞)`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.fSharpInverseImage_toInverseImage_eq :
    (f.comp (toInverseImage g)).fSharpInverseImage =
      (baseIso f g).inv ≫ (Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map f.fSharpInverseImage :=
  (baseIso_inv_comp_invImage_map f g).symm

omit [Y.J.HasSheafCompose (forget AddCommGrpCat)] [X.J.HasSheafCompose (forget AddCommGrpCat)]
  [HasWeakSheafify Y.J AddCommGrpCat] [Y.J.WEqualsLocallyBijective AddCommGrpCat]
  [Y.J.HasSheafCompose (forget CommRingCat)] [HasWeakSheafify Y.J CommRingCat]
  [Y.J.WEqualsLocallyBijective CommRingCat] in
/-- `g⁻¹` of the factorisation `f^♯ = (structure map) ≫ (reduction)` of `𝒪_{𝒞'}`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImage_fSharp_eq :
    (Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map f.fSharpInverseImage =
      Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invBaseMap g QC ≫ (Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction :=
  (congrArg (Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map
    (Stacks.Deformation.ToposThickening.RingedToposExtensionProblem.baseMap_comp_reduction_ofTrivialBase QC)).symm.trans
    ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map_comp _ _)

/-- The change of base ring `NL_{g⁻¹𝒪_𝒞/(f ∘ g)⁻¹𝒪_ℬ} ⟶ NL_{g⁻¹𝒪_𝒞/g⁻¹f⁻¹𝒪_ℬ}` of
**Stacks 08TX** along the identification `(f ∘ g)⁻¹𝒪_ℬ ≅ g⁻¹f⁻¹𝒪_ℬ`. -/
abbrev _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.baseIsoChange :
    Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} Y.J
        ((inverseImageCommRingFunctor (f.comp (toInverseImage g)).toToposHom).obj B.O)
        ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O) (f.comp (toInverseImage g)).fSharpInverseImage ⟶
      Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} Y.J
        ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj ((inverseImageCommRingFunctor f.toToposHom).obj B.O))
        ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O) ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map f.fSharpInverseImage) :=
  Stacks.SheafOfModules.naiveCotangentComplexMapOfBase.{u, u, u, u} Y.J _
    ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O) (f.comp (toInverseImage g)).fSharpInverseImage _
    ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map f.fSharpInverseImage) (baseIso f g).inv
    (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.fSharpInverseImage_toInverseImage_eq g)

/-- The base change `NL_{g⁻¹𝒪_𝒞/g⁻¹f⁻¹𝒪_ℬ} ⟶ NL_{g⁻¹𝒪_𝒞/g⁻¹𝒪_{𝒞'}}` of **Stacks 08TX** along
`g⁻¹` of the structure map of `𝒪_{𝒞'}`. -/
abbrev _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invBaseChange :
    Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} Y.J
        ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj ((inverseImageCommRingFunctor f.toToposHom).obj B.O))
        ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O) ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map f.fSharpInverseImage) ⟶
      Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} Y.J ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj QC.extension)
        ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O) ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction) :=
  Stacks.SheafOfModules.naiveCotangentComplexMapOfBase.{u, u, u, u} Y.J _ _
    ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map f.fSharpInverseImage) _ ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction)
    (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invBaseMap g QC) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImage_fSharp_eq g QC)

/-- `g⁻¹𝒪_{𝒞'} ⟶ 𝒪'₁` lies over `g⁻¹𝒪_𝒞`, as a factorisation. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImage_reduction_eq :
    (Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction =
      Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutIncl g QC QD c ≫ (pushoutSolution g QC QD c).reduction :=
  (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutIncl_comp_reduction g QC QD c).symm

/-- The base change `NL_{g⁻¹𝒪_𝒞/g⁻¹𝒪_{𝒞'}} ⟶ NL_{g⁻¹𝒪_𝒞/𝒪'₁}` along `g⁻¹𝒪_{𝒞'} ⟶ 𝒪'₁`. -/
abbrev _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutBaseChange :
    Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} Y.J ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj QC.extension)
        ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O) ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction) ⟶
      Stacks.SheafOfModules.naiveCotangentComplex.{u, u, u, u} Y.J
        (pushoutSolution g QC QD c).extension ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O)
        (pushoutSolution g QC QD c).reduction :=
  Stacks.SheafOfModules.naiveCotangentComplexMapOfBase.{u, u, u, u} Y.J _ _
    ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction) _ (pushoutSolution g QC QD c).reduction
    (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutIncl g QC QD c) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImage_reduction_eq g QC QD c)

omit [Y.J.HasSheafCompose (forget AddCommGrpCat)] [X.J.HasSheafCompose (forget AddCommGrpCat)]
  [HasWeakSheafify Y.J AddCommGrpCat] [Y.J.WEqualsLocallyBijective AddCommGrpCat]
  [HasWeakSheafify Y.J CommRingCat] [Y.J.WEqualsLocallyBijective CommRingCat] in
/-- The map `(f ∘ g)^♯` factors as `(f ∘ g)⁻¹𝒪_ℬ ≅ g⁻¹f⁻¹𝒪_ℬ ⟶ g⁻¹𝒪_{𝒞'} ⟶ g⁻¹𝒪_𝒞`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.fSharp_eq_comp_invBaseMap :
    (f.comp (toInverseImage g)).fSharpInverseImage =
      ((baseIso f g).inv ≫ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invBaseMap g QC) ≫ (Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction := by
  rw [Category.assoc, ← Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImage_fSharp_eq, Stacks.Deformation.ToposThickening.LiftingMorphismDerived.fSharpInverseImage_toInverseImage_eq]

/-- The map `(f ∘ g)^♯` factors as `(f ∘ g)⁻¹𝒪_ℬ ≅ g⁻¹f⁻¹𝒪_ℬ ⟶ g⁻¹𝒪_{𝒞'} ⟶ 𝒪'₁ ⟶ g⁻¹𝒪_𝒞`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.fSharp_eq_comp_pushoutIncl :
    (f.comp (toInverseImage g)).fSharpInverseImage =
      (((baseIso f g).inv ≫ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invBaseMap g QC) ≫ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutIncl g QC QD c) ≫
        (pushoutSolution g QC QD c).reduction := by
  rw [Category.assoc, ← Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImage_reduction_eq, ← Stacks.Deformation.ToposThickening.LiftingMorphismDerived.fSharp_eq_comp_invBaseMap]

/-- The base change of `𝒪'₁` factors through those of `(f ∘ g)⁻¹𝒪_ℬ ≅ g⁻¹f⁻¹𝒪_ℬ`,
`g⁻¹f⁻¹𝒪_ℬ ⟶ g⁻¹𝒪_{𝒞'}` and `g⁻¹𝒪_{𝒞'} ⟶ 𝒪'₁`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutSolution_naiveCotangentBaseChange_eq :
    (pushoutSolution g QC QD c).naiveCotangentBaseChange =
      (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.baseIsoChange g ≫ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invBaseChange g QC) ≫ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutBaseChange g QC QD c :=
  (Stacks.SheafOfModules.naiveCotangentComplexMapOfBase_congr Y.J _ _ _
    (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.fSharp_eq_comp_pushoutIncl g QC QD c) (Category.assoc _ _ _).symm).trans
    ((congrArg (· ≫ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutBaseChange g QC QD c)
      (Stacks.SheafOfModules.naiveCotangentComplexMapOfBase_comp Y.J
        (f.comp (toInverseImage g)).fSharpInverseImage ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map f.fSharpInverseImage)
        ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction) (baseIso f g).inv (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invBaseMap g QC)
        (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.fSharpInverseImage_toInverseImage_eq g) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImage_fSharp_eq g QC)
        (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.fSharp_eq_comp_invBaseMap g QC))).trans
      (Stacks.SheafOfModules.naiveCotangentComplexMapOfBase_comp Y.J
        (f.comp (toInverseImage g)).fSharpInverseImage ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction)
        (pushoutSolution g QC QD c).reduction ((baseIso f g).inv ≫ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invBaseMap g QC)
        (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutIncl g QC QD c) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.fSharp_eq_comp_invBaseMap g QC)
        (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImage_reduction_eq g QC QD c) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.fSharp_eq_comp_pushoutIncl g QC QD c))).symm

/-- `η` along `g⁻¹𝒪_{𝒞'} ⟶ 𝒪'₁`, in the derived category. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.Q_map_pushoutBaseChange_comp_inv :
    DerivedCategory.Q.map (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutBaseChange g QC QD c) ≫
        inv (DerivedCategory.Q.map (Stacks.SheafOfModules.conormalToNaiveCotangentComplex Y.J _ _
          (pushoutSolution g QC QD c).reduction)) =
      inv (DerivedCategory.Q.map (Stacks.SheafOfModules.conormalToNaiveCotangentComplex Y.J
          ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj QC.extension) ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O) ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction))) ≫
        DerivedCategory.Q.map ((CochainComplex.singleFunctor
          (SheafOfModules.{u}
            (Stacks.SheafOfModules.Tensor.ringSheaf ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O))) (-1)).map
          (Stacks.SheafOfModules.conormalMapOfFac Y.J ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj QC.extension)
            ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutIncl g QC QD c)
            (pushoutSolution g QC QD c).reduction (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImage_reduction_eq g QC QD c))) := by
  rw [IsIso.eq_inv_comp, ← Category.assoc, ← Functor.map_comp,
    Stacks.SheafOfModules.conormalToNaiveCotangentComplex_comp_mapOfBase, Functor.map_comp,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- **The class of `𝒪'₁` through canonical complexes**: the change of base ring
`(f ∘ g)⁻¹𝒪_ℬ ≅ g⁻¹f⁻¹𝒪_ℬ`, the base change of the naive cotangent complex of `g⁻¹𝒪_𝒞`
along `g⁻¹f⁻¹𝒪_ℬ ⟶ g⁻¹𝒪_{𝒞'}`, the inverse of `η` for `g⁻¹𝒪_{𝒞'} ⟶ g⁻¹𝒪_𝒞`, and the
pushout datum `Ker/Ker² ⟶ 𝒢`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutSolution_class :
    Stacks.Deformation.ToposThickening.RingedToposExtensionProblem.squareZeroExtensionClassesEquiv (f.comp (toInverseImage g))
        (restrictedIdeal g G)
        (Quotient.mk (Stacks.Deformation.ToposThickening.RingedToposExtensionProblem.CompatibleFirstOrderThickening.isomorphicSetoid _)
          (pushoutSolution g QC QD c)) =
      DerivedCategory.Q.map
          (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.baseIsoChange g ≫ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invBaseChange g QC) ≫
        inv (DerivedCategory.Q.map (Stacks.SheafOfModules.conormalToNaiveCotangentComplex Y.J
          ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj QC.extension) ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O) ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).map QC.reduction))) ≫
        DerivedCategory.Q.map ((CochainComplex.singleFunctor
          (SheafOfModules.{u}
            (Stacks.SheafOfModules.Tensor.ringSheaf ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O))) (-1)).map
          (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutConormalToModule g QC c)) ≫
        ((DerivedCategory.singleFunctors
          (SheafOfModules.{u}
            (Stacks.SheafOfModules.Tensor.ringSheaf ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O)))).shiftIso
          (1 : ℤ) (-1) 0 (by decide)).inv.app (restrictedIdeal g G) := by
  open _root_.Stacks.Deformation.ToposThickening.RingedToposExtensionProblem in
  rw [CompatibleFirstOrderThickening.squareZeroExtensionClassesEquiv_mk_eq_canonical,
    Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pushoutSolution_naiveCotangentBaseChange_eq, Functor.map_comp, Category.assoc,
    reassoc_of% Stacks.Deformation.ToposThickening.LiftingMorphismDerived.Q_map_pushoutBaseChange_comp_inv]
  congr 2
  rw [← Stacks.Deformation.ToposThickening.LiftingMorphismDerived.conormalMapOfFac_comp_kernelConormalToModule g QC QD c]
  refine Eq.trans ?_ (congrArg (· ≫ _) (congrArg DerivedCategory.Q.map
    ((CochainComplex.singleFunctor
      (SheafOfModules.{u}
        (Stacks.SheafOfModules.Tensor.ringSheaf ((Stacks.Deformation.ToposThickening.InverseImageExtension.invImage g).obj X.O))) (-1)).map_comp
      _ _))).symm
  rw [Functor.map_comp, Category.assoc]
  rfl

end Deformation.ToposThickening.LiftingMorphismDerived

end
