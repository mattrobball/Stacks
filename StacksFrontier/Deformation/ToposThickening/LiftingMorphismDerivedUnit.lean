module

public import StacksFrontier.Deformation.ToposThickening.LiftingMorphismDerivedClasses
public import StacksFrontier.CategoryTheory.Localization.AbsoluteLeftDerivedAdjunction
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposInverseImageExact

/-!
# The derived unit `g⁻¹ ⟶ Lg^*` of Stacks 0GQ7

Let `g : (Sh(𝒟), 𝒪_𝒟) ⟶ (Sh(𝒞), 𝒪_𝒞)` be a morphism of ringed topoi. The inverse image
`g⁻¹ : Mod(𝒪_𝒞) ⥤ Mod(g⁻¹𝒪_𝒞)` and the restriction of scalars
`Mod(𝒪_𝒟) ⥤ Mod(g⁻¹𝒪_𝒞)` along `g^♯ : g⁻¹𝒪_𝒞 ⟶ 𝒪_𝒟` are exact, so they act on unbounded
derived categories. The unit `M ⟶ g^*M = 𝒪_𝒟 ⊗_{g⁻¹𝒪_𝒞} g⁻¹M` of extension and restriction of
scalars along `g^♯` derives to a natural transformation `g⁻¹K ⟶ Lg^*K` of functors
`D(𝒪_𝒞) ⥤ D(g⁻¹𝒪_𝒞)`, the derived pullback `Lg^*` of **Stacks 06YY** being read over `g⁻¹𝒪_𝒞`.

It is obtained from the universal property of `Lg^*` read over `g⁻¹𝒪_𝒞`: since `Lg^*` is
computed by K-flat resolutions (**Stacks 06YS**, **Stacks 06YY**), it stays a left derived
functor after the exact restriction of scalars, and the degreewise unit, which lives on the
homotopy category, lifts uniquely. On a complex `K` it is the degreewise unit followed by the
comparison `Lg^*K ⟶ g^*K` (`derivedUnit_app_Q`).

## Main definitions

* `Deformation.ToposThickening.LiftingMorphismDerived.invImageDerived`: the inverse image on
  derived categories.
* `.restrictDerived`: the restriction of scalars along `g^♯` on derived categories, with
  `.restrictComplex` and `.restrictDerivedFactors` its action on complexes and the factorization
  `Q ⋙ restrictDerived g ≅ restrictComplex g ⋙ Q`.
* `.pullbackUnitComplex`: the degreewise unit `g⁻¹K ⟶ g^*K` on a complex.
* `.derivedUnit`: the derived unit `g⁻¹ ⟶ Lg^*`.

## Main results

* `.isLeftDerivedFunctor_derivedPullback_comp_restrictDerived`: `Lg^*` followed by restriction
  of scalars is still a left derived functor.
* `.derivedUnit_app_Q`: the derived unit at a complex, followed by the comparison
  `Lg^*K ⟶ g^*K`, is the degreewise unit.

## References

* [Stacks Project, Tag 0GQ7](https://stacks.math.columbia.edu/tag/0GQ7)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open _root_.Stacks.AlgebraicGeometry (RingedSite RingedToposHom)
open Stacks.Sheaves.ToposPushforward (inverseImageCommRingFunctor)
open Stacks.Sheaves.RingedToposModules (inverseImageModules extendScalarsFSharp fSharpCommRing)
open Stacks.Cohomology.DerivedPullbackOfToposHom
open Stacks.Cohomology.DerivedPullbackPushforwardAdjunction (IsKFlat hasResolutions_isKFlat)
open _root_.Stacks.Deformation.ToposThickening.InverseImageExtension (invImage baseIso
  comp_fSharpInverseImage_eq)
open _root_.Stacks.AlgebraicGeometry.SheafOfModules (underlyingRingHomOfSite)

universe u v' u' w'

attribute [local instance 10000] HasDerivedCategory.standard

namespace Deformation.ToposThickening.LiftingMorphismDerived

variable {X Y : RingedSite.{u, u, u}} {B : RingedSite.{u', v', w'}}
  [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget RingCat.{u})]
  [B.J.HasSheafCompose (forget RingCat.{w'})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [B.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

variable (g : RingedToposHom Y X)

/-! ### The two exact functors on derived categories -/

/-- **The inverse image on derived categories** `g⁻¹ : D(𝒪_𝒞) ⥤ D(g⁻¹𝒪_𝒞)`, induced by the
exact inverse image of sheaves of modules. -/
abbrev _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImageDerived :
    DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ⥤
      DerivedCategory (SheafOfModules.{u} (Stacks.Sheaves.ToposPushforward.inverseImageRingSheaf
        g.toToposHom (Stacks.SheafOfModules.Tensor.ringSheaf X.O))) :=
  (inverseImageModules g.toToposHom (Stacks.SheafOfModules.Tensor.ringSheaf X.O)).mapDerivedCategory

/-- **The restriction of scalars along `g^♯` on derived categories**
`D(𝒪_𝒟) ⥤ D(g⁻¹𝒪_𝒞)`, induced by the exact right adjoint `restrictAlong g` of
`extendRestrictAdjunction g`. -/
abbrev _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived :
    DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)) ⥤
      DerivedCategory (SheafOfModules.{u} (Stacks.Sheaves.ToposPushforward.inverseImageRingSheaf
        g.toToposHom (Stacks.SheafOfModules.Tensor.ringSheaf X.O))) :=
  (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictAlong g).mapDerivedCategory

/-- The restriction of scalars along `g^♯` on complexes, `C(𝒪_𝒟) ⥤ C(g⁻¹𝒪_𝒞)`, its source
and target spelled as those of `Lg^*` and of the inverse image. -/
abbrev _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictComplex :
    CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (Stacks.Sheaves.ToposPushforward.inverseImageRingSheaf
        g.toToposHom (Stacks.SheafOfModules.Tensor.ringSheaf X.O))) ℤ :=
  (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictAlong g).mapHomologicalComplex (ComplexShape.up ℤ)

/-- `restrictDerived g` is induced by `restrictComplex g`:
`Q ⋙ restrictDerived g ≅ restrictComplex g ⋙ Q` (`Functor.mapDerivedCategoryFactors`). -/
def _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerivedFactors :
    DerivedCategory.Q ⋙ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g ≅ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictComplex g ⋙ DerivedCategory.Q :=
  (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictAlong g).mapDerivedCategoryFactors

/-! ### The degreewise unit -/

/-- **The degreewise unit `g⁻¹K ⟶ g^*K`** on a complex `K` of `𝒪_𝒞`-modules, read over
`g⁻¹𝒪_𝒞`: in each degree the unit `g⁻¹Kⁱ ⟶ 𝒪_𝒟 ⊗_{g⁻¹𝒪_𝒞} g⁻¹Kⁱ` of
`extendRestrictAdjunction g`. -/
def _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitComplex
    (K : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    ((inverseImageModules g.toToposHom
        (Stacks.SheafOfModules.Tensor.ringSheaf X.O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K ⟶
      (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictComplex g).obj
        ((g.toRingedToposModulesHom.pullbackModules.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) where
  f i := (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.extendRestrictAdjunction g).unit.app
    ((inverseImageModules g.toToposHom (Stacks.SheafOfModules.Tensor.ringSheaf X.O)).obj (K.X i))
  comm' i j _ := ((Stacks.Deformation.ToposThickening.LiftingMorphismDerived.extendRestrictAdjunction g).unit.naturality
    ((inverseImageModules g.toToposHom (Stacks.SheafOfModules.Tensor.ringSheaf X.O)).map
      (K.d i j))).symm

/-- The degreewise unit, as a natural transformation of functors on complexes. -/
def _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitNat :
    (inverseImageModules g.toToposHom
        (Stacks.SheafOfModules.Tensor.ringSheaf X.O)).mapHomologicalComplex
        (ComplexShape.up ℤ) ⟶
      g.toRingedToposModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictComplex g where
  app K := Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitComplex g K
  naturality _ _ φ := HomologicalComplex.hom_ext _ _ fun i ↦
    (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.extendRestrictAdjunction g).unit.naturality
      ((inverseImageModules g.toToposHom (Stacks.SheafOfModules.Tensor.ringSheaf X.O)).map (φ.f i))

omit [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The degreewise unit is natural in the complex. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitComplex_naturality
    {K L : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (φ : K ⟶ L) :
    ((inverseImageModules g.toToposHom
        (Stacks.SheafOfModules.Tensor.ringSheaf X.O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map φ ≫ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitComplex g L =
      Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitComplex g K ≫
        (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictComplex g).map
          ((g.toRingedToposModulesHom.pullbackModules.mapHomologicalComplex
            (ComplexShape.up ℤ)).map φ) :=
  (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitNat g).naturality φ

/-! ### `Lg^*` read over `g⁻¹𝒪_𝒞` -/

/-- The derived pullback `Lg^*`, followed by restriction of scalars along `g^♯`, is a left
derived functor of degreewise pullback followed by restriction of scalars: `Lg^*` is computed by
K-flat resolutions (Stacks 06YS, 06YY), so it is absolute. -/
instance _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.isLeftDerivedFunctor_derivedPullback_comp_restrictDerived :
    (derivedPullback g ⋙ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g).IsLeftDerivedFunctor
      ((Functor.associator DerivedCategory.Qh (derivedPullback g) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g)).inv ≫
        Functor.whiskerRight (derivedPullbackComparison g) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g))
      (quasiIsoTarget (Y := X)) :=
  Stacks.CategoryTheory.LeftDerivedByResolutions.isLeftDerivedFunctor_comp_of_resolutions _ (IsKFlat (Y := X))
    (fun M ↦ hasResolutions_isKFlat (Y := X) M) (pullbackOnHomotopy g)
    (fun s hs hM hN ↦ pullbackInvertsQuasiIso_isKFlat g s hs hM hN) DerivedCategory.Qh _ _ _

/-- The degreewise pullback on the homotopy category, followed by localization, read on
complexes: it is degreewise pullback followed by `Q`. -/
def _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackOnHomotopyQuotientIso :
    HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ pullbackOnHomotopy g ≅
      g.toRingedToposModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (g.toModulesHom.pullbackModules.mapHomotopyCategoryFactors (ComplexShape.up ℤ))
      DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      (g.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.quotientCompQhIso _) ≪≫
    Functor.isoWhiskerRight (NatIso.mapHomologicalComplex (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackModulesIso g)
      (ComplexShape.up ℤ)) DerivedCategory.Q

/-- `derivedPullbackComparisonNat` is the counit `derivedPullbackComparison g` of `Lg^*`,
restricted to complexes and read through `pullbackOnHomotopyQuotientIso`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedPullbackComparisonNat_eq :
    Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedPullbackComparisonNat g =
      Functor.whiskerRight (DerivedCategory.quotientCompQhIso _).inv (derivedPullback g) ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (HomotopyCategory.quotient _ (ComplexShape.up ℤ))
          (derivedPullbackComparison g) ≫
        (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackOnHomotopyQuotientIso g).hom := by
  have h : Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedPullbackComparisonNat g =
      Functor.whiskerRight (DerivedCategory.quotientCompQhIso _).inv (derivedPullback g) ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (HomotopyCategory.quotient _ (ComplexShape.up ℤ))
          (derivedPullbackComparison g) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight
          (g.toModulesHom.pullbackModules.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom
          DerivedCategory.Qh ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft
          (g.toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ))
          (DerivedCategory.quotientCompQhIso _).hom ≫
        Functor.whiskerRight (NatIso.mapHomologicalComplex (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackModulesIso g)
          (ComplexShape.up ℤ)).hom DerivedCategory.Q :=
    rfl
  rw [h]
  congr 2

/-- The comparison `Lg^*K ⟶ g^*K` is the counit of `Lg^*` at `K`, read through
`pullbackOnHomotopyQuotientIso`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedPullbackComparisonComplex_eq
    (K : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedPullbackComparisonComplex g K =
      (derivedPullback g).map ((DerivedCategory.quotientCompQhIso _).inv.app K) ≫
        (derivedPullbackComparison g).app ((HomotopyCategory.quotient _ _).obj K) ≫
        (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackOnHomotopyQuotientIso g).hom.app K := by
  rw [Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedPullbackComparisonComplex, Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedPullbackComparisonNat_eq]
  simp

/-! ### The derived unit -/

/-- The degreewise unit, localized and read on complexes through the factorizations of the two
exact functors and of `Lg^*`'s target: the natural transformation whose lift along `Lg^*` is the
derived unit. -/
def _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitQuotientNat :
    HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ (DerivedCategory.Qh ⋙ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImageDerived g) ⟶
      HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙
        (pullbackOnHomotopy g ⋙ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g) :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (DerivedCategory.quotientCompQhIso _).hom (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImageDerived g) ≫
    (inverseImageModules g.toToposHom
      (Stacks.SheafOfModules.Tensor.ringSheaf X.O)).mapDerivedCategoryFactors.hom ≫
    Functor.whiskerRight (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitNat g) DerivedCategory.Q ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft
      (g.toRingedToposModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ))
      (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerivedFactors g).inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackOnHomotopyQuotientIso g).inv (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g) ≫
    (Functor.associator _ _ _).hom

/-- The degreewise unit on the homotopy category, localized:
`Qh ⋙ g⁻¹ ⟶ (Qh ∘ g^*) ⋙ restriction`. -/
def _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitHomotopyNat :
    DerivedCategory.Qh ⋙ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImageDerived g ⟶ pullbackOnHomotopy g ⋙ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g :=
  CategoryTheory.Quotient.natTransLift _ (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitQuotientNat g)

/-- `pullbackUnitHomotopyNat` on the homotopy class of a complex. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitHomotopyNat_app
    (K : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitHomotopyNat g).app ((HomotopyCategory.quotient _ _).obj K) =
      (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitQuotientNat g).app K :=
  rfl

/-- **The derived unit `g⁻¹ ⟶ Lg^*`**, of functors `D(𝒪_𝒞) ⥤ D(g⁻¹𝒪_𝒞)`, the derived pullback
being read over `g⁻¹𝒪_𝒞` by restriction of scalars along `g^♯`: the lift along the left
derived functor `Lg^*` of the degreewise unit of extension and restriction of scalars. -/
def _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedUnit : Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImageDerived g ⟶ derivedPullback g ⋙ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g :=
  (derivedPullback g ⋙ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g).leftDerivedLift
    ((Functor.associator DerivedCategory.Qh (derivedPullback g) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g)).inv ≫
      Functor.whiskerRight (derivedPullbackComparison g) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g))
    (quasiIsoTarget (Y := X)) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImageDerived g) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitHomotopyNat g)

/-- The derived unit on the homotopy class of a complex, followed by the counit of `Lg^*`. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedUnit_app_Qh
    (K : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedUnit g).app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K)) ≫
      (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g).map
        ((derivedPullbackComparison g).app ((HomotopyCategory.quotient _ _).obj K)) =
      (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitQuotientNat g).app K := by
  have h := Functor.leftDerived_fac_app (derivedPullback g ⋙ Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g)
    ((Functor.associator DerivedCategory.Qh (derivedPullback g) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g)).inv ≫
      Functor.whiskerRight (derivedPullbackComparison g) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g))
    (quasiIsoTarget (Y := X)) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImageDerived g) (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitHomotopyNat g)
    ((HomotopyCategory.quotient _ _).obj K)
  rw [Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitHomotopyNat_app] at h
  simpa [Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedUnit] using h

/-- **The derived unit on a complex** `K` of `𝒪_𝒞`-modules: followed by the comparison
`Lg^*K ⟶ g^*K`, it is the degreewise unit `g⁻¹K ⟶ g^*K` of extension and restriction of
scalars along `g^♯`, read through the factorizations `Q ⋙ g⁻¹ ≅ g⁻¹ ⋙ Q` and
`Q ⋙ restriction ≅ restriction ⋙ Q` of the two exact functors. -/
theorem _root_.Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedUnit_app_Q
    (K : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    (inverseImageModules g.toToposHom
        (Stacks.SheafOfModules.Tensor.ringSheaf X.O)).mapDerivedCategoryFactors.inv.app K ≫
      (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedUnit g).app (DerivedCategory.Q.obj K) ≫
      (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g).map (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedPullbackComparisonComplex g K) ≫
      (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerivedFactors g).hom.app
        ((g.toRingedToposModulesHom.pullbackModules.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) =
      DerivedCategory.Q.map (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitComplex g K) := by
  have h1 : (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedUnit g).app (DerivedCategory.Q.obj K) ≫
      (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.restrictDerived g).map ((derivedPullback g).map
        ((DerivedCategory.quotientCompQhIso _).inv.app K)) =
      (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.invImageDerived g).map ((DerivedCategory.quotientCompQhIso _).inv.app K) ≫
        (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedUnit g).app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K)) :=
    ((Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedUnit g).naturality _).symm
  rw [Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedPullbackComparisonComplex_eq]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% (Stacks.Deformation.ToposThickening.LiftingMorphismDerived.derivedUnit_app_Qh g K)]
  simp only [Stacks.Deformation.ToposThickening.LiftingMorphismDerived.pullbackUnitQuotientNat, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.id_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
  exact Category.comp_id _

end Deformation.ToposThickening.LiftingMorphismDerived

end
