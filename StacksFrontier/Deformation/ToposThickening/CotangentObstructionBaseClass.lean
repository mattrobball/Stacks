module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoextendScalarsKInjective
public import StacksFrontier.CategoryTheory.Sites.Modules.InternalHomAndFlatness.NaiveCotangentExtClass
public import StacksFrontier.CategoryTheory.Sites.Modules.InternalHomAndFlatness.NaiveCotangentSquare
public import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseTowerSheafification
public import StacksFrontier.Deformation.ToposThickening.CotangentObstructionBaseChange
public import StacksFrontier.Deformation.ToposThickening.CotangentObstructionHomology
public import StacksFrontier.Deformation.ToposThickening.CotangentObstructionNaiveSquare

/-!
# Maps out of the first vertex of the fundamental triangle of a quotient into `G[1]`

Let `g : A' ⟶ A` be a locally surjective homomorphism of sheaves of commutative rings on a site,
with kernel `I`, let `h : A ⟶ O` be a further homomorphism and `G` a sheaf of `O`-modules. The
first vertex `L_{A/A'} ⊗_A O` of the fundamental triangle of `A' ⟶ A ⟶ O` (Tag 08SZ) lies in
degrees `≤ -1` with `H^{-1} = (I/I²) ⊗_A O`, so maps from it to `G[1]` are the `A`-linear maps
`I/I² ⟶ G`. This file constructs that identification.

## Main definitions

* `Deformation.ToposThickening.CotangentObstruction.baseExtEquiv`: maps
  `L_{A/A'} ⊗_A O ⟶ G[1]` in the derived category are `A`-linear maps `I/I² ⟶ G`.

## Main results

* `Deformation.ToposThickening.CotangentObstruction.homologyMap_towerCotangentNaive_homologyToX`:
  the first morphism of the fundamental triangle on `H^{-1}`, read in the naive cotangent complex
  of the presentation by `P₀`.
* `Deformation.ToposThickening.CotangentObstruction.baseExtEquiv_Q_map_towerNaiveMap_comp`: the map
  `I/I² ⟶ G` attached to a map out of `NL_{O/A'}` through the first morphism of the triangle.

## References

* [Stacks Project, Tag 08SZ](https://stacks.math.columbia.edu/tag/08SZ)
* [Stacks Project, Tag 06XS](https://stacks.math.columbia.edu/tag/06XS)
-/

namespace Stacks
attribute [local instance high]
  CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat
  CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat

@[expose] public section

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite Simplicial

universe u v w

namespace Deformation.ToposThickening.CotangentObstruction

open _root_.CategoryTheory.Sheaf

/-! ### The comparison `L ⟶ NL` in degree `-1` -/

section Comparison


variable {C' : Type u} [Category.{v} C'] {J' : GrothendieckTopology C'}
  {B D : Sheaf J' CommRingCat.{max u v w}} (f : B ⟶ D)

/-- The inverse of the degree `-1` identification of the canonical conormal sequence, followed by
the `eqToHom` into the naive cotangent complex, is the identity. -/
private theorem doubleXIso₀_inv_comp_eqToHom :
    (HomologicalComplex.doubleXIso₀
      (Stacks.SheafOfModules.canonicalConormalSequence.{v, u, max u v w, u} J' B D f).f
        ComplexShape.upIntRelNegOneZero).inv ≫
      eqToHom (Stacks.SheafOfModules.naiveCotangentComplex_X_negOne.{v, u, max u v w, u}
        J' B D f) = 𝟙 _ :=
  (eqToHom_trans (dite_eq_left rfl).symm _).trans (eqToHom_refl _ _)

/-- In degree `-1` the comparison `L_{D/B} ⟶ NL_{D/B}` into the naive cotangent complex of the
canonical presentation is the comparison into the naive cotangent complex of the presentation by
`P₀`, read through `P₀ ≅ B[D]`. -/
theorem canonicalNaiveComparison_f_negOne_comp_doubleXIso₀ :
    (CategoryTheory.Sheaf.canonicalNaiveComparison.{u, v, w} J' f).f (-1) ≫
        eqToHom (Stacks.SheafOfModules.naiveCotangentComplex_X_negOne.{v, u, max u v w, u}
          J' B D f) =
      (CategoryTheory.Sheaf.cotangentComplex_degreeIso.{u, v, w} J' f 1).hom ≫ CategoryTheory.Sheaf.naiveComparisonNegOne J' f ≫
        (CategoryTheory.Sheaf.naiveConormalIso J' f).hom := by
  rw [CategoryTheory.Sheaf.canonicalNaiveComparison, HomologicalComplex.comp_f, CategoryTheory.Sheaf.naiveComparison_f_negOne,
    CategoryTheory.Sheaf.naiveCotangentComplexIsoCanonical, HomologicalComplex.doubleIsoOfIso_hom,
    HomologicalComplex.doubleMap_f₀]
  have key : ∀ {P Q R S T U : CategoryTheory.Sheaf.targetModules.{u, v, w} J' D} (a : P ⟶ Q) (b : Q ⟶ R)
      (x : R ⟶ S) (x' : S ⟶ R) (c : R ⟶ T) (y : T ⟶ U) (y' : U ⟶ T),
      x ≫ x' = 𝟙 _ → y ≫ y' = 𝟙 _ → (((a ≫ b) ≫ x) ≫ x' ≫ c ≫ y) ≫ y' = a ≫ b ≫ c := by
    intro _ _ _ _ _ _ a b x x' c y y' hx hy
    simp only [Category.assoc, reassoc_of% hx, hy, Category.comp_id]
  exact key _ _ _ _ _ _ _ (Iso.inv_hom_id _) (doubleXIso₀_inv_comp_eqToHom.{u, v, w} f)

/-- In degree `-1` the identification of the naive cotangent complexes of the presentations by
`P₀` and by `B[D]` is the identification of their conormal sheaves along `P₀ ≅ B[D]`. -/
theorem naiveCotangentComplexIsoCanonical_hom_f_negOne :
    (CategoryTheory.Sheaf.naiveCotangentComplexIsoCanonical.{u, v, w} J' f).hom.f (-1) ≫
        eqToHom (Stacks.SheafOfModules.naiveCotangentComplex_X_negOne.{v, u, max u v w, u}
          J' B D f) =
      (CategoryTheory.Sheaf.naiveCotangentComplexXNegOneIso.{u, v, w} J' f).hom ≫ (CategoryTheory.Sheaf.naiveConormalIso J' f).hom := by
  rw [CategoryTheory.Sheaf.naiveCotangentComplexIsoCanonical, HomologicalComplex.doubleIsoOfIso_hom,
    HomologicalComplex.doubleMap_f₀]
  have key : ∀ {P Q R S : CategoryTheory.Sheaf.targetModules.{u, v, w} J' D} (a : P ⟶ Q) (c : Q ⟶ R) (x : R ⟶ S)
      (y : S ⟶ R), x ≫ y = 𝟙 _ → (a ≫ c ≫ x) ≫ y = a ≫ c := by
    intro _ _ _ _ a c x y hxy
    rw [Category.assoc, Category.assoc, hxy, Category.comp_id]
  exact key _ _ _ _ (doubleXIso₀_inv_comp_eqToHom.{u, v, w} f)

/-- The degree `-1` comparison `L_{D/B} ⟶ I/I²`, restricted to the cycles of `L_{D/B}`, is killed
by the conormal map of the presentation by `P₀`. -/
theorem iCycles_comp_naiveComparisonNegOne_comp_f :
    haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J'
    haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J'
    (CategoryTheory.Sheaf.cotangentComplex.{u, v, w} J' f).iCycles (-1) ≫
        (CategoryTheory.Sheaf.cotangentComplex_degreeIso.{u, v, w} J' f 1).hom ≫ CategoryTheory.Sheaf.naiveComparisonNegOne J' f ≫
          (CategoryTheory.Sheaf.naiveSequence J' f).f = 0 := by
  have := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J'
  have := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J'
  have hcomm := (CategoryTheory.Sheaf.naiveComparison.{u, v, w} J' f).comm (-1) 0
  rw [CategoryTheory.Sheaf.naiveComparison_f_negOne] at hcomm
  have hd : (CategoryTheory.Sheaf.naiveCotangentComplex.{u, v, w} J' f).d (-1) 0 =
      (CategoryTheory.Sheaf.naiveCotangentComplexXNegOneIso.{u, v, w} J' f).hom ≫ (CategoryTheory.Sheaf.naiveSequence J' f).f ≫
        (CategoryTheory.Sheaf.naiveCotangentComplexXZeroIso.{u, v, w} J' f).inv :=
    HomologicalComplex.double_d _ _ (by decide)
  rw [hd] at hcomm
  have key : (CategoryTheory.Sheaf.cotangentComplex_degreeIso.{u, v, w} J' f 1).hom ≫ CategoryTheory.Sheaf.naiveComparisonNegOne J' f ≫
      (CategoryTheory.Sheaf.naiveSequence J' f).f = (CategoryTheory.Sheaf.cotangentComplex.{u, v, w} J' f).d (-1) 0 ≫
        (CategoryTheory.Sheaf.naiveComparison.{u, v, w} J' f).f 0 ≫
          (CategoryTheory.Sheaf.naiveCotangentComplexXZeroIso.{u, v, w} J' f).hom := by
    rw [← reassoc_of% hcomm]
    simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [key, HomologicalComplex.iCycles_d_assoc, zero_comp]

/-- The base map `B ⟶ P₀` of the standard resolution followed by its augmentation is `f`. -/
theorem resolutionBase_comp_resolutionAugmentation :
    CategoryTheory.Sheaf.resolutionBase.{u, v, w} J' f (op ⦋0⦌) ≫ CategoryTheory.Sheaf.resolutionAugmentation J' f (op ⦋0⦌) = f :=
  Under.w ((CategoryTheory.Sheaf.standardResolution.{v, u, w} J' f).hom.app (op ⦋0⦌))

variable [Presheaf.IsLocallySurjective J' f.hom]
  [J'.WEqualsLocallyBijective CommRingCat.{max u v w}]

/-- **`H^{-1}(L_{D/B}) = I/I²` on cycles.** A cycle of `L_{D/B}` in degree `-1`, read in the
conormal sheaf of `P₀ ⟶ D` through `H^{-1}(L_{D/B}) = I/I²` and the base map `B ⟶ P₀`, is its
image under the comparison `L_{D/B} ⟶ NL_{D/B}`. -/
theorem homologyπ_conormalIso_hom_conormalSheafMapOfFac :
    haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J'
    haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J'
    (CategoryTheory.Sheaf.cotangentComplex.{u, v, w} J' f).homologyπ (-1) ≫
        (CategoryTheory.Sheaf.cotangentComplexHomologyNegOneIsoConormal.{u, v, w} J' f).hom ≫
          Stacks.Sites.Conormal.conormalSheafMapOfFac.{v, u, max u v w, u} J' D B
            (CategoryTheory.Sheaf.resolutionTerm.{u, v, w} J' f (op ⦋0⦌)) f (CategoryTheory.Sheaf.resolutionAugmentation J' f (op ⦋0⦌))
            (CategoryTheory.Sheaf.resolutionBase.{u, v, w} J' f (op ⦋0⦌))
            (resolutionBase_comp_resolutionAugmentation f) =
      (CategoryTheory.Sheaf.cotangentComplex.{u, v, w} J' f).iCycles (-1) ≫
        (CategoryTheory.Sheaf.cotangentComplex_degreeIso.{u, v, w} J' f 1).hom ≫ CategoryTheory.Sheaf.naiveComparisonNegOne J' f := by
  have := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J'
  have := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J'
  have gen :=
    Stacks.SheafOfModules.naiveCotangentHomologyNegOneIsoConormal_hom_conormalSheafMapOfFac.{v,
    u, max u v w, u} J' B D f _ (CategoryTheory.Sheaf.resolutionBase.{u, v, w} J' f (op ⦋0⦌))
    (CategoryTheory.Sheaf.resolutionAugmentation J' f (op ⦋0⦌)) (resolutionBase_comp_resolutionAugmentation f)
    (CategoryTheory.Sheaf.resolutionZeroIsoFreeAlgebra J' f)
    (CategoryTheory.Sheaf.resolutionZeroIsoFreeAlgebra_hom_comp_canonicalPresentation J' f)
    (CategoryTheory.Sheaf.resolutionBase_comp_resolutionZeroIsoFreeAlgebra_hom J' f)
  have hS := canonicalNaiveComparison_f_negOne_comp_doubleXIso₀.{u, v, w} (J' := J') f
  refine (Iso.cancel_iso_hom_right _ _ (CategoryTheory.Sheaf.naiveConormalIso J' f)).1 ?_
  refine Eq.trans ?_ (congrArg ((CategoryTheory.Sheaf.cotangentComplex.{u, v, w} J' f).iCycles (-1) ≫ ·) hS)
  refine Eq.trans ?_ (HomologicalComplex.homologyπ_homologyMap_homologyToX_assoc _ _
    (Stacks.SheafOfModules.naiveCotangentComplex_d_prev_negOne.{v, u, max u v w, u} J' B D f) _)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) gen)

end Comparison

/-! ### Restriction of scalars is exact -/

section Exactness

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {B B' : Sheaf J CommRingCat.{max u v w}} (b : B ⟶ B')

/-- Restriction of scalars along a map of sheaves of commutative rings preserves finite limits:
it commutes with the forgetful functors to sheaves of abelian groups. -/
instance preservesFiniteLimits_squareRestrict :
    PreservesFiniteLimits (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J b) :=
  haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J
  haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J
  preservesFiniteLimits_of_reflects_of_preserves _
    (SheafOfModules.toSheaf (Stacks.SheafOfModules.Tensor.ringSheaf B))

/-- Restriction of scalars along a map of sheaves of commutative rings preserves finite
colimits: it commutes with the forgetful functors to sheaves of abelian groups. -/
instance preservesFiniteColimits_squareRestrict :
    PreservesFiniteColimits (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J b) :=
  haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J
  haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J
  haveI : PreservesFiniteColimits (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J b ⋙
      SheafOfModules.toSheaf.{max u v w} (Stacks.SheafOfModules.Tensor.ringSheaf B)) :=
    Stacks.SheafOfModules.instPreservesFiniteColimitsToSheaf.{max u v w}
      (Stacks.SheafOfModules.Tensor.ringSheaf B')
  preservesFiniteColimits_of_reflects_of_preserves _
    (SheafOfModules.toSheaf (Stacks.SheafOfModules.Tensor.ringSheaf B))

/-- The comparison of `H^{-1}` with restriction of scalars is compatible with the inclusions of
`H^{-1}` into the terms in degree `-1`, for a complex with no differential into degree `-1`. -/
@[reassoc]
theorem homologyMapIso_hom_map_homologyToX (K : CochainComplex (CategoryTheory.Sheaf.targetModules.{u, v, w} J B') ℤ)
    (hK : K.d ((ComplexShape.up ℤ).prev (-1)) (-1) = 0)
    (hRK : (((CategoryTheory.Sheaf.squareRestrict.{u, v, w} J b).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d
      ((ComplexShape.up ℤ).prev (-1)) (-1) = 0) :
    haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J
    haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J
    (CategoryTheory.ShortComplex.homologyMapIsoOfLeftHomologyData (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J b)
        (K.sc (-1)).leftHomologyData).hom ≫
      (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J b).map ((Root.HomologicalComplex.homologyToX K (-1) hK)) =
    (Root.HomologicalComplex.homologyToX (((CategoryTheory.Sheaf.squareRestrict.{u, v, w} J b).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (-1) hRK) := by
  have := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J
  have := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J
  refine (cancel_epi ((((CategoryTheory.Sheaf.squareRestrict.{u, v, w} J b).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K).homologyπ (-1))).1 ?_
  have e1 := CategoryTheory.ShortComplex.homologyπ_comp_homologyMapIsoOfLeftHomologyData_hom_assoc
    (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J b) (K.sc (-1)).leftHomologyData
    ((CategoryTheory.Sheaf.squareRestrict.{u, v, w} J b).map ((Root.HomologicalComplex.homologyToX K (-1) hK)))
  have e2 : (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J b).map (K.homologyπ (-1)) ≫
      (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J b).map ((Root.HomologicalComplex.homologyToX K (-1) hK)) =
      (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J b).map (K.iCycles (-1)) := by
    rw [← Functor.map_comp, HomologicalComplex.homologyπ_homologyToX]
  exact e1.trans ((congrArg _ e2).trans
    ((CategoryTheory.ShortComplex.cyclesMapIsoOfLeftHomologyData_hom_comp_map_iCycles _ _).trans
      (HomologicalComplex.homologyπ_homologyToX
        (((CategoryTheory.Sheaf.squareRestrict.{u, v, w} J b).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (-1) hRK).symm))

end Exactness

/-! ### The first morphism of the fundamental triangle in degree `-1` -/

section Tower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A' A O : Sheaf J CommRingCat.{max u v w}} (g : A' ⟶ A) (h : A ⟶ O)

/-- The map of standard resolutions attached to the square `(𝟙 A', h)` from `g` to `g ≫ h`. -/
noncomputable abbrev towerSquare : CategoryTheory.Sheaf.ResolutionSquareMap.{u, v, w} J g (g ≫ h) (𝟙 A') h :=
  CategoryTheory.Sheaf.towerBaseChangeSquare.{u, v, w} J g h

/-- The map of conormal sheaves of the degree-zero presentations along the tower square. -/
noncomputable abbrev towerZeroConormal :=
  Stacks.Sites.Conormal.conormalSheafMapOfSquare.{v, u, max u v w, u} J
    (CategoryTheory.Sheaf.resolutionTerm.{u, v, w} J g (op ⦋0⦌)) (CategoryTheory.Sheaf.resolutionTerm.{u, v, w} J (g ≫ h) (op ⦋0⦌)) A O
    (CategoryTheory.Sheaf.resolutionAugmentation J g (op ⦋0⦌)) (CategoryTheory.Sheaf.resolutionAugmentation J (g ≫ h) (op ⦋0⦌))
    ((towerSquare g h).resolution (op ⦋0⦌)) h
    ((towerSquare g h).resolution_augmentation (op ⦋0⦌))

/-- **The first morphism of the fundamental triangle, followed by the comparison with the naive
cotangent complex, in degree `-1`.** Its transpose along extension of scalars, followed by the
comparison `L_{O/A'} ⟶ NL_{O/A'}` of the presentation by `P₀`, is in degree `-1` the comparison
of `L_{A/A'}` followed by the map of conormal sheaves of the degree-zero presentations. -/
theorem towerCotangentNaive_f_negOne :
    (CategoryTheory.Sheaf.squareCotangentComplexMap (towerSquare g h) ≫
        ((CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (CategoryTheory.Sheaf.naiveComparison.{u, v, w} J (g ≫ h))).f (-1) ≫
      (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h).map (CategoryTheory.Sheaf.naiveCotangentComplexXNegOneIso.{u, v, w} J (g ≫ h)).hom =
    ((CategoryTheory.Sheaf.cotangentComplex_degreeIso.{u, v, w} J g 1).hom ≫ CategoryTheory.Sheaf.naiveComparisonNegOne J g) ≫
      towerZeroConormal g h := by
  have hu : (CategoryTheory.Sheaf.squareCotangentComplexMap (towerSquare g h)).f (-1) =
      (CategoryTheory.Sheaf.cotangentComplex_degreeIso.{u, v, w} J g 1).hom ≫
        CategoryTheory.Sheaf.squareCotangentTermMap (towerSquare g h) (op ⦋1⦌) ≫
          (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h).map
            (CategoryTheory.Sheaf.cotangentComplex_degreeIso.{u, v, w} J (g ≫ h) 1).inv :=
    CategoryTheory.Sheaf.squareCotangentComplexMap_f _ 1
  have hs := CategoryTheory.Sheaf.squareCotangentTermMap_comp_naiveComparisonNegOne (towerSquare g h)
  rw [HomologicalComplex.comp_f, Category.assoc]
  change _ ≫ (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h).map _ ≫ (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h).map _ = _
  rw [← Functor.map_comp, CategoryTheory.Sheaf.naiveComparison_f_negOne, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, hu, Category.assoc, Category.assoc, Functor.map_comp,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact (congrArg _ hs).trans (Category.assoc _ _ _).symm

/-- The naive cotangent complex of `P₀ ⟶ O`, with scalars restricted to `A`, has no
differential into degree `-1`. -/
theorem restrictedNaive_d_prev_negOne :
    (((CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CategoryTheory.Sheaf.naiveCotangentComplex.{u, v, w} J (g ≫ h))).d ((ComplexShape.up ℤ).prev (-1)) (-1) =
      0 := by
  rw [Functor.mapHomologicalComplex_obj_d,
    (CategoryTheory.Sheaf.naiveCotangentComplex_isZero_X.{u, v, w} J (g ≫ h) _ (by simp) (by simp)).eq_of_src
      ((CategoryTheory.Sheaf.naiveCotangentComplex.{u, v, w} J (g ≫ h)).d _ _) 0, Functor.map_zero]

variable [Presheaf.IsLocallySurjective J g.hom] [J.WEqualsLocallyBijective CommRingCat.{max u v w}]

/-- **The first morphism of the fundamental triangle on `H^{-1}`.** Its transpose along extension
of scalars, followed by the comparison with the naive cotangent complex of the presentation by
`P₀`, sends a class of `H^{-1}(L_{A/A'}) = I/I²` to the class in the conormal sheaf of
`P₀ ⟶ O` of its image under the base map `A' ⟶ P₀` of `g` and the map of standard resolutions. -/
theorem homologyMap_towerCotangentNaive_homologyToX :
    haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J
    haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J
    HomologicalComplex.homologyMap (CategoryTheory.Sheaf.squareCotangentComplexMap (towerSquare g h) ≫
        ((CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (CategoryTheory.Sheaf.naiveComparison.{u, v, w} J (g ≫ h))) (-1) ≫
      (Root.HomologicalComplex.homologyToX (((CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (CategoryTheory.Sheaf.naiveCotangentComplex.{u, v, w} J (g ≫ h))) (-1))
          (restrictedNaive_d_prev_negOne g h) ≫
        (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h).map
          (CategoryTheory.Sheaf.naiveCotangentComplexXNegOneIso.{u, v, w} J (g ≫ h)).hom =
    ((CategoryTheory.Sheaf.cotangentComplexHomologyNegOneIsoConormal.{u, v, w} J g).hom ≫
        Stacks.Sites.Conormal.conormalSheafMapOfFac.{v, u, max u v w, u} J A A'
          (CategoryTheory.Sheaf.resolutionTerm.{u, v, w} J g (op ⦋0⦌)) g (CategoryTheory.Sheaf.resolutionAugmentation J g (op ⦋0⦌))
          (CategoryTheory.Sheaf.resolutionBase.{u, v, w} J g (op ⦋0⦌))
          (resolutionBase_comp_resolutionAugmentation g)) ≫
      towerZeroConormal g h := by
  have := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J
  have := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J
  refine (cancel_epi ((CategoryTheory.Sheaf.cotangentComplex.{u, v, w} J g).homologyπ (-1))).1 ?_
  refine (HomologicalComplex.homologyπ_homologyMap_homologyToX_assoc _ _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (towerCotangentNaive_f_negOne g h)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _)
  exact congrArg (· ≫ towerZeroConormal g h)
    (homologyπ_conormalIso_hom_conormalSheafMapOfFac g).symm

end Tower

section Main

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.WEqualsLocallyBijective CommRingCat.{max u v w}]
  {A' A O : Sheaf J CommRingCat.{max u v w}} (g : A' ⟶ A) (h : A ⟶ O)
  [Presheaf.IsLocallySurjective J g.hom]
  [haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J;
    haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J;
    HasDerivedCategory (CategoryTheory.Sheaf.targetModules.{u, v, w} J O)] (G : CategoryTheory.Sheaf.targetModules.{u, v, w} J O)

/-- The degreewise base change `L_{A/A'} ⊗_A O`, as the image of the cotangent complex under
extension of scalars. -/
noncomputable abbrev baseChangedComplex : CochainComplex (CategoryTheory.Sheaf.targetModules.{u, v, w} J O) ℤ :=
  ((CategoryTheory.Sheaf.towerExtendScalars.{u, v, w} J h).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (CategoryTheory.Sheaf.cotangentComplex.{u, v, w} J g)

/-- The degreewise base change `L_{A/A'} ⊗_A O` lies in degrees `≤ -1` in the derived
category. -/
instance isLE_Q_obj_baseChangedComplex :
    haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J
    haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J
    (DerivedCategory.Q.obj (baseChangedComplex J g h)).IsLE (-1) :=
  haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J
  haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J
  haveI := CategoryTheory.Sheaf.isLE_Q_obj_baseChangedCotangentComplex.{u, v, w} J g h
  (DerivedCategory.TStructure.t.isLE_of_iso
    (DerivedCategory.Q.mapIso (CategoryTheory.Sheaf.towerExtendScalarsCotangentComplexIso.{u, v, w} J g h)).symm (-1))

/-- **Maps `L_{A/A'} ⊗_A O ⟶ G[1]` are the `A`-linear maps `I/I² ⟶ G`.** The map on `H^{-1}`
(Stacks 06XS), through `H^{-1}(L_{A/A'} ⊗_A O) = H^{-1}(L_{A/A'}) ⊗_A O`, transposed along
extension of scalars, and read through `H^{-1}(L_{A/A'}) = I/I²`. -/
noncomputable def baseExtEquiv :
    haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J
    haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J
    (DerivedCategory.Q.obj (baseChangedComplex J g h) ⟶
        ((DerivedCategory.singleFunctor _ 0).obj G)⟦(1 : ℤ)⟧) ≃
      (Stacks.Sites.Conormal.conormalSheaf.{v, u, max u v w, u} J A' A g ⟶
        (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h).obj G) :=
  haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J
  haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J
  (Equiv.ofBijective _ (DerivedCategory.bijective_negOneHomologyMap _ G)).trans
    ((((CategoryTheory.Sheaf.extendScalarsCotangentHomologyNegOneIso.{u, v, w} J g h).homCongr (Iso.refl G)).trans
      ((CategoryTheory.Sheaf.towerExtendRestrictAdjunction.{u, v, w} J h).homEquiv _ _)).trans
        ((CategoryTheory.Sheaf.cotangentComplexHomologyNegOneIsoConormal.{u, v, w} J g).homCongr (Iso.refl _)))

/-- The first morphism of the fundamental triangle of `A' ⟶ A ⟶ O`, read on the degreewise base
change and followed by the comparison with the naive cotangent complex of the presentation of `O`
by `P₀`. -/
noncomputable abbrev towerNaiveMap :
    baseChangedComplex J g h ⟶ CategoryTheory.Sheaf.naiveCotangentComplex.{u, v, w} J (g ≫ h) :=
  (CategoryTheory.Sheaf.towerExtendScalarsCotangentComplexIso.{u, v, w} J g h).hom ≫
    CategoryTheory.Sheaf.towerCotangentBaseChange.{u, v, w} J g h ≫ CategoryTheory.Sheaf.naiveComparison.{u, v, w} J (g ≫ h)

omit [J.WEqualsLocallyBijective CommRingCat] [Presheaf.IsLocallySurjective J g.hom]
  [haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J;
    haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J;
    HasDerivedCategory (CategoryTheory.Sheaf.targetModules J O)] in
/-- In each degree the first morphism of the fundamental triangle, read on the degreewise base
change, is the transpose of the map of base-changed differentials along the tower square. -/
theorem towerExtendScalarsCotangentComplexIso_hom_f_comp (j : ℤ) :
    (CategoryTheory.Sheaf.towerExtendScalarsCotangentComplexIso.{u, v, w} J g h).hom.f j ≫
        (CategoryTheory.Sheaf.towerCotangentBaseChange.{u, v, w} J g h).f j =
      ((CategoryTheory.Sheaf.towerExtendRestrictAdjunction.{u, v, w} J h).homEquiv _ _).symm
        ((CategoryTheory.Sheaf.squareCotangentComplexMap (towerSquare g h)).f j) :=
  (Category.assoc _ _ _).trans (CategoryTheory.Sheaf.towerCotangentBaseChange_f_eq_homEquiv_symm.{u, v, w} J g h j)

omit [J.WEqualsLocallyBijective CommRingCat] [Presheaf.IsLocallySurjective J g.hom]
  [haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J;
    haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J;
    HasDerivedCategory (CategoryTheory.Sheaf.targetModules J O)] in
/-- The transpose of `towerNaiveMap` in degree `-1`. -/
theorem homEquiv_towerNaiveMap_f (j : ℤ) :
    (CategoryTheory.Sheaf.towerExtendRestrictAdjunction.{u, v, w} J h).homEquiv _ _ ((towerNaiveMap J g h).f j) =
      (CategoryTheory.Sheaf.squareCotangentComplexMap (towerSquare g h) ≫
        ((CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (CategoryTheory.Sheaf.naiveComparison.{u, v, w} J (g ≫ h))).f j := by
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc,
    towerExtendScalarsCotangentComplexIso_hom_f_comp, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply]
  rfl

/-- **The class of a map out of `NL_{O/A'}` restricted to the base ideal, in the derived
category.** For `φ : NL_{O/A'} ⟶ G[1]`, the map `I/I² ⟶ G` attached to the composite of the
first morphism of the fundamental triangle with `L_{O/A'} ⟶ NL_{O/A'}` and `φ` is the map induced
on `H^{-1}` by the transpose of that first morphism, followed by the map `φ` induces on
`H^{-1}`. -/
theorem baseExtEquiv_Q_map_towerNaiveMap_comp
    (φ : haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J
      haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J
      DerivedCategory.Q.obj (CategoryTheory.Sheaf.naiveCotangentComplex.{u, v, w} J (g ≫ h)) ⟶
      ((DerivedCategory.singleFunctor _ 0).obj G)⟦(1 : ℤ)⟧) :
    haveI := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J
    haveI := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J
    baseExtEquiv J g h G (DerivedCategory.Q.map (towerNaiveMap J g h) ≫ φ) =
      (CategoryTheory.Sheaf.cotangentComplexHomologyNegOneIsoConormal.{u, v, w} J g).inv ≫
        HomologicalComplex.homologyMap (CategoryTheory.Sheaf.squareCotangentComplexMap (towerSquare g h) ≫
          ((CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h).mapHomologicalComplex (ComplexShape.up ℤ)).map
            (CategoryTheory.Sheaf.naiveComparison.{u, v, w} J (g ≫ h))) (-1) ≫
          (CategoryTheory.ShortComplex.homologyMapIsoOfLeftHomologyData (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h)
            ((CategoryTheory.Sheaf.naiveCotangentComplex.{u, v, w} J (g ≫ h)).sc (-1)).leftHomologyData).hom ≫
            (CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h).map
              (DerivedCategory.negOneHomologyMap _ G φ) := by
  have := CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, v, w} J
  have := CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, v, w} J
  have key := CategoryTheory.ShortComplex.homEquiv_homologyMapIso_inv_comp_homologyMap
    (CategoryTheory.Sheaf.towerExtendScalars.{u, v, w} J h) (CategoryTheory.Sheaf.cotangentNegOneData.{u, v, w} J g)
    (CategoryTheory.Sheaf.towerExtendRestrictAdjunction.{u, v, w} J h)
    ((CategoryTheory.Sheaf.naiveCotangentComplex.{u, v, w} J (g ≫ h)).sc (-1)).leftHomologyData
    ((HomologicalComplex.shortComplexFunctor _ _ (-1)).map (towerNaiveMap J g h))
    ((HomologicalComplex.shortComplexFunctor _ _ (-1)).map
      (CategoryTheory.Sheaf.squareCotangentComplexMap (towerSquare g h) ≫
        ((CategoryTheory.Sheaf.squareRestrict.{u, v, w} J h).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (CategoryTheory.Sheaf.naiveComparison.{u, v, w} J (g ≫ h))))
    (homEquiv_towerNaiveMap_f J g h (-1)).symm
  change (CategoryTheory.Sheaf.cotangentComplexHomologyNegOneIsoConormal.{u, v, w} J g).inv ≫
      (CategoryTheory.Sheaf.towerExtendRestrictAdjunction.{u, v, w} J h).homEquiv _ _
        ((CategoryTheory.Sheaf.extendScalarsCotangentHomologyNegOneIso.{u, v, w} J g h).inv ≫
          DerivedCategory.negOneHomologyMap _ G (DerivedCategory.Q.map (towerNaiveMap J g h) ≫ φ) ≫
            (Iso.refl G).hom) ≫ (Iso.refl _).hom = _
  have e1 : (CategoryTheory.Sheaf.extendScalarsCotangentHomologyNegOneIso.{u, v, w} J g h).inv ≫
      DerivedCategory.negOneHomologyMap _ G (DerivedCategory.Q.map (towerNaiveMap J g h) ≫ φ) ≫
        (Iso.refl G).hom =
      ((CategoryTheory.Sheaf.extendScalarsCotangentHomologyNegOneIso.{u, v, w} J g h).inv ≫
        HomologicalComplex.homologyMap (towerNaiveMap J g h) (-1)) ≫
          DerivedCategory.negOneHomologyMap _ G φ := by
    have aux : ∀ {X Y Z W : CategoryTheory.Sheaf.targetModules.{u, v, w} J O} (a : X ⟶ Y) (b : Y ⟶ W) (c : Y ⟶ Z)
        (d : Z ⟶ W), b = c ≫ d → a ≫ b ≫ 𝟙 W = (a ≫ c) ≫ d := by
      intro _ _ _ _ a b c d hb
      rw [hb, Category.comp_id, Category.assoc]
    exact aux _ _ _ _ (DerivedCategory.negOneHomologyMap_Q_map_comp _ G φ)
  refine congrArg (_ ≫ ·) ((Category.comp_id _).trans ?_)
  refine (congrArg ((CategoryTheory.Sheaf.towerExtendRestrictAdjunction.{u, v, w} J h).homEquiv _ _) e1).trans ?_
  refine (Adjunction.homEquiv_naturality_right _ _ _).trans ?_
  exact (congrArg (· ≫ _) key).trans (Category.assoc _ _ _)

end Main


end Deformation.ToposThickening.CotangentObstruction

end
end Stacks
