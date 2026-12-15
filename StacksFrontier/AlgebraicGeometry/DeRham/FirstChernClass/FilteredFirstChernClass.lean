module

public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
public import StacksFrontier.AlgebraicGeometry.DeRham.FirstChernClass.LogarithmicDifferential
public import StacksFrontier.AlgebraicGeometry.DeRham.HodgeFiltration.Basic
public import StacksFrontier.Homology.DerivedIndexing.Basic
public import StacksFrontier.Topology.Sheaves.Cohomology.Torsors.PicardGroupAndFirstCohomology

/-!
# The first Chern class in Hodge-filtered de Rham cohomology

Let `φ : A ⟶ 𝒪_X` be a morphism of sheaves of commutative rings on a topological space, with
`𝒪_X` the structure sheaf of a ringed space `X` whose stalks are local rings, and let
`Ω^•_{𝒪_X/A}` be the relative de Rham complex. Logarithmic differentiation
`d log u = u⁻¹ · d u` kills the differential, so it is a morphism of complexes of abelian
sheaves

`𝒪_X^*[-1] ⟶ σ^{≥1}Ω^•_{𝒪_X/A}`

from the sheaf of units placed in cohomological degree one into the first step of the Hodge
filtration — the brutal truncation of the de Rham complex in degrees `≥ 1`. Composing the
induced map on degree-two hypercohomology with the identification `Pic(X) = H¹(X, 𝒪_X^*)` of
Stacks Tag 09NU gives the **Hodge-filtered first Chern class**

`γ₁ : Pic(X) ⟶ H²(X, σ^{≥1}Ω^•_{𝒪_X/A})`.

Its image under the inclusion `σ^{≥1}Ω^• ⟶ Ω^•` is the de Rham first Chern class, so
`c₁^{dR}(L)` lies in the first step `F¹H²_{dR}` of the Hodge filtration.

Its image under the projection `σ^{≥1}Ω^• ⟶ Ω¹_{𝒪_X/A}[-1]` onto the bottom graded piece is the
Hodge first Chern class `c₁^{Hodge}(L) ∈ H¹(X, Ω¹_{𝒪_X/A})`.

That is the whole of Tag 0FME for a single invertible module, and it is the whole of what this
file covers.

## What of Tag 0FME is covered here, and where the rest is

Remark 50.9.2 is a list of nine clauses, A–I. **The covering set here is the `a = 1` case,
clauses A–E**; each registration below says in its attribute string or in its docstring
which clause it is. Written
out, the five that are covered are

* **(A)** `d log`, viewed as a map `𝒪_X^*[-1] ⟶ σ^{≥1}Ω^•` — on
  `AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap`, which constructs
  it, jointly with
  `AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap_ι`, which pins it
  down to `d log`;
* **(B)** the class `γ₁(L) ∈ H²(X, σ^{≥1}Ω^•)` — on
  `AlgebraicGeometry.SheafOfModules.filteredFirstChernClass`;
* **(C)** the image of `γ₁(L)` under `σ^{≥1}Ω^• ⟶ Ω^•` is `c₁^{dR}(L)` — on
  `AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelian_eq`;
* **(D)** `c₁^{dR}(L) ∈ F¹H²_{dR}` — on
  `AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelian_mem_hodgeFiltrationAbelian`;
* **(E)** the image of `γ₁(L)` under `σ^{≥1}Ω^• ⟶ Ω¹[-1]` is `c₁^{Hodge}(L)` — on
  `AlgebraicGeometry.SheafOfModules.hodgeFirstChernClassAbelian_eq`.

The four `a ≥ 2` cup-product clauses are the subject of the file
`StacksFrontier.AlgebraicGeometry.DeRham.FirstChernClass.CanonicalChernCupProduct`, which imports
this one and proves them there for every `a`. They are

* **(F)** `ξ = γ₁(L₁) ∪ … ∪ γ₁(L_a) ∈ H^{2a}(X, σ^{≥a}Ω^•)` —
  `AlgebraicGeometry.SheafOfModules.filteredChernProduct`;
* **(G)** the image of `ξ` under `σ^{≥a}Ω^• ⟶ Ω^•` is `c₁^{dR}(L₁) ∪ … ∪ c₁^{dR}(L_a)` in
  `H^{2a}_{dR}` —
  `AlgebraicGeometry.SheafOfModules.truncatedDeRhamCohomologyAbelianMap_filteredChernProduct`;
* **(H)** consequently `c₁^{dR}(L₁) ∪ … ∪ c₁^{dR}(L_a) ∈ F^a H^{2a}_{dR}` —
  `AlgebraicGeometry.SheafOfModules.deRhamChernProduct_mem_hodgeFiltrationAbelian`;
* **(I)** the image of `ξ` under `σ^{≥a}Ω^• ⟶ Ω^a[-a]`, read in `H^a(X, Ω^a)`, is
  `(-1)^{a(a - 1)/2} · c₁^{Hodge}(L₁) ∪ … ∪ c₁^{Hodge}(L_a)` for the Hodge cup product of
  Tag 0FM4, the sign (absent from the source) being the one the identifications force —
  `AlgebraicGeometry.SheafOfModules.hodgeGradedIso_inv_gradedPieceProjection_filteredChernProduct`.

`AlgebraicGeometry.SheafOfModules.remark_filteredFirstChernClass`, in that file, states all nine
clauses at once for every `a`.

What those four clauses need beyond this file is what the source itself cites from its Section
50.7, Tag 0FM7: the cup product on the hypercohomology of the brutal truncations, together with
the two commutative diagrams saying that the inclusion `σ^{≥p}Ω^• ⟶ Ω^•` and the projection
`σ^{≥p}Ω^• ⟶ Ω^p[-p]` are multiplicative. The cup product is
`AlgebraicGeometry.SheafOfModules.hodgeFiltrationCup` of
`StacksFrontier.AlgebraicGeometry.DeRham.HodgeFiltration.CanonicalCupProduct`, the cup product of
Cohomology, Section 0FKU built from the canonical global cup product, along the multiplication
`AlgebraicGeometry.SheafOfModules.hodgeFiltrationWedge` of the brutal truncations; the cup
products on de Rham cohomology and on the graded pieces are the same construction along the wedge
products. The `a`-fold clauses are proved from the two-factor diagrams by induction on the number
of factors, starting from clauses C and E below.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.unitsComplex`: the sheaf of units placed in cohomological
  degree one, `𝒪_X^*[-1]`.
* `AlgebraicGeometry.SheafOfModules.logarithmicDifferentialComplexMap` and
  `AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap`: **logarithmic
  differentiation as a morphism of complexes** `𝒪_X^*[-1] ⟶ Ω^•_{𝒪_X/A}`, and its canonical
  factorization through the brutal truncation `σ^{≥1}Ω^•_{𝒪_X/A}`.
* `AlgebraicGeometry.SheafOfModules.truncatedDeRhamCohomologyAbelian`: the hypercohomology
  `H^n(X, σ^{≥p}Ω^•_{𝒪_X/A})` of a brutal truncation of the de Rham complex of abelian sheaves,
  the group the Hodge filtration of
  `AlgebraicGeometry.SheafOfModules.hodgeFiltrationAbelian` is the image of.
* `AlgebraicGeometry.SheafOfModules.sheafCohomologyOneIsoShiftedCohomologyTwo`: the canonical
  identification `H¹(X, F) ≅ H²(X, F[-1])` of the first cohomology of an abelian sheaf with the
  degree-two hypercohomology of that sheaf placed in degree one.
* `AlgebraicGeometry.SheafOfModules.filteredFirstChernClass`: **the Hodge-filtered first Chern
  class** `γ₁ : Pic(X) ⟶ H²(X, σ^{≥1}Ω^•_{𝒪_X/A})`.
* `AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelian`: the de Rham first Chern class
  `c₁^{dR} : Pic(X) ⟶ H²_{dR}`, in the abelian-sheaf realization.
* `AlgebraicGeometry.SheafOfModules.degreeOneProjection`: **the projection
  `σ^{≥1}Ω^•_{𝒪_X/A} ⟶ Ω¹_{𝒪_X/A}[-1]`** of the first step of the Hodge filtration onto its
  bottom graded piece.
* `AlgebraicGeometry.SheafOfModules.hodgeFirstChernClassAbelian`: **the Hodge first Chern class**
  `c₁^{Hodge} : Pic(X) ⟶ H¹(X, Ω¹_{𝒪_X/A})`, in the abelian-sheaf realization.
* `AlgebraicGeometry.SheafOfModules.sheafCohomologyOneNatIsoShiftedCohomologyTwo`: the
  identification `H¹(X, F) ≅ H²(X, F[-1])` before evaluation at a sheaf, which is what makes its
  naturality available.

## Main results

* `AlgebraicGeometry.SheafOfModules.d_logarithmicDifferentialAbelian`: the logarithmic
  differential of a unit is a closed form, read as a morphism of abelian sheaves.
* `AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap_ι`: the
  factorization through the truncation composes with the inclusion of the truncation to give
  back the unfiltered logarithmic differential.
* `AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelian_eq`: **the de Rham first Chern
  class is the image of the Hodge-filtered one** under the inclusion
  `σ^{≥1}Ω^• ⟶ Ω^•`; in particular `c₁^{dR}(L) ∈ F¹H²_{dR}`, the first step of the Hodge
  filtration being by definition the image of that inclusion on hypercohomology.
* `AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelian_mem_hodgeFiltrationAbelian`:
  **`c₁^{dR}(L) ∈ F¹H²_{dR}`**, the first step of the Hodge filtration being by definition the
  image of that inclusion on hypercohomology.
* `AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap_degreeOneProjection`:
  the projection onto the bottom graded piece composed with the filtered `d log` is
  `d log : 𝒪_X^*[-1] ⟶ Ω¹_{𝒪_X/A}[-1]`.
* `AlgebraicGeometry.SheafOfModules.sheafCohomologyOneIsoShiftedCohomologyTwo_hom_naturality`:
  the identification `H¹(X, F) ≅ H²(X, F[-1])` is natural in `F`.
* `AlgebraicGeometry.SheafOfModules.hodgeFirstChernClassAbelian_eq`: **the image of `γ₁(L)`
  under `σ^{≥1}Ω^• ⟶ Ω¹_{𝒪_X/A}[-1]` is the Hodge first Chern class `c₁^{Hodge}(L)`.**

## Implementation notes

The construction is carried out in the abelian-sheaf realization of de Rham cohomology of
`StacksFrontier.AlgebraicGeometry.DeRham.HodgeFiltration.Basic`, because `d log` is only a morphism
of sheaves of *abelian groups*: it is additive in the unit but not linear over `𝒪_X`.

Two spellings of the category of sheaves of abelian groups on `X` are in play — `TopCat.Sheaf`,
in which the sheaf of units `Stacks.Cohomology.Generators.unitsSheaf` is stated, and
`Stacks.Cohomology.Leray.AbelianSheaf`, in which the de Rham complex of abelian sheaves is. They
are definitionally equal but carry separate category instances, so the sheaf of units is
relabelled once, as `AlgebraicGeometry.SheafOfModules.unitsAbelianSheaf`, and every morphism out
of it below is formed in the second spelling.

The identification `H¹(X, F) ≅ H²(X, F[-1])` is not constructed here: it is
`Stacks.DerivedIndexing.rightDerivedIso`, which compares Mathlib's `ℕ`-indexed
`CategoryTheory.Functor.rightDerived` — the one `Pic(X) = H¹(X, 𝒪_X^*)` is stated with — to the
derived-category `CategoryTheory.Functor.rightDerivedPlus`, followed by
`DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso`, which moves the degree of a
single complex across the shift-commuting functor `RΓ(X, -)`.

As everywhere in this group of files, the package `B` of the three algebras of Stacks Section
17.21 and the de Rham differential `D` on it are hypotheses; by
`AlgebraicGeometry.SheafOfModules.deRhamDifferential_unique` the differential is unique, so
nothing below depends on the choice.

## References

* [Stacks Project, Tag 0FME](https://stacks.math.columbia.edu/tag/0FME)
* [Stacks Project, Tag 0FLE](https://stacks.math.columbia.edu/tag/0FLE)
* [Stacks Project, Tag 0FM8](https://stacks.math.columbia.edu/tag/0FM8)
* [Stacks Project, Tag 09NU](https://stacks.math.columbia.edu/tag/09NU)
-/

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape _root_.Stacks.CategoryTheory.ComplexShape Opposite TopologicalSpace
open Stacks.Cohomology.Leray (AbelianSheaf sectionsFunctor)

universe u

namespace AlgebraicGeometry.SheafOfModules

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedIndexing.commShiftRightDerivedFunctorPlus

/-! ### First cohomology of an abelian sheaf as hypercohomology of its shift -/

section Shift

variable (Y : TopCat.{u}) (F : AbelianSheaf Y)

/-- An abelian sheaf placed in cohomological degree one, `F[-1]`, as a bounded-below complex. -/
def _root_.Stacks.AlgebraicGeometry.SheafOfModules.singleOneComplexPlus : CochainComplex.Plus (AbelianSheaf Y) :=
  ⟨(CochainComplex.singleFunctor _ 1).obj F, 1, inferInstance⟩

/-- **The first cohomology of an abelian sheaf is the degree-two hypercohomology of that sheaf
placed in cohomological degree one**: `H¹(X, F) ≅ H²(X, F[-1])`.

Both sides are read off the same injective resolution: the left-hand side is Mathlib's
`ℕ`-indexed right derived functor of global sections, which
`Stacks.DerivedIndexing.rightDerivedIso` identifies with the derived-category one, and the
remaining degree shift is `DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso` for
the shift-commuting functor `RΓ(X, -)`. -/
def _root_.Stacks.AlgebraicGeometry.SheafOfModules.sheafCohomologyOneIsoShiftedCohomologyTwo :
    ((sectionsFunctor Y ⊤).rightDerived 1).obj F ≅
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} 2).obj
        ((sectionsFunctor Y ⊤).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (Stacks.AlgebraicGeometry.SheafOfModules.singleOneComplexPlus Y F))) :=
  (Stacks.DerivedIndexing.rightDerivedIso (sectionsFunctor Y ⊤) 1).app F ≪≫
    ((Stacks.DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
      (sectionsFunctor Y ⊤).rightDerivedFunctorPlus 1 1).app F).symm

end Shift

section ShiftNaturality

variable (Y : TopCat.{u})

/-- **`H¹(X, -) ≅ H²(X, (-)[-1])` as an isomorphism of functors.** This is
`AlgebraicGeometry.SheafOfModules.sheafCohomologyOneIsoShiftedCohomologyTwo` assembled from the
two natural isomorphisms it is the composite of, before evaluating at a sheaf; its only purpose
is to make the naturality of that identification available. -/
def _root_.Stacks.AlgebraicGeometry.SheafOfModules.sheafCohomologyOneNatIsoShiftedCohomologyTwo :
    (sectionsFunctor Y ⊤).rightDerived 1 ≅
      DerivedCategory.Plus.singleFunctor (AbelianSheaf Y) 1 ⋙
        (sectionsFunctor Y ⊤).rightDerivedFunctorPlus ⋙
          DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} 2 :=
  Stacks.DerivedIndexing.rightDerivedIso (sectionsFunctor Y ⊤) 1 ≪≫
    (Stacks.DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
      (sectionsFunctor Y ⊤).rightDerivedFunctorPlus 1 1).symm

variable {Y}

/-- The functorial identification evaluates to the one used to define the first Chern
classes. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.sheafCohomologyOneNatIsoShiftedCohomologyTwo_app (F : AbelianSheaf Y) :
    (Stacks.AlgebraicGeometry.SheafOfModules.sheafCohomologyOneNatIsoShiftedCohomologyTwo Y).app F =
      Stacks.AlgebraicGeometry.SheafOfModules.sheafCohomologyOneIsoShiftedCohomologyTwo Y F := rfl

/-- **The identification `H¹(X, F) ≅ H²(X, F[-1])` is natural in the abelian sheaf `F`.** Both
of its two halves are components of natural isomorphisms, so this is their naturality. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.sheafCohomologyOneIsoShiftedCohomologyTwo_hom_naturality
    {F₁ F₂ : AbelianSheaf Y} (f : F₁ ⟶ F₂) :
    ((sectionsFunctor Y ⊤).rightDerived 1).map f ≫
        (Stacks.AlgebraicGeometry.SheafOfModules.sheafCohomologyOneIsoShiftedCohomologyTwo Y F₂).hom =
      (Stacks.AlgebraicGeometry.SheafOfModules.sheafCohomologyOneIsoShiftedCohomologyTwo Y F₁).hom ≫
        (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} 2).map
          ((sectionsFunctor Y ⊤).rightDerivedFunctorPlus.map
            ((DerivedCategory.Plus.singleFunctor (AbelianSheaf Y) 1).map f)) :=
  (Stacks.AlgebraicGeometry.SheafOfModules.sheafCohomologyOneNatIsoShiftedCohomologyTwo Y).hom.naturality f

end ShiftNaturality

variable {X : RingedSpace.{u, u}} {A : TopCat.Sheaf CommRingCat.{u} X.carrier} {φ : A ⟶ X.sheaf}
  (B : Stacks.SheafOfModules.TensorExteriorSymmetricAlgebras
    (Opens.grothendieckTopology X.carrier) (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials.{u, u, u} φ))
  (D : Stacks.AlgebraicGeometry.SheafOfModules.DeRhamDifferential B)

/-! ### The logarithmic differential as a morphism of complexes -/

/-- The sheaf of units of a ringed space, written additively and read in the spelling
`Stacks.Cohomology.Leray.AbelianSheaf` of the category of sheaves of abelian groups in which the
de Rham complex of abelian sheaves lives. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.unitsAbelianSheaf (X : RingedSpace.{u, u}) : AbelianSheaf X.carrier :=
  Stacks.Cohomology.Generators.unitsSheaf X

/-- `𝒪_X^*[-1]`: the sheaf of units placed in cohomological degree one. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.unitsComplex (X : RingedSpace.{u, u}) : CochainComplex (AbelianSheaf X.carrier) ℤ :=
  (CochainComplex.singleFunctor _ 1).obj (Stacks.AlgebraicGeometry.SheafOfModules.unitsAbelianSheaf X)

/-- `𝒪_X^*[-1]` as a bounded-below complex: it is concentrated in degree one. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.unitsComplexPlus (X : RingedSpace.{u, u}) : CochainComplex.Plus (AbelianSheaf X.carrier) :=
  Stacks.AlgebraicGeometry.SheafOfModules.singleOneComplexPlus X.carrier (Stacks.AlgebraicGeometry.SheafOfModules.unitsAbelianSheaf X)

/-- The degree-one term of the de Rham complex of abelian sheaves extended by zero to negative
degrees is `Ω¹`, the degree-one term of the complex it is extended from. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianIntXIsoOne :
    (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplexInt B D).X 1 ≅ (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplex B D).X 1 :=
  (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplex B D).extendXIso embeddingUpNat (i := 1) (i' := 1) rfl

/-- **Logarithmic differentiation as a morphism of sheaves of abelian groups**
`𝒪_X^* ⟶ Ω¹_{𝒪_X/A}`, read in the category of abelian sheaves the de Rham complex of abelian
sheaves lives in. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelianSheafHom :
    Stacks.AlgebraicGeometry.SheafOfModules.unitsAbelianSheaf X ⟶ (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplex B D).X 1 :=
  Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialSheafHom B

/-- **The logarithmic differential of a unit is a closed form**, read as an identity of
morphisms of sheaves of abelian groups: `d log` composed with the de Rham differential out of
degree one vanishes. On local sections this is
`AlgebraicGeometry.SheafOfModules.d_logarithmicDifferential`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.d_logarithmicDifferentialAbelian :
    Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelianSheafHom B D ≫ (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplex B D).d 1 2 = 0 := by
  ext U g
  exact Stacks.AlgebraicGeometry.SheafOfModules.d_logarithmicDifferential B D U (Additive.toMul g)

/-- Logarithmic differentiation into the degree-one term of the de Rham complex of abelian
sheaves extended by zero to negative degrees. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelian :
    Stacks.AlgebraicGeometry.SheafOfModules.unitsAbelianSheaf X ⟶ (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplexInt B D).X 1 :=
  Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelianSheafHom B D ≫ (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianIntXIsoOne B D).inv

/-- Closedness of the logarithmic differential, read in the extended complex. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelian_comp_d :
    Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelian B D ≫ (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplexInt B D).d 1 2 = 0 := by
  rw [Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelian, (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplex B D).extend_d_eq embeddingUpNat
      (i := 1) (j := 2) (i' := 1) (j' := 2) rfl rfl, Category.assoc,
    ← Category.assoc (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianIntXIsoOne B D).inv, Iso.inv_hom_id, Category.id_comp,
    ← Category.assoc, Stacks.AlgebraicGeometry.SheafOfModules.d_logarithmicDifferentialAbelian, Limits.zero_comp]

/-- **Stacks Project, Tag 0FLE.** **Logarithmic differentiation as a morphism of complexes of
abelian sheaves** `𝒪_X^*[-1] ⟶ Ω^•_{𝒪_X/A}`. There is a single condition to check, that
`d log u` is closed, and it is
`AlgebraicGeometry.SheafOfModules.d_logarithmicDifferentialAbelian`. -/
@[stacks 0FLE "d log as a map of complexes"]
def _root_.Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialComplexMap : Stacks.AlgebraicGeometry.SheafOfModules.unitsComplex X ⟶ Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplexInt B D :=
  HomologicalComplex.mkHomFromSingle (Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelian B D) fun k hk ↦ by
    have hk' : (1 : ℤ) + 1 = k := hk
    obtain rfl : k = 2 := by omega
    exact Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelian_comp_d B D

/-- **Stacks Project, Tag 0FME.** **Logarithmic differentiation as a morphism of complexes into
the first step of the Hodge filtration**, `d log : 𝒪_X^*[-1] ⟶ σ^{≥1}Ω^•_{𝒪_X/A}`.

The source is concentrated in degree one, hence strictly supported in degrees `≥ 1`, so the
morphism `AlgebraicGeometry.SheafOfModules.logarithmicDifferentialComplexMap` into the de Rham
complex factors uniquely through the brutal truncation. -/
@[stacks 0FME "d log as a map to the first step of the Hodge filtration"]
def _root_.Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap :
    Stacks.AlgebraicGeometry.SheafOfModules.unitsComplex X ⟶ (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplexInt B D).stupidTrunc (embeddingUpIntGE 1) :=
  Stacks.StacksDraft.StupidTruncation.liftStupidTrunc (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplexInt B D)
    (embeddingUpIntGE 1) (Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialComplexMap B D)

/-- The factorization of `d log` through the brutal truncation is one: composing it with the
inclusion of the truncation returns the unfiltered logarithmic differential. -/
@[stacks 0FME "Remark 50.9.2, clause A of A-I, the theorem half: the factorization of d log \
through σ^{≥1}Ω^• IS d log, composing with σ^{≥1}Ω^• ⟶ Ω^• back to the unfiltered one. This is \
what pins `filteredLogarithmicDifferentialComplexMap` down to the source's map rather than to \
some morphism into the truncation. The covering set here is the a = 1 case, clauses A-E; \
the a ≥ 2 clauses F-I are proved for every a in \
`StacksFrontier.AlgebraicGeometry.DeRham.FirstChernClass.CanonicalChernCupProduct`"]
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap_ι :
    Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap B D ≫
        HomologicalComplex.ιStupidTrunc (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplexInt B D)
          (embeddingUpIntGE 1) =
      Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialComplexMap B D :=
  Stacks.StacksDraft.StupidTruncation.liftStupidTrunc_ι _ _ _

/-- `d log : 𝒪_X^*[-1] ⟶ σ^{≥1}Ω^•_{𝒪_X/A}` as a morphism of bounded-below complexes. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMapPlus :
    Stacks.AlgebraicGeometry.SheafOfModules.unitsComplexPlus X ⟶ Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianTruncationPlus B D 1 :=
  ⟨Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap B D⟩

/-- `d log : 𝒪_X^*[-1] ⟶ Ω^•_{𝒪_X/A}` as a morphism of bounded-below complexes. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialComplexMapPlus :
    Stacks.AlgebraicGeometry.SheafOfModules.unitsComplexPlus X ⟶ Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplexPlus B D :=
  ⟨Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialComplexMap B D⟩

/-- The factorization of `d log` through the brutal truncation is one, read on bounded-below
complexes: morphisms of bounded-below complexes are morphisms of the underlying complexes, so
this is `AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap_ι`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMapPlus_ι :
    Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMapPlus B D ≫ Stacks.AlgebraicGeometry.SheafOfModules.ιDeRhamAbelianTruncationPlus B D 1 =
      Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialComplexMapPlus B D :=
  CochainComplex.Plus.ι _ |>.map_injective (Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap_ι B D)

/-! ### Hypercohomology of the filtered de Rham complex -/

/-- **The hypercohomology `H^n(X, σ^{≥p}Ω^•_{𝒪_X/A})` of a brutal truncation of the relative de
Rham complex** of abelian sheaves. The `p`-th step
`AlgebraicGeometry.SheafOfModules.hodgeFiltrationAbelian` of the Hodge filtration is the image
of this group in `H^n_{dR}`. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.truncatedDeRhamCohomologyAbelian (p n : ℤ) : AddCommGrpCat.{u} :=
  (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} n).obj
    ((sectionsFunctor X.carrier ⊤).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianTruncationPlus B D p)))

/-- The map `H^n(X, σ^{≥p}Ω^•) ⟶ H^n_{dR}` induced by the inclusion of the brutal truncation.
The Hodge filtration is its image. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.truncatedDeRhamCohomologyAbelianMap (p n : ℤ) :
    Stacks.AlgebraicGeometry.SheafOfModules.truncatedDeRhamCohomologyAbelian B D p n ⟶ Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyAbelian B D n :=
  (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} n).map
    ((sectionsFunctor X.carrier ⊤).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (Stacks.AlgebraicGeometry.SheafOfModules.ιDeRhamAbelianTruncationPlus B D p)))

/-- The degree-two hypercohomology `H²(X, 𝒪_X^*[-1])` of the sheaf of units placed in degree
one. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.shiftedUnitsCohomologyTwo (X : RingedSpace.{u, u}) : AddCommGrpCat.{u} :=
  (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} 2).obj
    ((sectionsFunctor X.carrier ⊤).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (Stacks.AlgebraicGeometry.SheafOfModules.unitsComplexPlus X)))

/-- The map `H²(X, 𝒪_X^*[-1]) ⟶ H²(X, σ^{≥1}Ω^•_{𝒪_X/A})` induced by `d log`. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialCohomologyMap :
    Stacks.AlgebraicGeometry.SheafOfModules.shiftedUnitsCohomologyTwo X ⟶ Stacks.AlgebraicGeometry.SheafOfModules.truncatedDeRhamCohomologyAbelian B D 1 2 :=
  (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} 2).map
    ((sectionsFunctor X.carrier ⊤).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMapPlus B D)))

/-- The map `H²(X, 𝒪_X^*[-1]) ⟶ H²_{dR}` induced by `d log`. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialCohomologyMap :
    Stacks.AlgebraicGeometry.SheafOfModules.shiftedUnitsCohomologyTwo X ⟶ Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyAbelian B D 2 :=
  (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} 2).map
    ((sectionsFunctor X.carrier ⊤).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialComplexMapPlus B D)))

/-- Degree-`n` hypercohomology maps induced by composable morphisms of bounded-below complexes
compose. -/
private theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.map_comp_hypercohomology {Y : TopCat.{u}}
    {P Q R : CochainComplex.Plus (AbelianSheaf Y)} (f : P ⟶ Q) (g : Q ⟶ R) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} n).map
        ((sectionsFunctor Y ⊤).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f)) ≫
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} n).map
        ((sectionsFunctor Y ⊤).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map g)) =
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} n).map
        ((sectionsFunctor Y ⊤).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (f ≫ g))) := by
  simp only [← Functor.map_comp]

/-- On degree-two hypercohomology, `d log` into the de Rham complex is `d log` into its first
filtered step followed by the inclusion of that step. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialCohomologyMap_eq :
    Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialCohomologyMap B D =
      Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialCohomologyMap B D ≫
        Stacks.AlgebraicGeometry.SheafOfModules.truncatedDeRhamCohomologyAbelianMap B D 1 2 := by
  rw [Stacks.AlgebraicGeometry.SheafOfModules.truncatedDeRhamCohomologyAbelianMap, Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialCohomologyMap,
    Stacks.AlgebraicGeometry.SheafOfModules.map_comp_hypercohomology, Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMapPlus_ι]

/-! ### The projection onto the degree-one graded piece -/

/-- **The projection `σ^{≥1}Ω^•_{𝒪_X/A} ⟶ Ω¹_{𝒪_X/A}[-1]`** of the first step of the Hodge
filtration onto its bottom graded piece: `StacksDraft.StupidTruncation.stupidTruncGEπ` followed
by the identification of the degree-one term of the extended complex with `Ω¹`. -/
def _root_.Stacks.AlgebraicGeometry.SheafOfModules.degreeOneProjection :
    (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplexInt B D).stupidTrunc (embeddingUpIntGE 1) ⟶
      (CochainComplex.singleFunctor (AbelianSheaf X.carrier) 1).obj
        ((Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplex B D).X 1) :=
  Stacks.StacksDraft.StupidTruncation.stupidTruncGEπ (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplexInt B D) 1 ≫
    (CochainComplex.singleFunctor (AbelianSheaf X.carrier) 1).map
      (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianIntXIsoOne B D).hom

/-- **The projection recovers `d log`**: composing
`AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap` with the projection
onto the bottom graded piece gives logarithmic differentiation `𝒪_X^*[-1] ⟶ Ω¹_{𝒪_X/A}[-1]`
between the two sheaves placed in cohomological degree one.

Both sides are morphisms out of a complex concentrated in degree one, so only the degree-one
component is at issue, and there the factorisation through the truncation and the projection off
it compose to the identification of `(σ^{≥1}Ω^•)¹` with `Ω¹`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap_degreeOneProjection :
    Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap B D ≫ Stacks.AlgebraicGeometry.SheafOfModules.degreeOneProjection B D =
      (CochainComplex.singleFunctor (AbelianSheaf X.carrier) 1).map
        (Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelianSheafHom B D) := by
  apply HomologicalComplex.to_single_hom_ext
  have hι : (Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap B D).f 1 ≫
      (Stacks.StacksDraft.StupidTruncation.stupidTruncGEXIso
        (Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplexInt B D) 1 1 le_rfl).hom =
      (Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialComplexMap B D).f 1 := by
    have h := congrArg (fun g => HomologicalComplex.Hom.f g 1)
      (Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap_ι B D)
    simpa [Stacks.StacksDraft.StupidTruncation.ιStupidTruncGE_f] using h
  rw [HomologicalComplex.comp_f, Stacks.AlgebraicGeometry.SheafOfModules.degreeOneProjection, HomologicalComplex.comp_f,
    Stacks.StacksDraft.StupidTruncation.stupidTruncGEπ_f, ← Category.assoc, ← Category.assoc, hι,
    Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialComplexMap, HomologicalComplex.mkHomFromSingle_f,
    Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelian]
  simp only [CochainComplex.singleFunctor,
    HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]

/-- `Ω¹_{𝒪_X/A}[-1]`: the sheaf of relative differentials placed in cohomological degree one, as
a bounded-below complex. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.degreeOneComplexPlus : CochainComplex.Plus (AbelianSheaf X.carrier) :=
  Stacks.AlgebraicGeometry.SheafOfModules.singleOneComplexPlus X.carrier ((Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplex B D).X 1)

/-- The projection `σ^{≥1}Ω^• ⟶ Ω¹[-1]` as a morphism of bounded-below complexes. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.degreeOneProjectionPlus :
    Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianTruncationPlus B D 1 ⟶ Stacks.AlgebraicGeometry.SheafOfModules.degreeOneComplexPlus B D :=
  ⟨Stacks.AlgebraicGeometry.SheafOfModules.degreeOneProjection B D⟩

/-- `d log : 𝒪_X^*[-1] ⟶ Ω¹_{𝒪_X/A}[-1]` as a morphism of bounded-below complexes. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialSingleMapPlus :
    Stacks.AlgebraicGeometry.SheafOfModules.unitsComplexPlus X ⟶ Stacks.AlgebraicGeometry.SheafOfModules.degreeOneComplexPlus B D :=
  ⟨(CochainComplex.singleFunctor (AbelianSheaf X.carrier) 1).map
    (Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelianSheafHom B D)⟩

/-- The projection recovers `d log`, read on bounded-below complexes: morphisms of bounded-below
complexes are morphisms of the underlying complexes, so this is
`AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap_degreeOneProjection`.
-/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMapPlus_degreeOneProjectionPlus :
    Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMapPlus B D ≫ Stacks.AlgebraicGeometry.SheafOfModules.degreeOneProjectionPlus B D =
      Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialSingleMapPlus B D :=
  CochainComplex.Plus.ι _ |>.map_injective
    (Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMap_degreeOneProjection B D)

/-- The degree-two hypercohomology `H²(X, Ω¹_{𝒪_X/A}[-1])` of the sheaf of relative
differentials placed in degree one. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.degreeOneShiftedCohomologyTwo : AddCommGrpCat.{u} :=
  (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} 2).obj
    ((sectionsFunctor X.carrier ⊤).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (Stacks.AlgebraicGeometry.SheafOfModules.degreeOneComplexPlus B D)))

/-- The map `H²(X, σ^{≥1}Ω^•) ⟶ H²(X, Ω¹[-1])` induced by the projection onto the bottom
graded piece. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.degreeOneProjectionCohomologyMap :
    Stacks.AlgebraicGeometry.SheafOfModules.truncatedDeRhamCohomologyAbelian B D 1 2 ⟶ Stacks.AlgebraicGeometry.SheafOfModules.degreeOneShiftedCohomologyTwo B D :=
  (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} 2).map
    ((sectionsFunctor X.carrier ⊤).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (Stacks.AlgebraicGeometry.SheafOfModules.degreeOneProjectionPlus B D)))

/-- **The Hodge cohomology group `H¹(X, Ω¹_{𝒪_X/A})`**, in the abelian-sheaf realization. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyOneAbelian : AddCommGrpCat.{u} :=
  ((sectionsFunctor X.carrier ⊤).rightDerived 1).obj ((Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplex B D).X 1)

/-! ### The first Chern classes -/

section Classes

variable [∀ x : X, IsLocalRing (X.presheaf.stalk x)]

/-! The abelian group structure on the Picard group of a ringed space, named for the same reason
as `Stacks.Cohomology.Generators.picardGroupAddCommGroup` in
`StacksFrontier.Topology.Sheaves.Cohomology.Torsors.PicardGroupAndFirstCohomology`, that instance
search does not find it through the universe constraints of a ringed space: it is that same
instance, re-seated here. -/

attribute [local instance] Stacks.Cohomology.Generators.picardGroupAddCommGroup

/-- The identification `Pic(X) = H¹(X, 𝒪_X^*) = H²(X, 𝒪_X^*[-1])` of the Picard group with the
degree-two hypercohomology of the sheaf of units placed in degree one, as a homomorphism of
abelian groups: Tag 09NU followed by the degree shift
`AlgebraicGeometry.SheafOfModules.sheafCohomologyOneIsoShiftedCohomologyTwo`. Both steps are
isomorphisms. -/
def _root_.Stacks.AlgebraicGeometry.SheafOfModules.picardGroupToShiftedUnitsCohomologyTwo :
    Stacks.SheafOfModules.Picard.PicardGroup X.sheaf.obj (Stacks.structureSheaf X.sheaf).property →+
      Stacks.AlgebraicGeometry.SheafOfModules.shiftedUnitsCohomologyTwo X :=
  ((Stacks.AlgebraicGeometry.SheafOfModules.sheafCohomologyOneIsoShiftedCohomologyTwo X.carrier (Stacks.AlgebraicGeometry.SheafOfModules.unitsAbelianSheaf X)).hom).hom.comp
    (Stacks.Cohomology.Generators.h1UnitsAddEquivPicardGroup X).symm.toAddMonoidHom

/-- **Stacks Project, Tag 0FME.** **The first Chern class in Hodge-filtered de Rham
cohomology.** Logarithmic differentiation is a morphism of complexes of abelian sheaves
`𝒪_X^*[-1] ⟶ σ^{≥1}Ω^•_{𝒪_X/A}`, and `Pic(X) = H¹(X, 𝒪_X^*) = H²(X, 𝒪_X^*[-1])`; the class
`γ₁(L) ∈ H²(X, σ^{≥1}Ω^•_{𝒪_X/A})` of an invertible module is the image of its Picard class
under the composite. -/
@[stacks 0FME "the filtered first Chern class"]
def _root_.Stacks.AlgebraicGeometry.SheafOfModules.filteredFirstChernClass :
    Stacks.SheafOfModules.Picard.PicardGroup X.sheaf.obj (Stacks.structureSheaf X.sheaf).property →+
      Stacks.AlgebraicGeometry.SheafOfModules.truncatedDeRhamCohomologyAbelian B D 1 2 :=
  (Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialCohomologyMap B D).hom.comp
    (Stacks.AlgebraicGeometry.SheafOfModules.picardGroupToShiftedUnitsCohomologyTwo (X := X))

/-- **Stacks Project, Tag 0FLE.** **The first Chern class in relative de Rham cohomology**, in
the abelian-sheaf realization: the image of a Picard class under the map on degree-two
hypercohomology induced by logarithmic differentiation `𝒪_X^*[-1] ⟶ Ω^•_{𝒪_X/A}`. -/
@[stacks 0FLE "the de Rham first Chern class"]
def _root_.Stacks.AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelian :
    Stacks.SheafOfModules.Picard.PicardGroup X.sheaf.obj (Stacks.structureSheaf X.sheaf).property →+
      Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyAbelian B D 2 :=
  (Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialCohomologyMap B D).hom.comp
    (Stacks.AlgebraicGeometry.SheafOfModules.picardGroupToShiftedUnitsCohomologyTwo (X := X))

/-- **The de Rham first Chern class is the image of the Hodge-filtered one** under the map
`H²(X, σ^{≥1}Ω^•) ⟶ H²_{dR}` induced by the inclusion of the first filtered step. In
particular `c₁^{dR}(L)` lies in the first step of the Hodge filtration,
`AlgebraicGeometry.SheafOfModules.hodgeFiltrationAbelian`, that step being by definition the
image of that map. -/
@[stacks 0FME "Remark 50.9.2, clause C of A-I: the image of γ₁(L) under σ^{≥1}Ω^• ⟶ Ω^• is the \
de Rham first Chern class c₁^dR(L). The a = 1 case; the a ≥ 2 analogue, clause G, is \
`truncatedDeRhamCohomologyAbelianMap_filteredChernProduct` in \
`StacksFrontier.AlgebraicGeometry.DeRham.FirstChernClass.CanonicalChernCupProduct`, \
which this is the base case of"]
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelian_eq
    (c : Stacks.SheafOfModules.Picard.PicardGroup X.sheaf.obj
      (Stacks.structureSheaf X.sheaf).property) :
    Stacks.AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelian B D c =
      (Stacks.AlgebraicGeometry.SheafOfModules.truncatedDeRhamCohomologyAbelianMap B D 1 2).hom (Stacks.AlgebraicGeometry.SheafOfModules.filteredFirstChernClass B D c) := by
  rw [Stacks.AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelian, Stacks.AlgebraicGeometry.SheafOfModules.filteredFirstChernClass, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialCohomologyMap_eq]
  rfl

/-- **Stacks Project, Tag 0FME.** **`c₁^{dR}(L)` lies in `F¹H²_{dR}(X/S)`**, the first step of
the Hodge filtration of Tag 0FM8.

The step `F¹H²_{dR}` is the image of `H²(X, σ^{≥1}Ω^•) ⟶ H²_{dR}`, and
`AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelian_eq` exhibits `c₁^{dR}(L)` as the
image of `γ₁(L)` under exactly that map; the witness is therefore `γ₁(L)` pushed into the
image. -/
@[stacks 0FME "Remark 50.9.2, clause D of A-I: c₁^dR(L) lies in the first step F¹H²_dR of the \
Hodge filtration. The a = 1 case; the a ≥ 2 analogue, clause H, that the a-fold product \
c₁^dR(L₁) ∪ … ∪ c₁^dR(L_a) lies in F^a H^{2a}_dR, is \
`deRhamChernProduct_mem_hodgeFiltrationAbelian` in \
`StacksFrontier.AlgebraicGeometry.DeRham.FirstChernClass.CanonicalChernCupProduct`"]
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelian_mem_hodgeFiltrationAbelian
    (c : Stacks.SheafOfModules.Picard.PicardGroup X.sheaf.obj
      (Stacks.structureSheaf X.sheaf).property) :
    ∃ y : (Stacks.AlgebraicGeometry.SheafOfModules.hodgeFiltrationAbelian B D 1 2 : AddCommGrpCat.{u}),
      ((Stacks.AlgebraicGeometry.SheafOfModules.hodgeFiltrationAbelian B D 1 2).arrow).hom y =
        Stacks.AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelian B D c := by
  refine ⟨(factorThruImageSubobject
    (Stacks.AlgebraicGeometry.SheafOfModules.truncatedDeRhamCohomologyAbelianMap B D 1 2)).hom (Stacks.AlgebraicGeometry.SheafOfModules.filteredFirstChernClass B D c), ?_⟩
  rw [Stacks.AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelian_eq]
  exact ConcreteCategory.congr_hom
    (imageSubobject_arrow_comp (Stacks.AlgebraicGeometry.SheafOfModules.truncatedDeRhamCohomologyAbelianMap B D 1 2))
    (Stacks.AlgebraicGeometry.SheafOfModules.filteredFirstChernClass B D c)

/-- **Stacks Project, Tag 0FLE.** **The first Chern class in Hodge cohomology**
`c₁^{Hodge} : Pic(X) ⟶ H¹(X, Ω¹_{𝒪_X/A})`, in the abelian-sheaf realization: the identification
`Pic(X) = H¹(X, 𝒪_X^*)` of Stacks Tag 09NU followed by the map on first cohomology induced by
logarithmic differentiation `𝒪_X^* ⟶ Ω¹_{𝒪_X/A}`.

The construction is the one of `AlgebraicGeometry.Scheme.Hom.hodgeFirstChernClass`, carried out
for a ringed space over a base ring sheaf rather than for a morphism of schemes — the two use
the same functor `(Γ(X, -)).rightDerived 1` and the same `d log`, but different spellings of the
identification of Tag 09NU, and no comparison between them is proved here. This realization is
the one the first step of the Hodge filtration projects onto, in
`AlgebraicGeometry.SheafOfModules.hodgeFirstChernClassAbelian_eq`. -/
@[stacks 0FLE "the Hodge first Chern class, for a ringed space over a base ring sheaf"]
def _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeFirstChernClassAbelian :
    Stacks.SheafOfModules.Picard.PicardGroup X.sheaf.obj (Stacks.structureSheaf X.sheaf).property →+
      Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyOneAbelian B D :=
  (((sectionsFunctor X.carrier ⊤).rightDerived 1).map
      (Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelianSheafHom B D)).hom.comp
    (Stacks.Cohomology.Generators.h1UnitsAddEquivPicardGroup X).symm.toAddMonoidHom

/-- **Stacks Project, Tag 0FME.** **The image of `γ₁(L)` under `σ^{≥1}Ω^• ⟶ Ω¹_{𝒪_X/A}[-1]`
recovers `c₁^{Hodge}(L)`**, read through the identification `H¹(X, Ω¹) ≅ H²(X, Ω¹[-1])` of
`sheafCohomologyOneIsoShiftedCohomologyTwo`.

Both sides are the image of the Picard class under a map on degree-two hypercohomology induced
by `d log : 𝒪_X^*[-1] ⟶ Ω¹[-1]`: on the left because the projection composed with the filtered
`d log` is that map (`filteredLogarithmicDifferentialComplexMapPlus_degreeOneProjectionPlus`), on
the right because the identification is natural in the sheaf
(`sheafCohomologyOneIsoShiftedCohomologyTwo_hom_naturality`). -/
@[stacks 0FME "Remark 50.9.2, clause E of A-I: the image of γ₁(L) under σ^{≥1}Ω^• ⟶ Ω¹[-1] is \
the Hodge first Chern class c₁^Hodge(L) ∈ H¹(X, Ω¹). The a = 1 case; the a ≥ 2 analogue, clause \
I, is `hodgeGradedIso_inv_gradedPieceProjection_filteredChernProduct` in \
`StacksFrontier.AlgebraicGeometry.DeRham.FirstChernClass.CanonicalChernCupProduct`, \
which this is the base case of"]
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeFirstChernClassAbelian_eq
    (c : Stacks.SheafOfModules.Picard.PicardGroup X.sheaf.obj
      (Stacks.structureSheaf X.sheaf).property) :
    (Stacks.AlgebraicGeometry.SheafOfModules.degreeOneProjectionCohomologyMap B D).hom (Stacks.AlgebraicGeometry.SheafOfModules.filteredFirstChernClass B D c) =
      (Stacks.AlgebraicGeometry.SheafOfModules.sheafCohomologyOneIsoShiftedCohomologyTwo X.carrier
          ((Stacks.AlgebraicGeometry.SheafOfModules.deRhamAbelianComplex B D).X 1)).hom.hom
        (Stacks.AlgebraicGeometry.SheafOfModules.hodgeFirstChernClassAbelian B D c) := by
  have hbridge : DerivedCategory.Plus.Q.map (Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialSingleMapPlus B D) =
      (DerivedCategory.Plus.singleFunctor (AbelianSheaf X.carrier) 1).map
        (Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelianSheafHom B D) := rfl
  have hcomp : Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialCohomologyMap B D ≫
        Stacks.AlgebraicGeometry.SheafOfModules.degreeOneProjectionCohomologyMap B D =
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} 2).map
        ((sectionsFunctor X.carrier ⊤).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialSingleMapPlus B D))) := by
    simp only [Stacks.AlgebraicGeometry.SheafOfModules.degreeOneProjectionCohomologyMap, Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialCohomologyMap,
      Stacks.AlgebraicGeometry.SheafOfModules.map_comp_hypercohomology,
      Stacks.AlgebraicGeometry.SheafOfModules.filteredLogarithmicDifferentialComplexMapPlus_degreeOneProjectionPlus]
  have h₁ := ConcreteCategory.congr_hom hcomp
    (Stacks.AlgebraicGeometry.SheafOfModules.picardGroupToShiftedUnitsCohomologyTwo (X := X) c)
  have h₂ := ConcreteCategory.congr_hom
    (Stacks.AlgebraicGeometry.SheafOfModules.sheafCohomologyOneIsoShiftedCohomologyTwo_hom_naturality
      (Stacks.AlgebraicGeometry.SheafOfModules.logarithmicDifferentialAbelianSheafHom B D))
    ((Stacks.Cohomology.Generators.h1UnitsAddEquivPicardGroup X).symm c)
  simp only [← hbridge] at h₂
  simp only [ConcreteCategory.comp_apply] at h₁ h₂
  exact h₁.trans h₂.symm

/-- The de Rham first Chern class of an invertible module. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelianOf (L : _root_.SheafOfModules.{u} (Stacks.structureSheaf X.sheaf))
    (hL : Stacks.SheafOfModules.IsInvertible X.sheaf.obj (Stacks.structureSheaf X.sheaf).property L) :
    Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyAbelian B D 2 :=
  Stacks.AlgebraicGeometry.SheafOfModules.deRhamFirstChernClassAbelian B D
    (Stacks.SheafOfModules.Picard.classOf X.sheaf.obj (Stacks.structureSheaf X.sheaf).property L hL)

/-- **Stacks Project, Tag 0FME.** The Hodge-filtered first Chern class of an invertible
module. -/
@[stacks 0FME "the filtered first Chern class of an invertible module"]
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.filteredFirstChernClassOf (L : _root_.SheafOfModules.{u} (Stacks.structureSheaf X.sheaf))
    (hL : Stacks.SheafOfModules.IsInvertible X.sheaf.obj (Stacks.structureSheaf X.sheaf).property L) :
    Stacks.AlgebraicGeometry.SheafOfModules.truncatedDeRhamCohomologyAbelian B D 1 2 :=
  Stacks.AlgebraicGeometry.SheafOfModules.filteredFirstChernClass B D
    (Stacks.SheafOfModules.Picard.classOf X.sheaf.obj (Stacks.structureSheaf X.sheaf).property L hL)

end Classes

end AlgebraicGeometry.SheafOfModules

end
