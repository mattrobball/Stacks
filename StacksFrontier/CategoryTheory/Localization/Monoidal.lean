module

public import Mathlib.CategoryTheory.Localization.Monoidal.Braided

/-!
# Monoidal structures on a localization

Let `L : C ⥤ D` be a localization functor for a monoidal morphism property `W` of a monoidal
category `C`, and let `L.obj (𝟙_ C) ≅ u` for an object `u` of `D`. This file equips `D` itself
with the monoidal structure for which `L` is monoidal with unit `u`, together with the braided
and symmetric structures induced from those of `C`.

## Main definitions

* `CategoryTheory.Localization.monoidalCategoryStruct`: the tensor product, unit, associator and
  unitors on `D` induced by `L`.
* `CategoryTheory.Localization.monoidalCategory`: the monoidal category structure on `D`.
* `CategoryTheory.Localization.coreMonoidal`: the monoidal structure on the functor `L`.
* `CategoryTheory.Localization.braidedCategory`: the braiding on `D` induced by a braiding on `C`.
* `CategoryTheory.Localization.symmetricCategory`: the symmetric structure on `D` induced by a
  symmetric structure on `C`.

## Implementation notes

The tensor, unitors, associator and their coherence come from the canonical localization
construction. They are assembled directly on `D`, without an instance cast from its
`LocalizedMonoidal` synonym, and are definitions rather than instances. The ordinary definitions
`monoidalCategoryStruct` and `coreMonoidal` keep the computational data exposed when specialized
to large concrete categories. The same construction supplies braided and symmetric structures
without another tensor product.
-/

namespace Stacks
@[expose] public noncomputable section

namespace CategoryTheory.Localization
open scoped _root_.CategoryTheory _root_.CategoryTheory.Localization

open _root_.CategoryTheory.MonoidalCategory

variable {Source Target : Type*} [CategoryTheory.Category Source] [CategoryTheory.Category Target] [CategoryTheory.MonoidalCategory Source]
  (localizingFunctor : Source ⥤ Target) (localIsomorphisms : CategoryTheory.MorphismProperty Source)
  [monoidalLocalIsomorphisms : localIsomorphisms.IsMonoidal]
  [localizingFunctor.IsLocalization localIsomorphisms]
  {unit : Target} (unitIso : localizingFunctor.obj (𝟙_ Source) ≅ unit)

/-- The tensor product, tensor unit, associator and unitors on the target of a localization
`localizingFunctor` for a monoidal morphism property, with tensor unit `unit`, induced by the
monoidal structure of the source. -/
@[instance_reducible]
def monoidalCategoryStruct : CategoryTheory.MonoidalCategoryStruct Target where
  tensorObj leftObject rightObject :=
    ((CategoryTheory.Localization.Monoidal.tensorBifunctor localizingFunctor localIsomorphisms unitIso).obj leftObject).obj
      rightObject
  whiskerLeft leftObject _ _ rightMap :=
    ((CategoryTheory.Localization.Monoidal.tensorBifunctor localizingFunctor localIsomorphisms unitIso).obj leftObject).map
      rightMap
  whiskerRight leftMap rightObject :=
    ((CategoryTheory.Localization.Monoidal.tensorBifunctor localizingFunctor localIsomorphisms unitIso).map leftMap).app
      rightObject
  tensorUnit := unit
  associator leftObject middleObject rightObject :=
    (((CategoryTheory.Localization.Monoidal.associator localizingFunctor localIsomorphisms unitIso).app leftObject).app
      middleObject).app rightObject
  leftUnitor object := (CategoryTheory.Localization.Monoidal.leftUnitor localizingFunctor localIsomorphisms unitIso).app object
  rightUnitor object :=
    (CategoryTheory.Localization.Monoidal.rightUnitor localizingFunctor localIsomorphisms unitIso).app object

/-- The monoidal category structure on the target of a localization `localizingFunctor` for a
monoidal morphism property, with tensor unit `unit`, induced by the monoidal structure of the
source. -/
@[instance_reducible]
def monoidalCategory : CategoryTheory.MonoidalCategory Target where
  toMonoidalCategoryStruct := monoidalCategoryStruct localizingFunctor localIsomorphisms unitIso
  tensorHom_def _ _ := rfl
  id_tensorHom_id := CategoryTheory.Localization.Monoidal.id_tensorHom_id localizingFunctor localIsomorphisms unitIso
  tensorHom_comp_tensorHom leftMap rightMap nextLeftMap nextRightMap :=
    (CategoryTheory.Localization.Monoidal.tensor_comp localizingFunctor localIsomorphisms unitIso
      leftMap rightMap nextLeftMap nextRightMap).symm
  whiskerLeft_id := CategoryTheory.Localization.Monoidal.whiskerLeft_id localizingFunctor localIsomorphisms unitIso
  id_whiskerRight := CategoryTheory.Localization.Monoidal.whiskerRight_id localizingFunctor localIsomorphisms unitIso
  associator_naturality :=
    CategoryTheory.Localization.Monoidal.associator_naturality localizingFunctor localIsomorphisms unitIso
  leftUnitor_naturality :=
    CategoryTheory.Localization.Monoidal.leftUnitor_naturality localizingFunctor localIsomorphisms unitIso
  rightUnitor_naturality :=
    CategoryTheory.Localization.Monoidal.rightUnitor_naturality localizingFunctor localIsomorphisms unitIso
  pentagon := CategoryTheory.Localization.Monoidal.pentagon (L := localizingFunctor) (W := localIsomorphisms) (ε := unitIso)
  triangle := CategoryTheory.Localization.Monoidal.triangle (L := localizingFunctor) (W := localIsomorphisms) (ε := unitIso)

/-- The localization functor `localizingFunctor` is monoidal for the monoidal structure
`monoidalCategory` on its target, with unit isomorphism given by `unitIso`. -/
def coreMonoidal :
    letI := monoidalCategory localizingFunctor localIsomorphisms unitIso
    localizingFunctor.CoreMonoidal :=
  letI := monoidalCategory localizingFunctor localIsomorphisms unitIso
  { εIso := unitIso.symm
    μIso := CategoryTheory.Localization.Monoidal.μ localizingFunctor localIsomorphisms unitIso
    μIso_hom_natural_left := CategoryTheory.Localization.Monoidal.μ_natural_left localizingFunctor localIsomorphisms unitIso
    μIso_hom_natural_right leftObject rightMap :=
      CategoryTheory.Localization.Monoidal.μ_natural_right localizingFunctor localIsomorphisms unitIso leftObject rightMap
    associativity leftObject middleObject rightObject :=
      CategoryTheory.Functor.LaxMonoidal.associativity
        (CategoryTheory.Localization.Monoidal.toMonoidalCategory localizingFunctor localIsomorphisms unitIso)
        leftObject middleObject rightObject
    left_unitality := CategoryTheory.Localization.Monoidal.leftUnitor_hom_app localizingFunctor localIsomorphisms unitIso
    right_unitality := CategoryTheory.Localization.Monoidal.rightUnitor_hom_app localizingFunctor localIsomorphisms unitIso }

/-- A braiding on the source induces a braiding on the target of the localization for the
monoidal structure `monoidalCategory`. -/
@[instance_reducible]
def braidedCategory [sourceBraided : CategoryTheory.BraidedCategory Source] :
    letI := monoidalCategory localizingFunctor localIsomorphisms unitIso
    CategoryTheory.BraidedCategory Target := by
  letI := monoidalCategory localizingFunctor localIsomorphisms unitIso
  refine .ofBifunctor (CategoryTheory.Localization.Monoidal.braidingNatIso localizingFunctor localIsomorphisms unitIso) ?_ ?_
  · apply CategoryTheory.Localization.natTrans₃_ext localizingFunctor localizingFunctor localizingFunctor
      localIsomorphisms localIsomorphisms localIsomorphisms
    simpa using! CategoryTheory.Localization.Monoidal.map_hexagon_forward localizingFunctor localIsomorphisms unitIso
  · apply CategoryTheory.Localization.natTrans₃_ext localizingFunctor localizingFunctor localizingFunctor
      localIsomorphisms localIsomorphisms localIsomorphisms
    simpa using! CategoryTheory.Localization.Monoidal.map_hexagon_reverse localizingFunctor localIsomorphisms unitIso

/-- A symmetric monoidal structure on the source induces a symmetric monoidal structure on the
target of the localization, extending `braidedCategory`. -/
@[instance_reducible]
def symmetricCategory [sourceSymmetric : CategoryTheory.SymmetricCategory Source] :
    letI := monoidalCategory localizingFunctor localIsomorphisms unitIso
    CategoryTheory.SymmetricCategory Target :=
  letI := monoidalCategory localizingFunctor localIsomorphisms unitIso
  { toBraidedCategory := braidedCategory localizingFunctor localIsomorphisms unitIso
    symmetry leftObject rightObject := CategoryTheory.SymmetricCategory.symmetry
      (C := CategoryTheory.LocalizedMonoidal localizingFunctor localIsomorphisms unitIso) leftObject rightObject }

end CategoryTheory.Localization

end
end Stacks
