module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-! # Initial objects: mirror lemmas

A monomorphism into an initial object is an isomorphism (it is split epi by
`IsInitial.isSplitEpi_to`), so its source is initial. Mathlib has `IsInitial.isIso_to` only under
`HasStrictInitialObjects`; these two hold in any category.
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory.Limits.IsInitial
open scoped _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.IsInitial

variable {C : Type*} [Category* C]

/-- A monomorphism into an initial object is an isomorphism: it is split epi
(`IsInitial.isSplitEpi_to`). -/
lemma isIso_of_mono {Y Z : C} (hZ : CategoryTheory.Limits.IsInitial Z) (g : Y ⟶ Z) [CategoryTheory.Mono g] : CategoryTheory.IsIso g :=
  have := hZ.isSplitEpi_to g
  CategoryTheory.isIso_of_mono_of_isSplitEpi g

/-- The source of a monomorphism into an initial object is initial. -/
noncomputable def ofMono {Y Z : C} (hZ : CategoryTheory.Limits.IsInitial Z) (g : Y ⟶ Z) [CategoryTheory.Mono g] : CategoryTheory.Limits.IsInitial Y :=
  have := (Limits.IsInitial.isIso_of_mono hZ g)
  hZ.ofIso (CategoryTheory.asIso g).symm

end CategoryTheory.Limits.IsInitial
end Stacks
