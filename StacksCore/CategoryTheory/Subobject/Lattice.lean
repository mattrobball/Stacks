module

public import Mathlib.CategoryTheory.Subobject.Lattice
public import StacksCore.CategoryTheory.Subobject.Basic

/-! ## The lattice of subobjects. -/

@[expose] public section

namespace Stacks
namespace CategoryTheory.Subobject
open scoped _root_.CategoryTheory _root_.CategoryTheory.Subobject

open _root_.CategoryTheory.Limits

variable {C : Type*} [Category* C]

/-- Pushing the top subobject of `B` forward along `B ↪ X` recovers `B`. -/
lemma map_arrow_top {X : C} (B : CategoryTheory.Subobject X) : (CategoryTheory.Subobject.map B.arrow).obj ⊤ = B := by
  rw [CategoryTheory.Subobject.map_top, CategoryTheory.Subobject.mk_arrow]

/-- A subobject is `⊥` iff its underlying object is initial; mirrors `Subobject.isIso_iff_mk_eq_top`
and `Subobject.mk_eq_bot_iff_zero`. -/
theorem mk_eq_bot_iff_nonempty_isInitial [HasInitial C] [InitialMonoClass C]
    {A B : C} (f : A ⟶ B) [CategoryTheory.Mono f] : CategoryTheory.Subobject.mk f = ⊥ ↔ Nonempty (IsInitial A) := by
  rw [CategoryTheory.Subobject.bot_eq_initial_to]
  refine ⟨fun h => ⟨initialIsInitial.ofIso (CategoryTheory.Subobject.isoOfMkEqMk _ _ h).symm⟩, fun ⟨hA⟩ => ?_⟩
  exact CategoryTheory.Subobject.mk_eq_mk_of_comm _ _ (hA.uniqueUpToIso initialIsInitial) (hA.hom_ext _ _)

/-! ### Own lemmas: transport of subobjects along a monomorphism and along preimages

For a monomorphism `n : Y ⟶ A` and a subobject `X` of `Y`, `n(X)` is represented by
`X.arrow ≫ n` (`map_obj_eq_mk`), so its underlying object is that of `X` (`mapObjIso`,
compatible with the inclusions: `mapObjIso_hom_arrow`, `mapObjIso_inv_arrow`, and
`mapObjIso_hom_comp_arrow` for `n = B.arrow`, where `n(X) ≤ B`: `map_arrow_obj_le`); the
restrictions of a morphism `q` to preimages are compatible with the inclusions
(`ofLE_pullback_comp_pullbackπ`). Used for the towers of Stacks 011N
(`StacksCore.Algebra.Homology.SpectralSequence.Tower`). -/

section Map

variable {Y A : C} (n : Y ⟶ A) [CategoryTheory.Mono n]

/-- Pushing a subobject `X` of `Y` forward along a monomorphism `n : Y ⟶ A` gives the subobject
of `A` represented by `X.arrow ≫ n`. -/
lemma map_obj_eq_mk (X : CategoryTheory.Subobject Y) : (CategoryTheory.Subobject.map n).obj X = CategoryTheory.Subobject.mk (X.arrow ≫ n) :=
  (congrArg (CategoryTheory.Subobject.map n).obj (CategoryTheory.Subobject.mk_arrow X).symm).trans (CategoryTheory.Subobject.map_mk X.arrow n)

/-- The underlying object of `n(X)` is that of `X`, for a monomorphism `n`. -/
noncomputable def mapObjIso (X : CategoryTheory.Subobject Y) : ((CategoryTheory.Subobject.map n).obj X : C) ≅ (X : C) :=
  CategoryTheory.Subobject.isoOfEq _ _ (map_obj_eq_mk n X) ≪≫ CategoryTheory.Subobject.underlyingIso (X.arrow ≫ n)

/-- The identification `n(X) ≅ X` is compatible with the inclusions into `A`. -/
@[reassoc (attr := simp)]
lemma mapObjIso_hom_arrow (X : CategoryTheory.Subobject Y) :
    (mapObjIso n X).hom ≫ X.arrow ≫ n = ((CategoryTheory.Subobject.map n).obj X).arrow := by
  simp [mapObjIso, CategoryTheory.Subobject.underlyingIso_hom_comp_eq_mk]

/-- The identification `n(X) ≅ X` is compatible with the inclusions into `A`. -/
@[reassoc (attr := simp)]
lemma mapObjIso_inv_arrow (X : CategoryTheory.Subobject Y) :
    (mapObjIso n X).inv ≫ ((CategoryTheory.Subobject.map n).obj X).arrow = X.arrow ≫ n := by
  rw [← mapObjIso_hom_arrow n X, CategoryTheory.Iso.inv_hom_id_assoc]

end Map

section MapArrow

variable {A : C} (B : CategoryTheory.Subobject A)

/-- A subobject of `B ⊆ A`, pushed forward into `A`, is contained in `B`. -/
lemma map_arrow_obj_le (X : CategoryTheory.Subobject (B : C)) : (CategoryTheory.Subobject.map B.arrow).obj X ≤ B :=
  ((CategoryTheory.Subobject.map B.arrow).monotone le_top).trans_eq (map_arrow_top B)

/-- For `X ⊆ B ⊆ A`, the identification `B.arrow(X) ≅ X` followed by `X ⊆ B` is the
inclusion `B.arrow(X) ⊆ B`. -/
@[reassoc (attr := simp)]
lemma mapObjIso_hom_comp_arrow (X : CategoryTheory.Subobject (B : C)) :
    (mapObjIso B.arrow X).hom ≫ X.arrow = CategoryTheory.Subobject.ofLE _ B (map_arrow_obj_le B X) := by
  rw [← CategoryTheory.cancel_mono B.arrow, CategoryTheory.Subobject.ofLE_arrow, CategoryTheory.Category.assoc, mapObjIso_hom_arrow]

end MapArrow

section Pullback

variable [HasPullbacks C] {Y E : C} (q : Y ⟶ E)

/-- The restrictions of `q` to the preimages of `X' ≤ Y'` are compatible with the inclusions. -/
@[reassoc]
lemma ofLE_pullback_comp_pullbackπ {X' Y' : CategoryTheory.Subobject E} (h : X' ≤ Y') :
    CategoryTheory.Subobject.ofLE _ _ ((CategoryTheory.Subobject.pullback q).monotone.imp h) ≫ CategoryTheory.Subobject.pullbackπ q Y' = CategoryTheory.Subobject.pullbackπ q X' ≫ CategoryTheory.Subobject.ofLE X' Y' h := by
  rw [← CategoryTheory.cancel_mono Y'.arrow, CategoryTheory.Category.assoc, (CategoryTheory.Subobject.isPullback q Y').w, CategoryTheory.Subobject.ofLE_arrow_assoc,
    CategoryTheory.Category.assoc, CategoryTheory.Subobject.ofLE_arrow, (CategoryTheory.Subobject.isPullback q X').w]

end Pullback

end CategoryTheory.Subobject
end Stacks
