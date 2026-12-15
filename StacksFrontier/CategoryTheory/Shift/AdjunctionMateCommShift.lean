module

public import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# The adjoint transpose of a shift-compatible natural transformation

Let `adj : F ⊣ G` be an adjunction between categories carrying a shift by an additive monoid
`A`, compatible with the shift in the sense of `CategoryTheory.Adjunction.CommShift`, and let
`H` and `K` be two further functors into the two categories, also compatible with the shift.
The adjunction turns a natural transformation `τ : H ⟶ K ⋙ G` into its adjoint transpose
`H ⋙ F ⟶ K`, whose value at an object is the inverse hom-equivalence applied to the value of
`τ`. This file records that the transpose commutes with the shift as soon as `τ` does.

## Main results

* `CategoryTheory.Adjunction.homEquiv_symm_app_commShift`: the shift compatibility of the
  transpose, in the form of a commuting square at an object.
* `CategoryTheory.Adjunction.natTrans_commShift_of_homEquiv_symm`: a natural transformation
  `H ⋙ F ⟶ K` whose values are the transposes of the values of `τ` commutes with the shift.
-/

namespace Stacks
@[expose] public section

namespace CategoryTheory.Adjunction
open scoped _root_.CategoryTheory _root_.CategoryTheory.Adjunction

open _root_.CategoryTheory.Category

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {B : Type u₁} [CategoryTheory.Category.{v₁} B] {E : Type u₂} [CategoryTheory.Category.{v₂} E]
  {D : Type u₃} [CategoryTheory.Category.{v₃} D] (A : Type*) [AddMonoid A]
  [CategoryTheory.HasShift B A] [CategoryTheory.HasShift E A] [CategoryTheory.HasShift D A]
  {F : B ⥤ E} {G : E ⥤ B} (adj : F ⊣ G)
  [F.CommShift A] [G.CommShift A] [adj.CommShift A]
  (H : D ⥤ B) (K : D ⥤ E) [H.CommShift A] [K.CommShift A]
  (τ : H ⟶ K ⋙ G) [CategoryTheory.NatTrans.CommShift τ A]

/-- The adjoint transpose of a natural transformation commuting with the shift commutes with the
shift. Both sides are compared after applying the hom-equivalence of the adjunction, where the
statement becomes the compatibility of `τ` with the shift. -/
lemma homEquiv_symm_app_commShift (X : D) (a : A) :
    (CategoryTheory.Functor.commShiftIso (H ⋙ F) a).hom.app X ≫
        (((adj.homEquiv (H.obj X) (K.obj X)).symm (τ.app X))⟦a⟧') =
      (adj.homEquiv (H.obj (X⟦a⟧)) (K.obj (X⟦a⟧))).symm
          (τ.app (X⟦a⟧)) ≫ (K.commShiftIso a).hom.app X := by
  apply (adj.homEquiv (H.obj (X⟦a⟧)) (K.obj X⟦a⟧)).injective
  simp only [CategoryTheory.Functor.commShiftIso_comp_hom_app,
    CategoryTheory.Adjunction.homEquiv_apply, CategoryTheory.Adjunction.homEquiv_symm_apply]
  simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.map_comp, CategoryTheory.Adjunction.shift_counit_app, CategoryTheory.Functor.id_obj,
    CategoryTheory.Functor.commShiftIso_inv_naturality_assoc, assoc, CategoryTheory.Iso.hom_inv_id_app_assoc,
    CategoryTheory.Adjunction.unit_naturality_assoc, CategoryTheory.Adjunction.right_triangle_components, comp_id,
    CategoryTheory.Adjunction.right_triangle_components_assoc]
  calc
    _ = τ.app (X⟦a⟧) ≫ (CategoryTheory.Functor.commShiftIso (K ⋙ G) a).hom.app X ≫
          (G.commShiftIso a).inv.app (K.obj X) := by
      simpa using congrArg (fun f => f ≫ (G.commShiftIso a).inv.app (K.obj X))
        (CategoryTheory.NatTrans.shift_app_comm τ a X)
    _ = τ.app (X⟦a⟧) ≫ G.map ((K.commShiftIso a).hom.app X) := by
      simp [CategoryTheory.Functor.commShiftIso_comp_hom_app]

/-- A natural transformation `H ⋙ F ⟶ K` whose value at every object is the adjoint transpose
of the value of `τ` commutes with the shift. -/
lemma natTrans_commShift_of_homEquiv_symm (σ : H ⋙ F ⟶ K)
    (hσ : ∀ X : D, σ.app X = (adj.homEquiv (H.obj X) (K.obj X)).symm (τ.app X)) :
    CategoryTheory.NatTrans.CommShift σ A := by
  apply CategoryTheory.NatTrans.CommShift.of_core
  intro a
  constructor
  ext X
  change (CategoryTheory.Functor.commShiftIso (H ⋙ F) a).hom.app X ≫ (σ.app X)⟦a⟧' =
    σ.app (X⟦a⟧) ≫ (K.commShiftIso a).hom.app X
  rw [hσ X, hσ (X⟦a⟧)]
  exact homEquiv_symm_app_commShift A adj H K τ X a

end CategoryTheory.Adjunction

end
end Stacks
