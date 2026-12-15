module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift

/-!
# The morphism out of a right derived functor commutes with the shift

Let `RF : H ⥤ D` be a right derived functor of `F : C ⥤ D` along a localization `L : C ⥤ H`,
with unit `α : F ⟶ L ⋙ RF`, everything commuting with shifts by an additive group `A` and `RF`
carrying the shift-commutation of `CategoryTheory.Functor.IsRightDerivedFunctor.commShift`. For
a functor `G : H ⥤ D` commuting with the shift and a natural transformation `β : F ⟶ L ⋙ G`
compatible with the shift, the morphism `RF ⟶ G` induced by the universal property,
`CategoryTheory.Functor.rightDerivedDesc`, is compatible with the shift.

## Main results

* `CategoryTheory.Functor.IsRightDerivedFunctor.rightDerivedDesc_commShift`: the morphism
  `RF.rightDerivedDesc α W G β` commutes with the shift.
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory
open scoped _root_.CategoryTheory

namespace Functor
open scoped _root_.CategoryTheory.Functor

namespace IsRightDerivedFunctor
open scoped _root_.CategoryTheory.Functor.IsRightDerivedFunctor

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  (RF : H ⥤ D) {F : C ⥤ D} {L : C ⥤ H}
  (α : F ⟶ L ⋙ RF) (W : CategoryTheory.MorphismProperty C) [L.IsLocalization W]
  [RF.IsRightDerivedFunctor α W]
  (A : Type*) [AddGroup A] [CategoryTheory.HasShift C A] [CategoryTheory.HasShift D A] [CategoryTheory.HasShift H A]
  [W.IsCompatibleWithShift A] [F.CommShift A] [L.CommShift A]
  (G : H ⥤ D) [G.CommShift A] (β : F ⟶ L ⋙ G) [CategoryTheory.NatTrans.CommShift β A]

/-- **The morphism out of a right derived functor induced by a shift-compatible transformation
is shift-compatible**, for the shift-commutation of the right derived functor deduced from its
unit. -/
theorem rightDerivedDesc_commShift :
    letI := CategoryTheory.Functor.IsRightDerivedFunctor.commShift RF α W A
    CategoryTheory.NatTrans.CommShift (RF.rightDerivedDesc α W G β) A := by
  let := CategoryTheory.Functor.IsRightDerivedFunctor.commShift RF α W A
  refine ⟨fun a => ?_⟩
  refine CategoryTheory.Functor.rightDerived_ext (RF := CategoryTheory.shiftFunctor H a ⋙ RF)
    (α := CategoryTheory.Functor.IsRightDerivedFunctor.precomposeShiftNatTrans RF α a) (W := W) _ _ _ ?_
  ext X
  have h₁ := CategoryTheory.Functor.IsRightDerivedFunctor.comp_map_commShiftIso_hom_app RF α W (A := A) a X
  have h₂ := CategoryTheory.NatTrans.shift_app_comm β a X
  have hfac := CategoryTheory.Functor.rightDerived_fac_app RF α W G β X
  have hfac' := CategoryTheory.Functor.rightDerived_fac_app RF α W G β (X⟦a⟧)
  have hnat := (RF.rightDerivedDesc α W G β).naturality ((L.commShiftIso a).hom.app X)
  simp only [CategoryTheory.Functor.commShiftIso_comp_hom_app] at h₂
  simp only [CategoryTheory.NatTrans.comp_app, CategoryTheory.Functor.whiskerLeft_app, CategoryTheory.Functor.IsRightDerivedFunctor.precomposeShiftNatTrans_app,
    CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.whiskerRight_app, CategoryTheory.Category.assoc]
  rw [reassoc_of% h₁, ← CategoryTheory.Functor.map_comp, hfac, reassoc_of% hnat, reassoc_of% hfac', ← h₂]

end IsRightDerivedFunctor

end Functor

end CategoryTheory
end Stacks
