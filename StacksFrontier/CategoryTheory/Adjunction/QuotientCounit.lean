module

public import StacksFrontier.CategoryTheory.Adjunction.Quotient
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Quotient
import all StacksFrontier.CategoryTheory.Adjunction.Quotient

/-!
# Additions to `StacksFrontier.CategoryTheory.Adjunction.Quotient`

Declarations extending `StacksFrontier.CategoryTheory.Adjunction.Quotient`, kept in their own
module.
-/

namespace Stacks
@[expose] public section

namespace CategoryTheory.Quotient
open scoped _root_.CategoryTheory _root_.CategoryTheory.Quotient

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [CategoryTheory.Category.{v₁} C] {D : Type u₂} [CategoryTheory.Category.{v₂} D]
variable (r : HomRel C) (s : HomRel D) {L : C ⥤ D} {R : D ⥤ C}

/-- The counit of a descended adjunction is invertible at the image of an object at which the
counit downstairs is invertible. -/
theorem isIso_adjunctionOfSquares_counit_app {L' : CategoryTheory.Quotient r ⥤ CategoryTheory.Quotient s}
    {R' : CategoryTheory.Quotient s ⥤ CategoryTheory.Quotient r} (adj : L ⊣ R) (α : L ⋙ CategoryTheory.Quotient.functor s ≅ CategoryTheory.Quotient.functor r ⋙ L')
    (β : R ⋙ CategoryTheory.Quotient.functor r ≅ CategoryTheory.Quotient.functor s ⋙ R') (Y : D) [CategoryTheory.IsIso (adj.counit.app Y)] :
    CategoryTheory.IsIso ((adjunctionOfSquares r s adj α β).counit.app ((CategoryTheory.Quotient.functor s).obj Y)) := by
  unfold adjunctionOfSquares
  simp only [CategoryTheory.Adjunction.ofNatIsoRight_counit, CategoryTheory.Adjunction.ofNatIsoLeft_counit, CategoryTheory.NatTrans.comp_app]
  have : CategoryTheory.IsIso ((CategoryTheory.Quotient.functor s).map (adj.counit.app Y)) := inferInstance
  exact CategoryTheory.IsIso.comp_isIso' inferInstance (CategoryTheory.IsIso.comp_isIso' inferInstance this)

end CategoryTheory.Quotient

end
end Stacks
