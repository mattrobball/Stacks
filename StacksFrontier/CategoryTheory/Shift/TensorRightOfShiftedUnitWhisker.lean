module

public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import StacksFrontier.AlgebraicGeometry.ProjectionFormulaInvertible.Abstract
public import StacksFrontier.CategoryTheory.Shift.TensorRightOfShiftedUnit

/-!
# Tensoring on the right by a shifted unit, along a functor

For a bifunctor `T : C ⥤ C ⥤ C` commuting with the shift by `ℤ` in both variables, a functor
`G : D ⥤ C` and an object `U` with `G ⋙ (- ⊗ U) ≅ G`, the functor `G ⋙ (- ⊗ U⟦m⟧)` is
isomorphic to `G ⋙ ⟦m⟧`.

## Main definitions

* `CategoryTheory.Functor.whiskerLeftFlipObjShiftIsoOfUnitor`: the isomorphism
  `G ⋙ (- ⊗ U⟦m⟧) ≅ G ⋙ ⟦m⟧` induced by an isomorphism `G ⋙ (- ⊗ U) ≅ G`.
-/

namespace Stacks
@[expose] public noncomputable section

open scoped CategoryTheory.Prod

namespace CategoryTheory.Functor
open scoped _root_.CategoryTheory _root_.CategoryTheory.Functor

universe v u

variable {C : Type u} [CategoryTheory.Category.{v} C] (T : C ⥤ C ⥤ C)

variable [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [T.CommShift₂Int]

/-- If `G ⋙ (- ⊗ U)` is isomorphic to `G` by `ρ`, then `G ⋙ (- ⊗ U⟦m⟧) ≅ G ⋙ ⟦m⟧`: the
component at `M` is the commutation of `G M ⊗ -` with the shift by `m`, read at `U`, followed by
the shift of `ρ` at `M`. -/
def whiskerLeftFlipObjShiftIsoOfUnitor {D : Type*} [CategoryTheory.Category D] (G : D ⥤ C) (U : C)
    (ρ : G ⋙ T.flip.obj U ≅ G) (m : ℤ) :
    G ⋙ T.flip.obj (U⟦m⟧) ≅ G ⋙ CategoryTheory.shiftFunctor C m :=
  CategoryTheory.NatIso.ofComponents
    (fun M => ((T.obj (G.obj M)).commShiftIso m).app U ≪≫ (CategoryTheory.shiftFunctor C m).mapIso (ρ.app M))
    (fun {M M'} g => by
      dsimp
      simp only [CategoryTheory.Category.assoc]
      rw [← CategoryTheory.NatTrans.shift_app_comm_assoc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      congr 2
      simpa using ρ.hom.naturality g)

end CategoryTheory.Functor

end
end Stacks
