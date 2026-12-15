module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-! # Additivity after exchanging the arguments of a bifunctor -/

namespace Stacks
@[expose] public section

namespace CategoryTheory.Functor
open scoped _root_.CategoryTheory _root_.CategoryTheory.Functor

variable {C D E : Type*} [CategoryTheory.Category C] [CategoryTheory.Category D] [CategoryTheory.Category E]

/-- A bifunctor additive in its second variable is additive after exchanging the variables. -/
instance flip_additive [CategoryTheory.Preadditive D] [CategoryTheory.Preadditive E]
    (F : C ⥤ D ⥤ E) [∀ X, (F.obj X).Additive] : F.flip.Additive where
  map_add := CategoryTheory.NatTrans.ext <| funext fun X ↦ (F.obj X).map_add

/-- Fixing the second variable of an additive bifunctor gives an additive functor. -/
instance flip_obj_additive [CategoryTheory.Preadditive C] [CategoryTheory.Preadditive E]
    (F : C ⥤ D ⥤ E) [F.Additive] (Y : D) : (F.flip.obj Y).Additive where
  map_add := CategoryTheory.NatTrans.congr_app F.map_add Y

end CategoryTheory.Functor

end
end Stacks
