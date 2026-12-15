module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Retract

/-!
# Retracts of zero objects

A retract of a zero object is a zero object. The statement needs no zero morphisms: the
retraction data already exhibit an isomorphism once the two morphisms out of the zero
object are identified.
-/

@[expose] public section

namespace Stacks
universe v u

namespace CategoryTheory.Limits
open scoped _root_.CategoryTheory _root_.CategoryTheory.Limits

/-- A retract of a zero object is a zero object. -/
lemma IsZero.of_retract {C : Type u} [CategoryTheory.Category.{v} C] {X Y : C} (hX : CategoryTheory.Limits.IsZero X)
    (r : CategoryTheory.Retract Y X) : CategoryTheory.Limits.IsZero Y :=
  hX.of_iso ⟨r.i, r.r, r.retract, hX.eq_of_src _ _⟩

end CategoryTheory.Limits
end Stacks
