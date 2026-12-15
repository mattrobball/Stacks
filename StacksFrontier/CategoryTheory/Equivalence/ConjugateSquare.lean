module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Whiskering

/-!
# Conjugating a commuting square of functors by equivalences

A square of functors whose two horizontal edges are equivalences can be read with those edges
reversed. Given equivalences `e : A ≌ A'` and `e' : C ≌ C'`, functors `Q : A ⥤ C` and
`P : A' ⥤ C'` and an isomorphism `e.functor ⋙ P ≅ Q ⋙ e'.functor`, the square with the two
equivalences replaced by their inverses again commutes.

## Main definitions

* `CategoryTheory.Equivalence.conjugateSquare`: the resulting isomorphism
  `e.inverse ⋙ Q ≅ P ⋙ e'.inverse`.
-/

namespace Stacks
@[expose] public section

namespace CategoryTheory.Equivalence
open scoped _root_.CategoryTheory _root_.CategoryTheory.Equivalence

variable {A : Type*} [CategoryTheory.Category A] {A' : Type*} [CategoryTheory.Category A']
  {C : Type*} [CategoryTheory.Category C] {C' : Type*} [CategoryTheory.Category C']

/-- **Conjugate a commuting square of functors by equivalences on its two horizontal sides.**
The inverse of an equivalence replaces it on both sides at once: the comparison is built from
the unit of `e'` and the counit of `e`. -/
def conjugateSquare (e : A ≌ A') (e' : C ≌ C') {P : A' ⥤ C'} {Q : A ⥤ C}
    (α : e.functor ⋙ P ≅ Q ⋙ e'.functor) : e.inverse ⋙ Q ≅ P ⋙ e'.inverse :=
  (CategoryTheory.Functor.rightUnitor (e.inverse ⋙ Q)).symm ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (e.inverse ⋙ Q) e'.unitIso ≪≫
    CategoryTheory.Functor.isoWhiskerLeft e.inverse (CategoryTheory.Functor.isoWhiskerRight α.symm e'.inverse) ≪≫
    CategoryTheory.Functor.isoWhiskerRight e.counitIso (P ⋙ e'.inverse) ≪≫
    CategoryTheory.Functor.leftUnitor (P ⋙ e'.inverse)

end CategoryTheory.Equivalence

end
end Stacks
