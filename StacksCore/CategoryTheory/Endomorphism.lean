module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Endomorphism rings under fully faithful functors

A fully faithful functor `F` induces an isomorphism `End X ≃ End (F.obj X)`. Mathlib records
the multiplicative version `CategoryTheory.Functor.FullyFaithful.mulEquivEnd`; this file upgrades
it to a ring isomorphism (for additive functors between preadditive categories) and to an
`R`-algebra isomorphism (for `R`-linear functors between `R`-linear categories).
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory.Functor.FullyFaithful
open scoped _root_.CategoryTheory _root_.CategoryTheory.Functor _root_.CategoryTheory.Functor.FullyFaithful

open CategoryTheory.Linear

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [CategoryTheory.Category.{v₁} C] {D : Type u₂} [CategoryTheory.Category.{v₂} D]
  [CategoryTheory.Preadditive C] [CategoryTheory.Preadditive D] {F : C ⥤ D} [F.Additive] (hF : F.FullyFaithful) (X : C)

/-- `mulEquivEnd` as an isomorphism between endomorphism rings. -/
@[simps!]
noncomputable def ringEquivEnd : CategoryTheory.End X ≃+* CategoryTheory.End (F.obj X) where
  __ := hF.mulEquivEnd X
  map_add' _ _ := by ext; simp [CategoryTheory.Functor.FullyFaithful.mulEquivEnd]

/-- `mulEquivEnd` as an isomorphism between endomorphism algebras. -/
@[simps!]
noncomputable def algEquivEnd (R : Type*) [CommSemiring R] [CategoryTheory.Linear R C]
    [CategoryTheory.Linear R D] [F.Linear R] : CategoryTheory.End X ≃ₐ[R] CategoryTheory.End (F.obj X) where
  __ := (FullyFaithful.ringEquivEnd hF X)
  map_smul' r f := by
    ext
    simp

end CategoryTheory.Functor.FullyFaithful
end Stacks
