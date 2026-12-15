module

public import StacksFrontier.CategoryTheory.Monoidal.Reseat

/-!
# Monoidal functors and re-seated monoidal structures

`CategoryTheory.MonoidalCategory.reseat e ε` is a monoidal structure on `C` whose tensor
bifunctor and unit are prescribed terms isomorphic to those of a given structure, and the identity
functor is monoidal from it to the given one (`CategoryTheory.MonoidalCategory.reseatMonoidal`).
This file records the converse and the consequence for a monoidal functor: a functor which is
monoidal for two given structures is monoidal for their re-seatings.

## Main definitions

* `CategoryTheory.MonoidalCategory.reseatMonoidalInverse` — the identity functor is monoidal from
  the given structure to the re-seated one.
* `CategoryTheory.MonoidalCategory.Functor.monoidalReseat` — a monoidal functor is monoidal for
  re-seatings of the structures of its source and target.
-/

@[expose] public noncomputable section

namespace Stacks
universe v₁ v₂ u₁ u₂

namespace CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory

variable {C : Type u₁} [CategoryTheory.Category.{v₁} C] [MC : CategoryTheory.MonoidalCategory C] {T : C ⥤ C ⥤ C} {U : C}

/-- The identity functor is monoidal from a monoidal structure to its re-seating: the inverse
of the monoidal equivalence `CategoryTheory.MonoidalCategory.reseatMonoidal`. -/
@[instance_reducible]
def reseatMonoidalInverse (e : CategoryTheory.MonoidalCategory.curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) :
    @CategoryTheory.Functor.Monoidal C _ MC C _ (reseat e ε) (𝟭 C) :=
  @CategoryTheory.Equivalence.inverseMonoidal C _ (reseat e ε) C _ MC (CategoryTheory.Equivalence.refl)
    (MonoidalCategory.reseatMonoidal e ε)

variable {D : Type u₂} [CategoryTheory.Category.{v₂} D] [MD : CategoryTheory.MonoidalCategory D] {T' : D ⥤ D ⥤ D} {U' : D}

/-- **A monoidal functor is monoidal for re-seatings** of the monoidal structures of its source
and target: it is the composite of the identity, monoidal from the re-seated source to the
given one, the functor, and the identity, monoidal from the given target to its re-seating. -/
@[instance_reducible]
def Functor.monoidalReseat (F : C ⥤ D) [F.Monoidal] (e : CategoryTheory.MonoidalCategory.curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U)
    (e' : CategoryTheory.MonoidalCategory.curriedTensor D ≅ T') (ε' : 𝟙_ D ≅ U') :
    @CategoryTheory.Functor.Monoidal C _ (reseat e ε) D _ (reseat e' ε') F :=
  @CategoryTheory.Functor.Monoidal.instComp C _ (reseat e ε) C _ MC D _ (reseat e' ε') (𝟭 C) (F ⋙ 𝟭 D)
    (MonoidalCategory.reseatMonoidal e ε)
    (@CategoryTheory.Functor.Monoidal.instComp C _ MC D _ MD D _ (reseat e' ε') F (𝟭 D) _
      (reseatMonoidalInverse e' ε'))

end CategoryTheory.MonoidalCategory
end Stacks
