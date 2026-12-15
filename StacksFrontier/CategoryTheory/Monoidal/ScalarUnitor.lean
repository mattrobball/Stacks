module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Scalars acting through the monoidal unit

Let `𝒞` be a monoidal category which is `R`-linear for a commutative ring `R`. Multiplication by
`a ∈ R` on the unit object, whiskered on the right with an object `X` and conjugated by the left
unitor, is an endomorphism of `X`; when it is multiplication by `a` for every `X`, the scalars
act on the tensor product through either factor:

`(a • 𝟙 X) ▷ Y = a • 𝟙 (X ⊗ Y)` and, if `𝒞` is braided, `X ◁ (a • 𝟙 Y) = a • 𝟙 (X ⊗ Y)`.

The condition is stable under isomorphism of objects and is carried along any monoidal
`R`-linear functor, so it passes from a monoidal category to its monoidal localizations, which is
how the monoidal categories built by localization (sheaves, homotopy and derived categories)
acquire it.

## Main results

* `CategoryTheory.MonoidalCategory.smul_id_eq_leftUnitor_of_iso`: invariance under isomorphism.
* `CategoryTheory.MonoidalCategory.smul_id_eq_leftUnitor_map`: transport along a monoidal linear
  functor.
* `CategoryTheory.MonoidalCategory.smul_id_whiskerRight_of_forall` and
  `CategoryTheory.MonoidalCategory.whiskerLeft_smul_id_of_forall`: linearity of whiskering.
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory

variable {R : Type*} [CommRing R] {𝒞 : Type*} [CategoryTheory.Category 𝒞] [CategoryTheory.Preadditive 𝒞] [CategoryTheory.Linear R 𝒞]
  [CategoryTheory.MonoidalCategory 𝒞]

/-- The action of a scalar through the unit object is compatible with isomorphisms: if
multiplication by `a` on `X` is the action through the unit, so is multiplication by `a` on any
object isomorphic to `X`. -/
theorem smul_id_eq_leftUnitor_of_iso {X Y : 𝒞} (e : X ≅ Y) (a : R)
    (h : a • 𝟙 X = (λ_ X).inv ≫ ((a • 𝟙 (𝟙_ 𝒞)) ▷ X) ≫ (λ_ X).hom) :
    a • 𝟙 Y = (λ_ Y).inv ≫ ((a • 𝟙 (𝟙_ 𝒞)) ▷ Y) ≫ (λ_ Y).hom := by
  have h' : a • 𝟙 Y = e.inv ≫ (a • 𝟙 X) ≫ e.hom := by simp
  rw [h', h]
  simp only [CategoryTheory.Category.assoc]
  rw [← CategoryTheory.MonoidalCategory.leftUnitor_naturality, ← CategoryTheory.MonoidalCategory.whisker_exchange_assoc, CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality_assoc]
  simp

variable (R) in
/-- **Scalars act on a tensor product through the left factor**, as soon as every scalar acts on
every object through the unit object. -/
theorem smul_id_whiskerRight_of_forall
    (h : ∀ (a : R) (X : 𝒞), a • 𝟙 X = (λ_ X).inv ≫ ((a • 𝟙 (𝟙_ 𝒞)) ▷ X) ≫ (λ_ X).hom)
    (a : R) (X Y : 𝒞) : (a • 𝟙 X) ▷ Y = a • 𝟙 (X ⊗ Y) := by
  rw [h a X, h a (X ⊗ Y), CategoryTheory.MonoidalCategory.whiskerRight_tensor]
  simp only [CategoryTheory.MonoidalCategory.comp_whiskerRight, CategoryTheory.MonoidalCategory.leftUnitor_inv_whiskerRight, CategoryTheory.MonoidalCategory.leftUnitor_whiskerRight,
    CategoryTheory.Category.assoc]

/-- **Scalars act on a tensor product through the right factor**, in a braided category in
which every scalar acts on every object through the unit object. -/
theorem whiskerLeft_smul_id_of_forall [CategoryTheory.BraidedCategory 𝒞]
    (h : ∀ (a : R) (X : 𝒞), a • 𝟙 X = (λ_ X).inv ≫ ((a • 𝟙 (𝟙_ 𝒞)) ▷ X) ≫ (λ_ X).hom)
    (a : R) (X Y : 𝒞) : X ◁ (a • 𝟙 Y) = a • 𝟙 (X ⊗ Y) := by
  rw [← CategoryTheory.cancel_mono (β_ X Y).hom, CategoryTheory.BraidedCategory.braiding_naturality_right,
    smul_id_whiskerRight_of_forall R h]
  simp

variable {𝒟 : Type*} [CategoryTheory.Category 𝒟] [CategoryTheory.Preadditive 𝒟] [CategoryTheory.Linear R 𝒟] [CategoryTheory.MonoidalCategory 𝒟]

/-- A monoidal `R`-linear functor carries the action of a scalar through the unit object to the
action through the unit object. -/
theorem smul_id_eq_leftUnitor_map (L : 𝒞 ⥤ 𝒟) [L.Monoidal] [L.Linear R] (a : R) (X : 𝒞)
    (h : a • 𝟙 X = (λ_ X).inv ≫ ((a • 𝟙 (𝟙_ 𝒞)) ▷ X) ≫ (λ_ X).hom) :
    a • 𝟙 (L.obj X) = (λ_ (L.obj X)).inv ≫ ((a • 𝟙 (𝟙_ 𝒟)) ▷ L.obj X) ≫ (λ_ (L.obj X)).hom := by
  have hL : a • 𝟙 (L.obj X) = L.map (a • 𝟙 X) := by simp
  rw [hL, h, L.map_comp, L.map_comp, CategoryTheory.Functor.Monoidal.map_leftUnitor_inv,
    CategoryTheory.Functor.Monoidal.map_whiskerRight, CategoryTheory.Functor.Monoidal.map_leftUnitor]
  simp only [CategoryTheory.Category.assoc, CategoryTheory.Functor.Monoidal.μ_δ_assoc, L.map_smul, L.map_id]
  rw [← CategoryTheory.MonoidalCategory.comp_whiskerRight_assoc, ← CategoryTheory.MonoidalCategory.comp_whiskerRight_assoc]
  simp [CategoryTheory.Functor.Monoidal.ε_η]

end CategoryTheory.MonoidalCategory
end Stacks
