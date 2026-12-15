module

public import StacksFrontier.CategoryTheory.Adjunction.RestrictEquivalence
public import StacksFrontier.CategoryTheory.Triangulated.LinearTriangulatedEquivalence
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Restricting an adjunction of linear triangulated categories to an equivalence

Let `F ⊣ G` be an adjunction between `R`-linear pretriangulated categories `C` and `D`, and let
`P` and `Q` be triangulated subcategories of `C` and `D` carried into each other by `F` and `G`.
If the unit is invertible on `P` and `G` reflects isomorphisms between objects of `Q`, the
adjunction restricts to an equivalence `P ≌ Q` whose functor is `F` on `P`. When `F` commutes
with the shifts, is triangulated and is `R`-linear, so is this functor, because the inclusion of
`Q` is fully faithful, triangulated and commutes with the shifts. The restricted equivalence is
then an equivalence of `R`-linear triangulated categories.

## Main definitions

* `CategoryTheory.Adjunction.restrictLinearTriangulatedEquivalence`: **the restricted
  equivalence `P ≌ Q` as an equivalence of `R`-linear triangulated categories.**

## Main results

* `CategoryTheory.Adjunction.restrictLinearTriangulatedEquivalence_equivalence`: its underlying
  equivalence is `Adjunction.restrictEquivalence`.
-/

namespace Stacks
@[expose] public noncomputable section

namespace CategoryTheory.Adjunction
open scoped _root_.CategoryTheory _root_.CategoryTheory.Adjunction

open _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated

universe w v₁ v₂ u₁ u₂

variable (R : Type w) [Ring R]
  {C : Type u₁} [CategoryTheory.Category.{v₁} C] [HasZeroObject C] [CategoryTheory.Preadditive C] [CategoryTheory.HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C] [CategoryTheory.Linear R C]
  {D : Type u₂} [CategoryTheory.Category.{v₂} D] [HasZeroObject D] [CategoryTheory.Preadditive D] [CategoryTheory.HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [CategoryTheory.Pretriangulated D] [CategoryTheory.Linear R D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {P : CategoryTheory.ObjectProperty C} {Q : CategoryTheory.ObjectProperty D}
  [P.IsTriangulated] [Q.IsTriangulated] [F.CommShift ℤ] [F.IsTriangulated] [F.Linear R]
  (hF : ∀ X, P X → Q (F.obj X)) (hG : ∀ Y, Q Y → P (G.obj Y))
  (hu : ∀ X, P X → CategoryTheory.IsIso (adj.unit.app X))
  (hr : ∀ ⦃Y Y' : D⦄ (g : Y ⟶ Y'), Q Y → Q Y' → CategoryTheory.IsIso (G.map g) → CategoryTheory.IsIso g)

/-- The functor of the restricted equivalence commutes with the shifts, compatibly with the
identification of its composite with the inclusion of `Q` with `F` on `P`. -/
@[instance_reducible]
instance restrictEquivalence_functor_commShift :
    ((restrictEquivalence adj hF hG hu hr)).functor.CommShift ℤ :=
  CategoryTheory.Functor.CommShift.ofComp ((restrictEquivalenceFunctorCompι adj hF hG hu hr)) ℤ

/-- The identification of the functor of the restricted equivalence followed by the inclusion of
`Q` with `F` on `P` commutes with the shifts. -/
instance restrictEquivalenceFunctorCompι_hom_commShift :
    CategoryTheory.NatTrans.CommShift ((restrictEquivalenceFunctorCompι adj hF hG hu hr)).hom ℤ :=
  CategoryTheory.Functor.CommShift.ofComp_compatibility _ _

/-- **The functor of the restricted equivalence is triangulated.** -/
instance restrictEquivalence_functor_isTriangulated :
    ((restrictEquivalence adj hF hG hu hr)).functor.IsTriangulated :=
  (CategoryTheory.Functor.isTriangulated_iff_comp_right
    ((restrictEquivalenceFunctorCompι adj hF hG hu hr))).2 inferInstance

/-- **The functor of the restricted equivalence is `R`-linear.** -/
instance restrictEquivalence_functor_linear :
    ((restrictEquivalence adj hF hG hu hr)).functor.Linear R where
  map_smul f r := by
    ext
    exact F.map_smul r f.hom

/-- **An adjunction of `R`-linear triangulated categories whose left adjoint commutes with the
shifts, is triangulated and is `R`-linear, whose unit is invertible on the triangulated
subcategory `P` and whose right adjoint reflects isomorphisms between objects of the triangulated
subcategory `Q`, restricts to an equivalence `P ≌ Q` of `R`-linear triangulated categories.** -/
def restrictLinearTriangulatedEquivalence :
    LinearTriangulatedEquivalence R P.FullSubcategory Q.FullSubcategory where
  equivalence := (restrictEquivalence adj hF hG hu hr)
  commShift := (Adjunction.restrictEquivalence_functor_commShift adj hF hG hu hr)
  isTriangulated := (Adjunction.restrictEquivalence_functor_isTriangulated adj hF hG hu hr)
  linear := (Adjunction.restrictEquivalence_functor_linear (adj := adj) R hF hG hu hr)

/-- The underlying equivalence of `restrictLinearTriangulatedEquivalence` is the restricted
equivalence. -/
theorem restrictLinearTriangulatedEquivalence_equivalence :
    ((Adjunction.restrictLinearTriangulatedEquivalence (adj := adj) R hF hG hu hr)).equivalence =
      (restrictEquivalence adj hF hG hu hr) :=
  rfl

end CategoryTheory.Adjunction

end
end Stacks
