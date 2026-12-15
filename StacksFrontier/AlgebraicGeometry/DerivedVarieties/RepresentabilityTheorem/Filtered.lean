module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import StacksFrontier.CategoryTheory.Triangulated.Functor
public import StacksCore.Tactic.StacksAttribute

/-!
# Arrows along a triangulated functor form a filtered category

Let `ι : C ⥤ D` be a triangulated functor between pretriangulated categories. For every object
`X` of `D` the category of arrows `ι.obj E ⟶ X`, with `E` ranging over `C`, is filtered. The
case of interest is the inclusion of a full triangulated subcategory, where this says that
every object of `D` is approximated by a filtered system of objects of `C`.

## Main results

* `CategoryTheory.isFiltered_costructuredArrow`: the category of arrows to a fixed object along
  a triangulated functor is filtered.

## Implementation notes

The category of arrows in the source is Mathlib's `CategoryTheory.CostructuredArrow ι X`. The
underlying argument uses only the axioms of a pretriangulated category — in particular not the
octahedral axiom — so the hypotheses are stated for pretriangulated categories. It also uses
only that `ι` commutes with shifts and preserves distinguished triangles: neither fullness nor
faithfulness is needed. The statement is therefore given for an arbitrary triangulated functor,
with the inclusion of a full triangulated subcategory as a special case.

## References

* [Stacks Project, Tag 0FYF](https://stacks.math.columbia.edu/tag/0FYF)
-/

@[expose] public section

namespace Stacks
open CategoryTheory.Limits
open scoped ZeroObject

namespace CategoryTheory
open scoped _root_.CategoryTheory

universe v v' u u'

variable {C : Type u} {D : Type u'} [CategoryTheory.Category.{v} C] [CategoryTheory.Category.{v'} D]
  [HasZeroObject C] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C]
  [HasZeroObject D] [CategoryTheory.HasShift D ℤ] [CategoryTheory.Preadditive D]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [CategoryTheory.Pretriangulated D]
  (ι : C ⥤ D) [ι.CommShift ℤ] [ι.IsTriangulated]

/-- **Stacks Project, Tag 0FYF.** The category of arrows to a fixed object along a triangulated
functor is filtered. -/
@[stacks 0FYF]
lemma isFiltered_costructuredArrow (X : D) :
    CategoryTheory.IsFiltered (CategoryTheory.CostructuredArrow ι X) where
  nonempty := ⟨CategoryTheory.CostructuredArrow.mk (0 : ι.obj (0 : C) ⟶ X)⟩
  cocone_objs A B := by
    let Z : CategoryTheory.CostructuredArrow ι X := CategoryTheory.CostructuredArrow.mk
      (ι.map biprod.fst ≫ A.hom + ι.map biprod.snd ≫ B.hom)
    refine ⟨Z, CategoryTheory.CostructuredArrow.homMk biprod.inl ?_,
      CategoryTheory.CostructuredArrow.homMk biprod.inr ?_, trivial⟩
    all_goals
      dsimp [Z]
      rw [CategoryTheory.Preadditive.comp_add, ← CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc,
        ← ι.map_comp, ← ι.map_comp]
      simp
  cocone_maps {A B} f g := by
    obtain ⟨Z, q, r, hT⟩ :=
      CategoryTheory.Pretriangulated.distinguished_cocone_triangle (f.left - g.left)
    let T := CategoryTheory.Pretriangulated.Triangle.mk (f.left - g.left) q r
    obtain ⟨c, hc, _⟩ := CategoryTheory.Pretriangulated.complete_distinguished_triangle_morphism
      (ι.mapTriangle.obj T) (CategoryTheory.Pretriangulated.Triangle.mk
        (0 : (0 : D) ⟶ X) (𝟙 X) (0 : X ⟶ _))
      (ι.map_distinguished T hT) (CategoryTheory.Pretriangulated.contractible_distinguished₁ X)
      0 B.hom (by
        change ι.map (f.left - g.left) ≫ B.hom = _
        rw [ι.map_sub, CategoryTheory.Preadditive.sub_comp, CategoryTheory.CostructuredArrow.w f,
          CategoryTheory.CostructuredArrow.w g, sub_self, zero_comp])
    refine ⟨CategoryTheory.CostructuredArrow.mk c, CategoryTheory.CostructuredArrow.homMk q ?_,
      CategoryTheory.CostructuredArrow.hom_ext _ _ ?_⟩
    · change ι.map q ≫ c = B.hom
      simpa using (show ι.map q ≫ c = B.hom ≫ 𝟙 X from hc)
    · dsimp
      simpa only [CategoryTheory.Preadditive.sub_comp, sub_eq_zero] using
        (show (f.left - g.left) ≫ q = 0 from
          CategoryTheory.Pretriangulated.comp_distTriang_mor_zero₁₂ T hT)

end CategoryTheory
end Stacks
