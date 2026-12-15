module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Limits.Types.Products
public import StacksCore.Tactic.StacksAttribute

/-!
# Colimits and finite products of sets (Stacks 09WQ)

Part (1) of Stacks 09WQ isolates what survives of "colimits commute with finite
products of sets" when filteredness is weakened to the bare pairwise-cocone
condition: the canonical comparison
`colim (M ⨯ N) ⟶ colim M ⨯ colim N` is still *surjective*, though no longer
injective.

The comparison is Mathlib's `Limits.prodComparison` at the colimit functor
`colim : (I ⥤ Type v) ⥤ Type v`, and the product `M ⨯ N` is the categorical binary
product in the functor category, which `CategoryTheory.FunctorToTypes` identifies
with the pointwise product. The hypothesis is the amalgamation condition
`∀ x y, ∃ z, (x ⟶ z) × (y ⟶ z)` alone — exactly the shape of Mathlib's
`IsFilteredOrEmpty.cocone_objs`, and strictly weaker than `IsFiltered I`, which is
why Mathlib's `isIso_colimitPointwiseProductToProductColimit` does not apply.

Part (2) of the tag, that injectivity genuinely fails, is
`exists_not_injective_prodComparison_colim` in
`StacksFrontier.CategoryTheory.Filtered.FiniteProductsNotInjective`, where both parts are
combined as `colim_prod_surjective_and_not_injective`.

The instance hypothesis `HasColimitsOfShape I (Type v)` is what makes `colim` a
functor and hence `prodComparison` expressible; it is automatic for a small index
category.
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory.Limits
open scoped _root_.CategoryTheory _root_.CategoryTheory.Limits

universe v u

variable {I : Type u} [CategoryTheory.Category.{v} I]

/-- **Stacks 09WQ (1).** If every pair of objects of `I` admits a common upper bound,
then for all set-valued diagrams `M, N : I ⥤ Type v` the canonical comparison
`colim (M ⨯ N) ⟶ colim M ⨯ colim N` is surjective.

Given a pair of elements, choose representatives at indices `i` and `j`, push both
along arrows into a common `k`, and pair them there; the resulting element of
`colim (M ⨯ N)` maps to the original pair. -/
@[stacks 09WQ "(1)"]
theorem surjective_prodComparison_colim [CategoryTheory.Limits.HasColimitsOfShape I (Type v)]
    (h : ∀ x y : I, ∃ (z : I) (_ : x ⟶ z) (_ : y ⟶ z), True)
    (M N : I ⥤ Type v) :
    Function.Surjective (CategoryTheory.Limits.prodComparison (CategoryTheory.Limits.colim : (I ⥤ Type v) ⥤ Type v) M N) := by
  intro p
  obtain ⟨i, m, hm⟩ := CategoryTheory.Limits.Types.jointly_surjective' (F := M)
    ((CategoryTheory.Limits.prod.fst : CategoryTheory.Limits.colim.obj M ⨯ CategoryTheory.Limits.colim.obj N ⟶ CategoryTheory.Limits.colim.obj M) p)
  obtain ⟨j, n, hn⟩ := CategoryTheory.Limits.Types.jointly_surjective' (F := N)
    ((CategoryTheory.Limits.prod.snd : CategoryTheory.Limits.colim.obj M ⨯ CategoryTheory.Limits.colim.obj N ⟶ CategoryTheory.Limits.colim.obj N) p)
  obtain ⟨k, f, g, -⟩ := h i j
  set w : (M ⨯ N).obj k := CategoryTheory.FunctorToTypes.prodMk (M.map f m) (N.map g n) with hw
  have key : ∀ {P : I ⥤ Type v} (f : M ⨯ N ⟶ P)
      (g : CategoryTheory.Limits.colim.obj M ⨯ CategoryTheory.Limits.colim.obj N ⟶ CategoryTheory.Limits.colim.obj P),
      CategoryTheory.Limits.prodComparison (CategoryTheory.Limits.colim : (I ⥤ Type v) ⥤ Type v) M N ≫ g = CategoryTheory.Limits.colim.map f →
      g (CategoryTheory.Limits.prodComparison (CategoryTheory.Limits.colim : (I ⥤ Type v) ⥤ Type v) M N (CategoryTheory.Limits.colimit.ι (M ⨯ N) k w))
        = CategoryTheory.Limits.colimit.ι P k (f.app k w) := by
    intro P f g hfg
    have e1 := CategoryTheory.ConcreteCategory.congr_hom hfg (CategoryTheory.Limits.colimit.ι (M ⨯ N) k w)
    have e2 := CategoryTheory.ConcreteCategory.congr_hom (CategoryTheory.Limits.ι_colimMap f k) w
    simp only [CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.Limits.colim_map] at e1 e2
    exact e1.trans e2
  refine ⟨CategoryTheory.Limits.colimit.ι (M ⨯ N) k w, ?_⟩
  apply (CategoryTheory.Limits.Types.binaryProductIso (CategoryTheory.Limits.colim.obj M) (CategoryTheory.Limits.colim.obj N)).toEquiv.injective
  simp only [CategoryTheory.Iso.toEquiv_fun]
  refine Prod.ext ?_ ?_
  · simp only [CategoryTheory.Limits.Types.binaryProductIso_hom_comp_fst_apply]
    rw [key _ _ (CategoryTheory.Limits.prodComparison_fst _ _ _), hw, CategoryTheory.FunctorToTypes.prodMk_fst, CategoryTheory.Limits.colimit.w_apply, hm]
  · simp only [CategoryTheory.Limits.Types.binaryProductIso_hom_comp_snd_apply]
    rw [key _ _ (CategoryTheory.Limits.prodComparison_snd _ _ _), hw, CategoryTheory.FunctorToTypes.prodMk_snd, CategoryTheory.Limits.colimit.w_apply, hn]

end CategoryTheory.Limits
end Stacks
