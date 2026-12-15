module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import StacksCore.Tactic.StacksAttribute

/-!
# The morphism of limits induced by a functor of index categories

Let `M : I ⥤ C` and `N : J ⥤ C` be diagrams, and `H : I ⥤ J` a functor. A natural transformation
`t : H ⋙ N ⟶ M` induces a unique morphism `θ : limit N ⟶ limit M` compatible with the
projections, and dually a natural transformation `t : M ⟶ H ⋙ N` induces a unique morphism
`θ : colimit M ⟶ colimit N` compatible with the coprojections.

Mathlib's `limit.pre N H ≫ limMap t` and `colimMap t ≫ colimit.pre N H` construct these morphisms
only when the composite diagram `H ⋙ N` has a limit (resp. colimit); the statements here assume
only that `M` and `N` do.

## Main statements

* `CategoryTheory.Limits.limit.existsUnique_comp_π_eq`: the morphism of limits.
* `CategoryTheory.Limits.colimit.existsUnique_ι_comp_eq`: the morphism of colimits.
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory.Limits
open scoped _root_.CategoryTheory _root_.CategoryTheory.Limits

variable {I J C : Type*} [Category* I] [Category* J] [Category* C]

/-- Given diagrams `M : I ⥤ C` and `N : J ⥤ C` with limits, a functor `H : I ⥤ J` and a
natural transformation `t : H ⋙ N ⟶ M`, there is a unique morphism
`θ : limit N ⟶ limit M` such that `limit.π N (H.obj i) ≫ t.app i = θ ≫ limit.π M i` for
every `i`. -/
@[stacks 002L]
lemma limit.existsUnique_comp_π_eq (M : I ⥤ C) (N : J ⥤ C) [CategoryTheory.Limits.HasLimit M] [CategoryTheory.Limits.HasLimit N]
    (H : I ⥤ J) (t : H ⋙ N ⟶ M) :
    ∃! θ : CategoryTheory.Limits.limit N ⟶ CategoryTheory.Limits.limit M, ∀ i, CategoryTheory.Limits.limit.π N (H.obj i) ≫ t.app i = θ ≫ CategoryTheory.Limits.limit.π M i :=
  ⟨CategoryTheory.Limits.limit.lift M
      { pt := CategoryTheory.Limits.limit N
        π :=
          { app i := CategoryTheory.Limits.limit.π N (H.obj i) ≫ t.app i
            naturality i i' f := by simp [← t.naturality f] } },
    fun i ↦ by rw [CategoryTheory.Limits.limit.lift_π], fun θ hθ ↦ CategoryTheory.Limits.limit.hom_ext fun i ↦ by rw [← hθ i, CategoryTheory.Limits.limit.lift_π]⟩

/-- Given diagrams `M : I ⥤ C` and `N : J ⥤ C` with colimits, a functor `H : I ⥤ J` and a
natural transformation `t : M ⟶ H ⋙ N`, there is a unique morphism
`θ : colimit M ⟶ colimit N` such that `colimit.ι M i ≫ θ = t.app i ≫ colimit.ι N (H.obj i)` for
every `i`. -/
@[stacks 002K]
lemma colimit.existsUnique_ι_comp_eq (M : I ⥤ C) (N : J ⥤ C) [CategoryTheory.Limits.HasColimit M] [CategoryTheory.Limits.HasColimit N]
    (H : I ⥤ J) (t : M ⟶ H ⋙ N) :
    ∃! θ : CategoryTheory.Limits.colimit M ⟶ CategoryTheory.Limits.colimit N, ∀ i, CategoryTheory.Limits.colimit.ι M i ≫ θ = t.app i ≫ CategoryTheory.Limits.colimit.ι N (H.obj i) :=
  ⟨CategoryTheory.Limits.colimit.desc M
      { pt := CategoryTheory.Limits.colimit N
        ι :=
          { app i := t.app i ≫ CategoryTheory.Limits.colimit.ι N (H.obj i)
            naturality i i' f := by rw [← CategoryTheory.Category.assoc, t.naturality f]; simp } },
    fun i ↦ CategoryTheory.Limits.colimit.ι_desc _ i, fun θ hθ ↦ CategoryTheory.Limits.colimit.hom_ext fun i ↦ by rw [hθ i, CategoryTheory.Limits.colimit.ι_desc]⟩

end CategoryTheory.Limits
end Stacks
