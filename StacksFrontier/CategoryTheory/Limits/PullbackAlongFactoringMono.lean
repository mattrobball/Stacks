module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import StacksCore.Tactic.StacksAttribute

/-!
# The pullback of a monomorphism along a morphism that factors through it

If `m : A ⟶ D` is a monomorphism and `f : B ⟶ D` factors as `g ≫ m`, then the pullback of `m`
along `f` is `B` itself: the second projection `B ×_D A ⟶ B` is an isomorphism, with inverse the
lift of `g` and the identity.

## Main results

* `CategoryTheory.Limits.isIso_pullback_snd_of_factors_through_mono`.

## Implementation notes

The inverse is `pullback.lift g (𝟙 B)`.  That it is a section of the second projection is the
defining property of the lift; that it is a retraction needs
`pullback.snd m f ≫ g = pullback.fst m f`, which holds after composing with the monomorphism `m`
because both sides then become the cartesian square's own commutation.
-/

namespace Stacks
@[expose] public section

namespace CategoryTheory.Limits
open scoped _root_.CategoryTheory _root_.CategoryTheory.Limits

/-- If a monomorphism `m` is a factor of `f`, the second projection of the pullback of `m` along
`f` is an isomorphism. -/
theorem isIso_pullback_snd_of_factors_through_mono {C : Type*} [CategoryTheory.Category C] {A B D : C}
    (m : A ⟶ D) (f : B ⟶ D) [CategoryTheory.Mono m] [CategoryTheory.Limits.HasPullback m f] (g : B ⟶ A) (hg : g ≫ m = f) :
    CategoryTheory.IsIso (CategoryTheory.Limits.pullback.snd m f) := by
  have hcond : g ≫ m = 𝟙 B ≫ f := by rw [hg, CategoryTheory.Category.id_comp]
  refine ⟨CategoryTheory.Limits.pullback.lift g (𝟙 B) hcond, ?_, ?_⟩
  · refine CategoryTheory.Limits.pullback.hom_ext ?_ ?_
    · rw [CategoryTheory.Category.assoc, CategoryTheory.Limits.pullback.lift_fst, CategoryTheory.Category.id_comp, ← CategoryTheory.cancel_mono m,
        CategoryTheory.Category.assoc, hg, CategoryTheory.Limits.pullback.condition]
    · rw [CategoryTheory.Category.assoc, CategoryTheory.Limits.pullback.lift_snd, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
  · rw [CategoryTheory.Limits.pullback.lift_snd]

end CategoryTheory.Limits

end
end Stacks
