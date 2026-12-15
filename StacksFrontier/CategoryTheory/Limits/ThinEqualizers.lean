module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Thin

/-!
# Every functor out of a thin category preserves equalizers

In a thin category the two arrows of a parallel pair are equal, so the identity of the source is
an equalizer of them (`CategoryTheory.Limits.isLimitIdFork`). Any functor carries that equalizer
to the identity fork of the two equal image arrows, which is again an equalizer. So every functor
out of a thin category, for instance out of the category of opens of a topological space,
preserves equalizers.

## Main results

* `CategoryTheory.Limits.preservesLimitsOfShape_walkingParallelPair_of_isThin`: a functor out of a
  thin category preserves equalizers.
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory.Limits
open scoped _root_.CategoryTheory _root_.CategoryTheory.Limits

variable {C D : Type*} [Category* C] [Category* D] [Quiver.IsThin C]

/-- **Every functor out of a thin category preserves equalizers.** The two arrows of a parallel
pair in a thin category are equal, so the identity fork is an equalizer, and its image under any
functor is the identity fork of the two equal image arrows. -/
theorem preservesLimitsOfShape_walkingParallelPair_of_isThin (F : C ⥤ D) :
    CategoryTheory.Limits.PreservesLimitsOfShape CategoryTheory.Limits.WalkingParallelPair F where
  preservesLimit {K} := by
    have h : K.map CategoryTheory.Limits.WalkingParallelPairHom.left = K.map CategoryTheory.Limits.WalkingParallelPairHom.right :=
      Subsingleton.elim _ _
    have : CategoryTheory.Limits.PreservesLimit (CategoryTheory.Limits.parallelPair (K.map CategoryTheory.Limits.WalkingParallelPairHom.left)
        (K.map CategoryTheory.Limits.WalkingParallelPairHom.right)) F :=
      CategoryTheory.Limits.preservesLimit_of_preserves_limit_cone (CategoryTheory.Limits.isLimitIdFork h)
        ((CategoryTheory.Limits.isLimitMapConeForkEquiv F _).symm
          (CategoryTheory.Limits.Fork.IsLimit.mk _ (fun s ↦ s.ι) (fun s ↦ by simp)
            (fun s m hm ↦ by simpa using hm)))
    exact CategoryTheory.Limits.preservesLimit_of_iso_diagram F (CategoryTheory.Limits.diagramIsoParallelPair K).symm

end CategoryTheory.Limits
end Stacks
