module

public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# A coproduct with a single nonvanishing summand

A coproduct `∐ A` in a preadditive category all but one of whose summands are zero objects is
that one summand.

## Main definitions

* `CategoryTheory.Limits.coprodIsoOfSingleSupport`: the isomorphism `∐ A ≅ A i₀`, for a family
  `A : ι → D` with `IsZero (A i)` for every `i ≠ i₀`.
-/

namespace Stacks
@[expose] public noncomputable section

namespace CategoryTheory.Limits
open scoped _root_.CategoryTheory _root_.CategoryTheory.Limits

/-- A coproduct all but one of whose summands vanish is that summand. -/
public def coprodIsoOfSingleSupport {D : Type*} [CategoryTheory.Category D] [CategoryTheory.Preadditive D] {ι : Type*}
    (A : ι → D) [CategoryTheory.Limits.HasCoproduct A] (i₀ : ι) (h : ∀ i, i ≠ i₀ → CategoryTheory.Limits.IsZero (A i)) :
    ∐ A ≅ A i₀ := by
  classical
  refine ⟨CategoryTheory.Limits.Sigma.desc (fun i => if hi : i = i₀ then CategoryTheory.eqToHom (congrArg A hi) else 0),
    CategoryTheory.Limits.Sigma.ι A i₀, ?_, by simp⟩
  refine CategoryTheory.Limits.Sigma.hom_ext _ _ fun i => ?_
  by_cases hi : i = i₀
  · subst hi
    simp
  · exact (h i hi).eq_of_src _ _

end CategoryTheory.Limits

end
end Stacks
