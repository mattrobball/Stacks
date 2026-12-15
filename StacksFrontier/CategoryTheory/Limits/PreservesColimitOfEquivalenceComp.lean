module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Preservation of one colimit along an equivalence of index categories

If `F` preserves the colimit of `e.functor ⋙ K` for an equivalence `e : J ≌ J'`, then it preserves
the colimit of `K`. This is the single-diagram form of Mathlib's
`CategoryTheory.Limits.preservesColimitsOfShape_of_equiv`.

## Main results

* `CategoryTheory.Limits.preservesColimit_of_equivalence_comp`: preservation of the colimit of `K`
  from that of `e.functor ⋙ K`.
* `CategoryTheory.Limits.preservesColimit_discrete_of_equiv`: the case of a family indexed by a
  type, reindexed along an equivalence of types.
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory.Limits
open scoped _root_.CategoryTheory _root_.CategoryTheory.Limits

variable {C D : Type*} [CategoryTheory.Category C] [CategoryTheory.Category D] {J J' : Type*} [CategoryTheory.Category J] [CategoryTheory.Category J']

/-- **Preservation of a single colimit along an equivalence of index categories**: if `F` preserves
the colimit of `e.functor ⋙ K` for an equivalence `e : J ≌ J'`, it preserves the colimit of `K`. -/
lemma preservesColimit_of_equivalence_comp (e : J ≌ J') (K : J' ⥤ C) (F : C ⥤ D)
    [CategoryTheory.Limits.PreservesColimit (e.functor ⋙ K) F] : CategoryTheory.Limits.PreservesColimit K F where
  preserves {c} t := ⟨by
    let equ := e.invFunIdAssoc (K ⋙ F)
    have := (CategoryTheory.Limits.isColimitOfPreserves F (t.whiskerEquivalence e)).whiskerEquivalence e.symm
    apply ((CategoryTheory.Limits.IsColimit.precomposeInvEquiv equ _).symm this).ofIsoColimit
    refine CategoryTheory.Limits.Cocone.ext (CategoryTheory.Iso.refl _) fun j => ?_
    simp [equ, ← CategoryTheory.Functor.map_comp]⟩

/-- **Preservation of the direct sum of a family along a reindexing**: if `F` preserves the direct
sum of `Z ∘ σ` for an equivalence of types `σ : I ≃ I'`, it preserves that of `Z`. -/
lemma preservesColimit_discrete_of_equiv {I I' : Type*} (σ : I ≃ I') (Z : I' → C) (F : C ⥤ D)
    [CategoryTheory.Limits.PreservesColimit (CategoryTheory.Discrete.functor (Z ∘ σ)) F] : CategoryTheory.Limits.PreservesColimit (CategoryTheory.Discrete.functor Z) F :=
  have : CategoryTheory.Limits.PreservesColimit ((CategoryTheory.Discrete.equivalence σ).functor ⋙ CategoryTheory.Discrete.functor Z) F :=
    CategoryTheory.Limits.preservesColimit_of_iso_diagram F (K₁ := CategoryTheory.Discrete.functor (Z ∘ σ))
      (CategoryTheory.Discrete.natIso fun _ => CategoryTheory.Iso.refl _)
  preservesColimit_of_equivalence_comp (CategoryTheory.Discrete.equivalence σ) (CategoryTheory.Discrete.functor Z) F

end CategoryTheory.Limits
end Stacks
