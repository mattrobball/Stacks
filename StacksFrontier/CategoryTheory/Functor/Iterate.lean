module

public import Mathlib.CategoryTheory.Equivalence
public import StacksFrontier.AlgebraicTopology.StandardResolution.Godement

/-!
# Iterates of a natural transformation out of the identity

For an endofunctor `F : C ⥤ C` and `n : ℕ`, the `n`-fold composite `F^{∘ n} = F ∘ ⋯ ∘ F` is
`CategoryTheory.Functor.iterate`. For a natural transformation `μ : 𝟭 ⟶ F` this file defines its
`n`-fold iterate `𝟭 ⟶ F^{∘ n}`, whose component at `X` is `X ⟶ F X ⟶ ⋯ ⟶ F^{∘ n} X`.

## Main definitions

* `CategoryTheory.Functor.iterateNatTrans`: the `n`-fold iterate of `μ : 𝟭 ⟶ F`.

## Main results

* `CategoryTheory.Functor.isEquivalence_iterate`: the iterates of an autoequivalence are
  autoequivalences.
* `CategoryTheory.Functor.iterateNatTrans_app_zero`,
  `CategoryTheory.Functor.iterateNatTrans_app_succ`: the components of the iterate.
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory.Functor
open scoped _root_.CategoryTheory _root_.CategoryTheory.Functor

universe v u

variable {C : Type u} [CategoryTheory.Category.{v} C] (F : C ⥤ C)

/-- **The iterates of an autoequivalence are autoequivalences.** -/
instance isEquivalence_iterate [F.IsEquivalence] : ∀ n : ℕ, ((iterate F n)).IsEquivalence
  | 0 => inferInstanceAs (𝟭 C).IsEquivalence
  | n + 1 =>
    have := isEquivalence_iterate n
    inferInstanceAs ((iterate F n) ⋙ F).IsEquivalence

variable {F}

/-- The `n`-fold iterate `𝟭 ⟶ F^{∘ n}` of a natural transformation `μ : 𝟭 ⟶ F`: its component at
`X` is the composite `X ⟶ F X ⟶ ⋯ ⟶ F^{∘ n} X` of the components of `μ`. -/
def iterateNatTrans (μ : 𝟭 C ⟶ F) : ∀ n : ℕ, 𝟭 C ⟶ (iterate F n)
  | 0 => 𝟙 _
  | n + 1 => iterateNatTrans μ n ≫ ((iterate F n)).rightUnitor.inv ≫ CategoryTheory.Functor.whiskerLeft ((iterate F n)) μ

/-- The component of the `0`-fold iterate is the identity. -/
@[simp]
theorem iterateNatTrans_app_zero (μ : 𝟭 C ⟶ F) (X : C) :
    (iterateNatTrans μ 0).app X = 𝟙 X := rfl

/-- The component of the `(n + 1)`-fold iterate at `X` is that of the `n`-fold iterate followed by
the component of `μ` at `F^{∘ n} X`. -/
@[simp]
theorem iterateNatTrans_app_succ (μ : 𝟭 C ⟶ F) (n : ℕ) (X : C) :
    (iterateNatTrans μ (n + 1)).app X =
      (iterateNatTrans μ n).app X ≫ μ.app (((iterate F n)).obj X) :=
  congrArg ((iterateNatTrans μ n).app X ≫ ·) (CategoryTheory.Category.id_comp (μ.app (((iterate F n)).obj X)))

end CategoryTheory.Functor
end Stacks
