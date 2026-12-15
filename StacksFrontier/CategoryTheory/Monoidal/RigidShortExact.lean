module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals of a pure short exact sequence

Let `C` be an abelian monoidal category in which tensoring on the left is right exact, and let
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence whose three terms have right duals. If the
sequence stays a monomorphism on the left after tensoring on the right with any object, that is
`f ▷ T : X₁ ⊗ T ⟶ X₂ ⊗ T` is a monomorphism for every `T`, then the sequence of right duals and
right adjoint mates

  `0 ⟶ X₃ᘁ ⟶ X₂ᘁ ⟶ X₁ᘁ ⟶ 0`

is short exact. For sheaves of modules the hypothesis holds when `X₃` is flat (Stacks 03EX), so
this is the exactness of the dual of a short exact sequence of finite locally free modules.

The proof reads morphisms out of `Xᘁ`, resp. into `Xᘁ`, through the duality: `g : Xᘁ ⟶ T`
corresponds to `η ≫ X ◁ g : 𝟙 ⟶ X ⊗ T`, and `φ : T ⟶ Xᘁ` to `φ ▷ X ≫ ε : T ⊗ X ⟶ 𝟙`; under
these bijections precomposition with a mate `fᘁ` becomes postcomposition with `f ▷ T`, resp.
precomposition with `T ◁ f`. The epimorphy of `X₂ᘁ ⟶ X₁ᘁ` is then the monomorphy of `f ▷ T`,
and the left exactness is the right exactness of `T ⊗ -`.

## Main definitions

* `CategoryTheory.ShortComplex.rightDual`: the short complex of right duals and right adjoint
  mates of a short complex whose terms have right duals.

## Main results

* `CategoryTheory.coevaluation_comp_whiskerLeft_comp_whiskerRight` and
  `CategoryTheory.whiskerRight_rightAdjointMate_comp_evaluation`: the two compatibilities of the
  duality bijections with mates.
* `CategoryTheory.coevaluation_comp_whiskerLeft_injective`,
  `CategoryTheory.whiskerRight_comp_evaluation_injective` and
  `CategoryTheory.whiskerRight_tensorRightHomEquiv_comp_evaluation`: the bijectivity of the
  duality bijections, in the form used here.
* `CategoryTheory.ShortComplex.ShortExact.rightDual`: **the dual of a short exact sequence which
  stays left exact after tensoring is short exact.**

## References

* [Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
* [Stacks Project, Tag 0FNY](https://stacks.math.columbia.edu/tag/0FNY)
* [Stacks Project, Tag 0ESD](https://stacks.math.columbia.edu/tag/0ESD)
-/

@[expose] public noncomputable section

namespace Stacks
namespace CategoryTheory
open scoped _root_.CategoryTheory

open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.Limits

variable {C : Type*} [CategoryTheory.Category C] [CategoryTheory.MonoidalCategory C]

/-! ### The duality bijections and mates -/

/-- The duality bijection `(X' ⊗ 𝟙 ⟶ T) ≃ (𝟙 ⟶ X ⊗ T)` of an exact pairing, evaluated on a
morphism out of `X'`. -/
theorem tensorLeftHomEquiv_unit_apply {X X' T : C} [CategoryTheory.ExactPairing X X'] (g : X' ⟶ T) :
    CategoryTheory.tensorLeftHomEquiv (𝟙_ C) X X' T ((ρ_ X').hom ≫ g) = η_ X X' ≫ X ◁ g := by
  simp only [CategoryTheory.tensorLeftHomEquiv, Equiv.coe_fn_mk, whiskerLeft_comp]
  rw [unitors_inv_equal, ← rightUnitor_inv_naturality_assoc, rightUnitor_tensor_inv]
  simp

/-- Under the duality bijection `(Xᘁ ⟶ T) ≃ (𝟙 ⟶ X ⊗ T)`, precomposition with the mate `fᘁ` is
postcomposition with `f ▷ T`. -/
theorem coevaluation_comp_whiskerLeft_comp_whiskerRight {X Y T : C} [CategoryTheory.HasRightDual X]
    [CategoryTheory.HasRightDual Y] (f : X ⟶ Y) (g : Xᘁ ⟶ T) :
    (η_ X Xᘁ ≫ X ◁ g) ≫ f ▷ T = η_ Y Yᘁ ≫ Y ◁ (fᘁ ≫ g) := by
  rw [CategoryTheory.Category.assoc, whisker_exchange, ← CategoryTheory.Category.assoc, ← CategoryTheory.coevaluation_comp_rightAdjointMate,
    CategoryTheory.Category.assoc, whiskerLeft_comp]

/-- The duality bijection `(Xᘁ ⟶ T) ≃ (𝟙 ⟶ X ⊗ T)` is injective. -/
theorem coevaluation_comp_whiskerLeft_injective {X T : C} [CategoryTheory.HasRightDual X] {g g' : Xᘁ ⟶ T}
    (h : η_ X Xᘁ ≫ X ◁ g = η_ X Xᘁ ≫ X ◁ g') : g = g' := by
  rw [← tensorLeftHomEquiv_unit_apply, ← tensorLeftHomEquiv_unit_apply] at h
  simpa using (CategoryTheory.tensorLeftHomEquiv (𝟙_ C) X Xᘁ T).injective h

/-- Under the duality bijection `(T ⟶ Xᘁ) ≃ (T ⊗ X ⟶ 𝟙)`, postcomposition with the mate `fᘁ` is
precomposition with `T ◁ f`. -/
theorem whiskerRight_rightAdjointMate_comp_evaluation {X Y T : C} [CategoryTheory.HasRightDual X]
    [CategoryTheory.HasRightDual Y] (f : X ⟶ Y) (φ : T ⟶ Yᘁ) :
    (φ ≫ fᘁ) ▷ X ≫ ε_ X Xᘁ = T ◁ f ≫ φ ▷ Y ≫ ε_ Y Yᘁ := by
  rw [comp_whiskerRight, CategoryTheory.Category.assoc, CategoryTheory.rightAdjointMate_comp_evaluation, ← CategoryTheory.Category.assoc,
    ← whisker_exchange, CategoryTheory.Category.assoc]

/-- The duality bijection `(T ⟶ Xᘁ) ≃ (T ⊗ X ⟶ 𝟙)` is injective. -/
theorem whiskerRight_comp_evaluation_injective {X T : C} [CategoryTheory.HasRightDual X] {φ φ' : T ⟶ Xᘁ}
    (h : φ ▷ X ≫ ε_ X Xᘁ = φ' ▷ X ≫ ε_ X Xᘁ) : φ = φ' := by
  have h' := congrArg (CategoryTheory.tensorRightHomEquiv T X Xᘁ (𝟙_ C)) h
  rw [CategoryTheory.tensorRightHomEquiv_whiskerRight_comp_evaluation,
    CategoryTheory.tensorRightHomEquiv_whiskerRight_comp_evaluation] at h'
  simpa using h'

/-- The duality bijection `(T ⟶ Xᘁ) ≃ (T ⊗ X ⟶ 𝟙)` is surjective: its inverse is read off
`tensorRightHomEquiv`. -/
theorem whiskerRight_tensorRightHomEquiv_comp_evaluation {X T : C} [CategoryTheory.HasRightDual X]
    (χ : T ⊗ X ⟶ 𝟙_ C) :
    (CategoryTheory.tensorRightHomEquiv T X Xᘁ (𝟙_ C) χ ≫ (λ_ _).hom) ▷ X ≫ ε_ X Xᘁ = χ := by
  apply (CategoryTheory.tensorRightHomEquiv T X Xᘁ (𝟙_ C)).injective
  rw [CategoryTheory.tensorRightHomEquiv_whiskerRight_comp_evaluation]
  simp

/-! ### The dual of a short complex -/

section Preadditive

variable [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalPreadditive C]

/-- The short complex `X₃ᘁ ⟶ X₂ᘁ ⟶ X₁ᘁ` of right duals and right adjoint mates of a short complex
`X₁ ⟶ X₂ ⟶ X₃` whose terms have right duals. -/
abbrev ShortComplex.rightDual (S : CategoryTheory.ShortComplex C) [CategoryTheory.HasRightDual S.X₁] [CategoryTheory.HasRightDual S.X₂]
    [CategoryTheory.HasRightDual S.X₃] : CategoryTheory.ShortComplex C :=
  CategoryTheory.ShortComplex.mk (CategoryTheory.rightAdjointMate S.g) (CategoryTheory.rightAdjointMate S.f)
    (by rw [← CategoryTheory.comp_rightAdjointMate, S.zero]; simp [CategoryTheory.rightAdjointMate])

end Preadditive

section Abelian

variable [CategoryTheory.Abelian C] [CategoryTheory.MonoidalPreadditive C] [∀ T : C, PreservesFiniteColimits (tensorLeft T)]

/-- **The dual of a pure short exact sequence is short exact.** Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be
short exact, with right duals of its three terms, and such that `f ▷ T` is a monomorphism for
every object `T`. Then `0 ⟶ X₃ᘁ ⟶ X₂ᘁ ⟶ X₁ᘁ ⟶ 0` is short exact. -/
theorem ShortComplex.ShortExact.rightDual {S : CategoryTheory.ShortComplex C} (hS : S.ShortExact)
    [CategoryTheory.HasRightDual S.X₁] [CategoryTheory.HasRightDual S.X₂] [CategoryTheory.HasRightDual S.X₃]
    (hpure : ∀ T : C, CategoryTheory.Mono (S.f ▷ T)) : (CategoryTheory.ShortComplex.rightDual S).ShortExact := by
  have hT : ∀ T : C, (S.map (tensorLeft T)).Exact ∧ CategoryTheory.Epi ((tensorLeft T).map S.g) := fun T =>
    (CategoryTheory.Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi (tensorLeft T)).1
      inferInstance S hS
  have hmono : CategoryTheory.Mono (CategoryTheory.rightAdjointMate S.g) := by
    refine ⟨fun {T} φ φ' h => ?_⟩
    have hepi : CategoryTheory.Epi (T ◁ S.g) := (hT T).2
    apply whiskerRight_comp_evaluation_injective
    rw [← CategoryTheory.cancel_epi (T ◁ S.g), ← whiskerRight_rightAdjointMate_comp_evaluation,
      ← whiskerRight_rightAdjointMate_comp_evaluation, h]
  have hepi : CategoryTheory.Epi (CategoryTheory.rightAdjointMate S.f) := by
    refine ⟨fun {T} g g' h => ?_⟩
    have := hpure T
    apply coevaluation_comp_whiskerLeft_injective
    rw [← CategoryTheory.cancel_mono (S.f ▷ T), coevaluation_comp_whiskerLeft_comp_whiskerRight,
      coevaluation_comp_whiskerLeft_comp_whiskerRight, h]
  refine CategoryTheory.ShortComplex.ShortExact.mk' ?_ hmono hepi
  have : CategoryTheory.Mono (CategoryTheory.ShortComplex.rightDual S).f := hmono
  refine CategoryTheory.ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun {T} φ hφ => ?_)
  have hex := (hT T).1
  have hepiT : CategoryTheory.Epi (S.map (tensorLeft T)).g := (hT T).2
  have hzero : (S.map (tensorLeft T)).f ≫ (φ ▷ S.X₂ ≫ ε_ S.X₂ S.X₂ᘁ) = 0 := by
    change T ◁ S.f ≫ _ = 0
    rw [← whiskerRight_rightAdjointMate_comp_evaluation]
    change (φ ≫ (CategoryTheory.ShortComplex.rightDual S).g) ▷ _ ≫ _ = 0
    rw [hφ, CategoryTheory.MonoidalPreadditive.zero_whiskerRight, zero_comp]
  let χ := hex.gIsCokernel.desc (CokernelCofork.ofπ _ hzero)
  refine ⟨CategoryTheory.tensorRightHomEquiv T S.X₃ S.X₃ᘁ (𝟙_ C) χ ≫ (λ_ _).hom, ?_⟩
  apply whiskerRight_comp_evaluation_injective
  change (_ ≫ CategoryTheory.rightAdjointMate S.g) ▷ S.X₂ ≫ _ = _
  rw [whiskerRight_rightAdjointMate_comp_evaluation,
    whiskerRight_tensorRightHomEquiv_comp_evaluation]
  exact hex.gIsCokernel.fac (CokernelCofork.ofπ _ hzero) WalkingParallelPair.one

end Abelian

end CategoryTheory
end Stacks
