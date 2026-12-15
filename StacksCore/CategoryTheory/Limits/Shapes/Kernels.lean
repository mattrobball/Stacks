module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import StacksCore.Tactic.StacksAttribute

/-! # Kernels and cokernels of composites

`KernelFork.IsLimit.ofIsPullback`: the kernel of a composite `g ≫ e` is the pullback along `g` of
the kernel of `e`, and conversely (`IsPullback.of_isKernel`) a commutative square between a kernel
of `g ≫ e` and a kernel of `e` is a pullback; dually `CokernelCofork.IsColimit.ofIsPushout`: the
cokernel of `m ≫ g` is the pushout along `g` of the cokernel of `m`, and conversely
(`IsPushout.of_isCokernel`) a commutative square between a cokernel of `m` and a cokernel of
`m ≫ g` is a pushout. All need only zero morphisms. -/

@[expose] public section

namespace Stacks
add_to_stacks 0106 CategoryTheory.Limits.kernel
add_to_stacks 0106 CategoryTheory.Limits.cokernel

namespace CategoryTheory.Limits.KernelFork.IsLimit
open scoped _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.KernelFork _root_.CategoryTheory.Limits.KernelFork.IsLimit

variable {C : Type*} [Category* C] [CategoryTheory.Limits.HasZeroMorphisms C]

/-- If `m` is a kernel of `e` and `(fst, snd)` is a pullback of `(g, m)`, then `fst` is a kernel
of `g ≫ e`: the kernel of a composite is the pullback of the kernel. This generalises the abelian
`Abelian.isLimitKernelForkOfIsPullback` (kernel of `j ≫ cokernel.π i`) to any category with zero
morphisms. -/
noncomputable def ofIsPullback {P X' Y W Z : C} {fst : P ⟶ Y} {snd : P ⟶ X'} {g : Y ⟶ W}
    {m : X' ⟶ W} (sq : CategoryTheory.IsPullback fst snd g m) {e : W ⟶ Z} {w : m ≫ e = 0}
    (hm : CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.KernelFork.ofι m w)) :
    CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.KernelFork.ofι fst (show fst ≫ g ≫ e = 0 by
      rw [sq.w_assoc, w, CategoryTheory.Limits.comp_zero])) := by
  have : CategoryTheory.Mono m := CategoryTheory.Limits.mono_of_isLimit_fork hm
  have : CategoryTheory.Mono fst := CategoryTheory.Limits.PullbackCone.mono_fst_of_is_pullback_of_mono sq.isLimit
  refine CategoryTheory.Limits.KernelFork.IsLimit.ofι' _ _ fun {T} k hk => ?_
  obtain ⟨l, hl⟩ := CategoryTheory.Limits.KernelFork.IsLimit.lift' hm (k ≫ g) (by rwa [CategoryTheory.Category.assoc])
  rw [CategoryTheory.Limits.Fork.ι_ofι] at hl
  exact ⟨sq.lift k l hl.symm, sq.lift_fst _ _ _⟩

end CategoryTheory.Limits.KernelFork.IsLimit

namespace CategoryTheory.Limits.CokernelCofork.IsColimit
open scoped _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Limits.CokernelCofork _root_.CategoryTheory.Limits.CokernelCofork.IsColimit

variable {C : Type*} [Category* C] [CategoryTheory.Limits.HasZeroMorphisms C]

/-- If `e` is a cokernel of `m` and `(inl, inr)` is a pushout of `(g, e)`, then `inl` is a
cokernel of `m ≫ g`: the cokernel of a composite is the pushout of the cokernel. Dual to
`KernelFork.IsLimit.ofIsPullback`. -/
noncomputable def ofIsPushout {X' W Y Z P : C} {g : W ⟶ Y} {e : W ⟶ Z} {inl : Y ⟶ P}
    {inr : Z ⟶ P} (sq : CategoryTheory.IsPushout g e inl inr) {m : X' ⟶ W} {w : m ≫ e = 0}
    (he : CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.CokernelCofork.ofπ e w)) :
    CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.CokernelCofork.ofπ inl (show (m ≫ g) ≫ inl = 0 by
      rw [CategoryTheory.Category.assoc, sq.w, ← CategoryTheory.Category.assoc, w, CategoryTheory.Limits.zero_comp])) := by
  have : CategoryTheory.Epi e := CategoryTheory.Limits.epi_of_isColimit_cofork he
  have : CategoryTheory.Epi inl := CategoryTheory.Limits.PushoutCocone.epi_inl_of_is_pushout_of_epi sq.isColimit
  refine CategoryTheory.Limits.CokernelCofork.IsColimit.ofπ' _ _ fun {T} k hk => ?_
  obtain ⟨l, hl⟩ := CategoryTheory.Limits.CokernelCofork.IsColimit.desc' he (g ≫ k) (by rwa [← CategoryTheory.Category.assoc])
  rw [CategoryTheory.Limits.Cofork.π_ofπ] at hl
  exact ⟨sq.desc k l hl.symm, sq.inl_desc _ _ _⟩

end CategoryTheory.Limits.CokernelCofork.IsColimit

namespace CategoryTheory.IsPullback
open scoped _root_.CategoryTheory _root_.CategoryTheory.IsPullback

open Limits _root_.CategoryTheory.Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- If `m` is a kernel of `e` and `k` is a kernel of `g ≫ e`, then a commutative square
`k ≫ g = t ≫ m` is a pullback: the converse of `KernelFork.IsLimit.ofIsPullback`. -/
lemma of_isKernel {P X' Y W Z : C} {k : P ⟶ Y} {t : P ⟶ X'} {g : Y ⟶ W} {m : X' ⟶ W}
    (comm : k ≫ g = t ≫ m) {e : W ⟶ Z} {w : m ≫ e = 0} (hm : IsLimit (KernelFork.ofι m w))
    {w' : k ≫ g ≫ e = 0} (hk : IsLimit (KernelFork.ofι k w')) : CategoryTheory.IsPullback k t g m := by
  have : CategoryTheory.Mono m := mono_of_isLimit_fork hm
  have : CategoryTheory.Mono k := mono_of_isLimit_fork hk
  have lift : ∀ s : PullbackCone g m, { l : s.pt ⟶ P // l ≫ k = s.fst } := fun s => by
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hk s.fst
      (by rw [← CategoryTheory.Category.assoc, s.condition, CategoryTheory.Category.assoc, w, comp_zero])
    exact ⟨l, hl⟩
  refine CategoryTheory.IsPullback.of_isLimit' ⟨comm⟩ (PullbackCone.IsLimit.mk _ (fun s => (lift s).val)
    (fun s => (lift s).property) (fun s => ?_) (fun s l h₁ _ => ?_))
  · rw [← CategoryTheory.cancel_mono m, CategoryTheory.Category.assoc, ← comm, ← CategoryTheory.Category.assoc, (lift s).property, s.condition]
  · rw [← CategoryTheory.cancel_mono k, h₁, (lift s).property]

end CategoryTheory.IsPullback

namespace CategoryTheory.IsPushout
open scoped _root_.CategoryTheory _root_.CategoryTheory.IsPushout

open Limits _root_.CategoryTheory.Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- If `e` is a cokernel of `m` and `p` is a cokernel of `m ≫ g`, then a commutative square
`g ≫ p = e ≫ q` is a pushout: the converse of `CokernelCofork.IsColimit.ofIsPushout`, dual to
`IsPullback.of_isKernel`. -/
lemma of_isCokernel {X' W Y Z P : C} {g : W ⟶ Y} {e : W ⟶ Z} {p : Y ⟶ P} {q : Z ⟶ P}
    (comm : g ≫ p = e ≫ q) {m : X' ⟶ W} {w : m ≫ e = 0}
    (he : IsColimit (CokernelCofork.ofπ e w)) {w' : (m ≫ g) ≫ p = 0}
    (hp : IsColimit (CokernelCofork.ofπ p w')) : CategoryTheory.IsPushout g e p q := by
  have : CategoryTheory.Epi e := epi_of_isColimit_cofork he
  have : CategoryTheory.Epi p := epi_of_isColimit_cofork hp
  have desc : ∀ s : PushoutCocone g e, { l : P ⟶ s.pt // p ≫ l = s.inl } := fun s => by
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hp s.inl
      (by rw [CategoryTheory.Category.assoc, s.condition, ← CategoryTheory.Category.assoc, w, zero_comp])
    exact ⟨l, hl⟩
  refine CategoryTheory.IsPushout.of_isColimit' ⟨comm⟩ (PushoutCocone.IsColimit.mk _ (fun s => (desc s).val)
    (fun s => (desc s).property) (fun s => ?_) (fun s l h₁ _ => ?_))
  · rw [← CategoryTheory.cancel_epi e, ← CategoryTheory.Category.assoc, ← comm, CategoryTheory.Category.assoc, (desc s).property, s.condition]
  · rw [← CategoryTheory.cancel_epi p, h₁, (desc s).property]

end CategoryTheory.IsPushout
end Stacks
