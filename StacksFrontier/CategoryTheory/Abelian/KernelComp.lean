module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The kernel of a composite

Let `C` be an abelian category, `0 ⟶ N ⟶ B ⟶ A ⟶ 0` a short exact sequence with maps `n` and
`a`, and `b : A ⟶ L` a morphism. The kernel of the composite `a ≫ b` sits in a short exact
sequence `0 ⟶ N ⟶ ker (a ≫ b) ⟶ ker b ⟶ 0`.

## Main definitions

* `CategoryTheory.kernelCompSub`: the map `N ⟶ ker (a ≫ b)` induced by `n`.
* `CategoryTheory.kernelCompQuot`: the map `ker (a ≫ b) ⟶ ker b` induced by `a`.

## Main results

* `CategoryTheory.isPullback_kernelCompQuot`: `ker (a ≫ b)` is the pullback of `ker b` along `a`.
* `CategoryTheory.epi_kernelCompQuot`: `ker (a ≫ b) ⟶ ker b` is an epimorphism when `a` is.
* `CategoryTheory.shortExact_kernelComp`: the sequence `0 ⟶ N ⟶ ker (a ≫ b) ⟶ ker b ⟶ 0` is
  short exact.
-/

namespace Stacks
@[expose] public noncomputable section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory
open scoped _root_.CategoryTheory

variable {C : Type u} [CategoryTheory.Category.{v} C]

/-! ### The kernel of a composite -/

section KernelComp

variable [CategoryTheory.Abelian C]

/-- The factorisation of `n : N ⟶ B` through `ker (a ≫ b)`, available whenever `n ≫ a = 0`. -/
def kernelCompSub {N B A L : C} {n : N ⟶ B} {a : B ⟶ A} (hna : n ≫ a = 0) (b : A ⟶ L) :
    N ⟶ kernel (a ≫ b) :=
  kernel.lift (a ≫ b) n (by rw [← CategoryTheory.Category.assoc, hna, zero_comp])

/-- The factorisation of `ker (a ≫ b) ⟶ B ⟶ A` through `ker b`: the kernel of a composite maps
to the kernel of its second factor. -/
def kernelCompQuot {B A L : C} (a : B ⟶ A) (b : A ⟶ L) :
    kernel (a ≫ b) ⟶ kernel b :=
  kernel.lift b (kernel.ι (a ≫ b) ≫ a)
    (by rw [CategoryTheory.Category.assoc]; exact kernel.condition _)

/-- The composite of `kernelCompSub hna b` with the inclusion `ker (a ≫ b) ⟶ B` is `n`. -/
@[simp]
theorem kernelCompSub_ι {N B A L : C} {n : N ⟶ B} {a : B ⟶ A} (hna : n ≫ a = 0) (b : A ⟶ L) :
    kernelCompSub hna b ≫ kernel.ι (a ≫ b) = n :=
  kernel.lift_ι _ _ _

/-- The composite of `kernelCompQuot a b` with the inclusion `ker b ⟶ A` is the composite
`ker (a ≫ b) ⟶ B ⟶ A`. -/
@[simp]
theorem kernelCompQuot_ι {B A L : C} (a : B ⟶ A) (b : A ⟶ L) :
    kernelCompQuot a b ≫ kernel.ι b = kernel.ι (a ≫ b) ≫ a :=
  kernel.lift_ι _ _ _

/-- The composite `N ⟶ ker (a ≫ b) ⟶ ker b` is zero. -/
theorem kernelCompSub_comp_kernelCompQuot {N B A L : C} {n : N ⟶ B} {a : B ⟶ A}
    (hna : n ≫ a = 0) (b : A ⟶ L) : kernelCompSub hna b ≫ kernelCompQuot a b = 0 := by
  refine zero_of_comp_mono (kernel.ι b) ?_
  rw [CategoryTheory.Category.assoc, kernelCompQuot_ι, ← CategoryTheory.Category.assoc, kernelCompSub_ι, hna]

/-- **The kernel of a composite is the preimage of the kernel of its second factor.** The square
```
ker (a ≫ b) ⟶ ker b
     |            |
     v            v
     B    --a-->  A
```
is a pullback. -/
theorem isPullback_kernelCompQuot {B A L : C} (a : B ⟶ A) (b : A ⟶ L) :
    CategoryTheory.IsPullback (kernelCompQuot a b) (kernel.ι (a ≫ b)) (kernel.ι b) a := by
  have hlift : ∀ s : PullbackCone (kernel.ι b) a, s.snd ≫ (a ≫ b) = 0 := by
    intro s
    rw [← CategoryTheory.Category.assoc, ← s.condition, CategoryTheory.Category.assoc, kernel.condition,
      comp_zero]
  refine CategoryTheory.IsPullback.of_isLimit' ⟨kernelCompQuot_ι a b⟩ (PullbackCone.IsLimit.mk _
    (fun s => kernel.lift (a ≫ b) s.snd (hlift s)) (fun s => ?_)
    (fun s => kernel.lift_ι _ _ _) (fun s m _ h₂ => ?_))
  · rw [← CategoryTheory.cancel_mono (kernel.ι b), CategoryTheory.Category.assoc, kernelCompQuot_ι, ← CategoryTheory.Category.assoc,
      kernel.lift_ι, s.condition]
  · rw [← CategoryTheory.cancel_mono (kernel.ι (a ≫ b)), kernel.lift_ι, h₂]

/-- **The kernel of a composite surjects onto the kernel of its second factor** when the first
factor is an epimorphism. -/
theorem epi_kernelCompQuot {B A L : C} (a : B ⟶ A) [CategoryTheory.Epi a] (b : A ⟶ L) :
    CategoryTheory.Epi (kernelCompQuot a b) := by
  have h := isPullback_kernelCompQuot a b
  have := h.hasPullback
  rw [← h.isoPullback_hom_fst]
  infer_instance

/-- **The kernel of a composite, as a short exact sequence.** For `0 ⟶ N ⟶ B ⟶ A ⟶ 0` short
exact and `b : A ⟶ L`,
```
0 ⟶ N ⟶ ker (a ≫ b) ⟶ ker b ⟶ 0
```
is short exact, with maps `kernelCompSub hna b` and `kernelCompQuot a b`. -/
theorem shortExact_kernelComp {N B A L : C} {n : N ⟶ B} {a : B ⟶ A} (hna : n ≫ a = 0)
    (hT : (CategoryTheory.ShortComplex.mk n a hna).ShortExact) (b : A ⟶ L) :
    (CategoryTheory.ShortComplex.mk (kernelCompSub hna b) (kernelCompQuot a b)
      (kernelCompSub_comp_kernelCompQuot hna b)).ShortExact := by
  have hmn : CategoryTheory.Mono (CategoryTheory.ShortComplex.mk n a hna).f := hT.mono_f
  have hea : CategoryTheory.Epi a := hT.epi_g
  have hmono : CategoryTheory.Mono (kernelCompSub hna b) := CategoryTheory.mono_of_mono_fac (kernelCompSub_ι hna b)
  refine { mono_f := hmono
           epi_g := epi_kernelCompQuot a b
           exact := CategoryTheory.ShortComplex.exact_of_f_is_kernel _ ?_ }
  refine KernelFork.IsLimit.ofι' _ _ fun {A'} k hk => ⟨hT.exact.lift
    (k ≫ kernel.ι (a ≫ b)) ?_, ?_⟩
  · change (k ≫ kernel.ι (a ≫ b)) ≫ a = 0
    rw [CategoryTheory.Category.assoc, ← kernelCompQuot_ι a b, ← CategoryTheory.Category.assoc, hk, zero_comp]
  · rw [← CategoryTheory.cancel_mono (kernel.ι (a ≫ b)), CategoryTheory.Category.assoc, kernelCompSub_ι]
    exact hT.exact.lift_f _ _

end KernelComp

end CategoryTheory

end
end Stacks
