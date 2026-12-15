module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Kernels of biproducts of morphisms

In a preadditive category with binary biproducts, the kernel of `biprod.map a b` is the
biproduct of the kernels of `a` and of `b`: a map into `X₁ ⊞ X₂` killed by `biprod.map a b`
has both of its components killed by the corresponding factor.

## Main results

* `CategoryTheory.Limits.isLimitKernelForkBiprodMap`: the biproduct of the two kernel
  inclusions is a kernel fork of `biprod.map a b`, and is a limit.
* `CategoryTheory.Limits.kernelBiprodMapIso`: the resulting isomorphism
  `kernel a ⊞ kernel b ≅ kernel (biprod.map a b)`.
-/

namespace Stacks
@[expose] public section

namespace CategoryTheory.Limits
open scoped _root_.CategoryTheory _root_.CategoryTheory.Limits

open CategoryTheory _root_.CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasBinaryBiproducts C]
  {X₁ X₂ Y₁ Y₂ : C} (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂) [Limits.HasKernel a] [Limits.HasKernel b]

/-- The biproduct of two kernel inclusions is killed by the biproduct of the two
morphisms. -/
public theorem biprod_map_kernel_ι_comp :
    Limits.biprod.map (Limits.kernel.ι a) (Limits.kernel.ι b) ≫ Limits.biprod.map a b = 0 := by
  apply Limits.biprod.hom_ext' <;> simp

/-- The biproduct of the two kernel inclusions is a kernel of `biprod.map a b`: a morphism
`k` with `k ≫ biprod.map a b = 0` has `k ≫ biprod.fst` killed by `a` and `k ≫ biprod.snd`
killed by `b`, so it factors through the two kernels componentwise. -/
public noncomputable def isLimitKernelForkBiprodMap :
    Limits.IsLimit (Limits.KernelFork.ofι (f := Limits.biprod.map a b)
      (Limits.biprod.map (Limits.kernel.ι a) (Limits.kernel.ι b)) (biprod_map_kernel_ι_comp a b)) :=
  Limits.KernelFork.IsLimit.ofι _ _
    (fun {_} k hk => Limits.biprod.lift
      (Limits.kernel.lift a (k ≫ Limits.biprod.fst) (by
        rw [Category.assoc, ← Limits.biprod.map_fst a b, ← Category.assoc, hk, Limits.zero_comp]))
      (Limits.kernel.lift b (k ≫ Limits.biprod.snd) (by
        rw [Category.assoc, ← Limits.biprod.map_snd a b, ← Category.assoc, hk, Limits.zero_comp])))
    (fun {_} _ _ => by apply Limits.biprod.hom_ext <;> simp)
    (fun {_} _ _ m hm => by
      apply Limits.biprod.hom_ext
      · rw [← cancel_mono (Limits.kernel.ι a)]
        simp only [Limits.biprod.lift_fst, Limits.kernel.lift_ι]
        rw [Category.assoc, ← Limits.biprod.map_fst (Limits.kernel.ι a) (Limits.kernel.ι b), ← Category.assoc, hm]
      · rw [← cancel_mono (Limits.kernel.ι b)]
        simp only [Limits.biprod.lift_snd, Limits.kernel.lift_ι]
        rw [Category.assoc, ← Limits.biprod.map_snd (Limits.kernel.ι a) (Limits.kernel.ι b), ← Category.assoc, hm])

/-- The kernel of a biproduct of two morphisms is the biproduct of their kernels. -/
public noncomputable def kernelBiprodMapIso [Limits.HasKernel (Limits.biprod.map a b)] :
    Limits.kernel a ⊞ Limits.kernel b ≅ Limits.kernel (Limits.biprod.map a b) :=
  (isLimitKernelForkBiprodMap a b).conePointUniqueUpToIso
    (Limits.limit.isLimit (Limits.parallelPair (Limits.biprod.map a b) 0))

end CategoryTheory.Limits

end
end Stacks
