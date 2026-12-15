module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import StacksFrontier.AlgebraicGeometry.Size.Basic

/-!
# The ideal sheaves of a scheme are bounded by its size

An ideal sheaf on `X` is determined by its components at the affine opens
(`AlgebraicGeometry.Scheme.IdealSheafData.ext`), each of which is an ideal of the ring of
sections there. Both the affine opens and their sections are bounded by
`AlgebraicGeometry.Scheme.size`, so the ideal sheaves are bounded by `2 ^ size`.

## Main results

* `AlgebraicGeometry.Scheme.mk_idealSheafData_le_two_power_size`: a scheme has at most
  `2 ^ size` ideal sheaves.
* `AlgebraicGeometry.Scheme.mk_idealSheafData_lt_of_size_lt`: fewer than `κ` of them, for `κ`
  a strong prelimit above the size.

## References

* [Stacks Project, Section 000H](https://stacks.math.columbia.edu/tag/000H)
-/

namespace Stacks
@[expose] public section

open CategoryTheory Cardinal

universe u

namespace AlgebraicGeometry.Scheme
open scoped _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

/-- **A scheme has at most `2 ^ size` ideal sheaves.** -/
theorem mk_idealSheafData_le_two_power_size (X : AlgebraicGeometry.Scheme.{u}) :
    #X.IdealSheafData ≤ 2 ^ (size X) := by
  have hinj : Function.Injective (fun I : X.IdealSheafData => I.ideal) :=
    fun _ _ h => AlgebraicGeometry.Scheme.IdealSheafData.ext h
  have hcomp : ∀ U : X.affineOpens, #(Ideal Γ(X, U.val)) ≤ 2 ^ (size X) := by
    intro U
    calc #(Ideal Γ(X, U.val))
        ≤ #(Set Γ(X, U.val)) := Cardinal.mk_le_of_injective SetLike.coe_injective
      _ = 2 ^ #Γ(X, U.val) := Cardinal.mk_set
      _ ≤ 2 ^ (size X) :=
          Cardinal.power_le_power_left two_ne_zero ((mk_sections_le_size X U))
  calc #X.IdealSheafData
      ≤ #(∀ U : X.affineOpens, Ideal Γ(X, U.val)) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.prod (fun U : X.affineOpens => #(Ideal Γ(X, U.val))) := Cardinal.mk_pi _
    _ ≤ Cardinal.prod (fun _ : X.affineOpens => (2 : Cardinal.{u}) ^ (size X)) :=
        Cardinal.prod_le_prod _ _ hcomp
    _ = ((2 : Cardinal.{u}) ^ (size X)) ^ #X.affineOpens := Cardinal.prod_const' _ _
    _ ≤ ((2 : Cardinal.{u}) ^ (size X)) ^ (size X) :=
        Cardinal.power_le_power_left (Cardinal.power_ne_zero _ two_ne_zero)
          (mk_affineOpens_le_size X)
    _ = (2 : Cardinal.{u}) ^ ((size X) * (size X)) := Cardinal.power_mul.symm
    _ = (2 : Cardinal.{u}) ^ (size X) := by rw [Cardinal.mul_eq_self (aleph0_le_size X)]

/-- **A scheme has fewer than `κ` ideal sheaves** for a strong prelimit cardinal `κ` exceeding
its size. -/
theorem mk_idealSheafData_lt_of_size_lt (X : AlgebraicGeometry.Scheme.{u}) {κ : Cardinal.{u}}
    (hκ : κ.IsStrongPrelimit) (hX : (size X) < κ) :
    #X.IdealSheafData < κ :=
  (AlgebraicGeometry.Scheme.mk_idealSheafData_le_two_power_size X).trans_lt (hκ hX)

end AlgebraicGeometry.Scheme

end
end Stacks
