module

public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassInjective
public import StacksFrontier.AlgebraicGeometry.Size.Basic
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback

/-!
# A cardinality bound for the Picard group of a normal integral scheme

On a locally Noetherian normal integral scheme `X` the first Chern class `Pic(X) → Cl(X)` is
injective ([Stacks, Tag 0BE8]), and the Weil divisors are integer-valued functions on the prime
divisors, which are determined by their ideal sheaves. This bounds the Picard group by
`2 ^ 2 ^ size X`.

## Main results

* `AlgebraicGeometry.Scheme.mk_idealSheafData_le`: `#X.IdealSheafData ≤ 2 ^ size X`.
* `Stacks.Picard.lift_mk_ofScheme_le`: `#Pic(X) ≤ 2 ^ 2 ^ size X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Cardinal

universe u

namespace AlgebraicGeometry.Scheme

/-- **There are at most `2 ^ size Y` quasi-coherent ideal sheaves on a scheme `Y`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.mk_idealSheafData_le (Y : Scheme.{u}) : #Y.IdealSheafData ≤ 2 ^ (Stacks.AlgebraicGeometry.Scheme.size Y) := by
  let φ : Y.IdealSheafData → Set (Σ U : Y.affineOpens, Γ(Y, U.val)) :=
    fun I => {p | p.2 ∈ I.ideal p.1}
  have hφ : Function.Injective φ := by
    intro I J h
    ext U x
    exact Iff.of_eq (congrArg (fun S => (⟨U, x⟩ : Σ U : Y.affineOpens, Γ(Y, U.val)) ∈ S) h)
  refine (Cardinal.mk_le_of_injective hφ).trans ?_
  rw [Cardinal.mk_set]
  refine Cardinal.power_le_power_left two_ne_zero ?_
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_mk_mul_iSup _).trans ?_
  calc #Y.affineOpens * (⨆ U : Y.affineOpens, #Γ(Y, U.val)) ≤ (Stacks.AlgebraicGeometry.Scheme.size Y) * (Stacks.AlgebraicGeometry.Scheme.size Y) :=
        mul_le_mul' (Stacks.AlgebraicGeometry.Scheme.mk_affineOpens_le_size Y) (ciSup_le' fun U => (Stacks.AlgebraicGeometry.Scheme.mk_sections_le_size Y U))
    _ = (Stacks.AlgebraicGeometry.Scheme.size Y) := Cardinal.mul_eq_self (Stacks.AlgebraicGeometry.Scheme.aleph0_le_size Y)

end AlgebraicGeometry.Scheme

namespace Stacks.Picard

/-- **The Picard group of a locally Noetherian normal integral scheme `Y` has at most
`2 ^ 2 ^ size Y` elements.** -/
theorem lift_mk_ofScheme_le (Y : Scheme.{u}) [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y] [AlgebraicGeometry.IsNormal Y] :
    #(ofScheme Y) ≤ Cardinal.lift.{u + 1} ((2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ (AlgebraicGeometry.Scheme.size Y)) := by
  have h0 : Cardinal.lift.{u} #(ofScheme Y) ≤ Cardinal.lift.{u + 1} #(AlgebraicGeometry.weilDivisorClassGroup Y) :=
    Cardinal.lift_mk_le'.2
      ⟨⟨(AlgebraicGeometry.picardToWeilDivisorClassGroup Y ·), AlgebraicGeometry.picardToWeilDivisorClassGroup_injective Y⟩⟩
  have h1 : #(ofScheme Y) ≤ Cardinal.lift.{u + 1} #(AlgebraicGeometry.weilDivisorClassGroup Y) := by
    rwa [Cardinal.lift_id'.{u, u + 1}] at h0
  refine h1.trans (Cardinal.lift_le.2 ?_)
  have hprime : #(AlgebraicGeometry.PrimeDivisor Y) ≤ 2 ^ (AlgebraicGeometry.Scheme.size Y) := by
    refine (Cardinal.mk_le_of_injective (f := fun Z : AlgebraicGeometry.PrimeDivisor Y => Z.idealSheaf) ?_).trans
      (AlgebraicGeometry.Scheme.mk_idealSheafData_le Y)
    rintro ⟨I, h₁, h₂⟩ ⟨J, h₃, h₄⟩ h
    cases h
    rfl
  calc #(AlgebraicGeometry.weilDivisorClassGroup Y) ≤ #(AlgebraicGeometry.WeilDivisor Y) := Cardinal.mk_quotient_le
    _ ≤ #(AlgebraicGeometry.PrimeDivisor Y → ℤ) := Cardinal.mk_subtype_le _
    _ = ℵ₀ ^ #(AlgebraicGeometry.PrimeDivisor Y) := by
        rw [Cardinal.mk_arrow, Cardinal.mk_int, Cardinal.lift_aleph0, Cardinal.lift_uzero]
    _ ≤ ((2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ (AlgebraicGeometry.Scheme.size Y)) ^ ((2 : Cardinal.{u}) ^ (AlgebraicGeometry.Scheme.size Y)) := by
        refine (Cardinal.power_le_power_right ?_).trans (Cardinal.power_le_power_left
          (Cardinal.power_ne_zero _ two_ne_zero) hprime)
        exact (AlgebraicGeometry.Scheme.aleph0_le_size Y).trans ((Cardinal.cantor _).le.trans (Cardinal.cantor _).le)
    _ = (2 : Cardinal.{u}) ^ (2 : Cardinal.{u}) ^ (AlgebraicGeometry.Scheme.size Y) := by
        rw [← Cardinal.power_mul, Cardinal.mul_eq_self]
        exact (AlgebraicGeometry.Scheme.aleph0_le_size Y).trans (Cardinal.cantor _).le

end Stacks.Picard
