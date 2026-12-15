module

public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedTensorPowers
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.EssentiallySmallTensorPerfect

/-!
# Products of integer tensor powers of perfect objects on an algebraic space are perfect

Let `X` be an algebraic space and let `E_1, …, E_r` be perfect objects of `D(𝒪_X)`. For every
`n ∈ ℤ^{⊕ r}` the object

`E_1^{⊗ n_1} ⊗ ⋯ ⊗ E_r^{⊗ n_r}`

of `D(𝒪_X)` is perfect. This is what makes `n ↦ E_1^{⊗ n_1} ⊗ ⋯ ⊗ E_r^{⊗ n_r}` a family of
perfect objects indexed by `ℤ^{⊕ r}`, the family Stacks 0DNE considers.

## Main results

* `AlgebraicGeometry.Space.isPerfect_derivedDual`: the dual `E^∨ = RSheafHom(E, 𝒪_X)` of a
  perfect object is perfect (Stacks 08JJ).
* `AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj`: the derived tensor
  product of two perfect objects is perfect (Stacks 09JB).
* `AlgebraicGeometry.Space.isPerfect_derivedTensorPower`: an integer tensor power `E^{⊗ n}` of a
  perfect object is perfect.
* `AlgebraicGeometry.Space.isPerfect_derivedTensorPowerProduct`: **the objects
  `E_1^{⊗ n_1} ⊗ ⋯ ⊗ E_r^{⊗ n_r}` are perfect** when the `E_j` are.

## Implementation notes

The small étale site of `X` is essentially small at the universe of its structure sheaf, and the
statements are the ones of an essentially small ringed site:
`AlgebraicGeometry.RingedSite.isPerfect_essentiallySmallDerivedDual` for the dual, which is
computed on a small model, and
`AlgebraicGeometry.RingedSite.isPerfect_derivedTensorProduct_of_essentiallySmall` for the
tensor product. The product of powers is then handled by
`AlgebraicGeometry.Space.derivedTensorPowerProduct_mem`, perfectness holding for `𝒪_X`
(`AlgebraicGeometry.Space.isPerfect_derivedStructureSheaf`), for the `E_j` and their duals, and
being stable under the derived tensor product.

## References

* [Stacks Project, Tag 0DNE](https://stacks.math.columbia.edu/tag/0DNE)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 09JB](https://stacks.math.columbia.edu/tag/09JB)
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.instEssentiallySmallSmallEtaleRingedSite
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance]
  Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_over_addCommGrpCat
attribute [local instance]
  Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasWeakSheafify_addCommGrpCat
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasWeakSheafify_over
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective_over

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS F}

/-- **The dual of a perfect object of `D(𝒪_X)` is perfect** (Stacks 08JJ). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isPerfect_derivedDual (E : DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF))
    (hE : (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).IsPerfect E) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).IsPerfect (Stacks.AlgebraicGeometry.Space.derivedDual B S hS F hF E) :=
  Stacks.AlgebraicGeometry.RingedSite.isPerfect_essentiallySmallDerivedDual _ E hE

/-- **The derived tensor product of two perfect objects of `D(𝒪_X)` is perfect**
(Stacks 09JB). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj
    (E E' : DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF))
    (hE : (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).IsPerfect E)
    (hE' : (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).IsPerfect E') :
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).IsPerfect
      (((Stacks.SheafOfModules.derivedTensorProductFunctor
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF)).obj E).obj E') :=
  Stacks.AlgebraicGeometry.RingedSite.isPerfect_derivedTensorProduct_of_essentiallySmall _ _ E E' hE hE'

/-- **An integer tensor power of a perfect object of `D(𝒪_X)` is perfect.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isPerfect_derivedTensorPower (E : DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF))
    (hE : (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).IsPerfect E) (n : ℤ) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).IsPerfect (Stacks.AlgebraicGeometry.Space.derivedTensorPower B S hS F hF E n) := by
  simpa [Stacks.AlgebraicGeometry.Space.derivedTensorPowerProduct_eq] using
    Stacks.AlgebraicGeometry.Space.derivedTensorPowerProduct_mem (r := 1) (E := fun _ => E)
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).IsPerfect (Stacks.AlgebraicGeometry.Space.isPerfect_derivedStructureSheaf B S hS F hF)
      Stacks.AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj (fun _ => hE)
      (fun _ => Stacks.AlgebraicGeometry.Space.isPerfect_derivedDual E hE) (fun _ => n)

/-- **The objects `E_1^{⊗ n_1} ⊗ ⋯ ⊗ E_r^{⊗ n_r}` of `D(𝒪_X)` are perfect** when
`E_1, …, E_r` are perfect: perfectness holds for `𝒪_X`, for each `E_j` and for each dual
`E_j^∨`, and it is stable under the derived tensor product. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isPerfect_derivedTensorPowerProduct {r : ℕ}
    (E : Fin r → DerivedCategory (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF))
    (hE : ∀ j, (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).IsPerfect (E j)) (n : Fin r → ℤ) :
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).IsPerfect (Stacks.AlgebraicGeometry.Space.derivedTensorPowerProduct B S hS F hF E n) :=
  Stacks.AlgebraicGeometry.Space.derivedTensorPowerProduct_mem _ (Stacks.AlgebraicGeometry.Space.isPerfect_derivedStructureSheaf B S hS F hF)
    Stacks.AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj hE (fun j => Stacks.AlgebraicGeometry.Space.isPerfect_derivedDual _ (hE j)) n

end AlgebraicGeometry.Space

end
