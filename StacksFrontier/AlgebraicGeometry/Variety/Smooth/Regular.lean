module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Properties.Regular
public import StacksFrontier.RingTheory.Smooth.RegularRing

/-!
# Regularity of schemes smooth over a field

A scheme smooth over a field is regular: each of its points has an affine open neighbourhood
whose ring of sections is a regular ring.

## Main results

* `AlgebraicGeometry.isRegular_of_smooth_over_field`: the source of a smooth morphism to the
  spectrum of a field is a regular scheme.

## Implementation notes

A scheme over `k` is represented by an explicit morphism to `Spec k`. Smoothness is Mathlib's
`AlgebraicGeometry.Smooth` and regularity is `AlgebraicGeometry.IsRegular`. The argument is
affine-local: on an affine open the sections form a smooth algebra over `Γ(Spec k, ⊤)`, which is
a field and hence a regular ring, so the ring-theoretic statement that a smooth algebra over a
regular ring is regular applies directly.

## References

* [Stacks Project, Tag 056S](https://stacks.math.columbia.edu/tag/056S)
-/

namespace Stacks
@[expose] public section

open _root_.CategoryTheory _root_.TopologicalSpace

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- **Stacks Project, Tag 056S.** A scheme smooth over a field is regular. -/
@[stacks 056S, ega "IV 17.15.2" "smooth ⇒ regular"]
public theorem isRegular_of_smooth_over_field
    {k : Type u} [Field k] {X : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ AlgebraicGeometry.Spec (.of k)) [AlgebraicGeometry.Smooth f] :
    IsRegular X := by
  intro x
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ U.val := by
    rw [← Opens.mem_iSup, AlgebraicGeometry.iSup_affineOpens_eq_top]
    trivial
  refine ⟨U, hxU, ?_⟩
  let : IsRegularRing Γ(AlgebraicGeometry.Spec (.of k), ⊤) :=
    IsRegularRing.of_ringEquiv (AlgebraicGeometry.Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let φ := (f.appLE ⊤ U.val (le_top : U.val ≤ f ⁻¹ᵁ ⊤)).hom
  let : Algebra Γ(AlgebraicGeometry.Spec (.of k), ⊤) Γ(X, U.val) := φ.toAlgebra
  let : Algebra.Smooth Γ(AlgebraicGeometry.Spec (.of k), ⊤) Γ(X, U.val) :=
    (f.smooth_appLE (AlgebraicGeometry.isAffineOpen_top _) U.property le_top).toAlgebra
  exact Algebra.isRegularRing_of_smooth Γ(AlgebraicGeometry.Spec (.of k), ⊤) Γ(X, U.val)

end AlgebraicGeometry

end
end Stacks
