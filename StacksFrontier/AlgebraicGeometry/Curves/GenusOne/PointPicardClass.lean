module

public import StacksFrontier.AlgebraicGeometry.CurveLocalRing.ClosedPointDivisor
public import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass

/-!
# The Picard class of a closed point of a smooth curve

Let `X` be a smooth curve over a field `k` and `x` a closed point of `X`. The reduced point
`x`, cut out by the vanishing ideal of `{x}`, is an effective Cartier divisor
(`AlgebraicGeometry.IsCurve.isEffectiveCartierDivisor_vanishingIdeal_closure_singleton`), so it
has an invertible sheaf `𝒪_X(x)` and a class `[𝒪_X(x)]` in `Pic(X) = Stacks.Picard.ofScheme X`.

## Main definitions

* `AlgebraicGeometry.IsCurve.pointPicardClass`: the class `[𝒪_X(x)]` of a closed point.
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.TopologicalSpace

universe u

namespace AlgebraicGeometry.IsCurve
open scoped _root_.AlgebraicGeometry

variable (k : Type u) [Field k] {X : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ AlgebraicGeometry.Spec (.of k)) [IsCurve k f] [AlgebraicGeometry.Smooth f]

/-- **The Picard class `[𝒪_X(x)]` of a closed point `x` of a smooth curve**: the class of the
invertible sheaf of the reduced point, an effective Cartier divisor. -/
def pointPicardClass {x : X} (hx : IsClosed ({x} : Set X)) : Stacks.Picard.ofScheme X :=
  letI := isEffectiveCartierDivisor_vanishingIdeal_closure_singleton k f hx
  Stacks.Divisors.picardClass (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X)))

end AlgebraicGeometry.IsCurve

end
end Stacks
