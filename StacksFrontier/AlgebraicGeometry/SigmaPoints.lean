module

public import Mathlib.AlgebraicGeometry.Limits

/-!
# Points of a coproduct of schemes

A coproduct of schemes is covered by its summands (`AlgebraicGeometry.sigmaOpenCover`), so every
point of it comes from a point of one summand.
-/

@[expose] public section

namespace Stacks
open CategoryTheory Limits

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

universe u

/-- Every point of a coproduct of schemes lies in the image of one of the injections. -/
theorem exists_sigmaι_eq {ι : Type*} [Small.{u} ι] (g : ι → AlgebraicGeometry.Scheme.{u})
    (x : ↥(∐ g : AlgebraicGeometry.Scheme.{u})) :
    ∃ (i : ι) (y : ↥(g i)), (Sigma.ι g i).base y = x :=
  (AlgebraicGeometry.sigmaOpenCover g).exists_eq x

end AlgebraicGeometry
end Stacks
