module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

/-!
# The scheme-theoretic image of a reduced scheme

For a morphism of schemes `f : X ⟶ Y` with `X` reduced, the scheme-theoretic image of `f` is the
reduced induced closed subscheme structure on the closure of the set-theoretic image of `f`:
the kernel ideal sheaf `AlgebraicGeometry.Scheme.Hom.ker` cutting out the image coincides with
the vanishing ideal sheaf of `closure (Set.range f)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.ker_eq_vanishingIdeal_closure_range`: the scheme-theoretic image
  of a morphism from a reduced scheme is the reduced induced structure on the closure of the
  set-theoretic image.
* `AlgebraicGeometry.Scheme.Hom.support_ker_eq_closure_range`: consequently the image is
  supported on the closure of the set-theoretic image, with no quasi-compactness hypothesis.
* `AlgebraicGeometry.Scheme.Hom.isReduced_image`: and the image is itself reduced.

## Implementation notes

Closed subschemes are represented by their ideal sheaves, so the statement is an equality of
ideal sheaves rather than an identification of closed immersions.

## References

* [Stacks Project, Tag 056B](https://stacks.math.columbia.edu/tag/056B)
-/

namespace Stacks
@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom
open scoped _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Hom

variable {X Y : AlgebraicGeometry.Scheme.{u}}

/-- The scheme-theoretic image of a morphism `f : X ⟶ Y` with `X` reduced is the reduced induced
closed subscheme structure on the closure of `Set.range f`, that is, the closed subscheme cut out
by the vanishing ideal sheaf of that closure. -/
@[stacks 056B, ega "I 9.5.4" "partial"]
theorem ker_eq_vanishingIdeal_closure_range [AlgebraicGeometry.IsReduced X] (f : X ⟶ Y) :
    f.ker = AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal (.closure (Set.range f)) := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.map_bot f, ← AlgebraicGeometry.Scheme.nilradical_eq_bot (X := X),
    ← AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal_top, AlgebraicGeometry.Scheme.IdealSheafData.map_vanishingIdeal]
  congr 2
  rw [Closeds.coe_top, Set.image_univ]

/-- The scheme-theoretic image of a morphism from a reduced scheme is supported on the closure of
the set-theoretic image. -/
@[ega "I 9.5.4" "partial"]
theorem support_ker_eq_closure_range [AlgebraicGeometry.IsReduced X] (f : X ⟶ Y) :
    f.ker.support = .closure (Set.range f) := by
  rw [ker_eq_vanishingIdeal_closure_range]
  exact SetLike.coe_injective (AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal _)

/-- The scheme-theoretic image of a morphism from a reduced scheme is reduced. -/
@[ega "I 9.5.9"]
instance isReduced_image [AlgebraicGeometry.IsReduced X] (f : X ⟶ Y) : AlgebraicGeometry.IsReduced f.image := by
  change AlgebraicGeometry.IsReduced f.ker.subscheme
  rw [ker_eq_vanishingIdeal_closure_range]
  infer_instance

end AlgebraicGeometry.Scheme.Hom

end
end Stacks
