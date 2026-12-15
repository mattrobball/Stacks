module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.ClosedSubsetPushforward
import StacksCore.Tactic.EgaSgaAttribute

/-!
# Right exactness of module pullback

Pullback of sheaves of modules along any morphism of ringed spaces,
`RingedSpaceModuleAdjunction.modulePullback`, is a left adjoint, hence preserves all colimits.
Consequently it is an exact functor, in the sense of membership of `CategoryTheory.exactFunctor`,
as soon as it preserves finite limits; in particular this holds for the pullback along the
inclusion of a closed subset.

## Main results

* `RingedSpaceModuleAdjunction.preservesColimits_modulePullback`: pullback of sheaves of modules
  along any morphism of ringed spaces preserves all colimits.
* `RingedSpaceModuleAdjunction.preservesFiniteColimits_modulePullback`: it preserves finite
  colimits.
* `RingedSpaceModuleAdjunction.exactFunctor_modulePullback_of_preservesFiniteLimits`: module
  pullback is an exact functor as soon as it preserves finite limits.
* `Stacks.Cohomology.SupportedComplexes.pullbackExact_of_preservesFiniteLimits`: pullback of
  sheaves of modules along the inclusion of a closed subset is an exact functor as soon as it
  preserves finite limits.

## References

* [Stacks Project, Tag 0AEF](https://stacks.math.columbia.edu/tag/0AEF)
* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace RingedSpaceModuleAdjunction

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- **Pullback of sheaves of modules along a morphism of ringed spaces preserves all colimits.** -/
@[sga "4 IV 13.6" "ringed spaces, u*"]
theorem _root_.Stacks.RingedSpaceModuleAdjunction.preservesColimits_modulePullback : PreservesColimits (Stacks.RingedSpaceModuleAdjunction.modulePullback f) :=
  (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction f).leftAdjoint_preservesColimits

/-- **Pullback of sheaves of modules along a morphism of ringed spaces is right exact**: it
preserves finite colimits. -/
theorem _root_.Stacks.RingedSpaceModuleAdjunction.preservesFiniteColimits_modulePullback :
    PreservesFiniteColimits (Stacks.RingedSpaceModuleAdjunction.modulePullback f) :=
  have := Stacks.RingedSpaceModuleAdjunction.preservesColimits_modulePullback f
  inferInstance

/-- **Module pullback is an exact functor as soon as it is left exact**: if it preserves finite
limits, it belongs to `CategoryTheory.exactFunctor`. -/
theorem _root_.Stacks.RingedSpaceModuleAdjunction.exactFunctor_modulePullback_of_preservesFiniteLimits
    (h : PreservesFiniteLimits (Stacks.RingedSpaceModuleAdjunction.modulePullback f)) :
    exactFunctor (SheafOfModules.{u} (Stacks.structureSheafRing Y))
      (SheafOfModules.{u} (Stacks.structureSheafRing X)) (Stacks.RingedSpaceModuleAdjunction.modulePullback f) :=
  ⟨h, Stacks.RingedSpaceModuleAdjunction.preservesFiniteColimits_modulePullback f⟩

end RingedSpaceModuleAdjunction

namespace Stacks.Cohomology.SupportedComplexes

open _root_.RingedSpaceModuleAdjunction

/-- Pullback of sheaves of modules along the inclusion of a closed subset `Z` of `X` is an exact
functor as soon as it preserves finite limits. -/
theorem pullbackExact_of_preservesFiniteLimits (X : RingedSpace.{u, u}) (Z : Set X.carrier)
    (h : PreservesFiniteLimits (RingedSpaceModuleAdjunction.modulePullback (closedSubsetInclusion X Z))) :
    exactFunctor (SheafOfModules.{u} (structureSheafRing X))
      (SheafOfModules.{u} (structureSheafRing (closedSubsetRingedSpace X Z)))
      (RingedSpaceModuleAdjunction.modulePullback (closedSubsetInclusion X Z)) :=
  RingedSpaceModuleAdjunction.exactFunctor_modulePullback_of_preservesFiniteLimits _ h

end Stacks.Cohomology.SupportedComplexes

end
