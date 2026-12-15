module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import StacksCore.Tactic.StacksAttribute

/-!
# Closed immersions are separated

A closed immersion of schemes is separated. In Mathlib this holds by a chain of general
instances: a closed immersion is a preimmersion, a preimmersion is a monomorphism, and a
monomorphism of schemes is separated, since its diagonal is an isomorphism. This file states
the implication itself.

## Main results

* `AlgebraicGeometry.IsClosedImmersion.isSeparated`: a closed immersion is separated.

## References

* [Stacks Project, Tag 01QU](https://stacks.math.columbia.edu/tag/01QU)
-/

@[expose] public section

namespace Stacks
open CategoryTheory

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- A closed immersion of schemes is separated. -/
@[stacks 01QU]
theorem IsClosedImmersion.isSeparated {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f] :
    AlgebraicGeometry.IsSeparated f :=
  inferInstance

end AlgebraicGeometry
end Stacks
