module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.Reduced

/-!
# Reducedness of schemes is local in the étale topology

Being reduced is a property of schemes local for jointly surjective families of étale
morphisms, the étale precoverage being contained in the smooth one.

## Main results

* `AlgebraicGeometry.isReduced_isLocal_etale` states that reducedness is local for the étale
  precoverage.

## Implementation notes

Locality for the smooth precoverage is `AlgebraicGeometry.isReduced_isLocal_smooth` of
`StacksFrontier/AlgebraicGeometry/Descent/LocalProperties/Reduced.lean`, which carries Tag 034E;
locality for a coarser precoverage is the weaker statement, so nothing beyond the inclusion
`Scheme.precoverage_mono` and `CategoryTheory.ObjectProperty.IsLocal.of_le` is needed here.

## References

* [Stacks Project, Tag 034E](https://stacks.math.columbia.edu/tag/034E)
-/

@[expose] public section

namespace Stacks
open _root_.CategoryTheory

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- Reducedness of schemes is local for the étale precoverage, the étale precoverage being
contained in the smooth one. -/
public instance isReduced_isLocal_etale :
    ObjectProperty.IsLocal (fun X : AlgebraicGeometry.Scheme.{u} => AlgebraicGeometry.IsReduced X)
      AlgebraicGeometry.Scheme.etalePrecoverage :=
  ObjectProperty.IsLocal.of_le
    (AlgebraicGeometry.Scheme.precoverage_mono (P := (@AlgebraicGeometry.Etale.{u} : MorphismProperty AlgebraicGeometry.Scheme.{u}))
      (Q := (@AlgebraicGeometry.Smooth.{u} : MorphismProperty AlgebraicGeometry.Scheme.{u})) (fun _ _ f hf => by
      have : AlgebraicGeometry.Etale f := hf
      exact inferInstance))

end AlgebraicGeometry
end Stacks
