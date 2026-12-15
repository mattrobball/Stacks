module

public import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.LocalHom
public import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.HullCoherentReflexive
public import StacksFrontier.AlgebraicGeometry.InternalHomCoherent.LocalKernel
public import StacksFrontier.AlgebraicGeometry.StalkFiniteType.Basic

/-!
# The internal Hom into a reflexive coherent module is reflexive

On an integral locally Noetherian scheme, if `𝒢` is a reflexive coherent module then
`SheafHom(ℱ, 𝒢)` is reflexive for every coherent `ℱ`.

## Main results

* `AlgebraicGeometry.sheafHom_isReflexive`: the internal Hom into a reflexive coherent module
  is reflexive.

## References

* [Stacks Project, Tag 0AY4](https://stacks.math.columbia.edu/tag/0AY4)
-/

namespace Stacks
@[expose] public section

open _root_.CategoryTheory _root_.TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveEquivalence
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.SheafOfModules.InternalHom
open Stacks.SheafOfModules.SheafHomStalk

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- On an integral locally Noetherian scheme, the internal Hom `SheafHom(ℱ, 𝒢)` of coherent modules
is reflexive as soon as `𝒢` is. -/
@[stacks 0AY4]
theorem sheafHom_isReflexive (X : AlgebraicGeometry.Scheme.{u}) [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsLocallyNoetherian X]
    (F G : X.Modules) [Root.SheafOfModules.IsCoherent F] [Root.SheafOfModules.IsCoherent G]
    (hG : IsReflexive G) :
    IsReflexive (sheafInternalHom (spaceRingedSite X.sheaf) F G) := by
  let H : X.Modules := sheafInternalHom (spaceRingedSite X.sheaf) F G
  let finitePresentation : F.IsFinitePresentation := isFinitePresentation_of_isCoherent F
  let : G.IsFinitePresentation := isFinitePresentation_of_isCoherent G
  let : Root.SheafOfModules.IsCoherent (dualSheaf G) := isCoherent_dualSheaf G
  let : (dualSheaf G).IsFinitePresentation := isFinitePresentation_of_isCoherent _
  let : Root.SheafOfModules.IsCoherent H :=
    @isCoherent_sheafInternalHom'.{u} X inferInstance X.sheaf F G finitePresentation
      (inferInstance : Root.SheafOfModules.IsCoherent G)
  let : H.IsFinitePresentation := isFinitePresentation_of_isCoherent H
  let : Root.SheafOfModules.IsCoherent (dualSheaf H) := isCoherent_dualSheaf H
  let : (dualSheaf H).IsFinitePresentation := isFinitePresentation_of_isCoherent _
  let : F.IsFiniteType := IsCoherent.toIsFiniteType F
  let : G.IsFiniteType := IsCoherent.toIsFiniteType G
  refine isReflexive_of_forall_isReflexive_stalk H fun x => ?_
  let : Module.Finite ↑(X.presheaf.stalk x) ↑(F.presheaf.stalk x) :=
    Stacks.StalkFiniteType.finite_stalk F x
  let : Module.Finite ↑(X.presheaf.stalk x) ↑(G.presheaf.stalk x) :=
    Stacks.StalkFiniteType.finite_stalk G x
  let : Module.IsReflexive ↑(X.presheaf.stalk x) ↑(G.presheaf.stalk x) :=
    isReflexive_stalk_of_isReflexive G hG x
  let : Module.IsReflexive ↑(X.presheaf.stalk x)
      (↑(F.presheaf.stalk x) →ₗ[↑(X.presheaf.stalk x)] ↑(G.presheaf.stalk x)) :=
    isReflexive_linearMap inferInstance
  let e : (↑(F.presheaf.stalk x) →ₗ[↑(X.presheaf.stalk x)] ↑(G.presheaf.stalk x))
      ≃ₗ[↑(X.presheaf.stalk x)] ↑(H.presheaf.stalk x) :=
    (sheafHomStalkLinearEquivOfFinitePresentation
      (internalSheafHom X.toTopCat X.sheaf F G) x).equiv.symm
  exact Module.equiv e

end AlgebraicGeometry

end
end Stacks
