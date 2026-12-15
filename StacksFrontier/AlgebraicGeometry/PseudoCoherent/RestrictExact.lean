module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Restriction of modules along an open immersion is exact

For an open immersion of schemes `f`, the restriction functor
`AlgebraicGeometry.Scheme.Modules.restrictFunctor f` on sheaves of modules is additive and
preserves finite limits. Being a left adjoint, it also preserves colimits, so it is exact.

## Main results

* `AlgebraicGeometry.Scheme.Modules.restrictFunctor_additive`: restriction is additive.
* `AlgebraicGeometry.Scheme.Modules.restrictFunctor_preservesFiniteLimits`: restriction preserves
  finite limits.

## References

* [The Stacks Project, Lemma 36.14.2 (0A86)](https://stacks.math.columbia.edu/tag/0A86)
-/

namespace Stacks
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.Modules
open scoped _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Modules

universe u

/-- Restriction of sheaves of modules along an open immersion is additive. -/
public instance restrictFunctor_additive {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.IsOpenImmersion f] :
    (AlgebraicGeometry.Scheme.Modules.restrictFunctor f).Additive :=
  letI : PreservesBinaryBiproducts (AlgebraicGeometry.Scheme.Modules.restrictFunctor f) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- Restriction of sheaves of modules along an open immersion preserves finite limits. -/
public instance restrictFunctor_preservesFiniteLimits {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] : PreservesFiniteLimits (AlgebraicGeometry.Scheme.Modules.restrictFunctor f) :=
  have : PreservesLimitsOfSize.{0, 0} (AlgebraicGeometry.Scheme.Modules.toPresheaf Y) := preservesLimitsOfSize_shrink _
  have : PreservesFiniteLimits
      ((Functor.whiskeringLeft _ _ Ab.{u}).obj f.opensFunctor.op) := inferInstance
  have e : AlgebraicGeometry.Scheme.Modules.restrictFunctor f ⋙ AlgebraicGeometry.Scheme.Modules.toPresheaf X ≅
      AlgebraicGeometry.Scheme.Modules.toPresheaf Y ⋙ (Functor.whiskeringLeft _ _ _).obj f.opensFunctor.op := Iso.refl _
  have : PreservesFiniteLimits (AlgebraicGeometry.Scheme.Modules.restrictFunctor f ⋙ AlgebraicGeometry.Scheme.Modules.toPresheaf X) :=
    preservesFiniteLimits_of_natIso e.symm
  preservesFiniteLimits_of_reflects_of_preserves _ (AlgebraicGeometry.Scheme.Modules.toPresheaf X)

end AlgebraicGeometry.Scheme.Modules

end
end Stacks
