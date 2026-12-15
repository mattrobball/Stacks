module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.AlgebraicGeometry.CoherentAbelian.Basic

/-!
# Coherence of modules on a scheme transfers along an isomorphism

Coherence of an `𝒪_X`-module is a property of isomorphism classes, so it transfers along any
isomorphism of modules.

## Main results

* `AlgebraicGeometry.isCoherent_of_moduleIso`: an isomorphic copy of a coherent module is
  coherent.
-/

namespace Stacks
@[expose] public section

open _root_.CategoryTheory

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- An isomorphic copy of a coherent module on a scheme is coherent. -/
theorem isCoherent_of_moduleIso {X : AlgebraicGeometry.Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (hM : (Root.SheafOfModules.IsCoherent M)) : (Root.SheafOfModules.IsCoherent N) :=
  have := AlgebraicGeometry.CoherentAbelian.coherentModules_isClosedUnderIsomorphisms
    (R := X.ringCatSheaf)
  ObjectProperty.prop_of_iso (P := fun M : SheafOfModules X.ringCatSheaf => (Root.SheafOfModules.IsCoherent M)) e hM

end AlgebraicGeometry

end
end Stacks
