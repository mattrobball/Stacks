module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.UniversallyCatenary
public import StacksFrontier.RingTheory.Catenary.Formal

/-!
# Sections of a universally catenary scheme over an affine open

A universally catenary scheme has universally catenary rings of sections over its affine
opens. This is the passage from the scheme-level hypothesis to the commutative algebra in
which the coherence criteria for a pushforward are stated.
-/

namespace Stacks
@[expose] public section

open _root_.CategoryTheory _root_.TopologicalSpace IrreducibleClosedsCodim

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- The ring of sections of a universally catenary scheme over an affine open is universally
catenary. -/
public theorem isUniversallyCatenary_sections_of_affineOpen {S : AlgebraicGeometry.Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian S] (hS : Scheme.IsUniversallyCatenary S) (U : S.affineOpens) :
    Ring.IsUniversallyCatenary Γ(S, (U : S.Opens)) := by
  intro C _ _ _
  apply isCatenary_of_isCatenarySpace
  have hφ : AlgebraicGeometry.LocallyOfFiniteType
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Γ(S, (U : S.Opens)) C))) :=
    AlgebraicGeometry.HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hι : AlgebraicGeometry.LocallyOfFiniteType U.property.fromSpec :=
    @AlgebraicGeometry.locallyOfFiniteType_of_isOpenImmersion _ _ U.property.fromSpec
      U.property.isOpenImmersion_fromSpec
  have hcomp : AlgebraicGeometry.LocallyOfFiniteType
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Γ(S, (U : S.Opens)) C)) ≫ U.property.fromSpec) :=
    @AlgebraicGeometry.locallyOfFiniteType_comp _ _ _
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Γ(S, (U : S.Opens)) C))) U.property.fromSpec hφ hι
  exact @Scheme.IsUniversallyCatenary.isCatenarySpace S _ _ hS
    (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Γ(S, (U : S.Opens)) C)) ≫ U.property.fromSpec) hcomp

end AlgebraicGeometry

end
end Stacks
