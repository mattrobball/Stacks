module

public import StacksFrontier.AlgebraicGeometry.Perfect.Coherator.DerivedLimitQuasiCoherent
public import StacksFrontier.AlgebraicGeometry.Perfect.Coherator.InverseLimitAffineCohomology

/-!
# Additivity of sections over an open of a scheme

For a scheme `X` and an open `U` of `X`, the functor taking a sheaf of modules on the ringed site
of opens of `X` to its sections over `U` is additive.
-/

namespace Stacks
@[expose] public noncomputable section
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
open Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
attribute [local instance] HasDerivedCategory.standard
namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry
universe u

theorem sectionsOverObjectAdditive (X : AlgebraicGeometry.Scheme.{u}) (U : X.Opens) :
    (Stacks.Cohomology.Localization.sectionsOverObject (schemeOpensRingedSite X) U).Additive := by
  dsimp [Stacks.Cohomology.Localization.sectionsOverObject, _root_.SheafOfModules.evaluation]
  infer_instance

end AlgebraicGeometry
end
end Stacks
