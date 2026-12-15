module

public import StacksFrontier.AlgebraicGeometry.Spaces.CommonLemmas

/-!
# Quasi-coherent modules on an algebraic space form a weak Serre class, as instances

The statements of `StacksFrontier/AlgebraicGeometry/Spaces/CommonLemmas.lean` (Stacks 03M1: the
quasi-coherent `𝒪_F`-modules on the small étale site of an algebraic space `F` are closed under
extensions and form a weak Serre class, at the universe of the schemes) registered as an instance
for an algebraic space given as a presheaf `F` together with a proof `hF` that it is one.

## Main results

* `AlgebraicGeometry.Space.quasicoherentSheaves_isWeakSerreClass_of_isAlgebraicSpace`
-/

namespace Stacks
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space
open scoped _root_.AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : AlgebraicGeometry.Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- **Stacks 03M1, as a weak Serre class**, as an instance: quasi-coherence of `𝒪_F`-modules on
the small étale site of an algebraic space contains `0` and is closed under isomorphisms,
kernels, cokernels and extensions. -/
theorem quasicoherentSheaves_isWeakSerreClass_of_isAlgebraicSpace :
    (CategoryTheory.ObjectProperty.IsWeakSerreClass (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O)))) :=
  isWeakSerreClass_quasicoherentSheaves B S hS ⟨F, hF⟩

end AlgebraicGeometry.Space

end
end Stacks
