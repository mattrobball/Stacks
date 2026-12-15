module

public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.BlowUpDualizing
import all StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.BlowUpDualizing
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowupTwist
public import StacksFrontier.AlgebraicGeometry.Blowup.TwistOneExceptionalIdeal
public import StacksFrontier.AlgebraicGeometry.CoherentPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Duality.DualizingModule
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneTwistSequence
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalCurve
import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalCurveSupplement
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.BlowUpEventualVanishing
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalIdealTwist

/-!
# Further results on `BlowUpDualizing`

Results about the objects of the module
`StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.BlowUpDualizing` that
need imports beyond those of that module.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open Stacks.Ample Stacks.RelativeVeryAmple

/-- `tensorModules` in this file is `Stacks.RelativeVeryAmple.tensorModules`, the tensor product
of two modules on a scheme given explicitly. `AlgebraicGeometry.tensorModules`, which is in scope
through the imports and would otherwise be found first from inside `AlgebraicGeometry`, takes
the two modules only. -/
local notation "tensorModules" => Stacks.RelativeVeryAmple.tensorModules
open Stacks.AlgebraicGeometry.HyperplaneTwistSequence
open Stacks.Cohomology.FormalFunctions (cohomologyDeltaFunctor)

universe u

namespace AlgebraicGeometry.BlowUpDualizing

variable (A : Type u) [CommRing A] [IsLocalRing A]

/-- The conormal sheaf of the exceptional curve is `𝒪_E(1)`: the identification
`ℐ_E ≅ 𝒪_X(1)` of the ideal sheaf of the exceptional divisor with the first twist, restricted
to `E`. -/
def _root_.Stacks.AlgebraicGeometry.BlowUpDualizing.conormalSheafIso_unconditional : Stacks.AlgebraicGeometry.BlowUpDualizing.conormalSheaf A ≅ Stacks.AlgebraicGeometry.BlowUpDualizing.curveTwistSheaf A 1 :=
  (Scheme.Modules.pullback (Stacks.AlgebraicGeometry.BlowUpDualizing.exceptionalImmersion A)).mapIso
      (Stacks.AlgebraicGeometry.BlowUpDualizing.exceptionalIdealModuleIsoTwistSheaf A) ≪≫
    Stacks.AlgebraicGeometry.BlowUpDualizing.pullbackTwistSheafIso A 1

/-- `𝒪_E(-1)` is a tensor inverse of the conormal sheaf of the exceptional curve. -/
def _root_.Stacks.AlgebraicGeometry.BlowUpDualizing.conormalTensorTwistNegOneIso_unconditional :
    Stacks.RelativeVeryAmple.tensorModules (Stacks.AlgebraicGeometry.BlowUpDualizing.exceptionalCurve A) (Stacks.AlgebraicGeometry.BlowUpDualizing.curveTwistSheaf A (-1))
        (Stacks.AlgebraicGeometry.BlowUpDualizing.conormalSheaf A) ≅
      unitModule (Stacks.AlgebraicGeometry.BlowUpDualizing.exceptionalCurve A) :=
  tensorModulesMapIso (Stacks.AlgebraicGeometry.BlowUpDualizing.exceptionalCurve A) (Iso.refl _) (Stacks.AlgebraicGeometry.BlowUpDualizing.conormalSheafIso_unconditional A) ≪≫
    Stacks.AlgebraicGeometry.BlowUpDualizing.curveTwistSheafAddIso A (-1) 1 ≪≫
    Stacks.AlgebraicGeometry.BlowUpDualizing.curveTwistSheafCongr A (show (-1 : ℤ) + 1 = 0 by ring) ≪≫ Stacks.AlgebraicGeometry.BlowUpDualizing.curveTwistSheafZeroIso A

/-- The conormal sheaf of the exceptional curve is invertible: it is `𝒪_E(1)`. -/
theorem _root_.Stacks.AlgebraicGeometry.BlowUpDualizing.isInvertibleModule_conormalSheaf_unconditional :
    IsInvertibleModule (Stacks.AlgebraicGeometry.BlowUpDualizing.exceptionalCurve A) (Stacks.AlgebraicGeometry.BlowUpDualizing.conormalSheaf A) :=
  Stacks.AlgebraicGeometry.ProjAmpleTwist.isInvertibleModule_of_iso
    (Stacks.AlgebraicGeometry.BlowUpDualizing.conormalSheafIso_unconditional A).symm

variable {A}

variable (A)

end AlgebraicGeometry.BlowUpDualizing

end
