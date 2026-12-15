/-
Copyright (c) 2026 Stacks Project Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotOverSpace.Bridge
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotOverSpace.SubobjectPullback
public import StacksFrontier.AlgebraicGeometry.Spaces.Descent.QuasiCoherent.RepresentedZariskiTransitionPullback

/-!
# The readings of `F_{T'}` and of `F_T` on projective spaces

Let `F/X/B` be a Quot situation over `Spec ℤ` with a projective frame and `h : T' ⟶ T` a morphism
of test schemes over `B`.  The reading of `F_{T'}` on `ℙⁿ_{T'}` is the inverse image along
`ℙⁿ_{T'} ⟶ ℙⁿ_T` of the reading of `F_T`: compare `F_{T'} ≅ (X_{T'} ⟶ X_T)^* F_T` and apply
`AlgebraicGeometry.ProjectiveQuotOverSpace.readingPullbackIso`.  This is the identification
through which base change of quotients
(`AlgebraicGeometry.ProjectiveQuotOverSpace.subobjectPullback`) is compared with the pullback of
quotients of Stacks 082M.

The file also records that the inverse images of modules along
`AlgebraicGeometry.Space.representedSpaceMap` and `AlgebraicGeometry.schemeSpaceMap` agree, on
morphisms as well as objects.

## Main definitions

* `AlgebraicGeometry.ProjectiveQuotOverSpace.baseChangeReadingIso`: the reading of `F_{T'}` is the
  inverse image of the reading of `F_T`.

## Main results

* `AlgebraicGeometry.ProjectiveQuotOverSpace.heq_map_modulePullback_representedSpaceMap`.

## References

* [Stacks Project, Tag 09TR](https://stacks.math.columbia.edu/tag/09TR)
* [Stacks Project, Tag 0DPB](https://stacks.math.columbia.edu/tag/0DPB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProjectiveQuotOverSpace

open _root_.Stacks.AlgebraicGeometry.ProjectiveQuot

universe u

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {n : ℕ}
  {D : Stacks.AlgebraicGeometry.Space.QuotSituation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase} (E : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.ProjectiveFrame B n D)

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

/-! ### Two spellings of the inverse image along a morphism of represented spaces -/

section Spelling

variable {W' W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase} (g : W' ⟶ W)

/-- The inverse images along `AlgebraicGeometry.Space.representedSpaceMap` and along
`AlgebraicGeometry.schemeSpaceMap` are the same functor. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.modulePullback_representedSpaceMap_eq :
    (@Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.schemeSpace W')
        (Stacks.AlgebraicGeometry.schemeSpace W)
        (Stacks.AlgebraicGeometry.schemeSpaceMap g) :
      Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.schemeSpace W).obj
          (Stacks.AlgebraicGeometry.schemeSpace W).property ⥤
        Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.schemeSpace W').obj
          (Stacks.AlgebraicGeometry.schemeSpace W').property) =
      Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.schemeSpaceMap g) :=
  rfl

/-- The inverse images along `AlgebraicGeometry.Space.representedSpaceMap` and along
`AlgebraicGeometry.schemeSpaceMap` agree on morphisms.  (Comparing the two directly by
unification unfolds the inverse image of modules and does not terminate in reasonable time; the
comparison goes through the equality of the functors instead.) -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.heq_map_modulePullback_representedSpaceMap
    {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.schemeSpace W).obj
      (Stacks.AlgebraicGeometry.schemeSpace W).property} (ψ : M ⟶ N) :
    HEq ((Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.schemeSpaceMap g)).map ψ)
      ((Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.schemeSpaceMap g)).map ψ) :=
  (HEq.rfl : HEq (@CategoryTheory.Functor.map
      (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.schemeSpace W).obj
        (Stacks.AlgebraicGeometry.schemeSpace W).property) _
      (Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.schemeSpace W').obj
        (Stacks.AlgebraicGeometry.schemeSpace W').property) _
      (@Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.schemeSpace W')
        (Stacks.AlgebraicGeometry.schemeSpace W)
        (Stacks.AlgebraicGeometry.schemeSpaceMap g)) M N ψ)
    ((Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.schemeSpaceMap g)).map ψ)).symm.trans
    (congr_arg_heq (fun F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.schemeSpace W).obj (Stacks.AlgebraicGeometry.schemeSpace W).property ⥤
          Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.schemeSpace W').obj
            (Stacks.AlgebraicGeometry.schemeSpace W').property => F.map ψ)
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.modulePullback_representedSpaceMap_eq g))

end Spelling

section BaseChange

variable {T' T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y} (h : T' ⟶ T)

/-- **The reading of `F_{T'}` is the inverse image of the reading of `F_T`** along
`ℙⁿ_{T'} ⟶ ℙⁿ_T`: `F_{T'} ≅ (X_{T'} ⟶ X_T)^* F_T` read on `ℙⁿ_{T'}`, followed by
`AlgebraicGeometry.ProjectiveQuotOverSpace.readingPullbackIso`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.baseChangeReadingIso :
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T').obj (D.baseChangeModule T') ≅
      (Scheme.Modules.pullback (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map h.left))).obj
        ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).obj (D.baseChangeModule T)) :=
  (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T').mapIso ((D.baseChangeComparison h).app D.F) ≪≫
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingPullbackIso E h _ (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_baseChangeModule T)

end BaseChange

end AlgebraicGeometry.ProjectiveQuotOverSpace

end
