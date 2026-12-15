module

public import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasiAffine
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.IndQuasiAffine.BaseChange

/-!
# Ind-quasi-affineness is fpqc local on the base

Being an ind-quasi-affine morphism of schemes is preserved by base change and descends along
fpqc coverings of the target.

## Main results

* `AlgebraicGeometry.isIndQuasiAffineHom_descendsAlong_surjective_inf_flat_inf_quasiCompact`:
  if the base change of a morphism along a surjective flat quasi-compact morphism is
  ind-quasi-affine, then so is the morphism itself.
* `AlgebraicGeometry.isIndQuasiAffineHom_isLocalAtTarget_fpqc`: ind-quasi-affineness of a
  morphism of schemes is fpqc local on the base.
-/

namespace Stacks
@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- Ind-quasi-affine morphisms of schemes satisfy fpqc descent: if the base change of `g` along a
surjective flat quasi-compact morphism is ind-quasi-affine, then so is `g`. -/
instance isIndQuasiAffineHom_descendsAlong_surjective_inf_flat_inf_quasiCompact :
    MorphismProperty.DescendsAlong (@IsIndQuasiAffineHom : MorphismProperty AlgebraicGeometry.Scheme.{u})
      (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.QuasiCompact) := by
  have hbc : MorphismProperty.IsStableUnderBaseChange (C := AlgebraicGeometry.Scheme.{u})
      (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat) := .inf
  have hcomp : MorphismProperty.IsStableUnderComposition (C := AlgebraicGeometry.Scheme.{u})
      (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat) :=
    have := AlgebraicGeometry.instIsMultiplicativeSchemeSurjective.{u}.toIsStableUnderComposition
    .inf
  refine AlgebraicGeometry.IsZariskiLocalAtTarget.descendsAlong_inf_quasiCompact @IsIndQuasiAffineHom
    (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat) Stacks.Descent.isLocalIso_inf_surjective_le_surjective_inf_flat ?_
  intro R S Y φ g hφ hfst
  obtain ⟨_, _⟩ := hφ
  rw [isIndQuasiAffineHom_iff_isIndQuasiAffine] at hfst ⊢
  refine ⟨fun W hW => ?_⟩
  have hqa : AlgebraicGeometry.Scheme.IsQuasiAffine ((pullback.snd (AlgebraicGeometry.Spec.map φ) g) ⁻¹ᵁ W).toScheme :=
    hfst.isQuasiAffine _ ((pullback.snd (AlgebraicGeometry.Spec.map φ) g).isCompact_preimage hW)
  exact Stacks.Descent.isQuasiAffine_of_isPullback_of_flat
    (((AlgebraicGeometry.isPullback_morphismRestrict (pullback.snd (AlgebraicGeometry.Spec.map φ) g) W).flip.paste_horiz
      (IsPullback.of_hasPullback (AlgebraicGeometry.Spec.map φ) g)).flip) hqa

/-- Being an ind-quasi-affine morphism of schemes is fpqc local on the base. -/
@[stacks 0AP8]
instance isIndQuasiAffineHom_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@IsIndQuasiAffineHom : MorphismProperty AlgebraicGeometry.Scheme.{u})
      AlgebraicGeometry.Scheme.fpqcPrecoverage :=
  have := Stacks.Descent.isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (@IsIndQuasiAffineHom : MorphismProperty AlgebraicGeometry.Scheme.{u})
  Stacks.Descent.isLocalAtTarget_fpqcPrecoverage _

end AlgebraicGeometry

end
end Stacks
