module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import StacksFrontier.AlgebraicGeometry.ProEtale.IndEtale.WeaklyEtaleAffineRefinement

/-!
# The pro-étale covering produced by a flat refinement

Let `T` be affine, let `a : U ⟶ T` be weakly étale with `U` affine, let `b : W ⟶ T` be flat and
*surjective* with `W` affine, and let `φ : W ⟶ U` be a morphism over `T`. The refinement
`AlgebraicGeometry.ProEtale.exists_weaklyEtale_affine_surjective_pullback` produces an affine `U'`
weakly étale over `T` with `h : U' ⟶ U` whose base change `W ×_U U' ⟶ W` is surjective. Then
the structure morphism `U' ⟶ T` is surjective as well, so the one-member family `{U' ⟶ T}` is a
pro-étale covering of `T`.

## Main results

* `AlgebraicGeometry.ProEtale.exists_weaklyEtale_affine_proetaleCovering_pullback`: the refinement
  together with surjectivity of `U' ⟶ T` and membership of `{U' ⟶ T}` in the pro-étale
  precoverage of `T`.

## References

* [Stacks Project, Tag 0F65](https://stacks.math.columbia.edu/tag/0F65)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.ProEtale
open scoped _root_.AlgebraicGeometry

/-- Let `T` be affine, let `a : U ⟶ T` be weakly étale with `U` affine, let `b : W ⟶ T` be flat
and surjective with `W` affine, and let `φ : W ⟶ U` be a morphism over `T`. Then there is an affine
`U'` and a morphism `h : U' ⟶ U` such that `U' ⟶ T` is weakly étale and surjective, `{U' ⟶ T}` is
a pro-étale covering of `T`, and `W' = W ×_U U'` is affine, `W' ⟶ W` is surjective and weakly
étale, and `W' ⟶ U'` is surjective. -/
public theorem exists_weaklyEtale_affine_proetaleCovering_pullback {T U W : AlgebraicGeometry.Scheme.{u}}
    [AlgebraicGeometry.IsAffine T] [AlgebraicGeometry.IsAffine U] [AlgebraicGeometry.IsAffine W] (a : U ⟶ T) (b : W ⟶ T) (φ : W ⟶ U) [AlgebraicGeometry.WeaklyEtale a]
    [AlgebraicGeometry.Flat b] [AlgebraicGeometry.Surjective b] (hφ : φ ≫ a = b) :
    ∃ (U' : AlgebraicGeometry.Scheme.{u}) (_ : AlgebraicGeometry.IsAffine U') (h : U' ⟶ U),
      AlgebraicGeometry.WeaklyEtale (h ≫ a) ∧ AlgebraicGeometry.Surjective (h ≫ a) ∧
        Presieve.singleton (h ≫ a) ∈ AlgebraicGeometry.Scheme.proetalePrecoverage T ∧
          AlgebraicGeometry.IsAffine (pullback φ h) ∧ AlgebraicGeometry.WeaklyEtale (pullback.fst φ h) ∧
            AlgebraicGeometry.Surjective (pullback.fst φ h) ∧ AlgebraicGeometry.Surjective (pullback.snd φ h) := by
  obtain ⟨U', hU', h, hwe, hpaff, hpwe, hpfst, hpsnd⟩ :=
    exists_weaklyEtale_affine_surjective_pullback a b φ hφ
  have hcomm : pullback.fst φ h ≫ b = pullback.snd φ h ≫ (h ≫ a) := by
    rw [← hφ, ← Category.assoc, pullback.condition, Category.assoc]
  have hsurj : AlgebraicGeometry.Surjective (h ≫ a) := by
    refine ⟨fun t ↦ ?_⟩
    obtain ⟨w, hw⟩ := (‹AlgebraicGeometry.Surjective b›).surj t
    obtain ⟨z, hz⟩ := hpfst.surj w
    refine ⟨pullback.snd φ h z, ?_⟩
    calc (h ≫ a) (pullback.snd φ h z)
        = (pullback.snd φ h ≫ (h ≫ a)) z := (AlgebraicGeometry.Scheme.Hom.comp_apply _ _ z).symm
      _ = (pullback.fst φ h ≫ b) z := by rw [hcomm]
      _ = b (pullback.fst φ h z) := AlgebraicGeometry.Scheme.Hom.comp_apply _ _ z
      _ = t := by rw [hz, hw]
  have : AlgebraicGeometry.IsAffine U' := hU'
  have : AlgebraicGeometry.WeaklyEtale (h ≫ a) := hwe
  have : AlgebraicGeometry.Surjective (h ≫ a) := hsurj
  have : AlgebraicGeometry.QuasiCompact (h ≫ a) := AlgebraicGeometry.quasiCompact_of_compactSpace _
  exact ⟨U', hU', h, hwe, hsurj,
    AlgebraicGeometry.Scheme.Hom.singleton_mem_propQCPrecoverage hwe, hpaff, hpwe, hpfst, hpsnd⟩

end AlgebraicGeometry.ProEtale

end
end Stacks
