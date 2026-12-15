module

public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcPlumbing
public import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImmersionImage

/-!
# Quasi-compact immersions are fpqc local on the base

A morphism of schemes is a quasi-compact immersion precisely when its base changes along the
members of an fpqc covering of the target are.

## Main results

* `AlgebraicGeometry.ker_pullback_snd_eq_comap_of_flat`: the kernel ideal sheaf of a quasi-compact
  morphism pulls back to the kernel ideal sheaf of its flat base change.
* `AlgebraicGeometry.isImmersion_inf_quasiCompact_descendsAlong`: quasi-compact immersions
  satisfy fpqc descent.
* `AlgebraicGeometry.isLocalAtTarget_isImmersion_inf_quasiCompact_fpqc`: being a quasi-compact
  immersion is fpqc local on the base.

## Implementation notes

A quasi-compact immersion factors as an open immersion onto its scheme-theoretic image followed
by the closed immersion of that image (`AlgebraicGeometry.isOpenImmersion_toImage`), and closed
immersions are already known to be fpqc local on the base. The descent step therefore reduces to
descending the open immersion, and that in turn to identifying the scheme-theoretic image of the
base change with the base change of the scheme-theoretic image.

That identification is the content of `ker_pullback_snd_eq_comap_of_flat`: for `f` quasi-compact
and `g` flat the kernel ideal sheaf of `pullback.snd f g` is the pullback of the kernel ideal
sheaf of `f`. Its proof factors `f` through its image, notes that the first factor is
scheme-theoretically dominant and that scheme-theoretic dominance is preserved by the flat base
change, and reads the kernel of the resulting composite off the closed immersion.

## References

* [Stacks Project, Tag 02L8](https://stacks.math.columbia.edu/tag/02L8)
-/

namespace Stacks
@[expose] public section

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

universe u

/-- For `f` quasi-compact and `g` flat, the kernel ideal sheaf of the base change of `f` along
`g` is the pullback along `g` of the kernel ideal sheaf of `f`. -/
theorem ker_pullback_snd_eq_comap_of_flat {X Y V : AlgebraicGeometry.Scheme.{u}}
    (f : X ⟶ Y) (g : V ⟶ Y) [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact f] :
    (pullback.snd f g).ker = f.ker.comap g := by
  conv_lhs => rw [← f.toImage_imageι]
  set i := f.imageι with hi
  set h := f.toImage
  have hdom : AlgebraicGeometry.IsSchemeTheoreticallyDominant h := by
    rw [AlgebraicGeometry.isSchemeTheoreticallyDominant_iff]
    refine AlgebraicGeometry.Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun U : Y.affineOpens ↦ ⟨i ⁻¹ᵁ U.val, U.property.preimage i⟩)
      (TopologicalSpace.IsOpenCover.comap (AlgebraicGeometry.iSup_affineOpens_eq_top Y) i.base.hom) fun U ↦ ?_
    simp only [AlgebraicGeometry.Scheme.Hom.ker_apply, AlgebraicGeometry.Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
    rw [← RingHom.injective_iff_ker_eq_bot]
    exact f.toImage_app_injective U
  have hp : AlgebraicGeometry.IsSchemeTheoreticallyDominant (pullback.snd h (pullback.fst i g)) := inferInstance
  have he : (pullbackRightPullbackFstIso i g h).hom ≫ pullback.snd (h ≫ i) g =
      pullback.snd h (pullback.fst i g) ≫ pullback.snd i g := by
    rw [pullbackRightPullbackFstIso_hom_snd]
  calc (pullback.snd (h ≫ i) g).ker
      = ((pullbackRightPullbackFstIso i g h).hom ≫ pullback.snd (h ≫ i) g).ker :=
        (AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso _ _).symm
    _ = (pullback.snd h (pullback.fst i g) ≫ pullback.snd i g).ker := congrArg AlgebraicGeometry.Scheme.Hom.ker he
    _ = (pullback.snd i g).ker := by
        rw [AlgebraicGeometry.Scheme.Hom.ker_comp, hp.ker_eq_bot, AlgebraicGeometry.Scheme.IdealSheafData.map_bot]
    _ = i.ker.comap g := by
        rw [← AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso (pullbackSymmetry g i).hom (pullback.snd i g),
          pullbackSymmetry_hom_comp_snd, AlgebraicGeometry.Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
    _ = f.ker.comap g := by rw [hi, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]

/-- If the base change of `f` along a surjective flat quasi-compact morphism `g` is a
quasi-compact immersion, then so is `f`. -/
@[sga "4 IV 8.5.5" "special case"]
private lemma isImmersion_of_pullbackSnd {S S' X : AlgebraicGeometry.Scheme.{u}} (g : S' ⟶ S)
    [AlgebraicGeometry.Surjective g] [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (f : X ⟶ S)
    (hf : AlgebraicGeometry.IsImmersion (pullback.snd f g)) (hqc : AlgebraicGeometry.QuasiCompact (pullback.snd f g)) :
    AlgebraicGeometry.IsImmersion f ∧ AlgebraicGeometry.QuasiCompact f := by
  have := Stacks.Descent.isStableUnderBaseChange_surjective_inf_flat_inf_quasiCompact.{u}
  let 𝒰 : Precoverage.ZeroHypercover.{0} AlgebraicGeometry.Scheme.fpqcPrecoverage S :=
    .singleton g g.singleton_mem_fpqcPrecoverage
  have _ : AlgebraicGeometry.QuasiCompact f :=
    MorphismProperty.IsLocalAtTarget.of_zeroHypercover (P := @AlgebraicGeometry.QuasiCompact) 𝒰
      fun i ↦ by cases i; exact hqc
  have _ : AlgebraicGeometry.IsImmersion (pullback.snd f g) := hf
  have _ : AlgebraicGeometry.QuasiCompact (pullback.snd f g) := hqc
  have _ : AlgebraicGeometry.IsOpenImmersion (pullback.snd f g).toImage :=
    isOpenImmersion_toImage _ (Or.inl hqc)
  -- The scheme-theoretic image of the base change is the base change of the image, because the
  -- two closed subschemes of `S'` are cut out by the same ideal sheaf.
  have hsame : (pullback.snd f g).ker = (pullback.snd f.imageι g).ker := by
    rw [ker_pullback_snd_eq_comap_of_flat f g, ker_pullback_snd_eq_comap_of_flat f.imageι g,
      AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]
  let j := AlgebraicGeometry.IsClosedImmersion.lift (pullback.snd f.imageι g) (pullback.snd f g).imageι
    (by rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]; exact hsame.symm.le)
  have hj : j ≫ pullback.snd f.imageι g = (pullback.snd f g).imageι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have _ : IsIso j :=
    AlgebraicGeometry.IsClosedImmersion.isIso_of_ker_eq (pullback.snd f g).imageι (pullback.snd f.imageι g) j hj
      (by rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]; exact hsame)
  -- Paste the two cartesian squares to compare the two descriptions of `X ×_S S'`.
  have hpb : IsPullback (pullback.fst f.toImage (pullback.fst f.imageι g))
      (pullback.snd f.toImage (pullback.fst f.imageι g) ≫ pullback.snd f.imageι g) f g := by
    have h := (IsPullback.of_hasPullback f.toImage (pullback.fst f.imageι g)).paste_vert
      (IsPullback.of_hasPullback f.imageι g)
    rwa [AlgebraicGeometry.Scheme.Hom.toImage_imageι] at h
  have hfac : hpb.isoPullback.hom ≫ (pullback.snd f g).toImage ≫ j =
      pullback.snd f.toImage (pullback.fst f.imageι g) := by
    refine (cancel_mono (pullback.snd f.imageι g)).mp ?_
    calc (hpb.isoPullback.hom ≫ (pullback.snd f g).toImage ≫ j) ≫ pullback.snd f.imageι g
        = hpb.isoPullback.hom ≫ (pullback.snd f g).toImage ≫ (pullback.snd f g).imageι := by
          simp only [Category.assoc, hj]
      _ = hpb.isoPullback.hom ≫ pullback.snd f g := by rw [AlgebraicGeometry.Scheme.Hom.toImage_imageι]
      _ = _ := hpb.isoPullback_hom_snd
  have hpOpen : AlgebraicGeometry.IsOpenImmersion (pullback.snd f.toImage (pullback.fst f.imageι g)) := by
    rw [← hfac]; infer_instance
  have _ : AlgebraicGeometry.IsOpenImmersion f.toImage :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @AlgebraicGeometry.IsOpenImmersion)
      (Q := (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.QuasiCompact : MorphismProperty AlgebraicGeometry.Scheme.{u}))
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hpOpen
  refine ⟨?_, inferInstance⟩
  rw [← AlgebraicGeometry.Scheme.Hom.toImage_imageι f]
  infer_instance

/-- Quasi-compact immersions satisfy fpqc descent. -/
@[ega "IV 2.7.1" "(xi)", sga "4 IV 8.5.5" "Target"]
instance isImmersion_inf_quasiCompact_descendsAlong :
    MorphismProperty.DescendsAlong
      (@AlgebraicGeometry.IsImmersion ⊓ @AlgebraicGeometry.QuasiCompact : MorphismProperty AlgebraicGeometry.Scheme.{u})
      (@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.QuasiCompact) where
  of_isPullback {_ _ _ _ _ _ g f} h hg hfst := by
    obtain ⟨⟨hsurj, hflat⟩, hqc⟩ := hg
    have _ : AlgebraicGeometry.Surjective g := hsurj
    have _ : AlgebraicGeometry.Flat g := hflat
    have _ : AlgebraicGeometry.QuasiCompact g := hqc
    have : MorphismProperty.IsStableUnderBaseChange
        (@AlgebraicGeometry.IsImmersion ⊓ @AlgebraicGeometry.QuasiCompact : MorphismProperty AlgebraicGeometry.Scheme.{u}) := .inf
    have : (@AlgebraicGeometry.IsImmersion ⊓ @AlgebraicGeometry.QuasiCompact : MorphismProperty AlgebraicGeometry.Scheme.{u}).RespectsIso :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have key : (@AlgebraicGeometry.IsImmersion ⊓ @AlgebraicGeometry.QuasiCompact : MorphismProperty AlgebraicGeometry.Scheme.{u})
        (pullback.snd f g) := by
      rw [← MorphismProperty.cancel_left_of_respectsIso
        (P := (@AlgebraicGeometry.IsImmersion ⊓ @AlgebraicGeometry.QuasiCompact : MorphismProperty AlgebraicGeometry.Scheme.{u}))
        h.flip.isoPullback.hom, h.flip.isoPullback_hom_snd]
      exact hfst
    exact isImmersion_of_pullbackSnd g f key.1 key.2

/-- **Stacks Project, Tag 02L8.** Quasi-compact immersions are fpqc local on the target. -/
@[stacks 02L8, ega "IV 2.7.1" "more general", sga "4 IV 8.5.5"]
instance isLocalAtTarget_isImmersion_inf_quasiCompact_fpqc :
    MorphismProperty.IsLocalAtTarget
      (@AlgebraicGeometry.IsImmersion ⊓ @AlgebraicGeometry.QuasiCompact : MorphismProperty AlgebraicGeometry.Scheme.{u}) AlgebraicGeometry.Scheme.fpqcPrecoverage :=
  have : AlgebraicGeometry.IsZariskiLocalAtTarget (@AlgebraicGeometry.QuasiCompact : MorphismProperty AlgebraicGeometry.Scheme.{u}) :=
    Stacks.Descent.quasiCompact_isLocalAtTarget_fpqc.of_le
      AlgebraicGeometry.Scheme.zariskiPrecoverage_le_fpqcPrecoverage
  have : AlgebraicGeometry.IsZariskiLocalAtTarget
      (@AlgebraicGeometry.IsImmersion ⊓ @AlgebraicGeometry.QuasiCompact : MorphismProperty AlgebraicGeometry.Scheme.{u}) := .inf _ _
  have : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.IsImmersion ⊓ @AlgebraicGeometry.QuasiCompact : MorphismProperty AlgebraicGeometry.Scheme.{u}) := .inf
  have := Stacks.Descent.isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (@AlgebraicGeometry.IsImmersion ⊓ @AlgebraicGeometry.QuasiCompact : MorphismProperty AlgebraicGeometry.Scheme.{u})
  Stacks.Descent.isLocalAtTarget_fpqcPrecoverage _

end AlgebraicGeometry

end
end Stacks
