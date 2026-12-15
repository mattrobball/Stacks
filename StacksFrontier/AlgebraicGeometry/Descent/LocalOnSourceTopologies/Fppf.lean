module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSourceTopologies.AffineCriteria
public import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.FaithfullyFlatRing

/-!
# Properties of morphisms local on the source for the fppf topology

Being locally of finite presentation, being locally of finite type, being an open map and being
universally open can each be checked after precomposing with the members of an fppf covering of
the source.

## Main results

* `AlgebraicGeometry.locallyOfFinitePresentation_isLocalAtSource`: being locally of finite
  presentation is fppf local on the source.
* `AlgebraicGeometry.locallyOfFiniteType_isLocalAtSource`: being locally of finite type is fppf
  local on the source.
* `AlgebraicGeometry.isLocalAtSource_fppf_isOpenMap`: being an open morphism is fppf local on the
  source.
* `AlgebraicGeometry.universallyOpen_isLocalAtSource`: being universally open is fppf local on the
  source.

## Implementation notes

An open morphism is `topologically IsOpenMap`, the morphism property of having an open
underlying map of topological spaces; universal openness is Mathlib's
`AlgebraicGeometry.UniversallyOpen`. Source locality is
`CategoryTheory.MorphismProperty.IsLocalAtSource` for Mathlib's
`AlgebraicGeometry.Scheme.fppfPrecoverage`.

## References

* [Stacks Project, Tag 0367](https://stacks.math.columbia.edu/tag/0367)
* [Stacks Project, Tag 02KK](https://stacks.math.columbia.edu/tag/02KK)
* [Stacks Project, Tag 036H](https://stacks.math.columbia.edu/tag/036H)
* [Stacks Project, Tag 036N](https://stacks.math.columbia.edu/tag/036N)
* [Stacks Project, Tag 036O](https://stacks.math.columbia.edu/tag/036O)
* [Stacks Project, Tag 036P](https://stacks.math.columbia.edu/tag/036P)
* [Stacks Project, Tag 036Q](https://stacks.math.columbia.edu/tag/036Q)
-/

namespace Stacks
@[expose] public section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- Being locally of finite presentation is local on the source for the fppf topology. -/
@[stacks 036N]
instance locallyOfFinitePresentation_isLocalAtSource :
    MorphismProperty.IsLocalAtSource (@AlgebraicGeometry.LocallyOfFinitePresentation.{u})
      AlgebraicGeometry.Scheme.fppfPrecoverage := by
  have : MorphismProperty.RespectsLeft (@AlgebraicGeometry.LocallyOfFinitePresentation.{u})
      (@AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation : MorphismProperty AlgebraicGeometry.Scheme.{u}) :=
    ⟨fun g hg f hf ↦ MorphismProperty.comp_mem _ g f hg.2 hf⟩
  have : AlgebraicGeometry.IsZariskiLocalAtSource (@AlgebraicGeometry.LocallyOfFinitePresentation.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  have : AlgebraicGeometry.IsZariskiLocalAtTarget (@AlgebraicGeometry.LocallyOfFinitePresentation.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtTarget (P := @AlgebraicGeometry.LocallyOfFinitePresentation.{u})
      (Q := RingHom.FinitePresentation)
  refine isLocalAtSource_fppf_of_affine_descent _ fun g f hg hflat hfp hcomp ↦ ?_
  have : AlgebraicGeometry.Surjective g := hg
  have : AlgebraicGeometry.Flat g := hflat
  have : AlgebraicGeometry.LocallyOfFinitePresentation g := hfp
  have : AlgebraicGeometry.LocallyOfFinitePresentation (g ≫ f) := hcomp
  rw [AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.LocallyOfFinitePresentation)]
  refine RingHom.finitePresentation_of_comp_of_faithfullyFlat f.appTop.hom g.appTop.hom ?_ ?_
    (AlgebraicGeometry.Scheme.Hom.finitePresentation_appTop g)
  · simpa only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
      AlgebraicGeometry.Scheme.Hom.finitePresentation_appTop (g ≫ f)
  · exact (AlgebraicGeometry.Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp
      ⟨inferInstance, inferInstance⟩

/-- Being locally of finite type is local on the source for the fppf topology. -/
@[stacks 036O]
instance locallyOfFiniteType_isLocalAtSource :
    MorphismProperty.IsLocalAtSource (@AlgebraicGeometry.LocallyOfFiniteType.{u}) AlgebraicGeometry.Scheme.fppfPrecoverage := by
  have : MorphismProperty.RespectsLeft (@AlgebraicGeometry.LocallyOfFiniteType.{u})
      (@AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation : MorphismProperty AlgebraicGeometry.Scheme.{u}) :=
    ⟨fun g hg f hf ↦ by
      have : AlgebraicGeometry.LocallyOfFinitePresentation g := hg.2
      exact MorphismProperty.comp_mem _ g f inferInstance hf⟩
  have : AlgebraicGeometry.IsZariskiLocalAtSource (@AlgebraicGeometry.LocallyOfFiniteType.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  have : AlgebraicGeometry.IsZariskiLocalAtTarget (@AlgebraicGeometry.LocallyOfFiniteType.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtTarget (P := @AlgebraicGeometry.LocallyOfFiniteType.{u})
      (Q := RingHom.FiniteType)
  refine isLocalAtSource_fppf_of_affine_descent _ fun g f hg hflat hfp hcomp ↦ ?_
  have : AlgebraicGeometry.Surjective g := hg
  have : AlgebraicGeometry.Flat g := hflat
  have : AlgebraicGeometry.LocallyOfFinitePresentation g := hfp
  have : AlgebraicGeometry.LocallyOfFiniteType (g ≫ f) := hcomp
  rw [AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.LocallyOfFiniteType)]
  refine RingHom.finiteType_of_comp_of_faithfullyFlat_of_finitePresentation
    (f := f.appTop.hom) (g := g.appTop.hom) ?_ ?_ (AlgebraicGeometry.Scheme.Hom.finitePresentation_appTop g)
  · simpa only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
      AlgebraicGeometry.HasRingHomProperty.appTop (P := @AlgebraicGeometry.LocallyOfFiniteType) (g ≫ f) inferInstance
  · exact (AlgebraicGeometry.Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp
      ⟨inferInstance, inferInstance⟩

/-- Being an open morphism is local on the source for the fppf topology. -/
@[stacks 036P]
instance isLocalAtSource_fppf_isOpenMap :
    (AlgebraicGeometry.topologically IsOpenMap : MorphismProperty AlgebraicGeometry.Scheme.{u}).IsLocalAtSource
      AlgebraicGeometry.Scheme.fppfPrecoverage := by
  have : MorphismProperty.RespectsLeft (AlgebraicGeometry.topologically IsOpenMap : MorphismProperty AlgebraicGeometry.Scheme.{u})
      (@AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation : MorphismProperty AlgebraicGeometry.Scheme.{u}) :=
    ⟨fun g hg f hf ↦ by
      have : AlgebraicGeometry.Flat g := hg.1
      have : AlgebraicGeometry.LocallyOfFinitePresentation g := hg.2
      have : AlgebraicGeometry.UniversallyOpen g := AlgebraicGeometry.UniversallyOpen.of_flat g
      exact MorphismProperty.comp_mem _ g f (AlgebraicGeometry.Scheme.Hom.isOpenMap g) hf⟩
  exact isLocalAtSource_fppf_of_affine_descent _ fun g f hsurj _ _ hcomp ↦
    IsOpenMap.of_comp g.continuous hsurj.surj hcomp

/-- Being universally open is local on the source for the fppf topology. -/
@[stacks 036Q]
instance universallyOpen_isLocalAtSource :
    MorphismProperty.IsLocalAtSource (@AlgebraicGeometry.UniversallyOpen.{u}) AlgebraicGeometry.Scheme.fppfPrecoverage := by
  refine MorphismProperty.IsLocalAtSource.mk_of_iff_of_zeroHypercover fun {X Y} f 𝒰 ↦ ⟨?_, ?_⟩
  · intro hf i
    have hmem : 𝒰.presieve₀ ∈
        AlgebraicGeometry.Scheme.precoverage (@AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation : MorphismProperty AlgebraicGeometry.Scheme.{u})
          _ := 𝒰.mem₀
    have hi := ((AlgebraicGeometry.Scheme.presieve₀_mem_precoverage_iff 𝒰.toPreZeroHypercover).mp hmem).2 i
    have : AlgebraicGeometry.Flat (𝒰.f i) := hi.1
    have : AlgebraicGeometry.LocallyOfFinitePresentation (𝒰.f i) := hi.2
    exact MorphismProperty.comp_mem _ (𝒰.f i) f (AlgebraicGeometry.UniversallyOpen.of_flat _) hf
  · intro h
    rw [AlgebraicGeometry.universallyOpen_iff]
    intro X' Y' i₁ i₂ f' hpull
    have hstd : IsOpenMap (pullback.fst i₂ f) := by
      refine MorphismProperty.IsLocalAtSource.of_zeroHypercover
        (P := (AlgebraicGeometry.topologically IsOpenMap : MorphismProperty AlgebraicGeometry.Scheme.{u}))
        (𝒰.pullbackCoverOfRight i₂ f) fun j ↦ ?_
      have hcomp : (𝒰.pullbackCoverOfRight i₂ f).f j ≫ pullback.fst i₂ f =
          pullback.fst i₂ (𝒰.f j ≫ f) := by
        change pullback.map i₂ (𝒰.f j ≫ f) i₂ f (𝟙 Y') (𝒰.f j) (𝟙 Y) (by simp) (by simp) ≫
          pullback.fst i₂ f = pullback.fst i₂ (𝒰.f j ≫ f)
        rw [pullback.lift_fst]
        simp
      rw [hcomp]
      exact (h j).universally_isOpenMap (pullback.snd i₂ (𝒰.f j ≫ f)) i₂
        (pullback.fst i₂ (𝒰.f j ≫ f)) (IsPullback.of_hasPullback i₂ (𝒰.f j ≫ f))
    change IsOpenMap f'
    rw [← hpull.isoPullback_hom_fst]
    exact IsOpenMap.comp (g := (pullback.fst i₂ f).base)
      (f := hpull.isoPullback.hom.base) hstd hpull.isoPullback.hom.isOpenMap

end AlgebraicGeometry

end
end Stacks
