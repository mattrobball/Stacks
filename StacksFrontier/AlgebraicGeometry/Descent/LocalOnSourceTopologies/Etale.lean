module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
public import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.FaithfullyFlatRing
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleSourceLocality
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleCharts

/-!
# Properties of morphisms local on the source for the étale topology

Being étale and being locally quasi-finite can each be checked after precomposing with the
members of an étale covering of the source.

Both are instances of the étale case of Tag 036H. For étaleness its four hypotheses are: étale
morphisms compose, étaleness is Zariski local on the source and on the target, and étaleness
descends along a surjective étale morphism of affine schemes, the étale case of Tag 02KM.

For local quasi-finiteness only the affine descent needs an argument. If `X' → X` is a
surjective étale morphism of affine schemes and `X' → Y` is locally quasi-finite, then
`X' → Y` is of finite type, so `X → Y` is of finite type by Tag 0367; and `X → Y` has finite
fibres because `X' → Y` does and `X' → X` is surjective.

## Main results

* `AlgebraicGeometry.etale_isLocalAtSource`: **Stacks 036W**.
* `AlgebraicGeometry.locallyQuasiFinite_isLocalAtSource_etale`: **Stacks 03X4**.

## Implementation notes

Following Tag 01TD, local quasi-finiteness is the conjunction of Mathlib's
`AlgebraicGeometry.LocallyOfFiniteType` and `AlgebraicGeometry.LocallyQuasiFinite`, the latter
of which omits the finite-type condition. Étale coverings of the source are the families of
`AlgebraicGeometry.Scheme.etalePrecoverage`.

A morphism of affine schemes is quasi-compact, which is what identifies local quasi-finiteness
with finiteness of the set-theoretic fibres through
`AlgebraicGeometry.locallyQuasiFinite_iff_finite_preimage_singleton`.

## References

* [Stacks Project, Tag 0367](https://stacks.math.columbia.edu/tag/0367)
* [Stacks Project, Tag 01TD](https://stacks.math.columbia.edu/tag/01TD)
* [Stacks Project, Tag 02KM](https://stacks.math.columbia.edu/tag/02KM)
* [Stacks Project, Tag 036H](https://stacks.math.columbia.edu/tag/036H)
* [Stacks Project, Tag 036W](https://stacks.math.columbia.edu/tag/036W)
* [Stacks Project, Tag 03X4](https://stacks.math.columbia.edu/tag/03X4)
-/

namespace Stacks
@[expose] public section

open _root_.CategoryTheory

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- **Stacks Project, Tag 036W.** Being an étale morphism of schemes is local on the source for
the étale topology. -/
@[stacks 036W]
instance etale_isLocalAtSource :
    MorphismProperty.IsLocalAtSource (@AlgebraicGeometry.Etale.{u}) AlgebraicGeometry.Scheme.etalePrecoverage := by
  have : MorphismProperty.RespectsLeft (@AlgebraicGeometry.Etale.{u}) (@AlgebraicGeometry.Etale.{u}) :=
    ⟨fun g hg f hf ↦ by
      have : AlgebraicGeometry.Etale g := hg
      have : AlgebraicGeometry.Etale f := hf
      exact inferInstance⟩
  have : AlgebraicGeometry.IsZariskiLocalAtSource (@AlgebraicGeometry.Etale.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  have : AlgebraicGeometry.IsZariskiLocalAtTarget (@AlgebraicGeometry.Etale.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtTarget (P := @AlgebraicGeometry.Etale.{u}) (Q := RingHom.Etale)
  refine isLocalAtSource_etale_of_affine_descent _ fun g f hg hge hcomp ↦ ?_
  have : AlgebraicGeometry.Surjective g := hg
  have : AlgebraicGeometry.Etale g := hge
  have : AlgebraicGeometry.Etale (g ≫ f) := hcomp
  exact Stacks.Etale.etale_of_comp_surjective_etale g f

/-- **Stacks Project, Tag 03X4.** Being locally quasi-finite is local on the source for the
étale topology. -/
@[stacks 03X4]
instance locallyQuasiFinite_isLocalAtSource_etale :
    MorphismProperty.IsLocalAtSource
      ((@AlgebraicGeometry.LocallyOfFiniteType.{u} ⊓ @AlgebraicGeometry.LocallyQuasiFinite.{u} : MorphismProperty AlgebraicGeometry.Scheme.{u}))
      AlgebraicGeometry.Scheme.etalePrecoverage := by
  have : AlgebraicGeometry.IsZariskiLocalAtSource (@AlgebraicGeometry.LocallyOfFiniteType.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  have : AlgebraicGeometry.IsZariskiLocalAtTarget (@AlgebraicGeometry.LocallyOfFiniteType.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtTarget (P := @AlgebraicGeometry.LocallyOfFiniteType.{u})
      (Q := RingHom.FiniteType)
  have : AlgebraicGeometry.IsZariskiLocalAtSource (@AlgebraicGeometry.LocallyQuasiFinite.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.QuasiFinite)
  have : AlgebraicGeometry.IsZariskiLocalAtTarget (@AlgebraicGeometry.LocallyQuasiFinite.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtTarget (P := @AlgebraicGeometry.LocallyQuasiFinite.{u})
      (Q := RingHom.QuasiFinite)
  have : AlgebraicGeometry.IsZariskiLocalAtSource
      (@AlgebraicGeometry.LocallyOfFiniteType.{u} ⊓ @AlgebraicGeometry.LocallyQuasiFinite.{u} : MorphismProperty AlgebraicGeometry.Scheme.{u}) :=
    MorphismProperty.IsLocalAtSource.inf _ _
  have : AlgebraicGeometry.IsZariskiLocalAtTarget
      (@AlgebraicGeometry.LocallyOfFiniteType.{u} ⊓ @AlgebraicGeometry.LocallyQuasiFinite.{u} : MorphismProperty AlgebraicGeometry.Scheme.{u}) :=
    MorphismProperty.IsLocalAtTarget.inf _ _
  have : MorphismProperty.RespectsLeft
      (@AlgebraicGeometry.LocallyOfFiniteType.{u} ⊓ @AlgebraicGeometry.LocallyQuasiFinite.{u} : MorphismProperty AlgebraicGeometry.Scheme.{u})
      (@AlgebraicGeometry.Etale.{u}) :=
    ⟨fun g hg f hf ↦ by
      have : AlgebraicGeometry.Etale g := hg
      exact ⟨MorphismProperty.comp_mem _ g f inferInstance hf.1,
        MorphismProperty.comp_mem _ g f inferInstance hf.2⟩⟩
  refine isLocalAtSource_etale_of_affine_descent _ ?_
  intro X' X Y _ _ _ g f hsurj hetale hcomp
  have : AlgebraicGeometry.Surjective g := hsurj
  have : AlgebraicGeometry.Etale g := hetale
  have : AlgebraicGeometry.LocallyOfFiniteType (g ≫ f) := hcomp.1
  have : AlgebraicGeometry.LocallyQuasiFinite (g ≫ f) := hcomp.2
  have hfFT : AlgebraicGeometry.LocallyOfFiniteType f :=
    (AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.LocallyOfFiniteType)).mpr
      (RingHom.finiteType_of_comp_of_faithfullyFlat_of_finitePresentation
        (AlgebraicGeometry.HasRingHomProperty.appTop (P := @AlgebraicGeometry.LocallyOfFiniteType) (g ≫ f) inferInstance)
        ((AlgebraicGeometry.Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp
          ⟨inferInstance, inferInstance⟩)
        ((AlgebraicGeometry.HasRingHomProperty.appTop (P := @AlgebraicGeometry.Etale) g inferInstance :
          g.appTop.hom.Etale).finitePresentation))
  have hfFibre (y : Y) : (f ⁻¹' {y}).Finite := by
    have hcompFibre :=
      (AlgebraicGeometry.locallyQuasiFinite_iff_finite_preimage_singleton (f := g ≫ f)).mp inferInstance y
    have himage := hcompFibre.image g
    have hsurjImage : g '' (g ⁻¹' (f ⁻¹' {y})) = f ⁻¹' {y} :=
      Set.image_preimage_eq (f ⁻¹' {y}) hsurj.surj
    rwa [show ((g ≫ f) ⁻¹' {y}) = g ⁻¹' (f ⁻¹' {y}) from rfl, hsurjImage] at himage
  exact ⟨hfFT, (AlgebraicGeometry.locallyQuasiFinite_iff_finite_preimage_singleton (f := f)).mpr hfFibre⟩

end AlgebraicGeometry

end
end Stacks
