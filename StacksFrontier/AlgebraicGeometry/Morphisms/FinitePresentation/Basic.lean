module

public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentationPoint

/-!
# Permanence of finite presentation

For a composable pair of morphisms of schemes, local finite presentation of the composite
descends to the first morphism when the second is locally of finite type. If the composite is
of finite presentation and the second morphism is also quasi-separated, then the first
morphism is of finite presentation.

## Main results

* `AlgebraicGeometry.locallyOfFinitePresentation_of_comp` proves the local assertion.
* `AlgebraicGeometry.finitePresentation_of_comp` proves the global assertion.

## Implementation notes

The structure morphism from the source scheme to the base is represented by the composite of
the two displayed morphisms. The two independent assertions in the source are stated as
separate lemmas. The local finite-presentation and finite-type conditions use Mathlib's
morphism-property classes.

The descent along a composite is isolated as a general statement about a pair of
`HasRingHomProperty` morphism properties: it reduces to the affine case by three successive
Zariski localizations, at the base, at the intermediate scheme, and at the source.

## References

* [Stacks Project, Tag 02FV](https://stacks.math.columbia.edu/tag/02FV)
-/

@[expose] public section

namespace Stacks
namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

open CategoryTheory

universe u

/-- A morphism property defined by a property of ring maps descends along a composite whenever
the corresponding property of ring maps does, after reducing to the affine case. -/
private theorem HasRingHomProperty.of_comp_of
    {P P' : MorphismProperty AlgebraicGeometry.Scheme.{u}}
    {Q Q' : ∀ {R T : Type u} [CommRing R] [CommRing T], (R →+* T) → Prop}
    [AlgebraicGeometry.HasRingHomProperty P Q] [AlgebraicGeometry.HasRingHomProperty P' Q']
    (H : ∀ {R T A : Type u} [CommRing R] [CommRing T] [CommRing A],
      ∀ (a : R →+* T) (b : T →+* A), Q (b.comp a) → Q' a → Q b)
    {X Y S : AlgebraicGeometry.Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ S} (h : P (f ≫ g)) (hg : P' g) : P f := by
  wlog hS : AlgebraicGeometry.IsAffine S generalizing X Y S
  · rw [AlgebraicGeometry.IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) _
      (g.iSup_preimage_eq_top (AlgebraicGeometry.iSup_affineOpens_eq_top S))]
    intro U
    have hcomp := AlgebraicGeometry.IsZariskiLocalAtTarget.restrict h U.val; rw [AlgebraicGeometry.morphismRestrict_comp] at hcomp
    exact this hcomp (AlgebraicGeometry.IsZariskiLocalAtTarget.restrict hg U.val) inferInstance
  wlog hY : AlgebraicGeometry.IsAffine Y generalizing X Y
  · rw [AlgebraicGeometry.IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) _ (AlgebraicGeometry.iSup_affineOpens_eq_top Y)]
    intro U
    exact this (by simpa only [AlgebraicGeometry.morphismRestrict_ι_assoc] using
      AlgebraicGeometry.HasRingHomProperty.comp_of_isOpenImmersion P (f ⁻¹ᵁ U.val).ι (f ≫ g) h)
      (AlgebraicGeometry.HasRingHomProperty.comp_of_isOpenImmersion (Q := Q') P' U.val.ι g hg) inferInstance
  wlog hX : AlgebraicGeometry.IsAffine X generalizing X
  · rw [AlgebraicGeometry.IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := P) _ (AlgebraicGeometry.iSup_affineOpens_eq_top X)]
    intro U
    exact this (by simpa only [Category.assoc] using
      AlgebraicGeometry.HasRingHomProperty.comp_of_isOpenImmersion P U.val.ι (f ≫ g) h) inferInstance
  rw [AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine (P := P)] at h ⊢
  rw [AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine (P := P')] at hg
  exact H _ _ h hg

/-- If `X ⟶ S` is locally of finite presentation and `Y ⟶ S` is locally of finite
type, then a factor `X ⟶ Y` is locally of finite presentation. -/
@[stacks 02FV "part (1)"]
theorem locallyOfFinitePresentation_of_comp {X Y S : AlgebraicGeometry.Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) [AlgebraicGeometry.LocallyOfFinitePresentation (f ≫ g)]
    [AlgebraicGeometry.LocallyOfFiniteType g] : AlgebraicGeometry.LocallyOfFinitePresentation f :=
  HasRingHomProperty.of_comp_of
    (P := @AlgebraicGeometry.LocallyOfFinitePresentation) (P' := @AlgebraicGeometry.LocallyOfFiniteType)
    (fun a _ h ha ↦ RingHom.FinitePresentation.of_comp_finiteType a h ha)
    (f := f) (g := g) inferInstance inferInstance

/-- If `X ⟶ S` is of finite presentation and `Y ⟶ S` is quasi-separated and locally
of finite type, then a factor `X ⟶ Y` is of finite presentation. -/
@[stacks 02FV "part (2)"]
theorem finitePresentation_of_comp {X Y S : AlgebraicGeometry.Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) (hX : AlgebraicGeometry.FinitePresentation (f ≫ g))
    [AlgebraicGeometry.QuasiSeparated g] [AlgebraicGeometry.LocallyOfFiniteType g] :
    AlgebraicGeometry.FinitePresentation f := by
  have := hX.1; have := hX.2.1; have := hX.2.2
  exact ⟨locallyOfFinitePresentation_of_comp f g, AlgebraicGeometry.QuasiCompact.of_comp f g,
    AlgebraicGeometry.QuasiSeparated.of_comp f g⟩

end AlgebraicGeometry
end Stacks
