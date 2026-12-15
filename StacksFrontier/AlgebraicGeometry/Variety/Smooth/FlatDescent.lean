module

public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.RegularDescent
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.RegularSmooth

/-!
# Flat descent of smoothness over a field

Let `X` and `Y` be schemes locally of finite type over a field `k`. If a morphism `f : X ⟶ Y`
is flat at a point of `X` and the structure morphism of `X` is smooth there, then the structure
morphism of `Y` is smooth at the image point. Globally, smoothness over `k` descends along a
flat surjective morphism.

## Main results

* `AlgebraicGeometry.smoothAt_of_flatAt`: the pointwise descent of smoothness along a morphism
  which is flat at the point.
* `AlgebraicGeometry.smooth_of_flat_of_surjective`: its global consequence, that a flat
  surjective image of a scheme smooth over `k` is smooth over `k`.

## Implementation notes

A scheme over `k` is represented by an explicit structure morphism to `Spec k`, so the structure
morphism of the source is the composite `f ≫ p` and the assertion that `f` is a morphism over
`k` is built into the formulation rather than carried as a separate commutativity hypothesis.

## References

* [Stacks Project, Tag 05AX](https://stacks.math.columbia.edu/tag/05AX)
-/

namespace Stacks
@[expose] public section

open _root_.CategoryTheory

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- Smoothness over a field descends at a point through a morphism which is flat there, provided
both schemes are locally of finite type over the field. -/
@[stacks 05AX "pointwise statement"]
public theorem smoothAt_of_flatAt
    {k : Type u} [Field k] {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
    (p : Y ⟶ AlgebraicGeometry.Spec (.of k)) [AlgebraicGeometry.LocallyOfFiniteType (f ≫ p)] [AlgebraicGeometry.LocallyOfFiniteType p]
    (x : X) (hX : InfinitesimalLifting.SmoothAt (f ≫ p) x)
    (hf : AlgebraicGeometry.IsFlatAt f.toLRSHom.toShHom x) :
    InfinitesimalLifting.SmoothAt p (f x) := by
  have : AlgebraicGeometry.IsLocallyNoetherian X := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  have : AlgebraicGeometry.IsLocallyNoetherian Y := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian p
  apply (isGeometricallyRegularAt_iff_smoothAt p (f x)).mp
  exact isGeometricallyRegularAt_of_flatAt f p x
    ((isGeometricallyRegularAt_iff_smoothAt (f ≫ p) x).mpr hX) hf

/-- A flat surjective image of a scheme smooth over a field is smooth, when both schemes are
locally of finite type over that field. -/
@[stacks 05AX "global consequence"]
public theorem smooth_of_flat_of_surjective
    {k : Type u} [Field k] {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
    (p : Y ⟶ AlgebraicGeometry.Spec (.of k)) [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.Smooth (f ≫ p)]
    [AlgebraicGeometry.Flat f] [AlgebraicGeometry.Surjective f] : AlgebraicGeometry.Smooth p := by
  let _ := AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtSource (P := @AlgebraicGeometry.Smooth) (Q := RingHom.Smooth)
  let _ := AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtTarget (P := @AlgebraicGeometry.Smooth) (Q := RingHom.Smooth)
  let _ := (inferInstance : MorphismProperty.Respects (@AlgebraicGeometry.Smooth) (@AlgebraicGeometry.IsOpenImmersion)).toRespectsRight
  apply (AlgebraicGeometry.IsZariskiLocalAtSource.iff_exists_resLE (P := @AlgebraicGeometry.Smooth) (f := p)).mpr
  intro y
  obtain ⟨x, rfl⟩ := f.surjective y
  obtain ⟨U, hxU, hU⟩ := smoothAt_of_flatAt f p x
    ⟨⊤, trivial, AlgebraicGeometry.IsZariskiLocalAtSource.resLE le_top (inferInstance : AlgebraicGeometry.Smooth (f ≫ p))⟩
    (AlgebraicGeometry.Flat.stalkMap f x)
  exact ⟨⊤, U, hxU, le_top, hU⟩

end AlgebraicGeometry

end
end Stacks
