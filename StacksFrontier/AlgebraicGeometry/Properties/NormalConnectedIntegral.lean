module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCoproduct

/-!
# Connected normal schemes are integral

A locally Noetherian normal scheme is a disjoint union of normal integral schemes
(Tag 033N), so a connected one is integral. A scheme smooth over a field is normal
(`AlgebraicGeometry.isNormal_of_smooth_over_field`), so a connected scheme smooth over a field is
integral.

## Main results

* `AlgebraicGeometry.isIntegral_of_isNormal_of_connectedSpace` — a connected locally Noetherian
  normal scheme is integral.
* `AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace` — a connected scheme smooth over a
  field is integral.

## References

* [Stacks Project, Tag 033N](https://stacks.math.columbia.edu/tag/033N)
* [Stacks Project, Tag 033I](https://stacks.math.columbia.edu/tag/033I)
-/

@[expose] public section

namespace Stacks
open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- **A connected locally Noetherian normal scheme is integral.** By Tag 033N it is a disjoint
union of normal integral schemes, and a connected disjoint union has a single summand: the
underlying space of a coproduct of schemes is the disjoint union of the underlying spaces, and a
connected subset of a disjoint union lies in one summand. -/
theorem isIntegral_of_isNormal_of_connectedSpace (X : AlgebraicGeometry.Scheme.{u}) [AlgebraicGeometry.IsLocallyNoetherian X]
    [IsNormal X] [ConnectedSpace X] : AlgebraicGeometry.IsIntegral X := by
  obtain ⟨ι, Y, -, hI, ⟨e⟩⟩ :=
    (isNormal_iff_exists_iso_coproduct_integral_normal X).1 inferInstance
  have : ConnectedSpace (∐ Y : AlgebraicGeometry.Scheme.{u}) :=
    e.hom.homeomorph.surjective.connectedSpace e.hom.homeomorph.continuous
  have : ConnectedSpace (Σ i, Y i) :=
    (AlgebraicGeometry.sigmaMk Y).symm.surjective.connectedSpace (AlgebraicGeometry.sigmaMk Y).symm.continuous
  obtain ⟨i, t, -, ht⟩ := Sigma.isConnected_iff.1 (isConnected_univ (α := Σ i, Y i))
  have hsurj : Function.Surjective (Sigma.ι Y i) := by
    intro z
    obtain ⟨⟨j, y⟩, rfl⟩ := (AlgebraicGeometry.sigmaMk Y).surjective z
    have hmem : (⟨j, y⟩ : Σ i, Y i) ∈ Sigma.mk i '' t := ht ▸ Set.mem_univ _
    obtain ⟨y', -, hy'⟩ := hmem
    cases hy'
    exact ⟨y', (AlgebraicGeometry.sigmaMk_mk Y i y').symm⟩
  have : AlgebraicGeometry.Surjective (Sigma.ι Y i) := ⟨hsurj⟩
  have : IsIso (Sigma.ι Y i) :=
    (AlgebraicGeometry.isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, inferInstance⟩
  have := hI i
  have : AlgebraicGeometry.IsIntegral (∐ Y : AlgebraicGeometry.Scheme.{u}) := AlgebraicGeometry.IsIntegral.of_isIso (Sigma.ι Y i)
  exact AlgebraicGeometry.IsIntegral.of_isIso e.inv

/-- **A connected scheme smooth over a field is integral.** -/
theorem isIntegral_of_smooth_of_connectedSpace {k : Type u} [Field k] {X : AlgebraicGeometry.Scheme.{u}}
    (f : X ⟶ AlgebraicGeometry.Spec (.of k)) [AlgebraicGeometry.Smooth f] [ConnectedSpace X] : AlgebraicGeometry.IsIntegral X :=
  have := isNormal_of_smooth_over_field f
  have : AlgebraicGeometry.IsLocallyNoetherian X := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  isIntegral_of_isNormal_of_connectedSpace X

end AlgebraicGeometry
end Stacks
