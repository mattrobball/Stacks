module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.GenericPoints
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-!
# Normality of the generic-point residue spectrum

The coproduct of the spectra of the residue fields at the generic points of a scheme is a
normal scheme: each of its local rings is a localization of a field, hence a field, and a field
is a normal domain.

This is the remaining elementary property of
`AlgebraicGeometry.Scheme.genericPointResidueSpectrum`; finiteness of the irreducible
components of its quasi-compact opens and dominance of the canonical morphism to the scheme are
in `StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.GenericPoints`.

## Main results

* `AlgebraicGeometry.Scheme.genericPointResidueSpectrum_isNormal`: the coproduct of the
  generic-point residue spectra is normal.

## Implementation notes

The stalks are identified through the coproduct inclusion and `Spec.stalkIso`, so normality is
checked for a localization of a residue field at a prime; both the domain structure and
integral closedness transport along those ring isomorphisms.

## References

* [Stacks Project, Tag 035M](https://stacks.math.columbia.edu/tag/035M)
* [Stacks Project, Tag 035N](https://stacks.math.columbia.edu/tag/035N)
-/

@[expose] public section

namespace Stacks
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme
open scoped _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

/-- The coproduct of the spectra of the residue fields at the generic points of a scheme is
normal. -/
public instance genericPointResidueSpectrum_isNormal (X : AlgebraicGeometry.Scheme.{u}) :
    IsNormal (genericPointResidueSpectrum X) := by
  rw [isNormal_iff_stalk_normal]
  intro y
  unfold genericPointResidueSpectrum at y ⊢
  obtain ⟨⟨η, z⟩, rfl⟩ := (AlgebraicGeometry.sigmaMk
    (fun η : genericPoints X ↦ AlgebraicGeometry.Spec (.of (X.residueField η.val)))).surjective y
  rw [AlgebraicGeometry.sigmaMk_mk]
  let e := (asIso ((Sigma.ι (fun η : genericPoints X ↦
    AlgebraicGeometry.Spec (.of (X.residueField η.val))) η).stalkMap z)).commRingCatIsoToRingEquiv
  let e' := (AlgebraicGeometry.Spec.stalkIso (.of (X.residueField η.val)) z).commRingCatIsoToRingEquiv
  have : IsDomain ((AlgebraicGeometry.Spec (.of (X.residueField η.val))).presheaf.stalk z) :=
    Function.Injective.isDomain e' e'.injective
  have : IsIntegrallyClosed ((AlgebraicGeometry.Spec (.of (X.residueField η.val))).presheaf.stalk z) :=
    IsIntegrallyClosed.of_equiv e'.symm
  have : IsDomain _ := Function.Injective.isDomain e e.injective
  exact ⟨this, IsIntegrallyClosed.of_equiv e.symm⟩

end AlgebraicGeometry.Scheme
end Stacks
