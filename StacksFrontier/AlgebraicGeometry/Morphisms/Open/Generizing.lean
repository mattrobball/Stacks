module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.RingTheory.Spectrum.Prime.Specialization
public import StacksFrontier.Topology.Specialization.Lifting

/-!
# Open morphisms are generizing

An open morphism of schemes lifts generalizations of points: if a point of the target
generalizes the image of a point of the source, that generalization is itself the image of a
generalization. Affine-locally this is the going-down property for the corresponding ring map,
which openness of the map on spectra supplies. Consequently a universally open morphism lifts
generalizations after every base change.

## Main results

* `AlgebraicGeometry.generalizingMap_of_isOpenMap`: an open morphism of schemes lifts
  generalizations.
* `AlgebraicGeometry.universally_generalizingMap_of_universallyOpen`: a universally open
  morphism lifts generalizations after every base change.

## Implementation notes

The generizing condition is Mathlib's `GeneralizingMap`. Its universal version is the
universal closure of the corresponding topological morphism property, matching Mathlib's
formulation of `UniversallyOpen`. The proof of the first result reduces to the affine case twice,
once at the target and once at the source, since both `topologically GeneralizingMap` and
`topologically IsOpenMap` are Zariski-local on each side.

## References

* [EGA IV, Corollary 1.10.4]
* [Stacks Project, Tag 040F](https://stacks.math.columbia.edu/tag/040F)
-/

@[expose] public section

namespace Stacks
open CategoryTheory CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- An open morphism of schemes lifts generalizations of points. -/
@[stacks 040F "open morphisms", ega "IV 1.10.3" "a) ⇒ b)", ega "IV 2.3.5" "partial"]
public lemma generalizingMap_of_isOpenMap {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
    (hf : IsOpenMap f) : GeneralizingMap f := by
  wlog hY : ∃ R, Y = AlgebraicGeometry.Spec R
  · change (AlgebraicGeometry.topologically GeneralizingMap) f
    rw [AlgebraicGeometry.IsZariskiLocalAtTarget.iff_of_openCover (P := AlgebraicGeometry.topologically GeneralizingMap)
      Y.affineCover]
    intro i
    dsimp only [AlgebraicGeometry.Scheme.Cover.pullbackHom]
    exact this _ (AlgebraicGeometry.IsZariskiLocalAtTarget.of_isPullback (P := AlgebraicGeometry.topologically IsOpenMap)
      (iY := Y.affineCover.f i) (IsPullback.of_hasPullback ..) hf) ⟨_, rfl⟩
  obtain ⟨R, rfl⟩ := hY
  wlog hX : ∃ S, X = AlgebraicGeometry.Spec S
  · change (AlgebraicGeometry.topologically GeneralizingMap) f
    rw [AlgebraicGeometry.IsZariskiLocalAtSource.iff_of_openCover (P := AlgebraicGeometry.topologically GeneralizingMap)
      X.affineCover]
    intro i
    refine this R (X.affineCover.f i ≫ f) ?_ ⟨_, rfl⟩
    exact AlgebraicGeometry.IsZariskiLocalAtSource.comp (P := AlgebraicGeometry.topologically IsOpenMap) hf _
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := AlgebraicGeometry.Spec.map_surjective f
  intro x y hyx
  obtain ⟨q, hqle, hover⟩ := exists_le_comap_eq_of_isOpenMap φ.hom hf
    (p' := PrimeSpectrum.comap φ.hom x) ((PrimeSpectrum.le_iff_specializes _ _).mpr hyx) rfl
  exact ⟨q, (PrimeSpectrum.le_iff_specializes _ _).mp hqle, hover⟩

/-- A universally open morphism of schemes lifts generalizations after every base change. -/
@[stacks 040F "universally open morphisms", ega "IV 2.3.5" "special case"]
public lemma universally_generalizingMap_of_universallyOpen {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.UniversallyOpen f] : universally (AlgebraicGeometry.topologically @GeneralizingMap) f := by
  intro X' Y' i₁ i₂ f' hpb
  exact generalizingMap_of_isOpenMap f'
    (AlgebraicGeometry.UniversallyOpen.universally_isOpenMap (f := f) i₁ i₂ f' hpb)

end AlgebraicGeometry
end Stacks
