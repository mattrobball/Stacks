module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import StacksFrontier.AlgebraicGeometry.OneDimensionalLocal.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.CompleteLocal.Stalk

/-!
# The spectrum of the completed local ring of a scheme

Let `X` be a locally Noetherian scheme and `x` a point of it. The completion `𝒪^∧_{X, x}` of the
local ring at its maximal ideal is a faithfully flat `𝒪_{X, x}`-algebra, and composing `Spec` of
the completion map with the canonical morphism `Spec 𝒪_{X, x} ⟶ X` gives a flat morphism
`Spec 𝒪^∧_{X, x} ⟶ X` carrying the closed point to `x` and with image the set of points
specializing to `x`.

This is the base change that the second paragraph of [Stacks, Tag 0AWC] performs: the
obstruction to coherence of a direct image is formulated there in terms of the associated primes
of `𝒪^∧_{X, z}`, so the argument has to move from `X` to `Spec 𝒪^∧_{X, z}` and back.

## Main definitions

* `AlgebraicGeometry.Scheme.completedLocalRingCat` is `𝒪^∧_{X, x}` as an object of
  `CommRingCat`, so that its spectrum can be formed.
* `AlgebraicGeometry.Scheme.toCompletedLocalRing` is the completion map
  `𝒪_{X, x} ⟶ 𝒪^∧_{X, x}` as a morphism of `CommRingCat`.
* `AlgebraicGeometry.Scheme.fromSpecCompletedLocalRing` is the morphism
  `Spec 𝒪^∧_{X, x} ⟶ X`.

## Main results

* the completed local ring is a faithfully flat module over the local ring: this is
  `Module.FaithfullyFlat.of_flat_of_isLocalHom`, used directly.
* `AlgebraicGeometry.Scheme.fromSpecCompletedLocalRing_closedPoint`: the closed point of
  `Spec 𝒪^∧_{X, x}` maps to `x`.
* `AlgebraicGeometry.Scheme.flat_fromSpecCompletedLocalRing`: the morphism
  `Spec 𝒪^∧_{X, x} ⟶ X` is flat.
* `AlgebraicGeometry.Scheme.range_fromSpecCompletedLocalRing`: its image is the set of points
  specializing to `x`.

## Implementation notes

Faithful flatness is `Module.FaithfullyFlat.of_flat_of_isLocalHom` applied to the two Mathlib
instances for the completion of a Noetherian local ring, `AdicCompletion.flat_of_isNoetherian`
and the `IsLocalHom` instance of `AdicCompletion.algebraMap_isLocalHom_of_fg`; for a general
ideal contained in the Jacobson radical it is `AdicCompletion.faithfullyFlat_of_le_ringJacobson`,
[Stacks, Tag 00MC], already in this repository.

`AlgebraicGeometry.Scheme.completedLocalRing` is a `Type`, while `Spec` consumes an object of
`CommRingCat`; `completedLocalRingCat` is the `CommRingCat` packaging, kept reducible so that
the ring-theoretic instances on the completion remain available. A consequence is that the
coercion `↥(Spec (X.completedLocalRingCat x))` does not reduce to `PrimeSpectrum (𝒪^∧_{X, x})`
at the transparency `rw` uses, which is why `AlgebraicGeometry.Scheme.Hom.comp_apply` is applied
as a term, with the two factors of `fromSpecCompletedLocalRing` given explicitly, rather than
through `rw`.

Surjectivity of `Spec 𝒪^∧_{X, x} ⟶ Spec 𝒪_{X, x}` is faithful flatness through
`PrimeSpectrum.comap_surjective_of_faithfullyFlat`; flatness of `Spec 𝒪_{X, x} ⟶ X` is
`AlgebraicGeometry.flat_fromSpecStalk`.

## References

* [Stacks Project, Tag 0AWC](https://stacks.math.columbia.edu/tag/0AWC)
* [Stacks Project, Tag 00MC](https://stacks.math.columbia.edu/tag/00MC)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme
open scoped _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {X : AlgebraicGeometry.Scheme.{u}}

/-- The completion `𝒪^∧_{X, x}` of the local ring of `X` at `x`, as an object of
`CommRingCat`. -/
abbrev completedLocalRingCat (X : AlgebraicGeometry.Scheme.{u}) (x : X) : CommRingCat.{u} :=
  .of ((completedLocalRing X x))

/-- The completion map `𝒪_{X, x} ⟶ 𝒪^∧_{X, x}`, as a morphism of `CommRingCat`. -/
def toCompletedLocalRing (X : AlgebraicGeometry.Scheme.{u}) (x : X) :
    X.presheaf.stalk x ⟶ (AlgebraicGeometry.Scheme.completedLocalRingCat X x) :=
  CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) ((completedLocalRing X x)))

/-- The completion map of a Noetherian local ring is a local homomorphism. -/
instance isLocalHom_toCompletedLocalRing [AlgebraicGeometry.IsLocallyNoetherian X] (x : X) :
    IsLocalHom ((AlgebraicGeometry.Scheme.toCompletedLocalRing X x)).hom :=
  inferInstanceAs
    (IsLocalHom (algebraMap (X.presheaf.stalk x) ((completedLocalRing X x))))

/-- **The canonical morphism `Spec 𝒪^∧_{X, x} ⟶ X`**: the spectrum of the completion map
followed by the canonical morphism from the spectrum of the local ring. -/
def fromSpecCompletedLocalRing (X : AlgebraicGeometry.Scheme.{u}) (x : X) :
    AlgebraicGeometry.Spec ((AlgebraicGeometry.Scheme.completedLocalRingCat X x)) ⟶ X :=
  AlgebraicGeometry.Spec.map ((AlgebraicGeometry.Scheme.toCompletedLocalRing X x)) ≫ X.fromSpecStalk x

/-- A point of `Spec 𝒪^∧_{X, x}` maps to `X` through the completion map and `fromSpecStalk`. -/
private theorem fromSpecCompletedLocalRing_apply (x : X) (s : AlgebraicGeometry.Spec ((AlgebraicGeometry.Scheme.completedLocalRingCat X x))) :
    (AlgebraicGeometry.Scheme.fromSpecCompletedLocalRing X x s) = X.fromSpecStalk x (AlgebraicGeometry.Spec.map ((AlgebraicGeometry.Scheme.toCompletedLocalRing X x)) s) :=
  AlgebraicGeometry.Scheme.Hom.comp_apply _ _ _

/-- **The closed point of `Spec 𝒪^∧_{X, x}` maps to `x`.** The completion map is a local
homomorphism, so it pulls the maximal ideal of the completion back to the maximal ideal of the
local ring. -/
theorem fromSpecCompletedLocalRing_closedPoint [AlgebraicGeometry.IsLocallyNoetherian X] (x : X) :
    (AlgebraicGeometry.Scheme.fromSpecCompletedLocalRing X x
        (IsLocalRing.closedPoint ((AlgebraicGeometry.Scheme.completedLocalRingCat X x)))) = x :=
  (fromSpecCompletedLocalRing_apply x _).trans <| by
    rw [show (AlgebraicGeometry.Spec.map ((AlgebraicGeometry.Scheme.toCompletedLocalRing X x)))
          (IsLocalRing.closedPoint ((AlgebraicGeometry.Scheme.completedLocalRingCat X x)))
        = IsLocalRing.closedPoint (X.presheaf.stalk x) from
      IsLocalRing.comap_closedPoint ((AlgebraicGeometry.Scheme.toCompletedLocalRing X x)).hom]
    exact AlgebraicGeometry.Scheme.fromSpecStalk_closedPoint

/-- **`Spec 𝒪^∧_{X, x} ⟶ X` is flat.** Both factors are: the completion of a Noetherian local
ring is a flat module over it, and `Spec 𝒪_{X, x} ⟶ X` is flat. -/
theorem flat_fromSpecCompletedLocalRing [AlgebraicGeometry.IsLocallyNoetherian X] (x : X) :
    AlgebraicGeometry.Flat ((AlgebraicGeometry.Scheme.fromSpecCompletedLocalRing X x)) := by
  have h₁ : AlgebraicGeometry.Flat (AlgebraicGeometry.Spec.map ((AlgebraicGeometry.Scheme.toCompletedLocalRing X x))) :=
    AlgebraicGeometry.Flat.SpecMap_iff.mpr (AdicCompletion.flat_of_isNoetherian _)
  have h₂ : AlgebraicGeometry.Flat (X.fromSpecStalk x) := flat_fromSpecStalk X x
  exact AlgebraicGeometry.Flat.comp _ _

/-- **`Spec 𝒪^∧_{X, x} ⟶ Spec 𝒪_{X, x}` is surjective**, the completion map being faithfully
flat. -/
theorem surjective_specMap_toCompletedLocalRing [AlgebraicGeometry.IsLocallyNoetherian X] (x : X) :
    Function.Surjective (AlgebraicGeometry.Spec.map ((AlgebraicGeometry.Scheme.toCompletedLocalRing X x))).base :=
  have : Module.FaithfullyFlat (X.presheaf.stalk x) ((completedLocalRing X x)) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (A := X.presheaf.stalk x) (B := (completedLocalRing X x))

/-- **The image of `Spec 𝒪^∧_{X, x} ⟶ X` is the set of points specializing to `x`.** The second
factor has that image, and the first is surjective. -/
theorem range_fromSpecCompletedLocalRing [AlgebraicGeometry.IsLocallyNoetherian X] (x : X) :
    Set.range ((AlgebraicGeometry.Scheme.fromSpecCompletedLocalRing X x)) = {y | y ⤳ x} := by
  rw [← AlgebraicGeometry.Scheme.range_fromSpecStalk (x := x),
    show ⇑((AlgebraicGeometry.Scheme.fromSpecCompletedLocalRing X x)) =
      X.fromSpecStalk x ∘ AlgebraicGeometry.Spec.map ((AlgebraicGeometry.Scheme.toCompletedLocalRing X x)) from
      funext (fromSpecCompletedLocalRing_apply x),
    Set.range_comp, ((AlgebraicGeometry.Scheme.surjective_specMap_toCompletedLocalRing (X := X) x)).range_eq, Set.image_univ]

end AlgebraicGeometry.Scheme

end
end Stacks
