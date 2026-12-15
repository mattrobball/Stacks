module

public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
public import StacksFrontier.AlgebraicGeometry.Spaces.CanonicalSectionRegular
public import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierDivisorSum
public import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierDivisorSumEffective

/-!
# The invertible sheaf of a sum of effective Cartier divisors

Let `X` be an algebraic space over a scheme `S` and let `D₁, D₂ ⊆ X` be effective Cartier
divisors with sum `D = D₁ + D₂`.  Following Stacks 0842 there is a *unique* isomorphism
`𝒪_X(D₁) ⊗_{𝒪_X} 𝒪_X(D₂) ⟶ 𝒪_X(D)` carrying `1_{D₁} ⊗ 1_{D₂}` to `1_D`.

## Main definitions

* `AlgebraicGeometry.Space.tensorCanonicalSection` is the global section `1_{D₁} ⊗ 1_{D₂}` of
  `𝒪_X(D₁) ⊗_{𝒪_X} 𝒪_X(D₂)`.
* `AlgebraicGeometry.Space.sumInvertibleEvaluation` is the evaluation pairing
  `(𝒪_X(D₁) ⊗ 𝒪_X(D₂)) ⊗ 𝓘_D ≅ 𝒪_X`, assembled from the two evaluation pairings
  `𝒪_X(Dᵢ) ⊗ 𝓘_{Dᵢ} ≅ 𝒪_X` of Stacks 0841 and the multiplication `𝓘_{D₁} ⊗ 𝓘_{D₂} ≅ 𝓘_D`.
* `AlgebraicGeometry.Space.mapTensorEvaluation` is the pairing against `𝓘_D` attached to a
  morphism `𝒪_X(D₁) ⊗ 𝒪_X(D₂) ⟶ 𝒪_X(D)`.

## Main results

* `AlgebraicGeometry.Space.existsUnique_tensorInvertibleSheafIso` is **Stacks 0842**.
* `AlgebraicGeometry.Space.idealSumEvaluationAt_canonicalTensorAt`: `1_{D₁} ⊗ 1_{D₂}` pairs with
  a local section of `𝓘_D` to give that section — the normalisation which pins the isomorphism
  down.
* `AlgebraicGeometry.Space.tensorHomAt_tensorPairing_of_map_eq`: a morphism which becomes an
  endomorphism `g` of `𝒪_X` after tensoring by `𝓘_D` has its values against `𝓘_D` computed
  by `g`.
* `AlgebraicGeometry.Space.eq_id_of_app_ι_eq`: an endomorphism of `𝒪_X` acting as the identity
  on `𝓘_D` is the identity, because `1_D` is a regular section (Stacks 0847 (1)).

## Implementation notes

Both halves of the statement come from the same computation.  Tensoring by the invertible sheaf
`𝓘_D` is an equivalence, so a morphism `θ : 𝒪_X(D₁) ⊗ 𝒪_X(D₂) ⟶ 𝒪_X(D)` is the same thing as
an endomorphism `g` of `𝒪_X`, read off from the two evaluation pairings; and the value of `θ`
on `1_{D₁} ⊗ 1_{D₂}`, paired against a local section `t` of `𝓘_D`, is `g` applied to `t`.
Existence is the case `g = 𝟙`, and uniqueness is the statement that `g` is determined — which
is where regularity of `1_D` enters.

The isomorphism is produced by full faithfulness of tensoring by `𝓘_D` rather than by a
monoidal reassociation of `(𝒪_X(D₁) ⊗ 𝒪_X(D₂)) ⊗ (𝓘_{D₁} ⊗ 𝓘_{D₂})`: the sheaf-level tensor
product of this library has no monoidal-category instance, while the *presheaf*-level one does,
so the only reassociation performed is `MonoidalCategory.tensorμ` on presheaves of modules, in
`AlgebraicGeometry.Space.tensorEvaluationPresheafPairing`, and the passage to sheaves is by the
universal property of sheafification throughout.

Morphisms out of a sheafified tensor product use the native curried
`Stacks.SheafOfModules.Tensor.sheafTensor`, and tensoring by `𝓘_D` on the right is its `flip`
at `𝓘_D`, an equivalence by `Stacks.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor`,
so its full faithfulness is used directly. Uniqueness follows by cancelling the evaluation
isomorphism.

The presheaf tensor product maps into the sheaf tensor product by
`AlgebraicGeometry.Space.sheafTensorUnit`, the unit of the sealed sheafification
`Stacks.SheafOfModules.Tensor.sheafification`; the isomorphism criteria on presheaves are phrased
with Mathlib's sheafification `Stacks.SheafOfModules.TensorSheafification.sheafify`, which inverts
that unit (`AlgebraicGeometry.Space.isIso_sheafify_map_sheafTensorUnit`).

## References

* [Stacks Project, Tag 0842](https://stacks.math.columbia.edu/tag/0842)
* [Stacks Project, Tag 0841](https://stacks.math.columbia.edu/tag/0841)
* [Stacks Project, Tag 0847](https://stacks.math.columbia.edu/tag/0847)
* [Stacks Project, Tag 083U](https://stacks.math.columbia.edu/tag/083U)
* [Stacks Project, Tag 083V](https://stacks.math.columbia.edu/tag/083V)
* [Stacks Project, Tag 083B](https://stacks.math.columbia.edu/tag/083B)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite
open Stacks.PresheafOfModules.TensorInternalHom
open Stacks.SheafOfModules.Invertible
open Stacks.SheafOfModules.TensorSheafification (sheafify)


universe w

namespace Stacks.SheafOfModules.Tensor

variable {C : Type*} [Category C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Mathlib's sheafification inverts the unit of `sheafificationForgetAdjunction R`. -/
private theorem isIso_sheafification_map_sheafificationForgetAdjunction_unit_app
    (M : PresheafOfModules.{w} (ringSheaf R).obj) :
    IsIso ((PresheafOfModules.sheafification (𝟙 (ringSheaf R).obj)).map
      ((sheafificationForgetAdjunction R).unit.app M)) := by
  rw [← isIso_sheafification_map_iff, sheafificationForgetAdjunction_unit_app, Functor.map_comp]
  infer_instance

/-- A morphism out of the sealed sheafification, adjoint to a morphism of presheaves which
Mathlib's sheafification inverts, is an isomorphism. -/
private theorem isIso_sheafificationForgetAdjunction_homEquiv_symm
    {P : PresheafOfModules.{w} (ringSheaf R).obj} {N : SheafOfModules.{w} (ringSheaf R)}
    (φ : P ⟶ (SheafOfModules.forget (ringSheaf R)).obj N)
    (hφ : IsIso ((PresheafOfModules.sheafification (𝟙 (ringSheaf R).obj)).map φ)) :
    IsIso (((sheafificationForgetAdjunction R).homEquiv P N).symm φ) := by
  have := (isIso_sheafification_map_iff φ).2 hφ
  have := (sheafificationForgetAdjunction R).counit_isIso_of_R_fully_faithful
  rw [Adjunction.homEquiv_counit]
  infer_instance

end Stacks.SheafOfModules.Tensor

namespace AlgebraicGeometry.Space

universe u

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)


/-- Mathlib's sheafification inverts the unit of the sealed sheafification
`Stacks.SheafOfModules.Invertible.structureSheafification`, the last factor of the sheaf tensor
product. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_structureSheafificationUnit
    (P : PresheafOfModules.{u} (Stacks.Oforget (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X))) :
    IsIso ((Stacks.SheafOfModules.TensorSheafification.sheafify (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property).map
      ((structureSheafificationAdjunction (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
        (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property).unit.app P)) :=
  Stacks.SheafOfModules.Tensor.isIso_sheafification_map_sheafificationForgetAdjunction_unit_app
    ⟨Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X, Presheaf.isSheaf_of_isSheaf_comp _ (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
      (forget₂ CommRingCat RingCat) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property⟩ P

/-- The unit of the sealed sheafification on the tensor product of the underlying presheaves of
two sheaves of `𝒪_X`-modules, landing in their sheaf tensor product. -/
def _root_.Stacks.AlgebraicGeometry.Space.sheafTensorUnit (M N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)) :
    Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X M ⊗ Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X N ⟶
      Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
        (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
          ⟨Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X, Presheaf.isSheaf_of_isSheaf_comp _
            (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (forget₂ CommRingCat RingCat)
            (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property⟩).obj M).obj N) :=
  (structureSheafificationAdjunction (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
    (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property).unit.app
      (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X M ⊗ Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X N :
        PresheafOfModules.{u} (Stacks.Oforget (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)))

/-- Mathlib's sheafification inverts `AlgebraicGeometry.Space.sheafTensorUnit`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_sheafTensorUnit
    (M N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)) :
    IsIso ((Stacks.SheafOfModules.TensorSheafification.sheafify (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property).map
      (Stacks.AlgebraicGeometry.Space.sheafTensorUnit B S hS X M N)) :=
  Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_structureSheafificationUnit B S hS X _

/-! ### The evaluation pairing of the tensor product of the two invertible sheaves -/

section Evaluation

variable (D₁ D₂ : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj)
    (hD₁ : Stacks.AlgebraicGeometry.Space.IsEffectiveCartierDivisor B S hS X D₁)
    (hD₂ : Stacks.AlgebraicGeometry.Space.IsEffectiveCartierDivisor B S hS X D₂)

/-- The presheaf-level pairing `(𝒪_X(D₁) ⊗ 𝒪_X(D₂)) ⊗ (𝓘_{D₁} ⊗ 𝓘_{D₂}) ⟶ 𝒪_X`: interchange
the two middle factors and multiply the two evaluation pairings `𝒪_X(Dᵢ) ⊗ 𝓘_{Dᵢ} ≅ 𝒪_X`. -/
def _root_.Stacks.AlgebraicGeometry.Space.tensorEvaluationPresheafPairing :
    (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁) ⊗
        Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)) ⊗
      (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D₁) ⊗
        Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D₂)) ⟶
    Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)) :=
  MonoidalCategory.tensorμ
      (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))
      (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))
      (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D₁))
      (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D₂)) ≫
    (tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D₁) (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁)
        (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X D₁ hD₁) ⊗ₘ
      tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D₂) (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)
        (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X D₂ hD₂)) ≫
    (λ_ (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)))).hom

/-- The pairing of the tensor products takes a pure tensor to the product of the values of the
two evaluation pairings. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.tensorEvaluationPresheafPairing_tmul (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (x₁ : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁)).obj W)
    (x₂ : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)).obj W)
    (t₁ : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D₁)).obj W)
    (t₂ : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D₂)).obj W) :
    Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
        (tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
          (Stacks.AlgebraicGeometry.Space.tensorEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂) W
          ((x₁ ⊗ₜ x₂) ⊗ₜ (t₁ ⊗ₜ t₂))) =
      Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
          (tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
            (tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
              (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D₁) (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁)
              (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
              (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X D₁ hD₁)) W (x₁ ⊗ₜ t₁)) *
        Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
          (tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
            (tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
              (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D₂) (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)
              (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
              (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X D₂ hD₂)) W (x₂ ⊗ₜ t₂)) := by
  rfl

/-- Sheafification inverts the presheaf-level pairing of the tensor products: it is an
interchange isomorphism followed by the tensor product of the two evaluation pairings, each of
which is a unit of sheafification followed by an isomorphism, followed by a unit constraint. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_tensorEvaluationPresheafPairing :
    IsIso ((Stacks.SheafOfModules.TensorSheafification.sheafify (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property).map
      (Stacks.AlgebraicGeometry.Space.tensorEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂)) := by
  have hpair : ∀ (D : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj) (hD : Stacks.AlgebraicGeometry.Space.IsEffectiveCartierDivisor B S hS X D),
      IsIso ((Stacks.SheafOfModules.TensorSheafification.sheafify (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
        (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property).map
        (tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
          (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D) (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D hD)
          (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
          (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X D hD))) := fun D hD =>
    Stacks.SheafOfModules.isIso_sheafify_map_comp _ _ _ _
      (Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_structureSheafificationUnit B S hS X _)
      (Stacks.SheafOfModules.isIso_sheafify_map_of_isIso _ _ _
        (Stacks.SheafOfModules.isIso_val_of_iso _))
  have htμ : IsIso (MonoidalCategory.tensorμ
      (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))
      (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))
      (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D₁))
      (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D₂))) :=
    ⟨MonoidalCategory.tensorδ _ _ _ _,
      MonoidalCategory.tensorμ_tensorδ _ _ _ _, MonoidalCategory.tensorδ_tensorμ _ _ _ _⟩
  refine Stacks.SheafOfModules.isIso_sheafify_map_comp _ _ _ _
    (Stacks.SheafOfModules.isIso_sheafify_map_of_isIso _ _ _ htμ) ?_
  refine Stacks.SheafOfModules.isIso_sheafify_map_comp _ _ _ _ ?_
    (Stacks.SheafOfModules.isIso_sheafify_map_of_isIso _ _ _ (Iso.isIso_hom _))
  rw [MonoidalCategory.tensorHom_def]
  refine Stacks.SheafOfModules.isIso_sheafify_map_comp _ _ _ _
    (Stacks.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerRight _ _ _ _
      (hpair D₁ hD₁))
    (Stacks.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerLeft _ _ _ _
      (hpair D₂ hD₂))

include hD₂ in
/-- Sheafification inverts the presheaf-level multiplication `𝓘_{D₁} ⊗ 𝓘_{D₂} ⟶ 𝓘_{D₁+D₂}`:
it is a unit of sheafification followed by the isomorphism of
`AlgebraicGeometry.Space.sumIdealIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_idealMulToSumPresheaf :
    IsIso ((Stacks.SheafOfModules.TensorSheafification.sheafify (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property).map
      (Stacks.AlgebraicGeometry.Space.idealMulToSumPresheaf B S hS X D₁ D₂)) := by
  rw [← Stacks.AlgebraicGeometry.Space.toSheafify_comp_sumIdealHom B S hS X D₁ D₂]
  have := Stacks.AlgebraicGeometry.Space.isIso_sumIdealHom B S hS X D₁ D₂ hD₂
  exact Stacks.SheafOfModules.isIso_sheafify_map_comp _ _ _ _
    (Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_structureSheafificationUnit B S hS X _)
    (Stacks.SheafOfModules.isIso_sheafify_map_of_isIso _ _ _
      (Stacks.SheafOfModules.isIso_val_of_iso (asIso (Stacks.AlgebraicGeometry.Space.sumIdealHom B S hS X D₁ D₂))))

/-- The pairing `(𝒪_X(D₁) ⊗ 𝒪_X(D₂)) ⊗ 𝓘_{D₁+D₂} ⟶ 𝒪_X` obtained from
`AlgebraicGeometry.Space.tensorEvaluationPresheafPairing` by replacing `𝓘_{D₁} ⊗ 𝓘_{D₂}` with
`𝓘_{D₁+D₂}`. -/
def _root_.Stacks.AlgebraicGeometry.Space.idealSumEvaluationPresheafPairing :
    (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁) ⊗
        Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)) ⊗
      Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)) ⟶
    Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)) :=
  Stacks.SheafOfModules.liftAlongSheafifyIso (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
    (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
    ((Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁) ⊗
        Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)) ◁
      Stacks.AlgebraicGeometry.Space.idealMulToSumPresheaf B S hS X D₁ D₂)
    (Stacks.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerLeft _ _ _ _
      (Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_idealMulToSumPresheaf B S hS X D₁ D₂ hD₂))
    (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
    (Stacks.AlgebraicGeometry.Space.tensorEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂)

/-- The pairing against `𝓘_{D₁+D₂}` restricts along the multiplication of the two ideal sheaves
to the pairing against `𝓘_{D₁} ⊗ 𝓘_{D₂}`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.whiskerLeft_comp_idealSumEvaluationPresheafPairing :
    ((Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁) ⊗
          Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)) ◁
        Stacks.AlgebraicGeometry.Space.idealMulToSumPresheaf B S hS X D₁ D₂) ≫
      Stacks.AlgebraicGeometry.Space.idealSumEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂ =
      Stacks.AlgebraicGeometry.Space.tensorEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂ :=
  Stacks.SheafOfModules.comp_liftAlongSheafifyIso _ _ _ _ _ _

/-- Sheafification inverts the pairing against `𝓘_{D₁+D₂}`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_idealSumEvaluationPresheafPairing :
    IsIso ((Stacks.SheafOfModules.TensorSheafification.sheafify (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property).map
      (Stacks.AlgebraicGeometry.Space.idealSumEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂)) :=
  Stacks.SheafOfModules.isIso_sheafify_map_liftAlongSheafifyIso _ _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_tensorEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂)

/-- The evaluation pairing `(𝒪_X(D₁) ⊗ 𝒪_X(D₂)) ⊗ 𝓘_{D₁+D₂} ⟶ 𝒪_X` on the *sheafified* tensor
product of the two invertible sheaves, extending
`AlgebraicGeometry.Space.idealSumEvaluationPresheafPairing` along the unit of
sheafification. -/
def _root_.Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluationPresheafPairing :
    Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
          ((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
              ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
              ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
              ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
              ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
              ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)))) ⊗
        Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
          (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)) ⟶
      Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)) :=
  Stacks.SheafOfModules.liftAlongSheafifyIso (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
    (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
    (Stacks.AlgebraicGeometry.Space.sheafTensorUnit B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁)
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂) ▷
      Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)))
    (Stacks.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerRight _ _ _ _
      (Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_sheafTensorUnit B S hS X _ _))
    (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
    (Stacks.AlgebraicGeometry.Space.idealSumEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂)

/-- The pairing on the sheafified tensor product restricts, along the unit of sheafification, to
the pairing on the tensor product of presheaves. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.whiskerRight_comp_sumInvertibleEvaluationPresheafPairing :
    (Stacks.AlgebraicGeometry.Space.sheafTensorUnit B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁)
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂) ▷
      Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))) ≫
      Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂ =
      Stacks.AlgebraicGeometry.Space.idealSumEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂ :=
  Stacks.SheafOfModules.comp_liftAlongSheafifyIso _ _ _ _ _ _

/-- Sheafification inverts the pairing on the sheafified tensor product. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_sumInvertibleEvaluationPresheafPairing :
    IsIso ((Stacks.SheafOfModules.TensorSheafification.sheafify (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property).map
      (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂)) :=
  Stacks.SheafOfModules.isIso_sheafify_map_liftAlongSheafifyIso (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
    (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
    (Stacks.AlgebraicGeometry.Space.sheafTensorUnit B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁)
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂) ▷
      Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)))
    (Stacks.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerRight _ _ _ _
      (Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_sheafTensorUnit B S hS X _ _))
    (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
    (Stacks.AlgebraicGeometry.Space.idealSumEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂)
    (Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_idealSumEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂)

/-- The evaluation pairing `(𝒪_X(D₁) ⊗ 𝒪_X(D₂)) ⊗ 𝓘_{D₁+D₂} ⟶ 𝒪_X` as a morphism of sheaves of
`𝒪_X`-modules. -/
def _root_.Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluationHom :
    (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
        (((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)))))).obj
        ((Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)))) ⟶
      SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) :=
  ((structureSheafificationAdjunction (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
    (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property).homEquiv _
      (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))).symm
      (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂)

/-- The evaluation pairing `(𝒪_X(D₁) ⊗ 𝒪_X(D₂)) ⊗ 𝓘_{D₁+D₂} ⟶ 𝒪_X` is an isomorphism: each of
the two evaluation pairings `𝒪_X(Dᵢ) ⊗ 𝓘_{Dᵢ} ≅ 𝒪_X` is one and so is the multiplication
`𝓘_{D₁} ⊗ 𝓘_{D₂} ≅ 𝓘_{D₁+D₂}`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_sumInvertibleEvaluationHom :
    IsIso (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluationHom B S hS X D₁ D₂ hD₁ hD₂) :=
  Stacks.SheafOfModules.Tensor.isIso_sheafificationForgetAdjunction_homEquiv_symm
    ⟨Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X, Presheaf.isSheaf_of_isSheaf_comp _ (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
      (forget₂ CommRingCat RingCat) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property⟩ _
    (Stacks.AlgebraicGeometry.Space.isIso_sheafify_map_sumInvertibleEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂)

/-- **The evaluation pairing `(𝒪_X(D₁) ⊗ 𝒪_X(D₂)) ⊗ 𝓘_{D₁+D₂} ≅ 𝒪_X`.** -/
def _root_.Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation :
    (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
        (((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)))))).obj
        ((Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)))) ≅
      SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) :=
  @asIso _ _ _ _ (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluationHom B S hS X D₁ D₂ hD₁ hD₂)
    (Stacks.AlgebraicGeometry.Space.isIso_sumInvertibleEvaluationHom B S hS X D₁ D₂ hD₁ hD₂)

/-- The pairing of presheaves attached to the evaluation isomorphism
`AlgebraicGeometry.Space.sumInvertibleEvaluation` is the pairing it was built from. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.tensorPairing_sumInvertibleEvaluation :
    tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))
        ((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
            ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
            ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
            ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
            ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
            ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))))
        (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
        (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂) =
      Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂ :=
  ((structureSheafificationAdjunction (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
    (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)

/-- The restriction maps of `𝒪_X` as a module over itself are the restriction maps of the
structure sheaf. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.unitSectionOf_restrictₛₗ {U V : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ} (f : U ⟶ V)
    (z : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))).obj U) :
    Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
        ((Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
          (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))).restrictₛₗ f z) =
      ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).obj.map f).hom (Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X z) :=
  rfl

/-- **The canonical section `1_{D₁} ⊗ 1_{D₂}`** of `𝒪_X(D₁) ⊗_{𝒪_X} 𝒪_X(D₂)`: the image under
the unit of sheafification of the pure tensor of the two canonical sections. -/
def _root_.Stacks.AlgebraicGeometry.Space.tensorCanonicalSection :
    ((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)))).sections :=
  PresheafOfModules.sectionsMk
    (M := Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      ((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
          ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
          ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
          ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
          ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
          ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)))))
    (fun U ↦ ((Stacks.AlgebraicGeometry.Space.sheafTensorUnit B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁)
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)).app U).hom
      ((Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₁ hD₁).val U ⊗ₜ (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₂ hD₂).val U))
    (fun {U V} f ↦ by
      refine Eq.trans (PresheafOfModules.naturality_apply
        (Stacks.AlgebraicGeometry.Space.sheafTensorUnit B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁)
            (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)) f
        ((Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₁ hD₁).val U ⊗ₜ
          (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₂ hD₂).val U)).symm ?_
      refine congrArg ((Stacks.AlgebraicGeometry.Space.sheafTensorUnit B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁)
          (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)).app V).hom ?_
      have h1 : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
            (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁)).restrictₛₗ f
            ((Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₁ hD₁).val U) =
          (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₁ hD₁).val V :=
        PresheafOfModules.sections_property (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₁ hD₁) f
      have h2 : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
            (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)).restrictₛₗ f
            ((Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₂ hD₂).val U) =
          (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₂ hD₂).val V :=
        PresheafOfModules.sections_property (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₂ hD₂) f
      rw [← h1, ← h2]
      exact PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul f _ _)

/-- The pure tensor of the two canonical sections pairs with a product of local sections of the
two defining ideal sheaves to give that product. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.tensorHomAt_idealSumEvaluationPresheafPairing_mul (V : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (t₁ : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D₁)).obj V)
    (t₂ : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X D₂)).obj V) :
    Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
        (tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
          (Stacks.AlgebraicGeometry.Space.idealSumEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂) V
          (((Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₁ hD₁).val V ⊗ₜ
              (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₂ hD₂).val V) ⊗ₜ
            ((Stacks.AlgebraicGeometry.Space.idealMulToSumPresheaf B S hS X D₁ D₂).app V).hom (t₁ ⊗ₜ t₂))) =
      Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
          (((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
            (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
            (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X D₁).ι).app V).hom t₁) *
        Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
          (((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
            (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
            (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X D₂).ι).app V).hom t₂) := by
  have hstep : tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
        (Stacks.AlgebraicGeometry.Space.idealSumEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂) V
        (((Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₁ hD₁).val V ⊗ₜ
            (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₂ hD₂).val V) ⊗ₜ
          ((Stacks.AlgebraicGeometry.Space.idealMulToSumPresheaf B S hS X D₁ D₂).app V).hom (t₁ ⊗ₜ t₂)) =
      tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
        (Stacks.AlgebraicGeometry.Space.tensorEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂) V
        (((Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₁ hD₁).val V ⊗ₜ
          (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₂ hD₂).val V) ⊗ₜ (t₁ ⊗ₜ t₂)) := by
    rw [← Stacks.AlgebraicGeometry.Space.whiskerLeft_comp_idealSumEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂]
    rfl
  have e1 := congrArg (Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X)
    (Stacks.AlgebraicGeometry.Space.tensorPairing_canonicalSection_tmul B S hS X D₁ hD₁ V t₁)
  have e2 := congrArg (Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X)
    (Stacks.AlgebraicGeometry.Space.tensorPairing_canonicalSection_tmul B S hS X D₂ hD₂ V t₂)
  refine Eq.trans (congrArg (Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X) hstep)
    (Eq.trans (Stacks.AlgebraicGeometry.Space.tensorEvaluationPresheafPairing_tmul B S hS X D₁ D₂ hD₁ hD₂ V
      ((Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₁ hD₁).val V)
      ((Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₂ hD₂).val V) t₁ t₂) ?_)
  rw [e1, e2]

/-- Pairing a fixed local section of `𝒪_X(D₁) ⊗ 𝒪_X(D₂)` against the local sections of
`𝓘_{D₁+D₂}`, as a linear map on the sections over an étale chart. -/
def _root_.Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (w : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁) ⊗
      Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)).obj W) :
    (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj W →ₗ[
      (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X).obj W]
      (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))).obj W :=
  (tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
    (Stacks.AlgebraicGeometry.Space.idealSumEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂) W).comp
      (TensorProduct.mk _ _ _ w)

/-- The pairing against a fixed local section is the value of the pairing on the pure tensor. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt_apply (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (w : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁) ⊗
      Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)).obj W)
    (t : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj W) :
    Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt B S hS X D₁ D₂ hD₁ hD₂ W w t =
      tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
        (Stacks.AlgebraicGeometry.Space.idealSumEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂) W (w ⊗ₜ t) :=
  rfl

/-- The canonical pure tensor `1_{D₁} ⊗ 1_{D₂}` of local sections over an étale chart. -/
def _root_.Stacks.AlgebraicGeometry.Space.canonicalTensorAt (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ) :
    (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁) ⊗
      Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)).obj W :=
  (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₁ hD₁).val W ⊗ₜ (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₂ hD₂).val W

include hD₁ hD₂ in
/-- **On an affine chart over the chart on which the sum is formed, `1_{D₁} ⊗ 1_{D₂}` pairs with
a local section of `𝓘_{D₁+D₂}` to give that section.** There the defining ideal of the sum is
the product of the two defining ideals, so such a section is a sum of products of local sections
of `𝓘_{D₁}` and `𝓘_{D₂}`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt_canonicalTensorAt_of_isAffine
    (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (hA : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).obj A)))
    (mA : A ⟶ Stacks.AlgebraicGeometry.Space.sumAtlasChart B S hS X)
    (t : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj (op A)) :
    Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
        (Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt B S hS X D₁ D₂ hD₁ hD₂ (op A)
          (Stacks.AlgebraicGeometry.Space.canonicalTensorAt B S hS X D₁ D₂ hD₁ hD₂ (op A)) t) =
      Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
        (((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
          (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app (op A)).hom
            t) := by
  have hAff : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj A.obj.left) := hA
  have heq : Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) (op A) =
      Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS X D₁ (op A) * Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS X D₂ (op A) :=
    Stacks.AlgebraicGeometry.Space.definingIdealAt_sumClosedSubspaces_of_isAffine B S hS X D₁ D₂ A mA
  have key : ∀ (r : ToType ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).obj.obj (op A)))
      (hr : r ∈ Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS X D₁ (op A) * Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS X D₂ (op A)),
      Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
          (Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt B S hS X D₁ D₂ hD₁ hD₂ (op A)
            (Stacks.AlgebraicGeometry.Space.canonicalTensorAt B S hS X D₁ D₂ hD₁ hD₂ (op A))
            (⟨r, heq.ge hr⟩ : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
              (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X
                (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj (op A))) = r := by
    intro r hr
    refine Submodule.mul_induction_on'
      (M := Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS X D₁ (op A)) (N := Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS X D₂ (op A))
      (C := fun r hr =>
        Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
          (Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt B S hS X D₁ D₂ hD₁ hD₂ (op A)
            (Stacks.AlgebraicGeometry.Space.canonicalTensorAt B S hS X D₁ D₂ hD₁ hD₂ (op A))
            (⟨r, heq.ge hr⟩ : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
              (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X
                (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj (op A))) = r) ?_ ?_ hr
    · intro a ha b hb
      exact Stacks.AlgebraicGeometry.Space.tensorHomAt_idealSumEvaluationPresheafPairing_mul B S hS X D₁ D₂ hD₁ hD₂ (op A)
        ⟨a, ha⟩ ⟨b, hb⟩
    · intro y hy z hz ihy ihz
      refine Eq.trans (congrArg (Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X)
        (map_add (Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt B S hS X D₁ D₂ hD₁ hD₂ (op A)
          (Stacks.AlgebraicGeometry.Space.canonicalTensorAt B S hS X D₁ D₂ hD₁ hD₂ (op A)))
          (⟨y, heq.ge hy⟩ : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
            (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X
              (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj (op A))
          (⟨z, heq.ge hz⟩ : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
            (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X
              (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj (op A)))) ?_
      refine Eq.trans (Stacks.AlgebraicGeometry.Space.unitSectionOf_add B S hS X _ _) ?_
      exact congrArg₂ (· + ·) ihy ihz
  exact key t.val (heq.le t.property)

/-- The pure tensor `1_{D₁} ⊗ 1_{D₂}` restricts to the pure tensor over a smaller chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.canonicalTensorAt_restrict {V W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ} (k : V ⟶ W) :
    (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁) ⊗
          Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)).restrictₛₗ k
        (Stacks.AlgebraicGeometry.Space.canonicalTensorAt B S hS X D₁ D₂ hD₁ hD₂ V) =
      Stacks.AlgebraicGeometry.Space.canonicalTensorAt B S hS X D₁ D₂ hD₁ hD₂ W := by
  have h1 : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁)).restrictₛₗ k
        ((Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₁ hD₁).val V) =
      (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₁ hD₁).val W :=
    PresheafOfModules.sections_property (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₁ hD₁) k
  have h2 : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)).restrictₛₗ k
        ((Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₂ hD₂).val V) =
      (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₂ hD₂).val W :=
    PresheafOfModules.sections_property (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₂ hD₂) k
  have e : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁) ⊗
          Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)).restrictₛₗ k
          (Stacks.AlgebraicGeometry.Space.canonicalTensorAt B S hS X D₁ D₂ hD₁ hD₂ V) =
      (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁)).restrictₛₗ k
            ((Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₁ hD₁).val V) ⊗ₜ
        (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)).restrictₛₗ k
          ((Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X D₂ hD₂).val V) :=
    PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul k _ _
  rw [e, h1, h2]
  rfl

include hD₁ hD₂ in
/-- **`1_{D₁} ⊗ 1_{D₂}` pairs with every local section of `𝓘_{D₁+D₂}` to give that section.**
Both sides are sections of `𝒪_X`, so the identity is local, and it holds on the affine charts
over the chart on which the sum is formed. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt_canonicalTensorAt (V : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (t : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj V) :
    Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
        (Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt B S hS X D₁ D₂ hD₁ hD₂ V
          (Stacks.AlgebraicGeometry.Space.canonicalTensorAt B S hS X D₁ D₂ hD₁ hD₂ V) t) =
      Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
        (((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
          (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom t) := by
  refine Stacks.AlgebraicGeometry.Space.structureSection_ext_of_forall_isAffine_hom B S hS X (Stacks.AlgebraicGeometry.Space.sumAtlasChart B S hS X)
    (Stacks.AlgebraicGeometry.Space.sumAtlasChart_isSurjective B S hS X) V _ _ fun A hA mA k => ?_
  have hL : ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).obj.map k.op).hom
        (Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
          (Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt B S hS X D₁ D₂ hD₁ hD₂ V
            (Stacks.AlgebraicGeometry.Space.canonicalTensorAt B S hS X D₁ D₂ hD₁ hD₂ V) t)) =
      Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
        (Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt B S hS X D₁ D₂ hD₁ hD₂ (op A)
          (Stacks.AlgebraicGeometry.Space.canonicalTensorAt B S hS X D₁ D₂ hD₁ hD₂ (op A))
          ((Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X
            (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).restrictₛₗ k.op t)) := by
    rw [← Stacks.AlgebraicGeometry.Space.unitSectionOf_restrictₛₗ]
    refine congrArg (Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X) ?_
    rw [Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt_apply, Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt_apply,
      ← Stacks.AlgebraicGeometry.Space.canonicalTensorAt_restrict B S hS X D₁ D₂ hD₁ hD₂ k.op]
    exact (tensorHomAt_restrict (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
      (Stacks.AlgebraicGeometry.Space.idealSumEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂) k.op
      (Stacks.AlgebraicGeometry.Space.canonicalTensorAt B S hS X D₁ D₂ hD₁ hD₂ V) t).symm
  have hR : ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).obj.map k.op).hom
        (Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
          (((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
            (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
            (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X
              (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom t)) =
      Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
        (((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
          (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
          (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X
            (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app (op A)).hom
          ((Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X
            (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).restrictₛₗ k.op t)) := by
    rw [← Stacks.AlgebraicGeometry.Space.unitSectionOf_restrictₛₗ]
    exact congrArg (Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X)
      (PresheafOfModules.naturality_apply (valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
        (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
        (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι) k.op t).symm
  rw [hL, hR]
  exact Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt_canonicalTensorAt_of_isAffine B S hS X D₁ D₂ hD₁ hD₂ A hA mA _

end Evaluation

/-! ### The tensor product isomorphism -/

section TensorIso

variable (D₁ D₂ : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj)
    (hD₁ : Stacks.AlgebraicGeometry.Space.IsEffectiveCartierDivisor B S hS X D₁)
    (hD₂ : Stacks.AlgebraicGeometry.Space.IsEffectiveCartierDivisor B S hS X D₂)
    (hD : Stacks.AlgebraicGeometry.Space.IsEffectiveCartierDivisor B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))

/-- An endomorphism of `𝒪_X`, regarded as a module over itself, is multiplication by the image
of the unit section. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.unitEndo_app_apply
    (g : SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) ⟶
      SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
    (V : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (y : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))).obj V) :
    Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X ((g.val.app V).hom y) =
      Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X y *
        Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
          (((SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).unitHomEquiv g).val V) := by
  conv_lhs =>
    rw [← (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).unitHomEquiv.symm_apply_apply g]
  rfl

/-- A local section of `𝒪_X`, regarded as a module over itself, read as a scalar acting on the
`𝒪_X`-modules. -/
def _root_.Stacks.AlgebraicGeometry.Space.unitScalarOf {U : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ}
    (z : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))).obj U) :
    ToType ((Stacks.Oforget (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)).obj U) := z

/-- Tensoring a morphism of sheaves of `𝒪_X`-modules on the right by `𝓘_{D₁+D₂}`, at the level
of presheaves of `𝒪_X`-modules. -/
def _root_.Stacks.AlgebraicGeometry.Space.whiskerSumIdeal
    {N N' : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)} (θ : N ⟶ N') :
    Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X N ⊗
        Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
          (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)) ⟶
      Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X N' ⊗
        Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
          (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)) :=
  valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property θ ▷
    Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))

/-- Restricting the tensor product of a morphism with `𝓘_{D₁+D₂}` along the unit of
sheafification gives the tensor product of the morphism of underlying presheaves. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toSheafify_comp_tensorSheafMapOnSite
    {N N' : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)} (θ : N ⟶ N') :
    Stacks.AlgebraicGeometry.Space.sheafTensorUnit B S hS X N (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)) ≫
        ((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
            ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
            (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (forget₂ CommRingCat RingCat)
            (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property⟩).map θ).app
            (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)))).val =
      Stacks.AlgebraicGeometry.Space.whiskerSumIdeal B S hS X D₁ D₂ θ ≫
        Stacks.AlgebraicGeometry.Space.sheafTensorUnit B S hS X N'
            (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)) :=
  ((structureSheafificationAdjunction (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
    (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property).unit.naturality
      (Stacks.AlgebraicGeometry.Space.whiskerSumIdeal B S hS X D₁ D₂ θ)).symm

/-- A pairing against `𝓘_{D₁+D₂}` restricts along `θ ▷ 𝓘_{D₁+D₂}` to the pairing of `θ ▷ 𝓘_{D₁+D₂}`
followed by it. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.whiskerSumIdeal_comp_toSheafify_comp
    {N N' H : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)} (θ : N ⟶ N')
    (ψ : (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj N').obj
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))) ⟶ H)
    (φ : (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj N).obj
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))) ⟶ H)
    (h : (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).map θ).app
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))) ≫ ψ = φ) :
    Stacks.AlgebraicGeometry.Space.whiskerSumIdeal B S hS X D₁ D₂ θ ≫
        Stacks.AlgebraicGeometry.Space.sheafTensorUnit B S hS X N'
            (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)) ≫ ψ.val =
      Stacks.AlgebraicGeometry.Space.sheafTensorUnit B S hS X N
          (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)) ≫ φ.val := by
  subst h
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ψ.val) (Stacks.AlgebraicGeometry.Space.toSheafify_comp_tensorSheafMapOnSite B S hS X D₁ D₂ θ).symm).trans
      (Category.assoc _ _ _))

include hD₁ hD₂ in
/-- **`1_{D₁} ⊗ 1_{D₂}` pairs with a local section of `𝓘_{D₁+D₂}` to give that section**, for
the evaluation pairing of `AlgebraicGeometry.Space.sumInvertibleEvaluation`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.tensorHomAt_sumInvertibleEvaluation_tensorCanonicalSection
    (V : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (t : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj V) :
    tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
        (tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
          (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))
          ((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
              ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
              ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
              ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
              ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
              ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))))
          (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
          (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂)) V
        ((Stacks.AlgebraicGeometry.Space.tensorCanonicalSection B S hS X D₁ D₂ hD₁ hD₂).val V ⊗ₜ t) =
      ((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
        (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom t := by
  have h1 : tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
        (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂) V
        ((Stacks.AlgebraicGeometry.Space.tensorCanonicalSection B S hS X D₁ D₂ hD₁ hD₂).val V ⊗ₜ t) =
      tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
        (Stacks.AlgebraicGeometry.Space.idealSumEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂) V
        (Stacks.AlgebraicGeometry.Space.canonicalTensorAt B S hS X D₁ D₂ hD₁ hD₂ V ⊗ₜ t) := by
    rw [← Stacks.AlgebraicGeometry.Space.whiskerRight_comp_sumInvertibleEvaluationPresheafPairing B S hS X D₁ D₂ hD₁ hD₂]
    rfl
  rw [Stacks.AlgebraicGeometry.Space.tensorPairing_sumInvertibleEvaluation, h1]
  exact Stacks.AlgebraicGeometry.Space.idealSumEvaluationAt_canonicalTensorAt B S hS X D₁ D₂ hD₁ hD₂ V t

/-- The pairing `(𝒪_X(D₁) ⊗ 𝒪_X(D₂)) ⊗ 𝓘_{D₁+D₂} ⟶ 𝒪_X` attached to a morphism
`θ : 𝒪_X(D₁) ⊗ 𝒪_X(D₂) ⟶ 𝒪_X(D₁+D₂)`: tensor `θ` by `𝓘_{D₁+D₂}` and follow it by the
evaluation pairing of `𝒪_X(D₁+D₂)`. -/
def _root_.Stacks.AlgebraicGeometry.Space.mapTensorEvaluation
    (θ : (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))) ⟶
      Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) hD) :
    (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
        (((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂)))))).obj
        ((Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)))) ⟶
      SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) :=
  (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
      (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (forget₂ CommRingCat RingCat)
      (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property⟩).map θ).app
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))) ≫
    (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) hD).hom

include hD₁ hD₂ in
/-- **The duality computation.** A morphism `θ : 𝒪_X(D₁) ⊗ 𝒪_X(D₂) ⟶ 𝒪_X(D₁+D₂)` which, after
tensoring by `𝓘_{D₁+D₂}` and composing with the two evaluation pairings, becomes an
endomorphism `g` of `𝒪_X`, has its values against `𝓘_{D₁+D₂}` computed by `g`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.tensorHomAt_tensorPairing_of_map_eq
    (θ : (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))) ⟶
      Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
        hD)
    (g : SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) ⟶
      SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
    (hg : Stacks.AlgebraicGeometry.Space.mapTensorEvaluation B S hS X D₁ D₂ hD₁ hD₂ hD θ =
      (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂).hom ≫ g)
    (V : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (x : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      ((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
          ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
          ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
          ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
          ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
          ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))))).obj V)
    (t : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj V) :
    tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
        (tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
          (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))
          (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
            hD)
          (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
          (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
            hD)) V
        ((θ.val.app V).hom x ⊗ₜ t) =
      (g.val.app V).hom
        (tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
          (tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
            (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))
            ((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
                ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
                ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
                ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
                ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
                ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))))
            (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
            (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂)) V (x ⊗ₜ t)) := by
  have key : Stacks.AlgebraicGeometry.Space.whiskerSumIdeal B S hS X D₁ D₂ θ ≫
      tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
          hD)
        (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
          hD) =
      tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
          (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))
          ((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
              ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
              ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
              ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
              ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
              ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))))
          (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
          (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂) ≫ g.val := by
    exact (Stacks.AlgebraicGeometry.Space.whiskerSumIdeal_comp_toSheafify_comp B S hS X D₁ D₂ θ _ _ hg).trans
      (Category.assoc _ _ _).symm
  exact congrArg (fun z => tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _ z V (x ⊗ₜ t)) key

/-- **The canonical section pairs by multiplication.** Multiplication by `1_{D₁+D₂}`, read
against `𝓘_{D₁+D₂}` through the evaluation pairing of `𝒪_X(D₁+D₂)`, is the multiplication of
`𝒪_X`: this is the content of Stacks 0847 (1) at the level of sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.tensorHomAt_tensorPairing_canonicalSectionHom
    (V : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (y : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))).obj V)
    (t : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj V) :
    Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
        (tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
          (tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
            (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))
            (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
              hD)
            (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
            (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
              hD)) V
          (((Stacks.AlgebraicGeometry.Space.canonicalSectionHom B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
            hD).val.app V).hom y ⊗ₜ t)) =
      Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X y *
        Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
          (((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
            (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
            (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X
              (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom t) := by
  have key : Stacks.AlgebraicGeometry.Space.whiskerSumIdeal B S hS X D₁ D₂
        (Stacks.AlgebraicGeometry.Space.canonicalSectionHom B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
          hD) ≫
      tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
          hD)
        (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
          hD) =
      (λ_ (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
          (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)))).hom ≫
        valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
          (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι := by
    refine (Stacks.AlgebraicGeometry.Space.whiskerSumIdeal_comp_toSheafify_comp B S hS X D₁ D₂ _ _ _
      (Stacks.AlgebraicGeometry.Space.map_canonicalSectionHom_comp_evaluation B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
        hD)).trans ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    exact congrArg (fun z => z ≫ valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
      (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
      (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι)
      (Stacks.AlgebraicGeometry.Space.toSheafify_comp_unitTensorHom B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))
  refine Eq.trans (congrArg (fun z => Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
    (tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _ z V (y ⊗ₜ t))) key) ?_
  refine Eq.trans (congrArg (Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X)
    (map_smul ((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
      (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
      (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom
      (Stacks.AlgebraicGeometry.Space.unitScalarOf B S hS X y) t)) ?_
  rfl

/-- The coefficient of the section of `𝒪_X(D₁+D₂)` corresponding to `s` is the evaluation pairing
of any section `s'` equal to its restriction with `t`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.homSectionCoeff_associatedInvertibleSheafHomEquiv_eq (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (s : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) hD)).obj (op U))
    (V : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ) (f : V.unop ⟶ U)
    (s' : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) hD)).obj V)
    (t : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj V)
    (h : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X
      (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) hD)).restrictₛₗ f.op s = s') :
    homSectionCoeff (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ U
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
          hD U s) V f t =
      tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
        (tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
          (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))
          (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) hD)
          (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
          (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
            hD)) V (s' ⊗ₜ t) := by
  subst h
  exact Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafHomEquiv_apply B S hS X _ hD U s V f t

include hD₁ hD₂ in
/-- **The coefficients of the morphism `θ` on `1_{D₁} ⊗ 1_{D₂}`.** Under the identification of
`𝒪_X(D₁+D₂)` with `SheafHom_{𝒪_X}(𝓘_{D₁+D₂}, 𝒪_X)`, the section `θ(1_{D₁} ⊗ 1_{D₂})`
corresponds to the inclusion `𝓘_{D₁+D₂} ⟶ 𝒪_X` followed by `g`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.homSectionCoeff_map_tensorCanonicalSection
    (θ : (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))) ⟶
      Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
        hD)
    (g : SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) ⟶
      SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
    (hg : Stacks.AlgebraicGeometry.Space.mapTensorEvaluation B S hS X D₁ D₂ hD₁ hD₂ hD θ =
      (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂).hom ≫ g)
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) (V : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ) (f : V.unop ⟶ U)
    (t : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj V) :
    homSectionCoeff (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ U
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
          hD U
          ((θ.val.app (op U)).hom
            ((Stacks.AlgebraicGeometry.Space.tensorCanonicalSection B S hS X D₁ D₂ hD₁ hD₂).val (op U)))) V f t =
      (g.val.app V).hom
        (((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
          (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom t) := by
  have h1 : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
          (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
            hD)).restrictₛₗ f.op
        ((θ.val.app (op U)).hom
          ((Stacks.AlgebraicGeometry.Space.tensorCanonicalSection B S hS X D₁ D₂ hD₁ hD₂).val (op U))) =
      (θ.val.app V).hom ((Stacks.AlgebraicGeometry.Space.tensorCanonicalSection B S hS X D₁ D₂ hD₁ hD₂).val V) :=
    Eq.trans (PresheafOfModules.naturality_apply θ.val f.op _).symm
      (congrArg (θ.val.app V).hom
        (PresheafOfModules.sections_property
          (Stacks.AlgebraicGeometry.Space.tensorCanonicalSection B S hS X D₁ D₂ hD₁ hD₂) f.op))
  refine (Stacks.AlgebraicGeometry.Space.homSectionCoeff_associatedInvertibleSheafHomEquiv_eq B S hS X D₁ D₂ hD U _ V f _ t
    h1).trans ?_
  refine Eq.trans (Stacks.AlgebraicGeometry.Space.tensorHomAt_tensorPairing_of_map_eq B S hS X D₁ D₂ hD₁ hD₂ hD θ g hg V _ t) ?_
  exact congrArg (g.val.app V).hom
    (Stacks.AlgebraicGeometry.Space.tensorHomAt_sumInvertibleEvaluation_tensorCanonicalSection B S hS X D₁ D₂ hD₁ hD₂ V t)

include hD in
/-- **An endomorphism of `𝒪_X` which is the identity on `𝓘_{D₁+D₂}` is the identity.**  Composing
with multiplication by `1_{D₁+D₂}` and reading the result through the identification of
`𝒪_X(D₁+D₂)` with `SheafHom_{𝒪_X}(𝓘_{D₁+D₂}, 𝒪_X)` turns the hypothesis into an equality of two
multiples of `1_{D₁+D₂}`; that section is regular by Stacks 0847 (1). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.eq_id_of_app_ι_eq
    (g : SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) ⟶
      SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
    (hid : ∀ (V : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
      (t : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj V),
      (g.val.app V).hom
          (((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
            (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
            (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X
              (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom t) =
        ((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
          (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom t) :
    g = 𝟙 (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)) := by
  have hcsh : Mono (Stacks.AlgebraicGeometry.Space.canonicalSectionHom B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
      hD) :=
    Stacks.AlgebraicGeometry.Space.canonicalSection_isRegular B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
      hD
  refine (cancel_mono (Stacks.AlgebraicGeometry.Space.canonicalSectionHom B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
    hD)).1 ?_
  refine (SheafOfModules.fullyFaithfulForget (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).map_injective ?_
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  refine (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
    hD U.unop).injective ?_
  refine homSection_ext (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ U.unop _ _ fun V f t => ?_
  have hcoef : ∀ (p : SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) ⟶
        Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
          hD),
      homSectionCoeff (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ U.unop
          (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
            hD U.unop
            ((p.val.app U).hom y)) V f t =
        tensorHomAt (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ _
          (tensorPairing (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
            (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))
            (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
              hD)
            (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
            (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
              hD)) V
          ((p.val.app V).hom
            ((Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
              (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))).restrictₛₗ f.op y) ⊗ₜ t) := by
    intro p
    exact Stacks.AlgebraicGeometry.Space.homSectionCoeff_associatedInvertibleSheafHomEquiv_eq B S hS X D₁ D₂ hD U.unop _ V f _ t
      (PresheafOfModules.naturality_apply p.val f.op y).symm
  refine Eq.trans (hcoef _) (Eq.trans ?_ (hcoef _).symm)
  refine Eq.trans (Stacks.AlgebraicGeometry.Space.tensorHomAt_tensorPairing_canonicalSectionHom B S hS X D₁ D₂ hD V
      ((g.val.app V).hom ((Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
        (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))).restrictₛₗ f.op y)) t)
    (Eq.trans ?_ (Stacks.AlgebraicGeometry.Space.tensorHomAt_tensorPairing_canonicalSectionHom B S hS X D₁ D₂ hD V
      ((Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
        (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))).restrictₛₗ f.op y) t).symm)
  have hu := Stacks.AlgebraicGeometry.Space.unitEndo_app_apply B S hS X g V
    ((Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))).restrictₛₗ f.op y)
  have hut := (Stacks.AlgebraicGeometry.Space.unitEndo_app_apply B S hS X g V
      (((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
        (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
        (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X
          (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom t)).symm.trans
    (congrArg (Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X) (hid V t))
  rw [hu, mul_assoc, Stacks.AlgebraicGeometry.Space.unitSection_mul_comm B S hS X
    (Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
      (((SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).unitHomEquiv g).val V))
    (Stacks.AlgebraicGeometry.Space.unitSectionOf B S hS X
      (((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
        (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
        (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X
          (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom t)), hut]

include hD in
/-- **The coefficients of the canonical section `1_{D₁+D₂}`.** Under the identification of
`𝒪_X(D₁+D₂)` with `SheafHom_{𝒪_X}(𝓘_{D₁+D₂}, 𝒪_X)` the canonical section corresponds to the
inclusion `𝓘_{D₁+D₂} ⟶ 𝒪_X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.homSectionCoeff_canonicalSection :
    ∀ (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) (V : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ) (f : V.unop ⟶ U)
    (t : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj V),
    homSectionCoeff (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ U
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
          hD U
          ((Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
            hD).val (op U))) V f t =
      ((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
        (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X
          (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom t := by
  intro U V f t
  exact (Stacks.AlgebraicGeometry.Space.homSectionCoeff_associatedInvertibleSheafHomEquiv_eq B S hS X D₁ D₂ hD U _ V f _ t
    (PresheafOfModules.sections_property _ f.op)).trans
    (Stacks.AlgebraicGeometry.Space.tensorPairing_canonicalSection_tmul B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
      hD V t)

include hD₁ hD₂ in
/-- **A morphism carries `1_{D₁} ⊗ 1_{D₂}` to `1_{D₁+D₂}`** as soon as the endomorphism of
`𝒪_X` attached to it by the duality acts as the identity on `𝓘_{D₁+D₂}`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.map_tensorCanonicalSection_eq_canonicalSection :
    ∀ (θ : (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))) ⟶
    Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
      hD)
    (g : SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) ⟶
      SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)),
    (Stacks.AlgebraicGeometry.Space.mapTensorEvaluation B S hS X D₁ D₂ hD₁ hD₂ hD θ =
      (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂).hom ≫ g) →
    (∀ (V : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
      (t : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
        (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj V),
      (g.val.app V).hom
          (((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
            (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
            (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X
              (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom t) =
        ((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
          (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
          (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X
            (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom t) →
    ∀ U : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ,
      (θ.val.app U).hom ((Stacks.AlgebraicGeometry.Space.tensorCanonicalSection B S hS X D₁ D₂ hD₁ hD₂).val U) =
        (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
          hD).val U := by
  intro θ g hg hid U
  refine (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafHomEquiv B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
    hD
    U.unop).injective ?_
  refine homSection_ext (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) _ _ U.unop _ _ fun V f t => ?_
  rw [Stacks.AlgebraicGeometry.Space.homSectionCoeff_map_tensorCanonicalSection B S hS X D₁ D₂ hD₁ hD₂ hD θ g hg U.unop V f t,
    Stacks.AlgebraicGeometry.Space.homSectionCoeff_canonicalSection B S hS X D₁ D₂ hD U.unop V f t, hid V t]

include hD₁ hD₂ in
/-- The isomorphism `𝒪_X(D₁) ⊗ 𝒪_X(D₂) ≅ 𝒪_X(D₁+D₂)` obtained from the two evaluation pairings
by full faithfulness of tensoring by `𝓘_{D₁+D₂}` has the expected image under that functor. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.map_preimageIso_sumInvertibleEvaluation
    (hfull : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).flip.obj
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).Full)
    (_hfaith : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).flip.obj
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).Faithful) :
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).flip.obj
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).map
          (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
              ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
              ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
              ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).flip.obj
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).preimageIso
            (X := (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
                ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
                ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
                ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
                ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
                ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))))
            (Y := Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X
              (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) hD)
            (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂ ≪≫
              (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X
                (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) hD).symm)).hom =
        (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂).hom ≫
          (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
            hD).inv :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
      ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
      ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).flip.obj
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).map_preimage
      (X := (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
          ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
          ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
          ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
          ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
          ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))))
      (Y := Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) hD)
      (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂ ≪≫
        (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
          hD).symm).hom

include hD₁ hD₂ in
/-- The pairing attached to the comparison isomorphism is the evaluation pairing of
`𝒪_X(D₁) ⊗ 𝒪_X(D₂)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.mapTensorEvaluation_preimageIso
    (hfull : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).flip.obj
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).Full)
    (hfaith : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).flip.obj
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).Faithful) :
    Stacks.AlgebraicGeometry.Space.mapTensorEvaluation B S hS X D₁ D₂ hD₁ hD₂ hD
        (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
            ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
            ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
            ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).flip.obj
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).preimageIso
          (X := (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
              ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
              ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
              ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
              ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
              ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))))
          (Y := Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) hD)
          (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂ ≪≫
            (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
              hD).symm)).hom =
      (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂).hom := by
  have evaluationEquality := congrArg (fun morphism => morphism ≫
    (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X
      (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) hD).hom)
    (Stacks.AlgebraicGeometry.Space.map_preimageIso_sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂ hD hfull hfaith)
  exact evaluationEquality.trans
    ((Category.assoc _ _ _).trans ((congrArg
      (fun morphism => (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂).hom ≫ morphism)
      (Iso.inv_hom_id (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X
        (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) hD))).trans (Category.comp_id _)))

include hD₁ hD₂ in
/-- **Stacks 0842**, with the effective Cartier-ness of the sum taken as a hypothesis.  For two
effective Cartier divisors `D₁, D₂` on an algebraic space `X` with sum `D = D₁ + D₂` there is a
*unique* isomorphism `𝒪_X(D₁) ⊗_{𝒪_X} 𝒪_X(D₂) ⟶ 𝒪_X(D)` carrying `1_{D₁} ⊗ 1_{D₂}` to
`1_D`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.existsUnique_tensorInvertibleSheafIso_of_isEffectiveCartierDivisor :
    ∃! e : (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))) ≅
        Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
          hD,
      ∀ U : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ,
        (e.hom.val.app U).hom
            ((Stacks.AlgebraicGeometry.Space.tensorCanonicalSection B S hS X D₁ D₂ hD₁ hD₂).val U) =
          (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
            hD).val U := by
  have hinv : Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
      (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)) :=
    hD
  have heq : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
      ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
      ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).flip.obj
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).IsEquivalence :=
    Stacks.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
      (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))
  have hfull : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
      ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
      ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).flip.obj
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).Full := heq.full
  have hfaith : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
      ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
      ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).flip.obj
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X
        (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).Faithful := heq.faithful
  refine ⟨((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
      ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
      ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).flip.obj
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).preimageIso
    (X := (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))))
    (Y := Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) hD)
    (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂ ≪≫
      (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
        hD).symm), ?_, ?_⟩
  · refine Stacks.AlgebraicGeometry.Space.map_tensorCanonicalSection_eq_canonicalSection B S hS X D₁ D₂ hD₁ hD₂ hD _
      (𝟙 (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))) ?_ fun V t => rfl
    exact Eq.trans
      (Stacks.AlgebraicGeometry.Space.mapTensorEvaluation_preimageIso B S hS X D₁ D₂ hD₁ hD₂ hD hfull hfaith)
      (Category.comp_id _).symm
  · intro e' he'
    have hg' : Stacks.AlgebraicGeometry.Space.mapTensorEvaluation B S hS X D₁ D₂ hD₁ hD₂ hD e'.hom =
        (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂).hom ≫
          ((Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂).inv ≫
            Stacks.AlgebraicGeometry.Space.mapTensorEvaluation B S hS X D₁ D₂ hD₁ hD₂ hD e'.hom) :=
      Eq.trans (Category.id_comp _).symm
        (Eq.trans (congrArg (fun z => z ≫ Stacks.AlgebraicGeometry.Space.mapTensorEvaluation B S hS X D₁ D₂ hD₁ hD₂ hD e'.hom)
          (Iso.hom_inv_id (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂)).symm)
          (Category.assoc _ _ _))
    have hid : ∀ (V : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
        (t : (Stacks.AlgebraicGeometry.Space.modulePresheaf B S hS X
          (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).obj V),
        (((Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂).inv ≫
          Stacks.AlgebraicGeometry.Space.mapTensorEvaluation B S hS X D₁ D₂ hD₁ hD₂ hD e'.hom).val.app V).hom
            (((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
              (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
              (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X
                (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom t) =
          ((valPresheafMap (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
            (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
            (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X
              (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)).ι).app V).hom t := by
      intro V t
      have h := Stacks.AlgebraicGeometry.Space.homSectionCoeff_map_tensorCanonicalSection B S hS X D₁ D₂ hD₁ hD₂ hD e'.hom _ hg'
        V.unop V (𝟙 V.unop) t
      rw [he' (op V.unop),
        Stacks.AlgebraicGeometry.Space.homSectionCoeff_canonicalSection B S hS X D₁ D₂ hD V.unop V (𝟙 V.unop) t] at h
      exact h.symm
    have hgid := Stacks.AlgebraicGeometry.Space.eq_id_of_app_ι_eq B S hS X D₁ D₂ hD _ hid
    have hcomp : Stacks.AlgebraicGeometry.Space.mapTensorEvaluation B S hS X D₁ D₂ hD₁ hD₂ hD e'.hom =
        (Stacks.AlgebraicGeometry.Space.sumInvertibleEvaluation B S hS X D₁ D₂ hD₁ hD₂).hom := by
      rw [hg', hgid]
      exact Category.comp_id _
    refine Iso.ext (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).flip.obj
      (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X
        (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂))).map_injective ?_)
    refine (Iso.cancel_iso_hom_right _ _ (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X
      (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂) hD)).mp ?_
    exact hcomp.trans
      (Stacks.AlgebraicGeometry.Space.mapTensorEvaluation_preimageIso B S hS X D₁ D₂ hD₁ hD₂ hD hfull hfaith).symm

include hD₁ hD₂ in
/-- **Stacks 0842.** For two effective Cartier divisors `D₁, D₂` on an algebraic space `X` with
sum `D = D₁ + D₂` there is a *unique* isomorphism
`𝒪_X(D₁) ⊗_{𝒪_X} 𝒪_X(D₂) ⟶ 𝒪_X(D)` carrying `1_{D₁} ⊗ 1_{D₂}` to `1_D`. -/
@[stacks 0842]
theorem _root_.Stacks.AlgebraicGeometry.Space.existsUnique_tensorInvertibleSheafIso :
    ∃! e : (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₁ hD₁))).obj
        ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X D₂ hD₂))) ≅
        Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
          (Stacks.AlgebraicGeometry.Space.isEffectiveCartierDivisor_sumClosedSubspaces B S hS X D₁ D₂ hD₁ hD₂),
      ∀ U : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ,
        (e.hom.val.app U).hom
            ((Stacks.AlgebraicGeometry.Space.tensorCanonicalSection B S hS X D₁ D₂ hD₁ hD₂).val U) =
          (Stacks.AlgebraicGeometry.Space.canonicalSection B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X D₁ D₂)
            (Stacks.AlgebraicGeometry.Space.isEffectiveCartierDivisor_sumClosedSubspaces B S hS X D₁ D₂ hD₁ hD₂)).val U :=
  Stacks.AlgebraicGeometry.Space.existsUnique_tensorInvertibleSheafIso_of_isEffectiveCartierDivisor B S hS X D₁ D₂ hD₁ hD₂
    (Stacks.AlgebraicGeometry.Space.isEffectiveCartierDivisor_sumClosedSubspaces B S hS X D₁ D₂ hD₁ hD₂)

end TensorIso

end AlgebraicGeometry.Space

end
