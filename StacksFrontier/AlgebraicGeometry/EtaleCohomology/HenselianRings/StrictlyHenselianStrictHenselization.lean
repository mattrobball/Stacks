module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationConeBase
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StrictlyHenselianVanishing
import StacksCore.Tactic.EgaSgaAttribute

/-!
# The strict henselization of a strictly henselian local scheme

Let `R` be a strictly henselian local ring and `σ` a geometric point of `Spec R` lying over the
closed point. Then the structure morphism `Spec 𝒪^{sh}_{Spec R, σ} ⟶ Spec R` of the strict
henselization is an isomorphism.

## Main results

* `AlgebraicGeometry.isIso_strictHenselizationToBase_of_strictlyHenselian` — the structure
  morphism of the strict henselization of a strictly henselian local scheme at a geometric point
  over the closed point is an isomorphism.
-/

@[expose] public noncomputable section

namespace Stacks
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.IsLocalRing

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- For a strictly henselian local ring `R` and a geometric point `σ` of `Spec R` lying over the
closed point, the structure morphism of the strict henselization of `Spec R` at `σ` is an
isomorphism. -/
@[ega "IV 18.8.8"]
theorem isIso_strictHenselizationToBase_of_strictlyHenselian (B : BigEtaleSite.{u})
    (R : Type u) [CommRing R] [StrictlyHenselianLocalRing R] (hS : B.Contains (AlgebraicGeometry.Spec (.of R)))
    (σ : GeometricPoint (AlgebraicGeometry.Spec (.of R))) (hσ : σ.LiesOver (closedPoint R)) :
    IsIso (strictHenselizationToBase B (AlgebraicGeometry.Spec (.of R)) hS σ) := by
  obtain ⟨hI⟩ := Stacks.StrictlyHenselian.nonempty_isInitial_finalNeighborhood B R hS σ hσ
  have hleg := (strictHenselizationConeIsLimit B (AlgebraicGeometry.Spec (.of R)) hS σ).isIso_π_app_of_isInitial
    _ hI
  rw [← strictHenselizationCone_π_comp_hom_eq B (AlgebraicGeometry.Spec (.of R)) hS σ
    (Stacks.StrictlyHenselian.finalNeighborhood B R hS σ)]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hleg (inferInstanceAs (IsIso (𝟙 (AlgebraicGeometry.Spec (.of R)))))

end AlgebraicGeometry
end Stacks
