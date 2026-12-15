module

public import StacksFrontier.AlgebraicGeometry.Spaces.FormallySmooth.ChartLifts
public import StacksFrontier.AlgebraicGeometry.Spaces.PrimeResidueFieldSite
public import StacksFrontier.RingTheory.Smooth.LiftDifferenceBaseChange

/-!
# Glueing infinitesimal lifts along an étale cover

Let `A' → A` be a surjection with square-zero kernel `I`, let `ξ` be a section of `X` over `Spec A`
lying over `Spec A'`, and suppose that `ξ` is presented on an étale, faithfully flat cover
`Spec (A ⊗_{A'} B') → Spec A` by a smooth chart `φ` over `Spec C` with unique infinitesimal lifts:
`ξ` restricted to `Spec (A ⊗_{A'} B')` is the pull-back of `φ` along a map
`ζ : C → A ⊗_{A'} B'`. This file proves that `ξ` then extends to a section over `Spec A'`
(`AlgebraicGeometry.Space.RelSec.exists_lift_of_chart`).

This is step (II) of the proof of Stacks 04AM in the case of an affine test object. Over the cover
the section lifts, through the chart, because `C` is smooth. Two lifts of the pull-backs of `ξ`
to `Spec (B' ⊗_{A'} B')` differ by an element of the module of differences of lifts, and the
difference of the two pull-backs of one lift over `Spec B'` is a Čech `1`-cocycle; it is a
coboundary because that module commutes with the flat base change `- ⊗_{A'} B'`
(`Stacks.SquareZeroLift.diffBaseChange_bijective`) and `B'` is faithfully flat. Correcting the lift
by the coboundary makes the two pull-backs agree, and the lift descends along the étale cover.

The module of differences on `B' ⊗_{A'} B'` is computed in the chart of the first factor, and the
pull-back along the second factor is compared with it through the linear part of the chart
transition, `AlgebraicGeometry.Space.transitionDiff`.

## Main results

* `AlgebraicGeometry.Space.RelSec.exists_lift_of_chart`.

## References

* [Stacks Project, Tag 04AM](https://stacks.math.columbia.edu/tag/04AM)
* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Stacks.SquareZeroLift Stacks.LocalThickening TensorProduct

universe u

namespace AlgebraicGeometry.Space

/-- A tensor product of two algebras in the site is in the site. -/
instance _root_.Stacks.AlgebraicGeometry.Space.inSite_tensorProduct {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {K R R' : Type u} [CommRing K] [CommRing R]
    [CommRing R'] [Algebra K R] [Algebra K R'] [hR : Stacks.AlgebraicGeometry.Space.InSite B R] [hR' : Stacks.AlgebraicGeometry.Space.InSite B R'] :
    Stacks.AlgebraicGeometry.Space.InSite B (R ⊗[K] R') :=
  ⟨Stacks.AlgebraicGeometry.BigFppfSite.contains_spec_tensorProduct B hR.out hR'.out⟩

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {A' : Type u} [CommRing A'] {s₀ : Spec (.of A') ⟶ S} {hA' : B.Contains (Spec (.of A'))}
  {X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : X ⟶ yoneda.obj (Stacks.AlgebraicGeometry.Space.specOver B S hS s₀ A' hA')}
  {A : Type u} [CommRing A] [Algebra A' A] [Stacks.AlgebraicGeometry.Space.InSite B A]
  {C : Type u} [CommRing C] [Algebra A' C] [Stacks.AlgebraicGeometry.Space.InSite B C]

/-! ### Charts and lifts of a section over `Spec A` -/

section Lifts

variable (φ : Stacks.AlgebraicGeometry.Space.RelSec p C) (ξ : Stacks.AlgebraicGeometry.Space.RelSec p A)

/-- `ζ` presents `ξ` over `Spec (A ⊗_{A'} E)` through the chart `φ`. -/
def _root_.Stacks.AlgebraicGeometry.Space.IsChartOf {E : Type u} [CommRing E] [Algebra A' E] [Stacks.AlgebraicGeometry.Space.InSite B E]
    (ζ : C →ₐ[A'] A ⊗[A'] E) : Prop :=
  Stacks.AlgebraicGeometry.Space.RelSec.map ζ φ = Stacks.AlgebraicGeometry.Space.RelSec.map (Algebra.TensorProduct.includeLeft : A →ₐ[A'] A ⊗[A'] E) ξ

/-- `z` is a lift of `ξ` to `Spec E`: its restriction to `Spec (A ⊗_{A'} E)` is that of `ξ`. -/
def _root_.Stacks.AlgebraicGeometry.Space.IsLiftOf {E : Type u} [CommRing E] [Algebra A' E] [Stacks.AlgebraicGeometry.Space.InSite B E] (z : Stacks.AlgebraicGeometry.Space.RelSec p E) : Prop :=
  Stacks.AlgebraicGeometry.Space.RelSec.map (redπ A' A E) z =
    Stacks.AlgebraicGeometry.Space.RelSec.map (Algebra.TensorProduct.includeLeft : A →ₐ[A'] A ⊗[A'] E) ξ

variable {φ ξ}
variable {E E₂ : Type u} [CommRing E] [CommRing E₂] [Algebra A' E] [Algebra A' E₂] [Stacks.AlgebraicGeometry.Space.InSite B E]
  [Stacks.AlgebraicGeometry.Space.InSite B E₂]

/-- `redMap A ρ` commutes with the inclusions of `A`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.redMap_comp_includeLeft (ρ : E →ₐ[A'] E₂) :
    (redMap A ρ).comp (Algebra.TensorProduct.includeLeft : A →ₐ[A'] A ⊗[A'] E) =
      Algebra.TensorProduct.includeLeft :=
  AlgHom.ext fun a => by simp

/-- A presentation of `ξ` through `φ` pushes forward along `ρ : E → E₂`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsChartOf.map {ζ : C →ₐ[A'] A ⊗[A'] E} (hζ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ) (ρ : E →ₐ[A'] E₂) :
    Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ((redMap A ρ).comp ζ) := by
  unfold Stacks.AlgebraicGeometry.Space.IsChartOf at hζ ⊢
  rw [← Stacks.AlgebraicGeometry.Space.RelSec.map_map, hζ, Stacks.AlgebraicGeometry.Space.RelSec.map_map, Stacks.AlgebraicGeometry.Space.redMap_comp_includeLeft]

/-- A lift of `ξ` to `Spec E` pulls back to a lift of `ξ` to `Spec E₂` along `ρ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsLiftOf.map {z : Stacks.AlgebraicGeometry.Space.RelSec p E} (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z) (ρ : E →ₐ[A'] E₂) :
    Stacks.AlgebraicGeometry.Space.IsLiftOf ξ (Stacks.AlgebraicGeometry.Space.RelSec.map ρ z) := by
  unfold Stacks.AlgebraicGeometry.Space.IsLiftOf at hz ⊢
  rw [Stacks.AlgebraicGeometry.Space.RelSec.map_map, ← redMap_comp_redπ, ← Stacks.AlgebraicGeometry.Space.RelSec.map_map, hz, Stacks.AlgebraicGeometry.Space.RelSec.map_map,
    Stacks.AlgebraicGeometry.Space.redMap_comp_includeLeft]

/-- The pull-back of `φ` along a lift `q` of a presentation `ζ` of `ξ` is a lift of `ξ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isLiftOf_map {ζ : C →ₐ[A'] A ⊗[A'] E} (hζ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ) {q : C →ₐ[A'] E}
    (hq : (redπ A' A E).comp q = ζ) : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ (Stacks.AlgebraicGeometry.Space.RelSec.map q φ) := by
  unfold Stacks.AlgebraicGeometry.Space.IsLiftOf
  rw [Stacks.AlgebraicGeometry.Space.RelSec.map_map, hq]
  exact hζ

/-- Two presentations of `ξ` through `φ` pull `φ` back to the same section. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.IsChartOf.compat {ζ ζ' : C →ₐ[A'] A ⊗[A'] E} (hζ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ)
    (hζ' : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ') : Stacks.AlgebraicGeometry.Space.RelSec.map ζ φ = Stacks.AlgebraicGeometry.Space.RelSec.map ζ' φ :=
  hζ.trans hζ'.symm

variable (hA : Function.Surjective (algebraMap A' A)) (hI : RingHom.ker (algebraMap A' A) ^ 2 = ⊥)
  (hφ : Stacks.AlgebraicGeometry.Space.ChartUniqueLifts φ)

/-- **The lift of a chart presenting a lift of `ξ`.** -/
def _root_.Stacks.AlgebraicGeometry.Space.qL {ζ : C →ₐ[A'] A ⊗[A'] E} (hζ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ) {z : Stacks.AlgebraicGeometry.Space.RelSec p E} (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z) :
    C →ₐ[A'] E :=
  Stacks.AlgebraicGeometry.Space.relChartLift hφ (redπ_surjective hA E) (isSqZero_redπ hA hI E) ζ z (hz.trans hζ.symm)

/-- `qL` lifts the presentation `ζ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.comp_qL {ζ : C →ₐ[A'] A ⊗[A'] E} (hζ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ) {z : Stacks.AlgebraicGeometry.Space.RelSec p E}
    (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z) : (redπ A' A E).comp (Stacks.AlgebraicGeometry.Space.qL hA hI hφ hζ hz) = ζ :=
  Stacks.AlgebraicGeometry.Space.comp_chartLift _ _ _ _ _ _

/-- The pull-back of `φ` along `qL` is the lift `z`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.map_qL {ζ : C →ₐ[A'] A ⊗[A'] E} (hζ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ) {z : Stacks.AlgebraicGeometry.Space.RelSec p E}
    (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z) : Stacks.AlgebraicGeometry.Space.RelSec.map (Stacks.AlgebraicGeometry.Space.qL hA hI hφ hζ hz) φ = z :=
  Stacks.AlgebraicGeometry.Space.map_chartLift _ _ _ _ _ _

/-- `qL` depends only on the presentation and the lift, not on the proofs. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.qL_congr {ζ₁ ζ₂ : C →ₐ[A'] A ⊗[A'] E} (hζ₁ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ₁)
    (hζ₂ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ₂) (hζ : ζ₁ = ζ₂) {z₁ z₂ : Stacks.AlgebraicGeometry.Space.RelSec p E} (hz₁ : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z₁)
    (hz₂ : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z₂) (hz : z₁ = z₂) : Stacks.AlgebraicGeometry.Space.qL hA hI hφ hζ₁ hz₁ = Stacks.AlgebraicGeometry.Space.qL hA hI hφ hζ₂ hz₂ := by
  subst hζ hz
  rfl

/-- `qL` of the pull-back of `φ` along a lift `q` of `ζ` is `q`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.qL_map {ζ : C →ₐ[A'] A ⊗[A'] E} (hζ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ) {q : C →ₐ[A'] E}
    (hq : (redπ A' A E).comp q = ζ) : Stacks.AlgebraicGeometry.Space.qL hA hI hφ hζ (Stacks.AlgebraicGeometry.Space.isLiftOf_map hζ hq) = q :=
  Stacks.AlgebraicGeometry.Space.chartLift_map _ _ _ hq

/-- `qL` is natural in `E`: it commutes with composition with `ρ : E → E₂`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.qL_naturality {ζ : C →ₐ[A'] A ⊗[A'] E} (hζ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ) {z : Stacks.AlgebraicGeometry.Space.RelSec p E}
    (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z) (ρ : E →ₐ[A'] E₂) :
    Stacks.AlgebraicGeometry.Space.qL hA hI hφ (hζ.map ρ) (hz.map ρ) = ρ.comp (Stacks.AlgebraicGeometry.Space.qL hA hI hφ hζ hz) :=
  Stacks.AlgebraicGeometry.Space.chartLift_algHom_naturality hφ _ _ _ _ ρ (redMap A ρ) (redMap_comp_redπ ρ).symm _ _

/-- The difference of `qL` at two lifts of `ξ` is a difference of lifts of `ζ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.qL_sub_mem {ζ : C →ₐ[A'] A ⊗[A'] E} (hζ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ) {z z' : Stacks.AlgebraicGeometry.Space.RelSec p E}
    (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z) (hz' : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z') :
    (Stacks.AlgebraicGeometry.Space.qL hA hI hφ hζ hz').toLinearMap - (Stacks.AlgebraicGeometry.Space.qL hA hI hφ hζ hz).toLinearMap ∈ diff (redπ A' A E) ζ :=
  sub_mem_diff (isSqZero_redπ hA hI E) (Stacks.AlgebraicGeometry.Space.comp_qL hA hI hφ hζ hz) (Stacks.AlgebraicGeometry.Space.comp_qL hA hI hφ hζ hz')

/-- The linear part of the transition between two presentations maps the difference of `qL` at
two lifts in the first presentation to their difference in the second. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.transitionDiff_qL [Algebra.FormallySmooth A' C] {ζ ζ' : C →ₐ[A'] A ⊗[A'] E}
    (hζ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ) (hζ' : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ') {z z' : Stacks.AlgebraicGeometry.Space.RelSec p E} (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z)
    (hz' : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z') :
    (Stacks.AlgebraicGeometry.Space.transitionDiff hφ (redπ_surjective hA E) (isSqZero_redπ hA hI E) (hζ.compat hζ')
      ⟨_, Stacks.AlgebraicGeometry.Space.qL_sub_mem hA hI hφ hζ hz hz'⟩).val =
      (Stacks.AlgebraicGeometry.Space.qL hA hI hφ hζ' hz').toLinearMap - (Stacks.AlgebraicGeometry.Space.qL hA hI hφ hζ' hz).toLinearMap :=
  Stacks.AlgebraicGeometry.Space.transitionDiff_chartLift_sub hφ _ _ _ _ _

/-- Two lifts of `ξ` with the same `qL` are equal. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.qL_injective {ζ : C →ₐ[A'] A ⊗[A'] E} (hζ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ) {z z' : Stacks.AlgebraicGeometry.Space.RelSec p E}
    (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z) (hz' : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z') (h : Stacks.AlgebraicGeometry.Space.qL hA hI hφ hζ hz = Stacks.AlgebraicGeometry.Space.qL hA hI hφ hζ hz') :
    z = z' := by
  rw [← Stacks.AlgebraicGeometry.Space.map_qL hA hI hφ hζ hz, ← Stacks.AlgebraicGeometry.Space.map_qL hA hI hφ hζ hz', h]

end Lifts

/-! ### The Čech argument -/

section Cech

variable {B' : Type u} [CommRing B'] [Algebra A' B'] [Stacks.AlgebraicGeometry.Space.InSite B B']

/-- The first inclusion `B' → B' ⊗_{A'} B'`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.inl₂ : B' →ₐ[A'] B' ⊗[A'] B' := incl A' B' B'

/-- The second inclusion `B' → B' ⊗_{A'} B'`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.inr₂ : B' →ₐ[A'] B' ⊗[A'] B' :=
  (Algebra.TensorProduct.includeRight : B' →ₐ[A'] B' ⊗[A'] B').restrictScalars A'

/-- The inclusion `B' ⊗ B' → (B' ⊗ B') ⊗ B'` of the first two factors. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.inl₃ : B' ⊗[A'] B' →ₐ[A'] (B' ⊗[A'] B') ⊗[A'] B' := incl A' (B' ⊗[A'] B') B'

/-- The map `B' ⊗ B' → (B' ⊗ B') ⊗ B'` onto the first and third factors. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.face₁₃ : B' ⊗[A'] B' →ₐ[A'] (B' ⊗[A'] B') ⊗[A'] B' :=
  Algebra.TensorProduct.map (Stacks.AlgebraicGeometry.Space.inl₂ (B' := B')) (AlgHom.id A' B')

/-- The map `B' ⊗ B' → (B' ⊗ B') ⊗ B'` onto the second and third factors. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.face₂₃ : B' ⊗[A'] B' →ₐ[A'] (B' ⊗[A'] B') ⊗[A'] B' :=
  Algebra.TensorProduct.map (Stacks.AlgebraicGeometry.Space.inr₂ (B' := B')) (AlgHom.id A' B')

/-- `face₁₃ ∘ inl₂ = inl₃ ∘ inl₂`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.face₁₃_comp_inl₂ :
    (Stacks.AlgebraicGeometry.Space.face₁₃ (A' := A') (B' := B')).comp Stacks.AlgebraicGeometry.Space.inl₂ = (Stacks.AlgebraicGeometry.Space.inl₃ (A' := A') (B' := B')).comp Stacks.AlgebraicGeometry.Space.inl₂ :=
  AlgHom.ext fun b => by simp

/-- `face₂₃ ∘ inl₂ = inl₃ ∘ inr₂`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.face₂₃_comp_inl₂ :
    (Stacks.AlgebraicGeometry.Space.face₂₃ (A' := A') (B' := B')).comp Stacks.AlgebraicGeometry.Space.inl₂ = (Stacks.AlgebraicGeometry.Space.inl₃ (A' := A') (B' := B')).comp Stacks.AlgebraicGeometry.Space.inr₂ :=
  AlgHom.ext fun b => by simp

/-- `face₁₃ ∘ inr₂` is the inclusion of the third factor. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.face₁₃_comp_inr₂ : (Stacks.AlgebraicGeometry.Space.face₁₃ (A' := A') (B' := B')).comp Stacks.AlgebraicGeometry.Space.inr₂ =
    (Algebra.TensorProduct.includeRight : B' →ₐ[A'] (B' ⊗[A'] B') ⊗[A'] B') :=
  AlgHom.ext fun b => by simp [Algebra.TensorProduct.one_def]

/-- `face₂₃ ∘ inr₂` is the inclusion of the third factor. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.face₂₃_comp_inr₂ : (Stacks.AlgebraicGeometry.Space.face₂₃ (A' := A') (B' := B')).comp Stacks.AlgebraicGeometry.Space.inr₂ =
    (Algebra.TensorProduct.includeRight : B' →ₐ[A'] (B' ⊗[A'] B') ⊗[A'] B') :=
  AlgHom.ext fun b => by simp [Algebra.TensorProduct.one_def]

variable {φ : Stacks.AlgebraicGeometry.Space.RelSec p C} {ξ : Stacks.AlgebraicGeometry.Space.RelSec p A}
  (hA : Function.Surjective (algebraMap A' A)) (hI : RingHom.ker (algebraMap A' A) ^ 2 = ⊥)
  (hφ : Stacks.AlgebraicGeometry.Space.ChartUniqueLifts φ) [Algebra.FormallySmooth A' C]

omit [Algebra.FormallySmooth A' C] in
/-- `redMap` is compatible with composition, after composing with `ζ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.redMap_comp_comp {E₁ E₂ E₃ : Type u} [CommRing E₁] [CommRing E₂] [CommRing E₃]
    [Algebra A' E₁] [Algebra A' E₂] [Algebra A' E₃] (τ : E₁ →ₐ[A'] E₂) (ρ : E₂ →ₐ[A'] E₃)
    (ζ : C →ₐ[A'] A ⊗[A'] E₁) :
    (redMap A ρ).comp ((redMap A τ).comp ζ) = (redMap A (ρ.comp τ)).comp ζ := by
  rw [← AlgHom.comp_assoc, redMap_comp]

variable {ζ : C →ₐ[A'] A ⊗[A'] B'} (hζ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ ζ)

/-- **The coboundary operator** `D ↦ D₁ - D₂` on the differences over `B'`, computed in the chart
of the first factor of `B' ⊗_{A'} B'`. -/
def _root_.Stacks.AlgebraicGeometry.Space.cechD₁ : diff (redπ A' A B') ζ →ₗ[A'] diff (redπ A' A (B' ⊗[A'] B'))
    ((redMap A (Stacks.AlgebraicGeometry.Space.inl₂ (B' := B'))).comp ζ) :=
  Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA B') (isSqZero_redπ hA hI B') (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.inl₂
      (redMap A Stacks.AlgebraicGeometry.Space.inl₂) (redMap_comp_redπ _).symm ζ -
    (Stacks.AlgebraicGeometry.Space.transitionDiff hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
      ((hζ.map Stacks.AlgebraicGeometry.Space.inr₂).compat (hζ.map Stacks.AlgebraicGeometry.Space.inl₂))).restrictScalars A' ∘ₗ
      Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA B') (isSqZero_redπ hA hI B') (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.inr₂
        (redMap A Stacks.AlgebraicGeometry.Space.inr₂) (redMap_comp_redπ _).symm ζ

omit [Algebra.FormallySmooth A' C] in
/-- Pushing the first-factor presentation forward along `face₁₃` or along `inl₃` gives the same
presentation over `(B' ⊗ B') ⊗ B'`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chart_face₁₃ :
    (redMap A (Stacks.AlgebraicGeometry.Space.face₁₃ (A' := A') (B' := B'))).comp ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ) =
      (redMap A Stacks.AlgebraicGeometry.Space.inl₃).comp ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ) := by
  rw [Stacks.AlgebraicGeometry.Space.redMap_comp_comp, Stacks.AlgebraicGeometry.Space.redMap_comp_comp, Stacks.AlgebraicGeometry.Space.face₁₃_comp_inl₂]

omit [Algebra.FormallySmooth A' C] in
/-- Pushing the first-factor presentation forward along `face₂₃` gives the push-forward along
`inl₃` of the second-factor presentation. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chart_face₂₃ :
    (redMap A (Stacks.AlgebraicGeometry.Space.face₂₃ (A' := A') (B' := B'))).comp ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ) =
      (redMap A Stacks.AlgebraicGeometry.Space.inl₃).comp ((redMap A Stacks.AlgebraicGeometry.Space.inr₂).comp ζ) := by
  rw [Stacks.AlgebraicGeometry.Space.redMap_comp_comp, Stacks.AlgebraicGeometry.Space.redMap_comp_comp, Stacks.AlgebraicGeometry.Space.face₂₃_comp_inl₂]

/-- **The coboundary operator** in the next degree, on the differences over `B' ⊗_{A'} B'`
computed in the chart of the first factor, with values in those over `(B' ⊗ B') ⊗ B'` computed in
the chart of the first factor: `c ↦ c₁₂ + c₂₃ - c₁₃`. -/
def _root_.Stacks.AlgebraicGeometry.Space.cechD₂ : diff (redπ A' A (B' ⊗[A'] B')) ((redMap A (Stacks.AlgebraicGeometry.Space.inl₂ (B' := B'))).comp ζ) →ₗ[A']
    diff (redπ A' A ((B' ⊗[A'] B') ⊗[A'] B'))
      ((redMap A (Stacks.AlgebraicGeometry.Space.inl₃ (B' := B'))).comp ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ)) :=
  Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA _) (isSqZero_redπ hA hI _) (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.inl₃
      (redMap A Stacks.AlgebraicGeometry.Space.inl₃) (redMap_comp_redπ _).symm ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ) +
    (Stacks.AlgebraicGeometry.Space.transitionDiff hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
      (((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.face₂₃).compat ((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.inl₃))).restrictScalars A' ∘ₗ
      Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA _) (isSqZero_redπ hA hI _) (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.face₂₃
        (redMap A Stacks.AlgebraicGeometry.Space.face₂₃) (redMap_comp_redπ _).symm ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ) -
    (Stacks.AlgebraicGeometry.Space.transitionDiff hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
      (((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.face₁₃).compat ((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.inl₃))).restrictScalars A' ∘ₗ
      Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA _) (isSqZero_redπ hA hI _) (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.face₁₃
        (redMap A Stacks.AlgebraicGeometry.Space.face₁₃) (redMap_comp_redπ _).symm ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ)

/-! #### The cocycle of a lift -/

/-- **The difference of the two pull-backs of a lift over `B'`**, in the chart of the first
factor of `B' ⊗_{A'} B'`. -/
def _root_.Stacks.AlgebraicGeometry.Space.cocycle {z : Stacks.AlgebraicGeometry.Space.RelSec p B'} (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z) :
    diff (redπ A' A (B' ⊗[A'] B')) ((redMap A (Stacks.AlgebraicGeometry.Space.inl₂ (B' := B'))).comp ζ) :=
  ⟨_, Stacks.AlgebraicGeometry.Space.qL_sub_mem hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inl₂) (hz.map Stacks.AlgebraicGeometry.Space.inl₂) (hz.map Stacks.AlgebraicGeometry.Space.inr₂)⟩

omit [Algebra.FormallySmooth A' C] in
/-- The underlying map of `cocycle` is the difference of the chart lifts of the two pull-backs. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.cocycle_val {z : Stacks.AlgebraicGeometry.Space.RelSec p B'} (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z) :
    (Stacks.AlgebraicGeometry.Space.cocycle hA hI hφ hζ hz).val = (Stacks.AlgebraicGeometry.Space.qL hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inl₂) (hz.map Stacks.AlgebraicGeometry.Space.inr₂)).toLinearMap -
      (Stacks.AlgebraicGeometry.Space.qL hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inl₂) (hz.map Stacks.AlgebraicGeometry.Space.inl₂)).toLinearMap :=
  rfl

omit [Algebra.FormallySmooth A' C] in
/-- **A lift over `B'` whose cocycle vanishes has equal pull-backs to `B' ⊗_{A'} B'`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.map_inl₂_eq_map_inr₂ {z : Stacks.AlgebraicGeometry.Space.RelSec p B'} (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z)
    (h : Stacks.AlgebraicGeometry.Space.cocycle hA hI hφ hζ hz = 0) :
    Stacks.AlgebraicGeometry.Space.RelSec.map Stacks.AlgebraicGeometry.Space.inl₂ z = (Stacks.AlgebraicGeometry.Space.RelSec.map Stacks.AlgebraicGeometry.Space.inr₂ z : Stacks.AlgebraicGeometry.Space.RelSec p (B' ⊗[A'] B')) := by
  refine Stacks.AlgebraicGeometry.Space.qL_injective hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inl₂) (hz.map Stacks.AlgebraicGeometry.Space.inl₂) (hz.map Stacks.AlgebraicGeometry.Space.inr₂) ?_
  have h' := congrArg Subtype.val h
  rw [Stacks.AlgebraicGeometry.Space.cocycle_val] at h'
  exact (AlgHom.toLinearMap_injective (sub_eq_zero.1 h')).symm

omit [Algebra.FormallySmooth A' C] in
/-- `qL` of a pull-back along `ρ` is `ρ` composed with `qL`, for presentations and lifts given up
to equality. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.qL_map_eq {E E₂ : Type u} [CommRing E] [CommRing E₂] [Algebra A' E] [Algebra A' E₂]
    [Stacks.AlgebraicGeometry.Space.InSite B E] [Stacks.AlgebraicGeometry.Space.InSite B E₂] {χ : C →ₐ[A'] A ⊗[A'] E} (hχ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ χ)
    {w : Stacks.AlgebraicGeometry.Space.RelSec p E} (hw : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ w) {ρ ρ' : E →ₐ[A'] E₂}
    {χ' : C →ₐ[A'] A ⊗[A'] E₂} (hχ' : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ χ') (hχχ : (redMap A ρ).comp χ = χ')
    (hρ : ρ = ρ') {w' : Stacks.AlgebraicGeometry.Space.RelSec p E₂} (hw' : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ w') (hww : Stacks.AlgebraicGeometry.Space.RelSec.map ρ' w = w') :
    Stacks.AlgebraicGeometry.Space.qL hA hI hφ hχ' hw' = ρ.comp (Stacks.AlgebraicGeometry.Space.qL hA hI hφ hχ hw) := by
  subst hρ hχχ hww
  exact Stacks.AlgebraicGeometry.Space.qL_naturality hA hI hφ hχ hw ρ

/-- Pushing the cocycle forward along `f : B' ⊗ B' → T` gives the difference of the chart lifts of
the pull-backs of `z` along the two restrictions `j`, `j'` of `f`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.diffMap_cocycle {T : Type u} [CommRing T] [Algebra A' T] [Stacks.AlgebraicGeometry.Space.InSite B T]
    {z : Stacks.AlgebraicGeometry.Space.RelSec p B'} (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z) (f : B' ⊗[A'] B' →ₐ[A'] T) {j j' : B' →ₐ[A'] T}
    (hj : f.comp Stacks.AlgebraicGeometry.Space.inl₂ = j) (hj' : f.comp Stacks.AlgebraicGeometry.Space.inr₂ = j') :
    Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA _) (isSqZero_redπ hA hI _) (isSqZero_redπ hA hI _) f
      (redMap A f) (redMap_comp_redπ _).symm ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ) (Stacks.AlgebraicGeometry.Space.cocycle hA hI hφ hζ hz) =
      ⟨_, Stacks.AlgebraicGeometry.Space.qL_sub_mem hA hI hφ ((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map f) (hz.map j) (hz.map j')⟩ := by
  refine Subtype.ext (LinearMap.ext fun c => ?_)
  simp only [Stacks.AlgebraicGeometry.Space.diffMap_apply, Stacks.AlgebraicGeometry.Space.cocycle_val, LinearMap.sub_apply, AlgHom.toLinearMap_apply, map_sub]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ← Stacks.AlgebraicGeometry.Space.qL_naturality hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inl₂) (hz.map Stacks.AlgebraicGeometry.Space.inr₂) f,
    ← Stacks.AlgebraicGeometry.Space.qL_naturality hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inl₂) (hz.map Stacks.AlgebraicGeometry.Space.inl₂) f,
    Stacks.AlgebraicGeometry.Space.qL_congr hA hI hφ _ ((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map f) rfl _ (hz.map j')
      ((Stacks.AlgebraicGeometry.Space.RelSec.map_map _ _ _).trans (Stacks.AlgebraicGeometry.Space.RelSec.map_congr hj' _)),
    Stacks.AlgebraicGeometry.Space.qL_congr hA hI hφ _ ((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map f) rfl _ (hz.map j)
      ((Stacks.AlgebraicGeometry.Space.RelSec.map_map _ _ _).trans (Stacks.AlgebraicGeometry.Space.RelSec.map_congr hj _))]

/-- The linear part of the transition to the chart `inl₃` maps the pushed-forward cocycle to the
difference of the chart lifts of the pull-backs of `z` along `j`, `j'`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.transitionDiff_diffMap_cocycle {z : Stacks.AlgebraicGeometry.Space.RelSec p B'} (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z)
    (f : B' ⊗[A'] B' →ₐ[A'] (B' ⊗[A'] B') ⊗[A'] B') {j j' : B' →ₐ[A'] (B' ⊗[A'] B') ⊗[A'] B'}
    (hj : f.comp Stacks.AlgebraicGeometry.Space.inl₂ = j) (hj' : f.comp Stacks.AlgebraicGeometry.Space.inr₂ = j') :
    (Stacks.AlgebraicGeometry.Space.transitionDiff hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
      (((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map f).compat ((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.inl₃))
      (Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA _) (isSqZero_redπ hA hI _) (isSqZero_redπ hA hI _) f
        (redMap A f) (redMap_comp_redπ _).symm ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ)
        (Stacks.AlgebraicGeometry.Space.cocycle hA hI hφ hζ hz))).val =
      (Stacks.AlgebraicGeometry.Space.qL hA hI hφ ((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.inl₃) (hz.map j')).toLinearMap -
        (Stacks.AlgebraicGeometry.Space.qL hA hI hφ ((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.inl₃) (hz.map j)).toLinearMap := by
  rw [Stacks.AlgebraicGeometry.Space.diffMap_cocycle hA hI hφ hζ hz f hj hj', Stacks.AlgebraicGeometry.Space.transitionDiff_qL]

/-- **The cocycle condition.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.cechD₂_cocycle {z : Stacks.AlgebraicGeometry.Space.RelSec p B'} (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z) :
    Stacks.AlgebraicGeometry.Space.cechD₂ hA hI hφ hζ (Stacks.AlgebraicGeometry.Space.cocycle hA hI hφ hζ hz) = 0 := by
  have hχ := (hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map (Stacks.AlgebraicGeometry.Space.inl₃ (B' := B'))
  set j₁ : B' →ₐ[A'] (B' ⊗[A'] B') ⊗[A'] B' := Stacks.AlgebraicGeometry.Space.inl₃.comp Stacks.AlgebraicGeometry.Space.inl₂
  set j₂ : B' →ₐ[A'] (B' ⊗[A'] B') ⊗[A'] B' := Stacks.AlgebraicGeometry.Space.inl₃.comp Stacks.AlgebraicGeometry.Space.inr₂
  set j₃ : B' →ₐ[A'] (B' ⊗[A'] B') ⊗[A'] B' :=
    (Algebra.TensorProduct.includeRight : B' →ₐ[A'] (B' ⊗[A'] B') ⊗[A'] B')
  set Q : (B' →ₐ[A'] (B' ⊗[A'] B') ⊗[A'] B') → (C →ₐ[A'] (B' ⊗[A'] B') ⊗[A'] B') :=
    fun ρ => Stacks.AlgebraicGeometry.Space.qL hA hI hφ hχ (hz.map ρ)
  have t₁ := congrArg Subtype.val (Stacks.AlgebraicGeometry.Space.diffMap_cocycle hA hI hφ hζ hz (Stacks.AlgebraicGeometry.Space.inl₃ (B' := B')) rfl rfl)
  have t₂ := Stacks.AlgebraicGeometry.Space.transitionDiff_diffMap_cocycle hA hI hφ hζ hz Stacks.AlgebraicGeometry.Space.face₂₃ Stacks.AlgebraicGeometry.Space.face₂₃_comp_inl₂
    Stacks.AlgebraicGeometry.Space.face₂₃_comp_inr₂
  have t₃ := Stacks.AlgebraicGeometry.Space.transitionDiff_diffMap_cocycle hA hI hφ hζ hz Stacks.AlgebraicGeometry.Space.face₁₃ Stacks.AlgebraicGeometry.Space.face₁₃_comp_inl₂
    Stacks.AlgebraicGeometry.Space.face₁₃_comp_inr₂
  refine Subtype.ext (LinearMap.ext fun c => ?_)
  have e₁ := LinearMap.congr_fun t₁ c
  have e₂ := LinearMap.congr_fun t₂ c
  have e₃ := LinearMap.congr_fun t₃ c
  simp only [LinearMap.sub_apply, AlgHom.toLinearMap_apply] at e₁ e₂ e₃
  simp only [Stacks.AlgebraicGeometry.Space.cechD₂, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, Submodule.coe_sub, Submodule.coe_add, LinearMap.sub_apply,
    LinearMap.add_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply]
  rw [e₁, e₂, e₃]
  ring

/-! #### Correcting a lift -/

omit [Algebra.FormallySmooth A' C] in
/-- The chart lift of a section presented in another chart is the transition. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.qL_eq_transition {E : Type u} [CommRing E] [Algebra A' E] [Stacks.AlgebraicGeometry.Space.InSite B E]
    {χ χ' : C →ₐ[A'] A ⊗[A'] E} (hχ : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ χ) (hχ' : Stacks.AlgebraicGeometry.Space.IsChartOf φ ξ χ')
    {w : Stacks.AlgebraicGeometry.Space.RelSec p E} (hw : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ w) :
    Stacks.AlgebraicGeometry.Space.qL hA hI hφ hχ' hw = Stacks.AlgebraicGeometry.Space.transition hφ (redπ_surjective hA E) (isSqZero_redπ hA hI E)
      (hχ.compat hχ') (Stacks.AlgebraicGeometry.Space.comp_qL hA hI hφ hχ hw) :=
  Stacks.AlgebraicGeometry.Space.eq_transition hφ _ _ _ _ (Stacks.AlgebraicGeometry.Space.comp_qL hA hI hφ hχ' hw)
    ((Stacks.AlgebraicGeometry.Space.map_qL hA hI hφ hχ' hw).trans (Stacks.AlgebraicGeometry.Space.map_qL hA hI hφ hχ hw).symm)

variable {z : Stacks.AlgebraicGeometry.Space.RelSec p B'} (hz : Stacks.AlgebraicGeometry.Space.IsLiftOf ξ z)

/-- A lift over `B'` corrected by a difference `e`. -/
def _root_.Stacks.AlgebraicGeometry.Space.correct (e : diff (redπ A' A B') ζ) : Stacks.AlgebraicGeometry.Space.RelSec p B' :=
  Stacks.AlgebraicGeometry.Space.RelSec.map (addDiff (isSqZero_redπ hA hI B') (Stacks.AlgebraicGeometry.Space.comp_qL hA hI hφ hζ hz) e.property) φ

omit [Algebra.FormallySmooth A' C] in
/-- A corrected lift is a lift of `ξ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isLiftOf_correct (e : diff (redπ A' A B') ζ) :
    Stacks.AlgebraicGeometry.Space.IsLiftOf ξ (Stacks.AlgebraicGeometry.Space.correct hA hI hφ hζ hz e) :=
  Stacks.AlgebraicGeometry.Space.isLiftOf_map hζ (comp_addDiff _ _ _)

/-- **Correcting a lift by `e` changes its cocycle by the coboundary of `e`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.cocycle_correct (e : diff (redπ A' A B') ζ) :
    Stacks.AlgebraicGeometry.Space.cocycle hA hI hφ hζ (Stacks.AlgebraicGeometry.Space.isLiftOf_correct hA hI hφ hζ hz e) =
      Stacks.AlgebraicGeometry.Space.cocycle hA hI hφ hζ hz - Stacks.AlgebraicGeometry.Space.cechD₁ hA hI hφ hζ e := by
  set q₀ := Stacks.AlgebraicGeometry.Space.qL hA hI hφ hζ hz with hq₀
  set q₁ := addDiff (isSqZero_redπ hA hI B') (Stacks.AlgebraicGeometry.Space.comp_qL hA hI hφ hζ hz) e.property with hq₁
  have hz' := Stacks.AlgebraicGeometry.Space.isLiftOf_correct hA hI hφ hζ hz e
  have hqe : Stacks.AlgebraicGeometry.Space.qL hA hI hφ hζ hz' = q₁ := Stacks.AlgebraicGeometry.Space.qL_map hA hI hφ hζ (comp_addDiff _ _ _)
  have h₁ : Stacks.AlgebraicGeometry.Space.qL hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inl₂) (hz'.map Stacks.AlgebraicGeometry.Space.inl₂) = Stacks.AlgebraicGeometry.Space.inl₂.comp q₁ := by
    rw [Stacks.AlgebraicGeometry.Space.qL_naturality hA hI hφ hζ hz' Stacks.AlgebraicGeometry.Space.inl₂, hqe]
  have h₂ : Stacks.AlgebraicGeometry.Space.qL hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inr₂) (hz'.map Stacks.AlgebraicGeometry.Space.inr₂) = Stacks.AlgebraicGeometry.Space.inr₂.comp q₁ := by
    rw [Stacks.AlgebraicGeometry.Space.qL_naturality hA hI hφ hζ hz' Stacks.AlgebraicGeometry.Space.inr₂, hqe]
  have h₂z : Stacks.AlgebraicGeometry.Space.qL hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inr₂) (hz.map Stacks.AlgebraicGeometry.Space.inr₂) = Stacks.AlgebraicGeometry.Space.inr₂.comp q₀ := Stacks.AlgebraicGeometry.Space.qL_naturality _ _ _ _ _ _
  have h₁z : Stacks.AlgebraicGeometry.Space.qL hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inl₂) (hz.map Stacks.AlgebraicGeometry.Space.inl₂) = Stacks.AlgebraicGeometry.Space.inl₂.comp q₀ := Stacks.AlgebraicGeometry.Space.qL_naturality _ _ _ _ _ _
  have hc₀ : (redπ A' A (B' ⊗[A'] B')).comp (Stacks.AlgebraicGeometry.Space.inr₂.comp q₀) = (redMap A Stacks.AlgebraicGeometry.Space.inr₂).comp ζ := by
    rw [← AlgHom.comp_assoc, ← redMap_comp_redπ, AlgHom.comp_assoc, hq₀, Stacks.AlgebraicGeometry.Space.comp_qL]
  have hinr : Stacks.AlgebraicGeometry.Space.inr₂.comp q₁ = addDiff (isSqZero_redπ hA hI _) hc₀
      (Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA B') (isSqZero_redπ hA hI B') (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.inr₂
        (redMap A Stacks.AlgebraicGeometry.Space.inr₂) (redMap_comp_redπ _).symm ζ e).property := by
    ext c
    simp [q₁, hq₀, tmul_add]
  have k₂ := Stacks.AlgebraicGeometry.Space.qL_eq_transition hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inr₂) (hζ.map Stacks.AlgebraicGeometry.Space.inl₂) (hz'.map Stacks.AlgebraicGeometry.Space.inr₂)
  have k₂z := Stacks.AlgebraicGeometry.Space.qL_eq_transition hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inr₂) (hζ.map Stacks.AlgebraicGeometry.Space.inl₂) (hz.map Stacks.AlgebraicGeometry.Space.inr₂)
  refine Subtype.ext (LinearMap.ext fun c => ?_)
  have key : Stacks.AlgebraicGeometry.Space.qL hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inl₂) (hz'.map Stacks.AlgebraicGeometry.Space.inr₂) c =
      Stacks.AlgebraicGeometry.Space.qL hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inl₂) (hz.map Stacks.AlgebraicGeometry.Space.inr₂) c +
        (Stacks.AlgebraicGeometry.Space.transitionDiff hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
          ((hζ.map Stacks.AlgebraicGeometry.Space.inr₂).compat (hζ.map Stacks.AlgebraicGeometry.Space.inl₂))
          (Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA B') (isSqZero_redπ hA hI B') (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.inr₂
            (redMap A Stacks.AlgebraicGeometry.Space.inr₂) (redMap_comp_redπ _).symm ζ e)).val c := by
    rw [k₂, k₂z]
    have hc := Stacks.AlgebraicGeometry.Space.transition_addDiff hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
      ((hζ.map Stacks.AlgebraicGeometry.Space.inr₂).compat (hζ.map Stacks.AlgebraicGeometry.Space.inl₂))
      hc₀ (Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA B') (isSqZero_redπ hA hI B') (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.inr₂
        (redMap A Stacks.AlgebraicGeometry.Space.inr₂) (redMap_comp_redπ _).symm ζ e).property c
    have ht₁ : Stacks.AlgebraicGeometry.Space.transition hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
        ((hζ.map Stacks.AlgebraicGeometry.Space.inr₂).compat (hζ.map Stacks.AlgebraicGeometry.Space.inl₂)) (Stacks.AlgebraicGeometry.Space.comp_qL hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inr₂) (hz'.map Stacks.AlgebraicGeometry.Space.inr₂)) =
        Stacks.AlgebraicGeometry.Space.transition hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
        ((hζ.map Stacks.AlgebraicGeometry.Space.inr₂).compat (hζ.map Stacks.AlgebraicGeometry.Space.inl₂)) (comp_addDiff (isSqZero_redπ hA hI _) hc₀
          (Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA B') (isSqZero_redπ hA hI B') (isSqZero_redπ hA hI _)
            Stacks.AlgebraicGeometry.Space.inr₂ (redMap A Stacks.AlgebraicGeometry.Space.inr₂) (redMap_comp_redπ _).symm ζ e).property) := by
      congr 1
      rw [h₂, hinr]
    have ht₂ : Stacks.AlgebraicGeometry.Space.transition hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
        ((hζ.map Stacks.AlgebraicGeometry.Space.inr₂).compat (hζ.map Stacks.AlgebraicGeometry.Space.inl₂)) (Stacks.AlgebraicGeometry.Space.comp_qL hA hI hφ (hζ.map Stacks.AlgebraicGeometry.Space.inr₂) (hz.map Stacks.AlgebraicGeometry.Space.inr₂)) =
        Stacks.AlgebraicGeometry.Space.transition hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
        ((hζ.map Stacks.AlgebraicGeometry.Space.inr₂).compat (hζ.map Stacks.AlgebraicGeometry.Space.inl₂)) hc₀ := by
      congr 1
    rw [ht₁, hc, ht₂]
  simp only [Stacks.AlgebraicGeometry.Space.cocycle_val, LinearMap.sub_apply, AlgHom.toLinearMap_apply, Submodule.coe_sub,
    Stacks.AlgebraicGeometry.Space.cechD₁, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Stacks.AlgebraicGeometry.Space.diffMap_apply]
  rw [key, h₁, h₁z]
  simp only [AlgHom.comp_apply, q₁, addDiff_apply, map_add]
  ring

/-! #### The base-changed coboundary and faithful flatness -/

/-- **The coboundary operator of the base-changed cover** `B' ⊗ B' → B'`, on the differences
over `B' ⊗_{A'} B'`: `c ↦ c₁₃ - c₂₃`. -/
def _root_.Stacks.AlgebraicGeometry.Space.cechD₁B : diff (redπ A' A (B' ⊗[A'] B')) ((redMap A (Stacks.AlgebraicGeometry.Space.inl₂ (B' := B'))).comp ζ) →ₗ[A']
    diff (redπ A' A ((B' ⊗[A'] B') ⊗[A'] B'))
      ((redMap A (Stacks.AlgebraicGeometry.Space.inl₃ (B' := B'))).comp ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ)) :=
  (Stacks.AlgebraicGeometry.Space.transitionDiff hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
      (((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.face₁₃).compat ((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.inl₃))).restrictScalars A' ∘ₗ
      Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA _) (isSqZero_redπ hA hI _) (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.face₁₃
        (redMap A Stacks.AlgebraicGeometry.Space.face₁₃) (redMap_comp_redπ _).symm ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ) -
    (Stacks.AlgebraicGeometry.Space.transitionDiff hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
      (((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.face₂₃).compat ((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.inl₃))).restrictScalars A' ∘ₗ
      Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA _) (isSqZero_redπ hA hI _) (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.face₂₃
        (redMap A Stacks.AlgebraicGeometry.Space.face₂₃) (redMap_comp_redπ _).symm ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ)

/-- On a cocycle, the base-changed coboundary is the inclusion of the first two factors. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.cechD₁B_of_cechD₂_eq_zero
    (c : diff (redπ A' A (B' ⊗[A'] B')) ((redMap A (Stacks.AlgebraicGeometry.Space.inl₂ (B' := B'))).comp ζ))
    (h : Stacks.AlgebraicGeometry.Space.cechD₂ hA hI hφ hζ c = 0) :
    Stacks.AlgebraicGeometry.Space.cechD₁B hA hI hφ hζ c = Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA _) (isSqZero_redπ hA hI _)
      (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.inl₃ (redMap A Stacks.AlgebraicGeometry.Space.inl₃) (redMap_comp_redπ _).symm
      ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ) c := by
  have e : Stacks.AlgebraicGeometry.Space.cechD₁B hA hI hφ hζ c = Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA _) (isSqZero_redπ hA hI _)
      (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.inl₃ (redMap A Stacks.AlgebraicGeometry.Space.inl₃) (redMap_comp_redπ _).symm
      ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ) c - Stacks.AlgebraicGeometry.Space.cechD₂ hA hI hφ hζ c := by
    simp only [Stacks.AlgebraicGeometry.Space.cechD₁B, Stacks.AlgebraicGeometry.Space.cechD₂, LinearMap.sub_apply, LinearMap.add_apply]
    abel
  rw [e, h, sub_zero]

/-- `diffBaseChange` sends `c ⊗ 1` to the push-forward of `c` along `inl₃`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.diffBaseChange_tmul_one
    (c : diff (redπ A' A (B' ⊗[A'] B')) ((redMap A (Stacks.AlgebraicGeometry.Space.inl₂ (B' := B'))).comp ζ)) :
    diffBaseChange ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ) hA hI (c ⊗ₜ (1 : B')) =
      Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA _) (isSqZero_redπ hA hI _) (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.inl₃
        (redMap A Stacks.AlgebraicGeometry.Space.inl₃) (redMap_comp_redπ _).symm ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ) c :=
  Subtype.ext (LinearMap.ext fun _ => rfl)

/-- **The coboundary operators commute with the flat base change.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.diffBaseChange_cechD₁ (t : diff (redπ A' A B') ζ ⊗[A'] B') :
    diffBaseChange ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ) hA hI ((Stacks.AlgebraicGeometry.Space.cechD₁ hA hI hφ hζ).rTensor B' t) =
      Stacks.AlgebraicGeometry.Space.cechD₁B hA hI hφ hζ (diffBaseChange ζ hA hI t) := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]
  | tmul D b =>
    rw [LinearMap.rTensor_tmul]
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    rw [diffBaseChange_tmul_apply]
    have e₁ := Stacks.AlgebraicGeometry.Space.transitionDiff_of_eq hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
      (((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.face₁₃).compat ((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.inl₃)) (Stacks.AlgebraicGeometry.Space.chart_face₁₃ (A := A))
      (Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA _) (isSqZero_redπ hA hI _) (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.face₁₃
        (redMap A Stacks.AlgebraicGeometry.Space.face₁₃) (redMap_comp_redπ _).symm ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ)
        (diffBaseChange ζ hA hI (D ⊗ₜ b)))
    set W := Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA B') (isSqZero_redπ hA hI B') (isSqZero_redπ hA hI _)
      Stacks.AlgebraicGeometry.Space.inr₂ (redMap A Stacks.AlgebraicGeometry.Space.inr₂) (redMap_comp_redπ _).symm ζ D with hW
    set Y := Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA _) (isSqZero_redπ hA hI _) (isSqZero_redπ hA hI _)
      Stacks.AlgebraicGeometry.Space.inl₃ (redMap A Stacks.AlgebraicGeometry.Space.inl₃) (redMap_comp_redπ _).symm ((redMap A Stacks.AlgebraicGeometry.Space.inr₂).comp ζ) W with hY
    set b₃ : (B' ⊗[A'] B') ⊗[A'] B' := (1 : B' ⊗[A'] B') ⊗ₜ b with hb₃
    have e₂ := Stacks.AlgebraicGeometry.Space.transitionDiff_congr hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
      (Stacks.AlgebraicGeometry.Space.chart_face₂₃ (A := A))
      (((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.face₂₃).compat ((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.inl₃))
      (((hζ.map Stacks.AlgebraicGeometry.Space.inr₂).map Stacks.AlgebraicGeometry.Space.inl₃).compat ((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.inl₃))
      (Stacks.AlgebraicGeometry.Space.diffMap (redπ_surjective hA _) (isSqZero_redπ hA hI _) (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.face₂₃
        (redMap A Stacks.AlgebraicGeometry.Space.face₂₃) (redMap_comp_redπ _).symm ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ)
        (diffBaseChange ζ hA hI (D ⊗ₜ b))) (b₃ • Y) (LinearMap.ext fun y => by
          change Stacks.AlgebraicGeometry.Space.face₂₃ (D.val y ⊗ₜ b) = b₃ * Stacks.AlgebraicGeometry.Space.inl₃ (Stacks.AlgebraicGeometry.Space.inr₂ (D.val y))
          simp [hb₃])
    have e₃ := Stacks.AlgebraicGeometry.Space.transitionDiff_naturality hφ (redπ_surjective hA _) (isSqZero_redπ hA hI _)
      (redπ_surjective hA _) (isSqZero_redπ hA hI _) Stacks.AlgebraicGeometry.Space.inl₃ (redMap A Stacks.AlgebraicGeometry.Space.inl₃)
      (redMap_comp_redπ _).symm ((hζ.map Stacks.AlgebraicGeometry.Space.inr₂).compat (hζ.map Stacks.AlgebraicGeometry.Space.inl₂))
      (((hζ.map Stacks.AlgebraicGeometry.Space.inr₂).map Stacks.AlgebraicGeometry.Space.inl₃).compat ((hζ.map Stacks.AlgebraicGeometry.Space.inl₂).map Stacks.AlgebraicGeometry.Space.inl₃)) W
    simp only [Stacks.AlgebraicGeometry.Space.cechD₁B, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, Submodule.coe_sub, LinearMap.sub_apply]
    rw [e₁, e₂, map_smul, hY, e₃]
    simp only [SetLike.val_smul, LinearMap.smul_apply, smul_eq_mul, Stacks.AlgebraicGeometry.Space.diffMap_apply,
      diffBaseChange_tmul_apply, Stacks.AlgebraicGeometry.Space.cechD₁, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, Submodule.coe_sub, sub_tmul, hb₃, ← hW]
    simp

variable [Algebra.Smooth A' C] [Module.FaithfullyFlat A' B']

/-- **A cocycle is a coboundary**, because the differences commute with the flat base change
and `B'` is faithfully flat. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_cechD₁_eq
    (c : diff (redπ A' A (B' ⊗[A'] B')) ((redMap A (Stacks.AlgebraicGeometry.Space.inl₂ (B' := B'))).comp ζ))
    (h : Stacks.AlgebraicGeometry.Space.cechD₂ hA hI hφ hζ c = 0) : ∃ e, Stacks.AlgebraicGeometry.Space.cechD₁ hA hI hφ hζ e = c := by
  obtain ⟨t, ht⟩ := (diffBaseChange_bijective ζ hA hI (B' := B')).2 c
  have h₁ : (Stacks.AlgebraicGeometry.Space.cechD₁ hA hI hφ hζ).rTensor B' t = c ⊗ₜ (1 : B') := by
    refine (diffBaseChange_bijective ((redMap A Stacks.AlgebraicGeometry.Space.inl₂).comp ζ) hA hI (B' := B')).1 ?_
    rw [Stacks.AlgebraicGeometry.Space.diffBaseChange_cechD₁, ht, Stacks.AlgebraicGeometry.Space.cechD₁B_of_cechD₂_eq_zero hA hI hφ hζ c h,
      Stacks.AlgebraicGeometry.Space.diffBaseChange_tmul_one]
  let Q := (LinearMap.range (Stacks.AlgebraicGeometry.Space.cechD₁ hA hI hφ hζ)).mkQ
  have h₂ : Q.rTensor B' (c ⊗ₜ (1 : B')) = 0 := by
    rw [← h₁, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have : Q ∘ₗ Stacks.AlgebraicGeometry.Space.cechD₁ hA hI hφ hζ = 0 := by
      ext e
      simp [Q]
    rw [this, LinearMap.rTensor_zero, LinearMap.zero_apply]
  rw [LinearMap.rTensor_tmul] at h₂
  have h₃ : (1 : B') ⊗ₜ[A'] Q c = 0 := by
    rw [← TensorProduct.comm_tmul A' _ B', h₂, LinearEquiv.map_zero]
  rw [Module.FaithfullyFlat.one_tmul_eq_zero_iff, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at h₃
  exact h₃

/-! #### The lift -/

variable [Algebra.Etale A' B']

include hA hI hφ hζ in
/-- **A section over `Spec A` presented by a smooth chart on an étale cover extends over
`Spec A'`.** Let `A' → A` be surjective with square-zero kernel, `ξ` a section of `X` over
`Spec A` lying over `Spec A'`, `B'` an étale, faithfully flat `A'`-algebra and `φ` a section
over the spectrum of a smooth `A'`-algebra `C` with unique infinitesimal lifts, along which `ξ`
pulls back over `Spec (A ⊗_{A'} B')` through `ζ`. Then `ξ` is the restriction of a section over
`Spec A'` lying over `Spec A'`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.RelSec.exists_lift_of_chart (hX : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS X) [hA'' : Stacks.AlgebraicGeometry.Space.InSite B A'] :
    ∃ w : Stacks.AlgebraicGeometry.Space.RelSec p A', Stacks.AlgebraicGeometry.Space.RelSec.map (Algebra.ofId A' A) w = ξ := by
  set g := Stacks.AlgebraicGeometry.Space.someLift (redπ_surjective hA B') (isSqZero_redπ hA hI B') ζ with hg
  have hgz := Stacks.AlgebraicGeometry.Space.comp_someLift (redπ_surjective hA B') (isSqZero_redπ hA hI B') ζ
  have hz := Stacks.AlgebraicGeometry.Space.isLiftOf_map hζ hgz
  obtain ⟨e, he⟩ := Stacks.AlgebraicGeometry.Space.exists_cechD₁_eq hA hI hφ hζ _ (Stacks.AlgebraicGeometry.Space.cechD₂_cocycle hA hI hφ hζ hz)
  set z' := Stacks.AlgebraicGeometry.Space.correct hA hI hφ hζ hz e
  have hz' := Stacks.AlgebraicGeometry.Space.isLiftOf_correct hA hI hφ hζ hz e
  have hcoc : Stacks.AlgebraicGeometry.Space.cocycle hA hI hφ hζ hz' = 0 := by
    rw [Stacks.AlgebraicGeometry.Space.cocycle_correct, he, sub_self]
  have hdesc := Stacks.AlgebraicGeometry.Space.map_inl₂_eq_map_inr₂ hA hI hφ hζ hz' hcoc
  obtain ⟨w, hw, -⟩ := Stacks.AlgebraicGeometry.Space.RelSec.existsUnique_descend (R := A') (R' := B') hX z' hdesc
  refine ⟨w, ?_⟩
  have hdA := Stacks.AlgebraicGeometry.Space.RelSec.existsUnique_descend (R := A) (R' := A ⊗[A'] B') hX
    (Stacks.AlgebraicGeometry.Space.RelSec.map (Algebra.TensorProduct.includeLeft : A →ₐ[A'] A ⊗[A'] B') ξ) (by
      rw [Stacks.AlgebraicGeometry.Space.RelSec.map_map, Stacks.AlgebraicGeometry.Space.RelSec.map_map]
      refine Stacks.AlgebraicGeometry.Space.RelSec.map_congr (AlgHom.ext fun a => ?_) ξ
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        AlgHom.coe_restrictScalars', Algebra.TensorProduct.includeRight_apply]
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', TensorProduct.smul_tmul,
        Algebra.TensorProduct.one_def])
  refine hdA.unique ?_ ?_
  · rw [Stacks.AlgebraicGeometry.Space.RelSec.map_map]
    have h1 : (IsScalarTower.toAlgHom A' A (A ⊗[A'] B')).comp (Algebra.ofId A' A) =
        (redπ A' A B').comp (IsScalarTower.toAlgHom A' A' B') := Stacks.AlgebraicGeometry.Space.algHom_self_ext _ _
    rw [h1, ← Stacks.AlgebraicGeometry.Space.RelSec.map_map, hw]
    exact hz'
  · exact Stacks.AlgebraicGeometry.Space.RelSec.map_congr (AlgHom.ext fun a => rfl) ξ

end Cech

end AlgebraicGeometry.Space

end
