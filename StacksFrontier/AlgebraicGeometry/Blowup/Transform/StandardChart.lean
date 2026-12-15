module

public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.AffineCharts

/-!
# The standard affine charts of a blowup

The blowup of a scheme `X` in a quasi-coherent ideal `I` is covered by the spectra of the
affine blowup algebras `Γ(X, U)[I(U)/a]`, one for each affine open `U` of `X` and each section
`a` of `I(U)`. This file packages those charts and their structure morphisms.

## Main definitions

* `AlgebraicGeometry.blowUpAffineChartRing`: the coordinate ring `Γ(X, U)[I(U)/a]` of a chart.
* `AlgebraicGeometry.blowUpAffineChart`: the chart, as an open immersion into the blowup.
* `AlgebraicGeometry.blowUpAffineChartCover`: the charts, as an open cover of the blowup.

## Main results

* `AlgebraicGeometry.blowUpAffineChart_comp_blowUpToBase`: the structure morphism of a chart to
  the base is `Spec` of the canonical map `Γ(X, U) → Γ(X, U)[I(U)/a]`, followed by the
  inclusion of `U`.
* `AlgebraicGeometry.exists_mem_range_blowUpAffineChart`: the charts cover the blowup.

## Implementation notes

A chart is the composite of the identification of `Spec Γ(X, U)[I(U)/a]` with a basic open of
the `Proj` of the Rees algebra over `U` (`AlgebraicGeometry.affineBlowupStandardOpenIso`, the
first assertion of Stacks tag 0804) with the relative-`Proj` chart of the blowup over `U`. That
these cover is the second assertion of the same tag,
`AlgebraicGeometry.blownUpAffine_chart_cover`.

## References

* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The coordinate ring of the standard affine chart of the blowup of `X` in `I` attached to an
affine open `U` and a section `a` of `I(U)`: the affine blowup algebra `Γ(X, U)[I(U)/a]`. -/
abbrev _root_.Stacks.AlgebraicGeometry.blowUpAffineChartRing (U : X.affineOpens) (a : I.ideal U) : Type u :=
  Stacks.affineBlowupAlgebra (I.ideal U) (a : X.presheaf.obj (.op U.val))
    (Localization.Away (a : X.presheaf.obj (.op U.val)))

/-- The relative-`Proj` chart of the blowup of `X` in `I` over an affine open `U` of `X`, from the
`Proj` of the Rees algebra over `U` into the blowup, is an open immersion. -/
instance _root_.Stacks.AlgebraicGeometry.isOpenImmersion_relativeProjChart_reesSituation (U : X.affineOpens) :
    IsOpenImmersion (Stacks.RelativeProj.Situation.relativeProjChart (Stacks.AlgebraicGeometry.reesSituation I) U) :=
  MorphismProperty.of_isPullback
    (Stacks.RelativeProj.Situation.relativeProjChart_isPullback (Stacks.AlgebraicGeometry.reesSituation I) U).flip
    inferInstance

/-- The standard affine chart of the blowup of `X` in `I` attached to an affine open `U` of `X`
and a section `a` of `I(U)`: the spectrum of `Γ(X, U)[I(U)/a]`, mapped into the blowup. -/
def _root_.Stacks.AlgebraicGeometry.blowUpAffineChart (U : X.affineOpens) (a : I.ideal U) :
    Spec (.of (Stacks.AlgebraicGeometry.blowUpAffineChartRing I U a)) ⟶ Stacks.AlgebraicGeometry.blowUp I :=
  letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
  letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
  (Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso I U a).hom ≫
    (Proj.basicOpen ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val) (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val).ι ≫
      Stacks.RelativeProj.Situation.relativeProjChart (Stacks.AlgebraicGeometry.reesSituation I) U

/-- The standard affine chart `blowUpAffineChart I U a` is an open immersion into the blowup. -/
instance _root_.Stacks.AlgebraicGeometry.isOpenImmersion_blowUpAffineChart (U : X.affineOpens) (a : I.ideal U) :
    IsOpenImmersion (Stacks.AlgebraicGeometry.blowUpAffineChart I U a) := by
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
  dsimp only [Stacks.AlgebraicGeometry.blowUpAffineChart]
  infer_instance

/-- The structure morphism of a standard affine chart of the blowup down to the base is `Spec`
of the canonical map of `Γ(X, U)` into the affine blowup algebra, followed by the inclusion of
the affine open `U`. -/
theorem _root_.Stacks.AlgebraicGeometry.blowUpAffineChart_comp_blowUpToBase (U : X.affineOpens) (a : I.ideal U) :
    Stacks.AlgebraicGeometry.blowUpAffineChart I U a ≫ Stacks.AlgebraicGeometry.blowUpToBase I =
      Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.obj (.op U.val))
        (Stacks.AlgebraicGeometry.blowUpAffineChartRing I U a))) ≫ U.property.isoSpec.inv ≫ U.val.ι := by
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
  have hw := (Stacks.RelativeProj.Situation.relativeProjChart_isPullback
    (Stacks.AlgebraicGeometry.reesSituation I) U).w
  have hover := Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso_over I U a
  change ((Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso I U a).hom ≫
    (Proj.basicOpen ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val) (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val).ι ≫
      Stacks.RelativeProj.Situation.relativeProjChart (Stacks.AlgebraicGeometry.reesSituation I) U) ≫
        Stacks.AlgebraicGeometry.blowUpToBase I = _
  rw [Category.assoc, Category.assoc, hw, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun k ↦ k ≫ U.val.ι)
    (by simpa only [Category.assoc] using hover)

/-- Every point of the blowup lying over an affine open `U` of `X` lies on the standard affine
chart attached to `U` and some section `a` of `I(U)`. -/
theorem _root_.Stacks.AlgebraicGeometry.exists_mem_range_blowUpAffineChart_of_mem (U : X.affineOpens) (x : Stacks.AlgebraicGeometry.blowUp I)
    (hx : x ∈ Stacks.AlgebraicGeometry.blowUpToBase I ⁻¹ᵁ U.val) :
    ∃ a : I.ideal U, x ∈ Set.range (Stacks.AlgebraicGeometry.blowUpAffineChart I U a) := by
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
  have hxchart : x ∈ ⋃ a : I.ideal U,
      Set.range ((Proj.basicOpen ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
        (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val).ι ≫
        Stacks.RelativeProj.Situation.relativeProjChart (Stacks.AlgebraicGeometry.reesSituation I) U) := by
    rw [Stacks.AlgebraicGeometry.blownUpAffine_chart_cover I U]
    exact hx
  obtain ⟨a, z, hz⟩ := Set.mem_iUnion.mp hxchart
  refine ⟨a, (Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso I U a).inv z, ?_⟩
  change Stacks.RelativeProj.Situation.relativeProjChart (Stacks.AlgebraicGeometry.reesSituation I) U
    ((Proj.basicOpen ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
      (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val).ι
      ((Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso I U a).hom
        ((Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso I U a).inv z))) = x
  rw [show (Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso I U a).hom
    ((Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso I U a).inv z) = z from
      congrArg (fun f ↦ f z) (Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso I U a).inv_hom_id]
  exact hz

/-- Every point of the blowup lies on a standard affine chart. -/
theorem _root_.Stacks.AlgebraicGeometry.exists_mem_range_blowUpAffineChart (x : Stacks.AlgebraicGeometry.blowUp I) :
    ∃ (U : X.affineOpens) (a : I.ideal U), x ∈ Set.range (Stacks.AlgebraicGeometry.blowUpAffineChart I U a) := by
  obtain ⟨y, hy⟩ := X.affineCover.covers (Stacks.AlgebraicGeometry.blowUpToBase I x)
  refine ⟨⟨(X.affineCover.f (X.affineCover.idx (Stacks.AlgebraicGeometry.blowUpToBase I x))).opensRange,
    isAffineOpen_opensRange _⟩, ?_⟩
  exact Stacks.AlgebraicGeometry.exists_mem_range_blowUpAffineChart_of_mem I _ x ⟨y, hy⟩

/-- The degree-one Rees element attached to the zero section of the centre is zero.

This is the form that asks for no membership proof and concludes in the submodule `I(U)` itself;
`AlgebraicGeometry.reesDegreeOne_zero` is the form that takes a membership proof for the zero
section and concludes in the ambient graded ring. -/
theorem _root_.Stacks.AlgebraicGeometry.reesDegreeOne_zero' (U : X.affineOpens) : Stacks.AlgebraicGeometry.reesDegreeOne I U (0 : I.ideal U) = 0 := by
  refine Subtype.ext ?_
  have he : ((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv 1 (by omega) U).symm
      ⟨(0 : X.presheaf.obj (.op U.val)), by simp⟩ = 0 :=
    ((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv 1 (by omega) U).injective (Subtype.ext (by simp))
  change DirectSum.of ((Stacks.AlgebraicGeometry.reesSituation I).sectionPieces U.val) 1
    (((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv 1 (by omega) U).symm ⟨0, by simp⟩) = 0
  rw [he]
  exact map_zero _

/-- The standard affine chart at a zero section of the centre is empty: it is the basic open
of the degree-one Rees element attached to that section, which is zero. -/
theorem _root_.Stacks.AlgebraicGeometry.isEmpty_spec_blowUpAffineChartRing_of_eq_zero (U : X.affineOpens) (a : I.ideal U)
    (ha : (a : X.presheaf.obj (.op U.val)) = 0) :
    IsEmpty (Spec (.of (Stacks.AlgebraicGeometry.blowUpAffineChartRing I U a))) := by
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
  refine ⟨fun w ↦ ?_⟩
  have hz : (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val = 0 := by
    rw [show a = 0 from Subtype.ext ha, Stacks.AlgebraicGeometry.reesDegreeOne_zero']
    rfl
  have hbot : ∀ p : Proj ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val),
      p ∉ Proj.basicOpen ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
        (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val := by
    rw [hz]
    intro p
    simp
  exact hbot _ ((Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso I U a).hom w).property

/-- The standard affine charts, indexed by pairs of an affine open `U` of `X` and a section of
`I(U)`, as an open cover of the blowup. -/
def _root_.Stacks.AlgebraicGeometry.blowUpAffineChartCover : (Stacks.AlgebraicGeometry.blowUp I).OpenCover :=
  Scheme.Cover.mkOfCovers (J := Σ U : X.affineOpens, I.ideal U)
    (fun j ↦ Spec (.of (Stacks.AlgebraicGeometry.blowUpAffineChartRing I j.1 j.2)))
    (fun j ↦ Stacks.AlgebraicGeometry.blowUpAffineChart I j.1 j.2)
    (fun x ↦ by
      obtain ⟨U, a, z, hz⟩ := Stacks.AlgebraicGeometry.exists_mem_range_blowUpAffineChart I x
      exact ⟨⟨U, a⟩, z, hz⟩)
    (fun _ ↦ inferInstance)

end AlgebraicGeometry

end
