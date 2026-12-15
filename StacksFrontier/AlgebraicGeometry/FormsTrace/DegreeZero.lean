module

public import StacksFrontier.AlgebraicGeometry.FormsTrace.Construction
public import StacksFrontier.AlgebraicGeometry.DeRham.CoordinateBundleFormsDegreeZero

/-!
# The trace maps on forms in degree zero

Under the degree-zero identifications `Ω^0_{X/ℤ} ≅ 𝒪_X` and `Ω^0_{Y/ℤ} ≅ 𝒪_Y`
(`AlgebraicGeometry.Scheme.Hom.relativeDifferentialFormsZeroIso`), the degree-zero map
`Θ^0_{Y/X} : f_*Ω^0_{Y/ℤ} ⟶ Ω^0_{X/ℤ}` of a rule satisfying condition (1) of Stacks, Lemma 0FLB
is the trace `Trace_f : f_*𝒪_Y ⟶ 𝒪_X`. This is clause (1) of Stacks, Proposition 0FLC.

## Main results

* `AlgebraicGeometry.FormsTraceRule.IsTrace.comp_relativeDifferentialFormsZeroIso`: for any rule
  with condition (1).
* `AlgebraicGeometry.Scheme.Hom.formsTrace_zero`: for the rule `formsTraceRule`, i.e. for the
  maps `Scheme.Hom.formsTrace`.

## Implementation notes

The identity is checked on sections. A degree-zero form over `f⁻¹U` is `b • 1` with `b` its
image under the degree-zero identification
(`SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorPieceZeroIsoUnit_smul_one`), condition
(1) on the unit form (`AlgebraicGeometry.FormsTraceRule.IsTrace.apply_smul_unitForm`) gives
`Θ^0(b • 1) = Trace_f(b) • 1`, and the degree-zero identification of `X` carries `t • 1` back to
`t` (`exteriorPieceZeroIsoUnit_hom_smul_one`). The scalars are taken in `Γ(Y, f⁻¹U)` and
`Γ(X, U)` throughout, in the spelling
`AlgebraicGeometry.Scheme.Hom.formsDirectImageComparison_zero` uses for the same passage.

## References

* [Stacks Project, Tag 0FLC](https://stacks.math.columbia.edu/tag/0FLC)
* [Stacks Project, Tag 0FLB](https://stacks.math.columbia.edu/tag/0FLB)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory Opposite

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

namespace FormsTraceRule

/-- **Stacks 0FLC (1) for any rule with condition (1) of 0FLB**: under the degree-zero
identifications `Ω^0 ≅ 𝒪`, the map `Θ^0_{Y/X}` is the trace `Trace_f : f_*𝒪_Y ⟶ 𝒪_X`. -/
theorem IsTrace.comp_relativeDifferentialFormsZeroIso {Θ : FormsTraceRule.{u}} (h : Θ.IsTrace)
    {X Y : AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] (hf : Syntomic f) :
    haveI := AlgebraicGeometry.flat hf
    haveI := AlgebraicGeometry.locallyOfFinitePresentation hf
    Θ f hf 0 ≫ (Scheme.Hom.relativeDifferentialFormsZeroIso (AlgebraicGeometry.Scheme.toSpecZ X)).hom =
      (AlgebraicGeometry.Scheme.Modules.pushforward f).map
          (Scheme.Hom.relativeDifferentialFormsZeroIso (AlgebraicGeometry.Scheme.toSpecZ Y)).hom ≫ (AlgebraicGeometry.Scheme.Hom.finiteTrace f) := by
  have := AlgebraicGeometry.flat hf
  have := AlgebraicGeometry.locallyOfFinitePresentation hf
  refine AlgebraicGeometry.Scheme.Modules.hom_ext _ _ fun U => ?_
  ext x
  change (Scheme.Hom.relativeDifferentialFormsZeroIso (AlgebraicGeometry.Scheme.toSpecZ X)).hom.val.app (op U)
      ((Θ f hf 0).app U x) =
    (AlgebraicGeometry.Scheme.Hom.finiteTrace f).app U
      ((Scheme.Hom.relativeDifferentialFormsZeroIso (AlgebraicGeometry.Scheme.toSpecZ Y)).hom.val.app (op (f ⁻¹ᵁ U)) x)
  obtain ⟨r, hr⟩ : ∃ r : Γ(Y, f ⁻¹ᵁ U),
      (Scheme.Hom.relativeDifferentialFormsZeroIso (AlgebraicGeometry.Scheme.toSpecZ Y)).hom.val.app (op (f ⁻¹ᵁ U)) x = r :=
    ⟨_, rfl⟩
  have hx := (Scheme.Hom.deRhamAlgebras (AlgebraicGeometry.Scheme.toSpecZ Y)).exteriorPieceZeroIsoUnit_smul_one
    (op (f ⁻¹ᵁ U)) x r hr
  have hΘ := h.apply_smul_unitForm f hf U r
  rw [hr, ← hx]
  refine (congrArg (ConcreteCategory.hom
    ((Scheme.Hom.relativeDifferentialFormsZeroIso (AlgebraicGeometry.Scheme.toSpecZ X)).hom.val.app (op U))) hΘ).trans ?_
  exact (Scheme.Hom.deRhamAlgebras (AlgebraicGeometry.Scheme.toSpecZ X)).exteriorPieceZeroIsoUnit_hom_smul_one (op U) _

end FormsTraceRule

namespace Scheme.Hom
open scoped _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Hom

/-- **Stacks 0FLC (1): in degree `0` the trace maps on forms are the trace.** Under the
degree-zero identifications `Ω^0_{X/ℤ} ≅ 𝒪_X` and `Ω^0_{Y/ℤ} ≅ 𝒪_Y`, the map
`Θ^0_{Y/X} : f_*Ω^0_{Y/ℤ} ⟶ Ω^0_{X/ℤ}` of a finite syntomic `f : Y ⟶ X` is
`Trace_f : f_*𝒪_Y ⟶ 𝒪_X`. -/
theorem formsTrace_zero {X Y : AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] (hf : Syntomic f) :
    haveI := AlgebraicGeometry.flat hf
    haveI := AlgebraicGeometry.locallyOfFinitePresentation hf
    (formsTrace f hf 0) ≫ (relativeDifferentialFormsZeroIso (toSpecZ X)).hom =
      (AlgebraicGeometry.Scheme.Modules.pushforward f).map (relativeDifferentialFormsZeroIso (toSpecZ Y)).hom ≫
        (finiteTrace f) :=
  formsTraceRule_isTrace.comp_relativeDifferentialFormsZeroIso f hf

end Scheme.Hom

end AlgebraicGeometry

end
end Stacks
