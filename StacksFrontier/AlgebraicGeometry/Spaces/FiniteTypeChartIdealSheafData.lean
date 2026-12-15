module

public import StacksFrontier.AlgebraicGeometry.Sheaves.SectionsWithSupport.QuasiCompactOpenIdealSheaf
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeChartSections
public import StacksFrontier.AlgebraicGeometry.Spaces.IdealSheafDataFromCartesian

/-!
# The chartwise sheaf of ideals of a finite type sheaf of ideals is of finite type

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site `B`, and let
`ℐ ⊆ 𝒪_X` be a quasi-coherent sheaf of ideals on its small étale site which is of finite type.
`AlgebraicGeometry.Space.idealSheafDataOfChart` turns `ℐ` into a Zariski sheaf of ideals on the
scheme of an étale chart of `X`.  That sheaf of ideals is of finite type in the sense of
`AlgebraicGeometry.Scheme.IdealSheafData.IsFiniteType`: its ideal over every affine open of the
chart is finitely generated.

## Main results

* `AlgebraicGeometry.Space.fg_chartIdeal_of_isFiniteTypeOnSite`: the ideal of sections of `ℐ`
  over an affine étale chart is finitely generated.
* `AlgebraicGeometry.Space.isFiniteType_idealSheafDataOfChart`: the chartwise Zariski sheaf of
  ideals is of finite type.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

namespace Stacks
@[expose] public section

open _root_.CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space
open scoped _root_.AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : AlgebraicGeometry.Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)

/-- The ideal of sections of a finite type quasi-coherent sheaf of ideals over an affine étale
chart is finitely generated. -/
theorem fg_chartIdeal_of_isFiniteTypeOnSite
    (hIq : (SheafOfModules.IsQuasicoherentOnSite I.toSheafOfModules))
    (hIft : SheafOfModules.IsFiniteTypeOnSite I.toSheafOfModules)
    (P : SmallEtale B S hS X.obj)
    (hP : AlgebraicGeometry.IsAffine ((SmallEtale.toOver B S hS X.obj ⋙ BigFppfOver.toScheme B S hS).obj P)) :
    (chartIdeal B S hS X I P).FG :=
  Module.Finite.iff_fg.1 (module_finite_sections_of_isFiniteTypeOnSite
    (B := B) (S := S) (hS := hS) (F := X.obj) (hF := X.property) I.toSheafOfModules hIq hIft P hP)

/-- The chartwise Zariski sheaf of ideals attached to a finite type quasi-coherent sheaf of
ideals is of finite type. -/
theorem isFiniteType_idealSheafDataOfChart
    (hIq : (SheafOfModules.IsQuasicoherentOnSite I.toSheafOfModules))
    (hIft : SheafOfModules.IsFiniteTypeOnSite I.toSheafOfModules)
    (hcart : IsCartesianOnAffineCharts I.toSheafOfModules)
    (A : SmallEtale B S hS X.obj) :
    (AlgebraicGeometry.Scheme.IdealSheafData.IsFiniteType (idealSheafDataOfChart B S hS X I hcart A)) :=
  fun V => Ideal.FG.map (fg_chartIdeal_of_isFiniteTypeOnSite B S hS X I hIq hIft
    (openChart B S hS X.obj A V.val) V.property) _

end AlgebraicGeometry.Space

end
end Stacks
