module

public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.FramedQuotUnitReading
public import StacksFrontier.AlgebraicGeometry.Quot.HilbertFamilyQuotSituation
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedModuleComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedZariskiModuleBase
public import StacksFrontier.AlgebraicGeometry.Spaces.StructureSheafChartRestriction

/-!
# The Quot situation of `𝒪` on `ℙⁿ_U ⟶ U`

For an object `U` of the big fppf site over `Spec ℤ`, the structure morphism `ℙⁿ_U ⟶ U`, read as
a morphism of algebraic spaces, is of finite presentation, so it has the Quot situation of its
structure sheaf (`AlgebraicGeometry.Space.structureSheafQuotSituation`), the one whose Quot functor
is the Hilbert functor of `ℙⁿ_U ⟶ U` (Stacks 0D00). This file equips that situation with its
projective frame `ℙⁿ_U = U × ℙⁿ_ℤ` and shows that the reading of `𝒪_{ℙⁿ_U}` on `ℙⁿ_T` is
`𝒪_{ℙⁿ_T}` for every test scheme `T`.

## Main definitions

* `AlgebraicGeometry.C1590Private.projectiveSpaceQuotSituation`.
* `AlgebraicGeometry.C1590Private.projectiveSpaceFrame`.

## Main results

* `AlgebraicGeometry.C1590Private.hasUnitReading_projectiveSpaceFrame`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.C1590Private

open _root_.Stacks.AlgebraicGeometry.ProjectiveQuot _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace

universe u

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} (n : ℕ) (U : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

/-- The structure morphism `ℙⁿ_U ⟶ U`, as a morphism of algebraic spaces. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceMap : Stacks.AlgebraicGeometry.schemeSpace (projectiveSite B n U) ⟶ Stacks.AlgebraicGeometry.schemeSpace U :=
  Stacks.AlgebraicGeometry.schemeSpaceMap (projectiveSiteStructure B n U)

/-- The structure morphism `ℙⁿ_U ⟶ U` is of finite presentation. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.isFinitePresentation_projectiveSpaceMap :
    Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceMap n U).hom :=
  Stacks.AlgebraicGeometry.Space.isFinitePresentation_yoneda_map B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _
    (finitePresentation_projectiveSpaceOver n _)

/-- **The Quot situation of `𝒪_{ℙⁿ_U}/ℙⁿ_U/U`.** -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotSituation : Stacks.AlgebraicGeometry.Space.QuotSituation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase :=
  Stacks.AlgebraicGeometry.Space.structureSheafQuotSituation (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceMap n U)
    (Stacks.AlgebraicGeometry.C1590Private.isFinitePresentation_projectiveSpaceMap n U)

/-- **The projective frame `ℙⁿ_U = U × ℙⁿ_ℤ`.** -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceFrame : ProjectiveFrame B n (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotSituation n U) where
  toProjective := Stacks.AlgebraicGeometry.schemeSpaceMap (projectiveSiteMap B n (toSiteBase B U))
  isPullback := by
    have h := isPullback_projectiveSiteSpace (B := B) (n := n) (r := 0) U
    rwa [show Stacks.AlgebraicGeometry.schemeSpaceMap (toSiteBase B U) = toBaseSpace (Stacks.AlgebraicGeometry.schemeSpace U) from
      Subsingleton.elim _ _] at h

/-- **The reading of `𝒪_{ℙⁿ_U}` on `ℙⁿ_T` is `𝒪_{ℙⁿ_T}`.** -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.hasUnitReading_projectiveSpaceFrame : Stacks.AlgebraicGeometry.C1590Private.HasUnitReading (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceFrame n U) := by
  intro T
  let D := Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceQuotSituation n U
  let W := projectiveSite B n T.left
  let φ := @Iso.hom _ _ (Stacks.AlgebraicGeometry.schemeSpace W : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) _
    (spaceIso (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceFrame n U) T)
  have e₁ := (Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase φ).mapIso
    (Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (D.sourceProjection T)) ≪≫
    Stacks.AlgebraicGeometry.Space.modulePullbackUnitIso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase φ ≪≫
    (Stacks.AlgebraicGeometry.Space.representedAssociatedModuleObjUnitIso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W)).symm
  exact ⟨(Stacks.AlgebraicGeometry.SmallEtale.restrictModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
      ((𝒯).obj W) W.left.property).mapIso
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        W).inverse.mapIso e₁) ≪≫
    Stacks.AlgebraicGeometry.Space.representedZariskiModuleQuasicoherentSchemeIso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W
      ⟨SheafOfModules.unit _,
        Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _⟩ ≪≫
    (coproductUniqueIso fun _ : Fin 1 =>
      Stacks.AlgebraicGeometry.Scheme.unitModule (Stacks.AlgebraicGeometry.projectiveSpaceOver n ((𝒯).obj T.left))).symm⟩

end AlgebraicGeometry.C1590Private

end
