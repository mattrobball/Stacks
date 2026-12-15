module

public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SiteReading
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.ReindexFinitePresentation
public import StacksFrontier.AlgebraicGeometry.Quot.QuotientFunctorBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.FlatModuleAllPoints
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationChartRestriction
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedQuasicoherentSelfChart
public import StacksFrontier.AlgebraicGeometry.Topologies.FinitePresentationOnSiteIff
public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.FinitePresentationAgreement03DX

/-!
# Finite presentation and flatness, read on `ℙⁿ_T`

For a test scheme `T` of the Quot situation `𝒪^{⊕ r}/ℙⁿ_ℤ/ℤ` and a quasi-coherent module `Q` on
the base change `X_T`, the reading `AlgebraicGeometry.ProjectiveQuot.siteReading` of `Q` on the
scheme `ℙⁿ_T` is of finite presentation exactly when `Q` is (Stacks 05VG), and flat over `T`
exactly when `Q` is flat over `T` in the sense of Stacks 05VV.

## Main results

* `AlgebraicGeometry.ProjectiveQuot.isFinitePresentationOnSite_iff_siteReading`.
* `AlgebraicGeometry.ProjectiveQuot.isFlatOver_iff_siteReading`.
-/

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProjectiveQuot

universe u

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {n r : ℕ}

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

/-- **The two Zariski readings of a quasi-coherent module on a represented algebraic space
agree**: the restriction to the identity chart and the restriction of the small étale reading. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.representedZariskiRestrictionIsoModule (W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.obj W)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W))
    (hN : (Stacks.SheafOfModules.IsQuasicoherentOnSite N)) :
    Stacks.AlgebraicGeometry.Space.representedZariskiRestriction B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W) N ≅
      Stacks.AlgebraicGeometry.Space.representedZariskiModule B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W N :=
  haveI := Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_zariskiAdjunction_counit_app W N hN
  (Stacks.AlgebraicGeometry.Space.representedZariskiRestrictionIso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W _
      (asIso ((Stacks.AlgebraicGeometry.ProjectiveQuot.zariskiAdjunction B W).counit.app N))).symm ≪≫
    Stacks.AlgebraicGeometry.Space.representedZariskiRestriction_representedQuasicoherentIso B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase W _
      (Stacks.AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule
        (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) _ _ _
        (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleInverse B Stacks.AlgebraicGeometry.integerBase
          B.contains_integerBase W N hN))

variable (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y)
  (Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space T).obj
    ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space T).property)

/-- The pullback of a module on `X_T` to `h_{ℙⁿ_T}`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.siteChartModule := ((Stacks.AlgebraicGeometry.ProjectiveQuot.siteSpaceEquivalence r T).functor.obj Q :
  Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.obj (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left))
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)))

/-- The pullback to `h_{ℙⁿ_T}` of a quasi-coherent module on `X_T` is quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherentOnSite_siteChartModule (hQ : (Stacks.SheafOfModules.IsQuasicoherentOnSite Q)) :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite (Stacks.AlgebraicGeometry.ProjectiveQuot.siteChartModule T Q)) :=
  Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso r T).hom Q hQ

/-- **Finite presentation is read on `ℙⁿ_T`** (Stacks 05VG). -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isFinitePresentationOnSite_iff_siteReading (hQ : (Stacks.SheafOfModules.IsQuasicoherentOnSite Q)) :
    Stacks.SheafOfModules.IsFinitePresentationOnSite Q ↔
      ((Stacks.AlgebraicGeometry.ProjectiveQuot.siteReading r T).obj Q).IsFinitePresentation := by
  have hN := Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherentOnSite_siteChartModule T Q hQ
  refine ⟨fun hfp => Stacks.SheafOfModules.IsFinitePresentation.of_iso
    (Stacks.AlgebraicGeometry.Space.isFinitePresentation_restrictToChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)) _ hN
      (Stacks.AlgebraicGeometry.Space.isFinitePresentationOnSite_modulePullback B Stacks.AlgebraicGeometry.integerBase
        B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso r T).hom Q hfp) _)
    (Stacks.AlgebraicGeometry.ProjectiveQuot.representedZariskiRestrictionIsoModule (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left) _ hN), fun hfp => ?_⟩
  set L := (Stacks.AlgebraicGeometry.ProjectiveQuot.siteReading r T).obj Q
  have : SheafOfModules.IsQuasicoherent L := Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherent_siteReading_obj T Q hQ
  have h1 : Stacks.SheafOfModules.IsFinitePresentationOnSite
      ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)) (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left).left.property).obj L) :=
    (Stacks.AlgebraicGeometry.SmallEtale.isFinitePresentationOnSite_iff_associatedModule
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) _ _ L).1
      ((Stacks.SheafOfModules.isFinitePresentationOnSite_iff_isFinitePresentation L).2 hfp)
  have h2 := Stacks.SheafOfModules.isFinitePresentationOnSite_reindex
    (J' := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (yoneda.obj (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)))
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left))
    (Stacks.AlgebraicGeometry.Space.representedSchemeStructureSheaf B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)) _ (hM := h1)
  have h3 := Stacks.AlgebraicGeometry.Space.isFinitePresentationOnSite_modulePullback B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso r T).inv _ h2
  have := Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_siteReadingAdjunction_counit_app T Q hQ
  exact Stacks.SheafOfModules.IsFinitePresentationOnSite.of_iso
    (asIso (((Stacks.AlgebraicGeometry.ProjectiveQuot.zariskiAdjunction B (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)).comp
      (Stacks.AlgebraicGeometry.ProjectiveQuot.siteSpaceEquivalence r T).symm.toAdjunction).counit.app Q)) h3

/-- **Flatness over `T` is read on `ℙⁿ_T`.**  Flatness of a quasi-coherent module on `X_T` over
`T` in the sense of Stacks 05VV is flatness of its pullback to `h_{ℙⁿ_T}` over `T`
(`AlgebraicGeometry.Space.isFlatOver_modulePullback_iso_iff`), which is checked at the points of
the representing scheme `ℙⁿ_T` on the identity chart
(`AlgebraicGeometry.Space.isFlatOverAtPoint_iff_isFlatOverAt_representedZariskiRestriction`), where
it is the flatness of Stacks 08KT of the Zariski reading. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isFlatOver_iff_siteReading (hQ : (Stacks.SheafOfModules.IsQuasicoherentOnSite Q)) :
    Stacks.AlgebraicGeometry.Space.IsFlatOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space T).property
        ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).projection T).hom Q ↔
      Stacks.AlgebraicGeometry.IsFlatOver ((𝒯).map (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteStructure B n T.left)).toLRSHom.toShHom
        ((Stacks.AlgebraicGeometry.ProjectiveQuot.siteReading r T).obj Q) := by
  have hN := Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherentOnSite_siteChartModule T Q hQ
  rw [← Stacks.AlgebraicGeometry.Space.isFlatOver_modulePullback_iso_iff (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso r T)
    ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).projection T) Q hQ, Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso_hom_projection]
  refine (Stacks.AlgebraicGeometry.Space.isFlatOver_iff_forall_isFlatOverAtPoint B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    (X := Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)) (Y := Stacks.AlgebraicGeometry.schemeSpace T.left)
    (Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteStructure B n T.left)) (Stacks.AlgebraicGeometry.ProjectiveQuot.siteChartModule T Q) hN).trans ?_
  have key : ∀ u, Stacks.AlgebraicGeometry.Space.IsFlatOverAtPoint B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left))
      (yoneda.map (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteStructure B n T.left)) (Stacks.AlgebraicGeometry.ProjectiveQuot.siteChartModule T Q)
      (Stacks.AlgebraicGeometry.Space.pointOfEtaleChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.Space.selfChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)) u) ↔
      Stacks.AlgebraicGeometry.IsFlatOverAt ((𝒯).map (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteStructure B n T.left)).toLRSHom.toShHom
        ((Stacks.AlgebraicGeometry.ProjectiveQuot.siteReading r T).obj Q) u := fun u =>
    (Stacks.AlgebraicGeometry.Space.isFlatOverAtPoint_iff_isFlatOverAt_representedZariskiRestriction B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteStructure B n T.left) _ hN u).trans
      (Stacks.AlgebraicGeometry.flatOverAt_iff_of_iso _ (Stacks.AlgebraicGeometry.ProjectiveQuot.representedZariskiRestrictionIsoModule _ _ hN) u)
  refine ⟨fun h u => (key u).1 (h _), fun h x => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, Stacks.AlgebraicGeometry.Space.pointOfEtaleChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.Space.selfChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)) u = x :=
    ⟨Stacks.AlgebraicGeometry.Space.pointsEquivScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left) x,
      (Stacks.AlgebraicGeometry.Space.pointOfEtaleChart_selfChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left) _).trans (Equiv.symm_apply_apply _ x)⟩
  exact (key u).2 (h u)

end AlgebraicGeometry.ProjectiveQuot

end
