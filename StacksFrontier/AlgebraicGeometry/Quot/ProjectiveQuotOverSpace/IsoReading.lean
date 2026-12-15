/-
Copyright (c) 2026 Stacks Project Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SiteReadingConditions

/-!
# Reading the modules of an algebraic space identified with a scheme

Let `e : h_W ≅ Z` identify an algebraic space `Z` over `Spec ℤ` with the algebraic space of an
object `W` of the big fppf site.  A module on the small étale site of `Z` is read as a module on
the scheme underlying `W` by pulling it back along `e` and taking the Zariski reading of
`AlgebraicGeometry.Space.representedZariskiModule`.  This reading is right adjoint to the
associated-module functor of Stacks 03DU followed by the transport back along `e`, and the
adjunction is an equivalence on quasi-coherent modules (Stacks 03DX), so it matches the
quasi-coherent quotients on both sides (`CategoryTheory.Adjunction.QuotientCorrespondence`).
Finite presentation (Stacks 05VG) and flatness over a scheme (Stacks 05VV against 08KT) are read
on `W`.

This is the reading of `AlgebraicGeometry.ProjectiveQuot.siteReading` for an arbitrary
identification `e`, as needed for the base changes of a Quot situation with a projective frame.

## Main definitions

* `AlgebraicGeometry.ProjectiveQuotOverSpace.isoReading`: the reading `Mod(Z) ⥤ Mod(W)`.
* `AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingLeft`: its left adjoint.

## Main results

* `AlgebraicGeometry.ProjectiveQuotOverSpace.quotientCorrespondence_isoReadingAdjunction`: the
  adjunction matches quasi-coherent quotients on both sides.
* `AlgebraicGeometry.ProjectiveQuotOverSpace.isFinitePresentationOnSite_iff_isoReading`.
* `AlgebraicGeometry.ProjectiveQuotOverSpace.isFlatOver_iff_isoReading`.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 05VG](https://stacks.math.columbia.edu/tag/05VG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProjectiveQuotOverSpace

open _root_.Stacks.AlgebraicGeometry.ProjectiveQuot

universe u

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}}

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

variable {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
  {Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase} (e : Stacks.AlgebraicGeometry.schemeSpace W ≅ Z)

/-! ### The reading along `h_W ≅ Z` -/

/-- **The reading on the scheme `W` of a module on `Z ≅ h_W`**: pull back along `h_W ≅ Z`, read
on the small étale site of the scheme `W`, restrict to its Zariski site. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReading :
    Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z.obj Z.property ⥤ ((𝒯).obj
        W).Modules :=
  Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase e.hom ⋙
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      W).inverse ⋙
    Stacks.AlgebraicGeometry.SmallEtale.restrictModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
      ((𝒯).obj W) W.left.property)

/-- The equivalence of module categories induced by `h_W ≅ Z`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingEquivalence :=
  (Stacks.AlgebraicGeometry.Space.modulePushforwardCoherence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).modulePullbackEquivalence
    e

/-- The left adjoint of the reading: the associated module of Stacks 03DU on the small étale site
of `W`, read on `h_W`, then transported to `Z` along `e`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingLeft : ((𝒯).obj W).Modules ⥤
    Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z.obj Z.property :=
  (Stacks.AlgebraicGeometry.SmallEtale.associatedModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
      ((𝒯).obj W) W.left.property ⋙
    (Stacks.AlgebraicGeometry.Space.representedSpaceModulesEquivalence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W).functor) ⋙
  Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase e.inv

/-- Pulling a quasi-coherent module back along `e.hom` gives a quasi-coherent module. -/
private theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_modulePullback_hom
    {A : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z.obj Z.property}
    (hA : (Stacks.SheafOfModules.IsQuasicoherentOnSite A)) :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingEquivalence e).symm.inverse.obj A)) :=
  Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite _ _ _ _ _ hA

/-- The counit of the reading adjunction is invertible at a quasi-coherent module. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isIso_isoReadingAdjunction_counit_app
    (A : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z.obj Z.property)
    (hA : (Stacks.SheafOfModules.IsQuasicoherentOnSite A)) :
    IsIso (((zariskiAdjunction B W).comp
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingEquivalence e).symm.toAdjunction).counit.app A) := by
  have h1 : IsIso ((zariskiAdjunction B W).counit.app
      ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingEquivalence e).symm.inverse.obj A)) :=
    isIso_zariskiAdjunction_counit_app W _
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_modulePullback_hom e hA)
  have h2 : IsIso ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingEquivalence e).symm.toAdjunction.counit.app A) :=
    inferInstanceAs (IsIso ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingEquivalence e).symm.counitIso.app A).hom)
  exact (congrArg IsIso (Adjunction.comp_counit_app (zariskiAdjunction B W)
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingEquivalence e).symm.toAdjunction A)).mpr
    (@IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) h2)

/-- The unit of the reading adjunction is invertible at a quasi-coherent module. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isIso_isoReadingAdjunction_unit_app (M : ((𝒯).obj W).Modules)
    (hM : SheafOfModules.IsQuasicoherent M) :
    IsIso (((zariskiAdjunction B W).comp
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingEquivalence e).symm.toAdjunction).unit.app M) := by
  have h1 := isIso_zariskiAdjunction_unit_app W M hM
  have h2 : IsIso ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingEquivalence e).symm.toAdjunction.unit.app
      ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((𝒯).obj W) W.left.property ⋙
      (Stacks.AlgebraicGeometry.Space.representedSpaceModulesEquivalence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        W).functor).obj M)) :=
    inferInstanceAs (IsIso ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingEquivalence e).symm.unitIso.app _).hom)
  exact @isIso_comp_unit_app _ _ _ _ _ _ _ _ _ _ (zariskiAdjunction B W)
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingEquivalence e).symm.toAdjunction M h1 h2

/-- The reading of a quasi-coherent module is quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherent_isoReading_obj
    (A : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z.obj Z.property)
    (hA : (Stacks.SheafOfModules.IsQuasicoherentOnSite A)) :
    SheafOfModules.IsQuasicoherent ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReading e).obj A) :=
  Stacks.AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) _ _ _
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleInverse B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase _ _
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_modulePullback_hom e hA))

/-- The left adjoint of the reading carries quasi-coherent modules to quasi-coherent modules. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_isoReadingLeft_obj (M : ((𝒯).obj W).Modules)
    (hM : SheafOfModules.IsQuasicoherent M) :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingLeft e).obj M)) :=
  Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase e.inv _
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_associatedModule_schemeSpace W M hM)

/-- **The reading on `W` matches quasi-coherent quotients on both sides** (Stacks 03DX). -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.quotientCorrespondence_isoReadingAdjunction :
    (Stacks.CategoryTheory.Adjunction.QuotientCorrespondence ((zariskiAdjunction B W).comp
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingEquivalence e).symm.toAdjunction))
      (fun M => (Stacks.SheafOfModules.IsQuasicoherentOnSite M)) (fun L => SheafOfModules.IsQuasicoherent L) where
  isIso_counit A hA := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isIso_isoReadingAdjunction_counit_app e A hA
  isIso_unit M hM := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isIso_isoReadingAdjunction_unit_app e M hM
  map_right A hA := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherent_isoReading_obj e A hA
  map_left M hM := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_isoReadingLeft_obj e M hM
  cokernel_mem f hM hM' := by
    have := hM
    have := hM'
    exact Stacks.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel f
  of_iso_left e h := Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso e h
  of_iso_right e h := (SheafOfModules.isQuasicoherent _).prop_of_iso e h

/-! ### Finite presentation and flatness, read on `W` -/

/-- **Finite presentation is read on `W`** (Stacks 05VG). -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFinitePresentationOnSite_iff_isoReading
    (Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z.obj Z.property)
    (hQ : (Stacks.SheafOfModules.IsQuasicoherentOnSite Q)) :
    Stacks.SheafOfModules.IsFinitePresentationOnSite Q ↔ ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReading e).obj Q).IsFinitePresentation := by
  refine ⟨fun hfp => ?_, fun hfp => ?_⟩
  · have hN := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_modulePullback_hom e hQ
    exact Stacks.SheafOfModules.IsFinitePresentation.of_iso
      (Stacks.AlgebraicGeometry.Space.isFinitePresentation_restrictToChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.schemeSpace W) _ hN (Stacks.AlgebraicGeometry.Space.isFinitePresentationOnSite_modulePullback B Stacks.AlgebraicGeometry.integerBase
          B.contains_integerBase e.hom Q hfp) _)
      (representedZariskiRestrictionIsoModule W _ hN)
  · set L := (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReading e).obj Q
    have : SheafOfModules.IsQuasicoherent L := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherent_isoReading_obj e Q hQ
    have h1 : Stacks.SheafOfModules.IsFinitePresentationOnSite
        ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
          ((𝒯).obj W) W.left.property).obj L) :=
      (Stacks.AlgebraicGeometry.SmallEtale.isFinitePresentationOnSite_iff_associatedModule
        (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) _ _ L).1
        ((Stacks.SheafOfModules.isFinitePresentationOnSite_iff_isFinitePresentation L).2 hfp)
    have h2 := Stacks.SheafOfModules.isFinitePresentationOnSite_reindex
      (J' := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.obj W))
      (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W)
      (Stacks.AlgebraicGeometry.Space.representedSchemeStructureSheaf B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W) _ (hM := h1)
    have h3 := Stacks.AlgebraicGeometry.Space.isFinitePresentationOnSite_modulePullback B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase e.inv _ h2
    have := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isIso_isoReadingAdjunction_counit_app e Q hQ
    exact Stacks.SheafOfModules.IsFinitePresentationOnSite.of_iso
      (asIso (((zariskiAdjunction B W).comp
        (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReadingEquivalence e).symm.toAdjunction).counit.app Q)) h3

/-- **Flatness over a scheme is read on `W`.**  For a morphism `π : Z ⟶ h_V` which is read on
`h_W` as the morphism represented by `s : W ⟶ V`, a quasi-coherent module on `Z` is flat over
`V` in the sense of Stacks 05VV exactly when its reading on `W` is flat over `V` in the sense of
Stacks 08KT. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFlatOver_iff_isoReading {V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    (π : Z ⟶ Stacks.AlgebraicGeometry.schemeSpace V) (s : W ⟶ V) (hs : e.hom ≫ π = Stacks.AlgebraicGeometry.schemeSpaceMap s)
    (Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z.obj Z.property)
    (hQ : (Stacks.SheafOfModules.IsQuasicoherentOnSite Q)) :
    Stacks.AlgebraicGeometry.Space.IsFlatOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z.property π.hom Q ↔
      Stacks.AlgebraicGeometry.IsFlatOver ((𝒯).map s).toLRSHom.toShHom ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReading e).obj Q) := by
  have hN := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_modulePullback_hom e hQ
  rw [← Stacks.AlgebraicGeometry.Space.isFlatOver_modulePullback_iso_iff e π Q hQ, hs]
  refine (Stacks.AlgebraicGeometry.Space.isFlatOver_iff_forall_isFlatOverAtPoint B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    (X := Stacks.AlgebraicGeometry.schemeSpace W) (Y := Stacks.AlgebraicGeometry.schemeSpace V) (Stacks.AlgebraicGeometry.schemeSpaceMap s)
    ((Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase e.hom).obj Q) hN).trans ?_
  have key : ∀ u, Stacks.AlgebraicGeometry.Space.IsFlatOverAtPoint B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W)
      (yoneda.map s) ((Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase e.hom).obj Q)
      (Stacks.AlgebraicGeometry.Space.pointOfEtaleChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.Space.selfChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W) u) ↔
      Stacks.AlgebraicGeometry.IsFlatOverAt ((𝒯).map s).toLRSHom.toShHom ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReading e).obj Q) u :=
    fun u =>
    (Stacks.AlgebraicGeometry.Space.isFlatOverAtPoint_iff_isFlatOverAt_representedZariskiRestriction B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase s _ hN u).trans
      (Stacks.AlgebraicGeometry.flatOverAt_iff_of_iso _ (representedZariskiRestrictionIsoModule _ _ hN) u)
  refine ⟨fun h u => (key u).1 (h _), fun h x => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, Stacks.AlgebraicGeometry.Space.pointOfEtaleChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.Space.selfChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W) u = x :=
    ⟨Stacks.AlgebraicGeometry.Space.pointsEquivScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W x,
      (Stacks.AlgebraicGeometry.Space.pointOfEtaleChart_selfChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W _).trans
        (Equiv.symm_apply_apply _ x)⟩
  exact (key u).2 (h u)

end AlgebraicGeometry.ProjectiveQuotOverSpace

end
