module

public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SiteSituation
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.AdjunctionQuotientCorrespondence
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeProjPoint.ZariskiReadingAdjunction
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedZariskiModuleBase
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedZariskiModulePullback

/-!
# Reading the modules of the base changes of the Quot situation on `ℙⁿ_T`

For a test scheme `T` of the Quot situation `𝒪^{⊕ r}/ℙⁿ_ℤ/ℤ`
(`AlgebraicGeometry.ProjectiveQuot.quotSituation`), the base change `X_T` is the algebraic space
of `ℙⁿ_T` (`AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso`).  A module on the small
étale site of `X_T` is read on the Zariski site of the scheme `ℙⁿ_T` by pulling it back along that
isomorphism and restricting it to the Zariski site
(`AlgebraicGeometry.Space.representedZariskiModule`). This reading is right adjoint to the
associated-module functor of Stacks 03DU followed by the transport back to `X_T`, and the
adjunction is an equivalence on quasi-coherent modules (Stacks 03DX), so the quotients of `F_T`
with quasi-coherent target correspond to those of the reading of `F_T`
(`CategoryTheory.Adjunction.QuotientCorrespondence`). The reading of `F_T` is `𝒪^{⊕ r}` on
`ℙⁿ_T`.

## Main definitions

* `AlgebraicGeometry.ProjectiveQuot.siteReading`: the reading `Mod(X_T) ⥤ Mod(ℙⁿ_T)`.
* `AlgebraicGeometry.ProjectiveQuot.siteReadingAdjunction`: its left adjoint.
* `AlgebraicGeometry.ProjectiveQuot.siteReadingFreeIso`: `𝒪^{⊕ r} ≅` the reading of `F_T`.

## Main results

* `AlgebraicGeometry.ProjectiveQuot.quotientCorrespondence_siteReadingAdjunction`: the adjunction
  matches quasi-coherent quotients on both sides.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProjectiveQuot

universe u

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {n r : ℕ}

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

/-- The unit of a composite of adjunctions is invertible where both units are. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_comp_unit_app {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ]
    {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} {H : 𝒟 ⥤ ℰ} {I : ℰ ⥤ 𝒟} (adj₁ : F ⊣ G) (adj₂ : H ⊣ I) (X : 𝒞)
    [IsIso (adj₁.unit.app X)] [IsIso (adj₂.unit.app (F.obj X))] :
    IsIso ((adj₁.comp adj₂).unit.app X) := by
  rw [Adjunction.comp_unit_app]
  infer_instance

/-- The unit of an adjunction followed by an equivalence is invertible where the unit is. -/
private theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_comp_equivalence_unit_app {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟]
    [Category* ℰ] {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G) (e : 𝒟 ≌ ℰ) (X : 𝒞)
    [IsIso (adj.unit.app X)] : IsIso ((adj.comp e.toAdjunction).unit.app X) :=
  Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_comp_unit_app adj e.toAdjunction X

/-- The counit of an adjunction followed by an equivalence is invertible where the counit is. -/
private theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_comp_equivalence_counit_app {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟]
    [Category* ℰ] {F : 𝒞 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒞} (adj : F ⊣ G) (e : 𝒟 ≌ ℰ) (X : ℰ)
    [IsIso (adj.counit.app (e.inverse.obj X))] :
    IsIso ((adj.comp e.toAdjunction).counit.app X) := by
  rw [Adjunction.comp_counit_app]
  infer_instance

/-! ### The Zariski reading on a represented algebraic space, as an adjunction -/

variable (B) in
/-- The associated-module functor of Stacks 03DU on the small étale site of an object `W` of the
site, followed by the identification with the small étale site of `h_W`, is left adjoint to the
Zariski reading `AlgebraicGeometry.Space.representedZariskiModule`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.zariskiAdjunction (W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :=
  (Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
      ((𝒯).obj W) W.left.property).comp
    (Stacks.AlgebraicGeometry.Space.representedSpaceModulesEquivalence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W).toAdjunction

/-- The unit of `AlgebraicGeometry.ProjectiveQuot.zariskiAdjunction` is invertible at a
quasi-coherent module. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_zariskiAdjunction_unit_app (W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
    (M : ((𝒯).obj W).Modules) (hM : SheafOfModules.IsQuasicoherent M) :
    IsIso ((Stacks.AlgebraicGeometry.ProjectiveQuot.zariskiAdjunction B W).unit.app M) := by
  have := Stacks.AlgebraicGeometry.SmallEtale.unitIsoOnQuasicoherent (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
    ((𝒯).obj W) W.left.property ⟨M, hM⟩
  exact Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_comp_equivalence_unit_app _ _ M

/-- The counit of `AlgebraicGeometry.ProjectiveQuot.zariskiAdjunction` is invertible at a
quasi-coherent module. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_zariskiAdjunction_counit_app (W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.obj W)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W))
    (hN : (Stacks.SheafOfModules.IsQuasicoherentOnSite N)) :
    IsIso ((Stacks.AlgebraicGeometry.ProjectiveQuot.zariskiAdjunction B W).counit.app N) := by
  let E := Stacks.AlgebraicGeometry.Space.representedSpaceModulesEquivalence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W
  have hG : (Stacks.SheafOfModules.IsQuasicoherentOnSite (E.inverse.obj N)) :=
    Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleInverse B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      W N hN
  have := Stacks.AlgebraicGeometry.SmallEtale.isIso_counit (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
    ((𝒯).obj W) W.left.property (E.inverse.obj N) hG
    (Stacks.AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) ((𝒯).obj W) W.left.property (E.inverse.obj N) hG)
  exact Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_comp_equivalence_counit_app _ E N

/-! ### The reading of the modules of a base change -/

variable (r) in
/-- The equivalence of module categories induced by `h_{ℙⁿ_T} ≅ X_T`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.siteSpaceEquivalence (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y) :=
  (Stacks.AlgebraicGeometry.Space.modulePushforwardCoherence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).modulePullbackEquivalence
    (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso r T)

variable (r) in
/-- **The reading on `ℙⁿ_T` of a module on the base change `X_T`**: pull back along
`h_{ℙⁿ_T} ≅ X_T`, read on the small étale site of the scheme `ℙⁿ_T`, restrict to its Zariski
site. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.siteReading (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y) :
    Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space T).obj
        ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space T).property ⥤
      ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)).Modules :=
  (Stacks.AlgebraicGeometry.ProjectiveQuot.siteSpaceEquivalence r T).symm.inverse ⋙
    ((Stacks.AlgebraicGeometry.Space.representedSpaceModulesEquivalence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)).inverse ⋙
    Stacks.AlgebraicGeometry.SmallEtale.restrictModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
      ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)) (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left).left.property)

/-- The counit of the reading adjunction is invertible at a quasi-coherent module. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_siteReadingAdjunction_counit_app (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y)
    (A : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space T).obj
        ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space T).property) (hA : (Stacks.SheafOfModules.IsQuasicoherentOnSite A)) :
    IsIso (((Stacks.AlgebraicGeometry.ProjectiveQuot.zariskiAdjunction B (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)).comp
      (Stacks.AlgebraicGeometry.ProjectiveQuot.siteSpaceEquivalence r T).symm.toAdjunction).counit.app A) := by
  have hA' := Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso r T).hom A hA
  have := Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_zariskiAdjunction_counit_app (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)
    ((Stacks.AlgebraicGeometry.ProjectiveQuot.siteSpaceEquivalence r T).symm.inverse.obj A) hA'
  exact Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_comp_equivalence_counit_app _ _ A

/-- The unit of the reading adjunction is invertible at a quasi-coherent module. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_siteReadingAdjunction_unit_app (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y)
    (M : ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)).Modules)
    (hM : SheafOfModules.IsQuasicoherent M) :
    IsIso (((Stacks.AlgebraicGeometry.ProjectiveQuot.zariskiAdjunction B (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)).comp
      (Stacks.AlgebraicGeometry.ProjectiveQuot.siteSpaceEquivalence r T).symm.toAdjunction).unit.app M) := by
  have := Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_zariskiAdjunction_unit_app (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left) M hM
  exact Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_comp_equivalence_unit_app _ _ M

/-- The reading of a quasi-coherent module is quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherent_siteReading_obj (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y)
    (A : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space T).obj
        ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space T).property) (hA : (Stacks.SheafOfModules.IsQuasicoherentOnSite A)) :
    SheafOfModules.IsQuasicoherent ((Stacks.AlgebraicGeometry.ProjectiveQuot.siteReading r T).obj A) :=
  Stacks.AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) _ _ _
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleInverse B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase _ _
      (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B Stacks.AlgebraicGeometry.integerBase
        B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso r T).hom A hA))

/-- **The reading on `ℙⁿ_T` matches quasi-coherent quotients on both sides** (Stacks 03DX). -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.quotientCorrespondence_siteReadingAdjunction
    (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y) :
    (Stacks.CategoryTheory.Adjunction.QuotientCorrespondence ((Stacks.AlgebraicGeometry.ProjectiveQuot.zariskiAdjunction B (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)).comp
      (Stacks.AlgebraicGeometry.ProjectiveQuot.siteSpaceEquivalence r T).symm.toAdjunction)
        (fun M => (Stacks.SheafOfModules.IsQuasicoherentOnSite M))
        (fun L => SheafOfModules.IsQuasicoherent L)) where
  isIso_counit A hA := Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_siteReadingAdjunction_counit_app T A hA
  isIso_unit M hM := Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_siteReadingAdjunction_unit_app T M hM
  map_right A hA := Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherent_siteReading_obj T A hA
  map_left M hM :=
    Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso r T).inv _
      (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_associatedModule_schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left) M hM)
  cokernel_mem f hM hM' := by
    have := hM
    have := hM'
    exact Stacks.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel f
  of_iso_left e h := Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso e h
  of_iso_right e h := (SheafOfModules.isQuasicoherent _).prop_of_iso e h

/-! ### The reading of `F_T` is `𝒪^{⊕ r}` -/

/-- The morphism `X_T ⟶ X` read on `h_{ℙⁿ_T}` is the morphism of algebraic spaces represented by
`ℙⁿ_T ⟶ ℙⁿ_ℤ`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso_hom_sourceProjection_eq_representedSpaceMap
    (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y) :
    (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso r T).hom ≫ (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).sourceProjection T =
      Stacks.AlgebraicGeometry.Space.representedSpaceMap B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteMap B n (Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase B T.left)) :=
  Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso_hom_sourceProjection T

variable (r) in
/-- **The reading of `F_T` on `ℙⁿ_T` is `𝒪^{⊕ r}`.**  The free module of `ℙⁿ_T` is the pullback
of that of `ℙⁿ_ℤ`, which is the Zariski reading of `F` (Stacks 03DX); the Zariski reading commutes
with pullback along `ℙⁿ_T ⟶ ℙⁿ_ℤ`
(`AlgebraicGeometry.Space.representedZariskiModulePullbackIso`), and the pullback of `F` along
`h_{ℙⁿ_T} ⟶ X` is the pullback of `F_T` along `h_{ℙⁿ_T} ≅ X_T`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.siteReadingFreeIso (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y) :
    Stacks.AlgebraicGeometry.ProjectiveQuot.freeModule n r ((𝒯).obj T.left) ≅
      (Stacks.AlgebraicGeometry.ProjectiveQuot.siteReading r T).obj ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).baseChangeModule T) :=
  (Stacks.AlgebraicGeometry.ProjectiveQuot.freeModulePullbackIso n r ((𝒯).map (Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase B T.left))).symm ≪≫
    (Scheme.Modules.pullback (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map (Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase B T.left)))).mapIso
      (Stacks.AlgebraicGeometry.Space.representedZariskiModuleQuasicoherentSchemeIso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteBase B n)
        ⟨Stacks.AlgebraicGeometry.ProjectiveQuot.freeModule n r Stacks.AlgebraicGeometry.integerBase, Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherent_freeModule n r _⟩).symm ≪≫
    Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackIso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteMap B n (Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase B T.left))
      (Functor.relativelyRepresentable.map yoneda _) (Stacks.AlgebraicGeometry.ProjectiveQuot.siteFreeModuleQcoh B n r).obj
      (Stacks.AlgebraicGeometry.ProjectiveQuot.siteFreeModuleQcoh B n r).property ≪≫
    ((Stacks.AlgebraicGeometry.Space.representedSpaceModulesEquivalence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)).inverse ⋙
      Stacks.AlgebraicGeometry.SmallEtale.restrictModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left)) (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left).left.property).mapIso
      ((Stacks.AlgebraicGeometry.Space.modulePullbackTriangle B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso_hom_sourceProjection_eq_representedSpaceMap T)).app
          (Stacks.AlgebraicGeometry.ProjectiveQuot.siteFreeModuleQcoh B n r).obj)

end AlgebraicGeometry.ProjectiveQuot

end
