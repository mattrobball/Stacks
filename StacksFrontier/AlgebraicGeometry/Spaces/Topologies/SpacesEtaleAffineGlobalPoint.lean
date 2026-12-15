module

public import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.BigFppfPushforwardQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.BigFppfModuleUnit
public import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.BigFppfQuasicoherentHomologyCohomology
public import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.BigFppfFlatAffineSchemesOver
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DenseSubsiteBaseChangePresentation
public import StacksFrontier.CategoryTheory.Sites.Localization.SheavesOverTerminal
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSiteGlobalPoint

/-!
# The ringed point of global sections of an affine algebraic space

Let `T` be a big fppf site of algebraic spaces over a scheme `S` and `X` an object of `T` which is
the algebraic space of an affine scheme `V₀`, with ring `A = Γ(X, 𝒪_X)`. This file studies the
morphism of ringed sites

`p : (X_{spaces,étale}, 𝒪_X) ⟶ (pt, A)`

of `AlgebraicGeometry.RingedSite.toGlobalPoint`, at the final object of `X_{spaces,étale}`
presented by `V₀`. Its pullback `p^*` is the associated module functor `M ↦ M^a`, which on an
affine scheme `U` étale over `X` is `M ⊗_A 𝒪(U)` (Stacks 03DX). The facts proved are those of
Stacks 03DX (2) and of the exactness of `M ↦ M^a`:

* `p^*` is exact, the ring maps `A ⟶ 𝒪(U)` being flat for affine `U` étale over `X`;
* the unit `M ⟶ Γ(X, p^*M)` is invertible;
* the counit `p^*Γ(X, 𝓕) ⟶ 𝓕` is invertible for every quasi-coherent `𝓕`.

`M ↦ M^a` is `Stacks.DenseSubsiteBaseChange.associatedSheaf` on the dense subsite of the affine
schemes étale over `X`.

## Main definitions

* `AlgebraicGeometry.BigFppfSpaceSite.affinePoint`: the final object of `X_{spaces,étale}`
  presented by `V₀`.
* `AlgebraicGeometry.BigFppfSpaceSite.affineAssociated`: `M ↦ M^a`, from modules over the ring of
  sections over `affinePoint` to modules on `X_{spaces,étale}`.
* `AlgebraicGeometry.BigFppfSpaceSite.affinePointHom`: the morphism `p` to the ringed point.

## Main results

* `AlgebraicGeometry.BigFppfSpaceSite.affineAssociatedAdjunction`: `M ↦ M^a` is left adjoint to
  sections over `affinePoint`, and `affineAssociatedFullyFaithful`: it is fully faithful.
* `AlgebraicGeometry.BigFppfSpaceSite.preservesFiniteLimits_affineAssociated`: it is exact.
* `AlgebraicGeometry.BigFppfSpaceSite.exists_iso_affineAssociated_of_isQuasicoherentOnSite`:
  every quasi-coherent module is some `M^a`.
* `AlgebraicGeometry.BigFppfSpaceSite.isIso_affinePointHom_unit`,
  `AlgebraicGeometry.BigFppfSpaceSite.isIso_affinePointHom_counit_app`: the unit of `p^* ⊣ p_*`
  is invertible, and the counit is invertible at quasi-coherent modules.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.DenseSubsiteBaseChange Stacks.DenseSubsiteModules

universe u

namespace Stacks.TerminalBaseChange

variable {C : Type*} [Category C] {X : C} (hX : IsTerminal X)

/-- Flatness of the ring maps out of the terminal object is unchanged along an equality of
presheaves of rings. -/
theorem flat_rho_iff_of_eq {O O' : Cᵒᵖ ⥤ RingCat.{u}} [CommSections O] [CommSections O']
    (h : O = O') (Y : Cᵒᵖ) : (rho O hX Y).Flat ↔ (rho O' hX Y).Flat := by
  subst h
  rfl

/-- **Base change along flat ring maps is exact**: if every ring map out of the terminal object
is flat, the base change presheaf `M ↦ (U ↦ O(U) ⊗ M)` preserves finite limits. -/
theorem preservesFiniteLimits_baseChangePresheaf_of_flat (O : Cᵒᵖ ⥤ RingCat.{u})
    [CommSections O] (hflat : ∀ Y : Cᵒᵖ, (rho O hX Y).Flat) :
    PreservesFiniteLimits (baseChangePresheaf.{u} O hX) := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦
    ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _ (fun Y ↦ ?_)⟩⟩⟩⟩
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (hflat Y)
  exact (IsLimit.postcomposeHomEquiv (Functor.isoWhiskerLeft K
      (baseChangeEvaluationIso.{u} O hX Y)).symm _).symm
    (IsLimit.ofIsoLimit (isLimitOfPreserves (ModuleCat.extendScalars.{u, u, u} (rho O hX Y)) hc)
      (Cone.ext (Iso.refl _) (fun _ ↦ rfl)))

end Stacks.TerminalBaseChange

namespace Stacks.DenseSubsiteBaseChange

variable {C : Type*} [Category C] {C' : Type*} [Category C']
  {J : GrothendieckTopology C} {K : GrothendieckTopology C'}
  {v : C ⥤ C'} [v.IsDenseSubsite J K]
  {R : Sheaf K RingCat.{u}} [Stacks.TerminalBaseChange.CommSections (ringRestriction J K v R).obj]
  {X : C} {hX : IsTerminal X} (h : BaseChangeIsSheaf J K v R hX)

/-- **The base change sheaf on a dense subsite is exact** when the ring maps out of the terminal
object are flat. -/
theorem preservesFiniteLimits_baseChangeSheaf_of_flat
    (hflat : ∀ Y : Cᵒᵖ, (Stacks.TerminalBaseChange.rho (ringRestriction J K v R).obj hX Y).Flat) :
    PreservesFiniteLimits (baseChangeSheaf h) := by
  have := Stacks.TerminalBaseChange.preservesFiniteLimits_baseChangePresheaf_of_flat hX _ hflat
  have : PreservesFiniteLimits (baseChangeSheaf h ⋙ SheafOfModules.forget.{u} _) :=
    inferInstanceAs (PreservesFiniteLimits
      (Stacks.TerminalBaseChange.baseChangePresheaf.{u} (ringRestriction J K v R).obj hX))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (SheafOfModules.forget.{u} _)

/-- **`M ↦ M^a` is exact** when the ring maps out of the terminal object are flat. -/
theorem preservesFiniteLimits_associatedSheaf_of_flat
    [(v.sheafPushforwardContinuous AddCommGrpCat.{u} J K).IsEquivalence]
    (hflat : ∀ Y : Cᵒᵖ, (Stacks.TerminalBaseChange.rho (ringRestriction J K v R).obj hX Y).Flat) :
    PreservesFiniteLimits (associatedSheaf h) := by
  have := preservesFiniteLimits_baseChangeSheaf_of_flat h hflat
  exact comp_preservesFiniteLimits _ _

end Stacks.DenseSubsiteBaseChange

namespace AlgebraicGeometry.BigFppfSpaceSite

open _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.EtaleAffineSchemesOver

variable {S : Scheme.{u}} (T : Stacks.AlgebraicGeometry.BigFppfSpaceSite S) (X : T.Spaces)

/-- The ring sheaf of the ringed spaces-étale site of `X`. -/
abbrev _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.spacesEtaleRing :
    Sheaf (Stacks.AlgebraicGeometry.Space.SpacesEtale.topology T.schemeSite S T.scheme_mem X) RingCat.{u + 1} :=
  Stacks.SheafOfModules.Tensor.ringSheaf
    (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedSite T.schemeSite S T.scheme_mem X).O

/-- **Modules on `X_{spaces,étale}` are modules on its slice at the final object.** -/
def _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.finalSliceModuleEquivalence :
    SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.spacesEtaleRing T X) ≌
      SheafOfModules.{u + 1} (sliceRingSheaf (W := Stacks.AlgebraicGeometry.Space.SpacesEtale.final T.schemeSite S
        T.scheme_mem X)) :=
  haveI := Stacks.CategoryTheory.GrothendieckTopology.isDenseSubsite_overForget
    (Stacks.AlgebraicGeometry.Space.SpacesEtale.topology T.schemeSite S T.scheme_mem X)
    (Stacks.AlgebraicGeometry.Space.SpacesEtale.final_isTerminal T.schemeSite S T.scheme_mem X)
  moduleRestrictionEquivalence _ _ (Over.forget (Stacks.AlgebraicGeometry.Space.SpacesEtale.final T.schemeSite S
    T.scheme_mem X)) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.spacesEtaleRing T X)

variable {X} (V₀ : T.Schemes)
  (hV₀ : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme T.schemeSite S T.scheme_mem).obj V₀))
  (e : (Stacks.AlgebraicGeometry.schemeSpaceFunctor T.schemeSite S T.scheme_mem).obj V₀ ≅ X)

/-- The affine scheme `V₀`, as the terminal affine scheme étale over the final object. -/
abbrev _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineChartTerminal :
    Stacks.AlgebraicGeometry.BigFppfSpaceSite.EtaleAffineSchemesOver (Stacks.AlgebraicGeometry.Space.SpacesEtale.final T.schemeSite S T.scheme_mem X) :=
  ofIso V₀ hV₀ e

/-- **The final object of `X_{spaces,étale}` presented by `V₀`**: the algebraic space of `V₀`,
étale over `X` through the identification `e`. -/
abbrev _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePoint : Stacks.AlgebraicGeometry.Space.SpacesEtale T.schemeSite S T.scheme_mem X :=
  ((toSmallSlice (Stacks.AlgebraicGeometry.Space.SpacesEtale.final T.schemeSite S T.scheme_mem X)).obj
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineChartTerminal T V₀ hV₀ e)).left

/-- `affinePoint` is final in `X_{spaces,étale}`. -/
def _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.isTerminal_affinePoint : IsTerminal (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePoint T V₀ hV₀ e) :=
  (Stacks.AlgebraicGeometry.Space.SpacesEtale.final_isTerminal T.schemeSite S T.scheme_mem X).ofIso
    (ObjectProperty.isoMk _ (Over.isoMk (show (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePoint T V₀ hV₀ e).obj.left ≅
      (Stacks.AlgebraicGeometry.Space.SpacesEtale.final T.schemeSite S T.scheme_mem X).obj.left from e)
      (by rfl))).symm

/-- **The associated module `M ↦ M^a`** on `X_{spaces,étale}`, for a module `M` over the ring of
sections over `affinePoint`: on an affine scheme `U` étale over `X` its sections are
`𝒪(U) ⊗ M`. -/
def _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociated :
    ModuleCat.{u + 1} ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.spacesEtaleRing T X).obj.obj (op (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePoint T V₀ hV₀ e))) ⥤
      SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.spacesEtaleRing T X) :=
  associatedSheaf (baseChangeIsSheaf (W := Stacks.AlgebraicGeometry.Space.SpacesEtale.final T.schemeSite S T.scheme_mem X)
    V₀ hV₀ e) ⋙ (Stacks.AlgebraicGeometry.BigFppfSpaceSite.finalSliceModuleEquivalence T X).inverse

/-- **`M ↦ M^a` is left adjoint to sections over `affinePoint`.** -/
def _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociatedAdjunction :
    Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociated T V₀ hV₀ e ⊣
      SheafOfModules.evaluation (Stacks.AlgebraicGeometry.BigFppfSpaceSite.spacesEtaleRing T X) (op (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePoint T V₀ hV₀ e)) :=
  ((associatedSheafAdj (baseChangeIsSheaf
    (W := Stacks.AlgebraicGeometry.Space.SpacesEtale.final T.schemeSite S T.scheme_mem X) V₀ hV₀ e)).comp
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.finalSliceModuleEquivalence T X).symm.toAdjunction).ofNatIsoRight
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))

/-- **`M ↦ M^a` is fully faithful.** -/
def _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociatedFullyFaithful : (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociated T V₀ hV₀ e).FullyFaithful :=
  (associatedSheafFullyFaithful (baseChangeIsSheaf
    (W := Stacks.AlgebraicGeometry.Space.SpacesEtale.final T.schemeSite S T.scheme_mem X) V₀ hV₀ e)).comp
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.finalSliceModuleEquivalence T X).fullyFaithfulInverse

/-! ### Exactness of `M ↦ M^a` -/

section Flat

variable {T} {W : Stacks.AlgebraicGeometry.Space.SpacesEtale T.schemeSite S T.scheme_mem X}
  (e' : (Stacks.AlgebraicGeometry.schemeSpaceFunctor T.schemeSite S T.scheme_mem).obj V₀ ≅ W.obj.left)

/-- **An affine scheme étale over `X` is étale over `V₀`**: the morphism of schemes underlying
the unique map to the terminal affine scheme étale over `W` is étale. -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.etale_from_isTerminalOfIso (A : Stacks.AlgebraicGeometry.BigFppfSpaceSite.EtaleAffineSchemesOver W) :
    Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme T.schemeSite S T.scheme_mem).map
      ((isTerminalOfIso V₀ hV₀ e').from A).hom.hom.left) := by
  let φ := ((isTerminalOfIso V₀ hV₀ e').from A).hom.hom.left
  have het : Stacks.AlgebraicGeometry.Space.IsEtale T.schemeSite S T.scheme_mem (yoneda.map φ) :=
    Stacks.AlgebraicGeometry.Space.isEtale_of_isEtale_over T.schemeSite S T.scheme_mem
      ((Stacks.AlgebraicGeometry.schemeSpaceFunctor T.schemeSite S T.scheme_mem).obj A.obj.obj.left).property
      ((Stacks.AlgebraicGeometry.schemeSpaceFunctor T.schemeSite S T.scheme_mem).obj V₀).property X.property
      (yoneda.map φ) _ _ A.property (ofIso V₀ hV₀ e').property
      (congrArg (fun k ↦ (k ≫ W.obj.hom).hom)
        (CostructuredArrow.w ((isTerminalOfIso V₀ hV₀ e').from A).hom.hom))
  exact (Stacks.AlgebraicGeometry.Space.presheaf_yoneda_map_etale_iff T.schemeSite S T.scheme_mem φ).1
    ((Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda T.schemeSite S T.scheme_mem (yoneda.map φ)).1 het)

/-- **The ring maps of the base change are flat**: for an affine scheme `U` étale over `W`, the
ring of `U` is flat over the ring of `V₀`. -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.flat_rho_isTerminalOfIso (Y : (Stacks.AlgebraicGeometry.BigFppfSpaceSite.EtaleAffineSchemesOver W)ᵒᵖ) :
    (Stacks.TerminalBaseChange.rho (ringPresheaf (W := W)) (isTerminalOfIso V₀ hV₀ e') Y).Flat := by
  have : Stacks.TerminalBaseChange.CommSections
      ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.IsEtaleAffineSchemeOver W).ι.op ⋙ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringPresheaf (T := T) (V := W.obj)) :=
    ⟨fun U ↦ Stacks.TerminalBaseChange.CommSections.mul_comm
      (O := Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringPresheaf (T := T) (V := W.obj)) _⟩
  refine (Stacks.TerminalBaseChange.flat_rho_iff_of_eq (isTerminalOfIso V₀ hV₀ e')
    (O' := (Stacks.AlgebraicGeometry.BigFppfSpaceSite.IsEtaleAffineSchemeOver W).ι.op ⋙ Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.ringPresheaf (T := T) (V := W.obj))
    rfl Y).2 ?_
  have := Stacks.AlgebraicGeometry.BigFppfSpaceSite.etale_from_isTerminalOfIso V₀ hV₀ e' Y.unop
  exact Stacks.AlgebraicGeometry.BigFppfSpaceSite.AffineSchemesOver.flat_ringFunctor_map_of_flat
    ((isTerminalOfIso V₀ hV₀ e').from Y.unop).hom inferInstance

/-- **`M ↦ M^a` on the slice at `W` is exact.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.preservesFiniteLimits_associatedSheaf_isTerminalOfIso :
    PreservesFiniteLimits (associatedSheaf (baseChangeIsSheaf (W := W) V₀ hV₀ e')) :=
  preservesFiniteLimits_associatedSheaf_of_flat _ (Stacks.AlgebraicGeometry.BigFppfSpaceSite.flat_rho_isTerminalOfIso V₀ hV₀ e')

end Flat

/-- **`M ↦ M^a` is exact.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.preservesFiniteLimits_affineAssociated :
    PreservesFiniteLimits (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociated T V₀ hV₀ e) := by
  have h₁ := Stacks.AlgebraicGeometry.BigFppfSpaceSite.preservesFiniteLimits_associatedSheaf_isTerminalOfIso V₀ hV₀
    (W := Stacks.AlgebraicGeometry.Space.SpacesEtale.final T.schemeSite S T.scheme_mem X) e
  have := (Stacks.AlgebraicGeometry.BigFppfSpaceSite.finalSliceModuleEquivalence T X).toAdjunction.rightAdjoint_preservesLimits
  have h₂ : PreservesFiniteLimits (Stacks.AlgebraicGeometry.BigFppfSpaceSite.finalSliceModuleEquivalence T X).inverse := inferInstance
  exact @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ h₁ h₂

/-! ### Quasi-coherent modules are associated modules -/

section Quasicoherent

variable {T} {W : Stacks.AlgebraicGeometry.Space.SpacesEtale T.schemeSite S T.scheme_mem X}
  (e' : (Stacks.AlgebraicGeometry.schemeSpaceFunctor T.schemeSite S T.scheme_mem).obj V₀ ≅ W.obj.left)

/-- **Over an affine object `W` of the spaces-étale site, the direct image `a_{X,*}H` of a locally
presented module is `M^a`** for its module `M` of sections over `W`. -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.nonempty_iso_associatedSheaf_pushforward_over
    (H : SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.bigFppfRingSheaf T X))
    (hH : ∀ Z : Stacks.AlgebraicGeometry.BigFppfSpaceOver T X,
      Sieve.generate (fun (Z' : Stacks.AlgebraicGeometry.BigFppfSpaceOver T X) (_ : Z' ⟶ Z) ↦
        (Stacks.SheafOfModules.HasGlobalPresentation (H.over Z'))) ∈ Stacks.AlgebraicGeometry.BigFppfSpaceOver.topology T X Z) :
    ∃ M, Nonempty ((((Stacks.AlgebraicGeometry.BigFppfSpaceSite.fppfToSpacesEtaleRingedSiteHom T X).toRingedToposSiteHom.pushforwardTopos.obj
        H).over W) ≅ (associatedSheaf (baseChangeIsSheaf V₀ hV₀ e')).obj M) := by
  let hs := baseChangeIsSheaf V₀ hV₀ e'
  let N := pushforwardRestriction (W := W) H
  have hc : IsIso (Stacks.TerminalBaseChange.baseChangeComparison.{u + 1} (ringPresheaf (W := W))
      (isTerminalOfIso V₀ hV₀ e') N.val) :=
    Stacks.TerminalBaseChange.isIso_baseChangeComparison_of_forall _ _ _ (fun U ↦ by
      have h := isIso_restrictionBaseChange_pushforwardRestriction V₀ hV₀ e' H hH
        ((isTerminalOfIso V₀ hV₀ e').from U.unop)
      convert h using 2 <;> rfl)
  let M := N.val.obj (op (ofIso V₀ hV₀ e'))
  let i₁ : (Stacks.DenseSubsiteBaseChange.baseChangeSheaf hs).obj M ≅ N :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso
      (@asIso _ _ _ _ (Stacks.TerminalBaseChange.baseChangeComparison.{u + 1}
        (ringPresheaf (W := W)) (isTerminalOfIso V₀ hV₀ e') N.val) hc)
  let E := Stacks.DenseSubsiteModules.moduleRestrictionEquivalence
    (topology W)
    ((Stacks.AlgebraicGeometry.Space.SpacesEtale.topology T.schemeSite S T.scheme_mem X).over W) (toSmallSlice W)
    sliceRingSheaf
  exact ⟨M, ⟨E.unitIso.app _ ≪≫ E.inverse.mapIso i₁.symm⟩⟩

/-- `M^a` on the slice at `W` has a global presentation. -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.hasGlobalPresentation_associatedSheaf_isTerminalOfIso (M) :
    (Stacks.SheafOfModules.HasGlobalPresentation ((associatedSheaf (baseChangeIsSheaf V₀ hV₀ e')).obj M)) := by
  obtain ⟨p⟩ := nonempty_presentation_associatedSheaf (baseChangeIsSheaf V₀ hV₀ e')
    (isTerminal_toSmallSlice_ofIso V₀ hV₀ e') M
  exact Stacks.SheafOfModules.HasGlobalPresentation.of_presentation' p

end Quasicoherent

/-- **Every quasi-coherent module on the spaces-étale site of the affine `X` is some `M^a`**
(Stacks 03DX (2)). -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.exists_iso_affineAssociated_of_isQuasicoherentOnSite
    (N : SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.spacesEtaleRing T X)) (hN : (Stacks.SheafOfModules.IsQuasicoherentOnSite N)) :
    ∃ M, Nonempty (N ≅ (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociated T V₀ hV₀ e).obj M) := by
  let a := (Stacks.AlgebraicGeometry.BigFppfSpaceSite.fppfToSpacesEtaleRingedSiteHom T X).toRingedToposSiteHom
  have := Stacks.AlgebraicGeometry.BigFppfSpaceSite.isIso_unit_app_of_isQuasicoherentOnSite N
  obtain ⟨M, ⟨i⟩⟩ := Stacks.AlgebraicGeometry.BigFppfSpaceSite.nonempty_iso_associatedSheaf_pushforward_over V₀ hV₀
    (W := Stacks.AlgebraicGeometry.Space.SpacesEtale.final T.schemeSite S T.scheme_mem X) e (a.pullbackTopos.obj N)
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.generate_hasGlobalPresentation_pullback_mem N)
  let E := Stacks.AlgebraicGeometry.BigFppfSpaceSite.finalSliceModuleEquivalence T X
  exact ⟨M, ⟨asIso (a.pullbackPushforwardAdjunctionTopos.unit.app N) ≪≫
    E.unitIso.app _ ≪≫ E.inverse.mapIso (Iso.refl _ ≪≫ i)⟩⟩

/-- **`M^a` is quasi-coherent.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.isQuasicoherentOnSite_affineAssociated_obj
    (M : ModuleCat.{u + 1} ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.spacesEtaleRing T X).obj.obj (op (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePoint T V₀ hV₀ e)))) :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociated T V₀ hV₀ e).obj M)) where
  locally_hasGlobalPresentation U := by
    refine ⟨ULift.{u + 1} PUnit.{1}, fun _ ↦ U, fun _ ↦ 𝟙 U, ?_, fun _ ↦ ?_⟩
    · refine GrothendieckTopology.superset_covering _ (fun Z g _ ↦ ?_)
        (GrothendieckTopology.top_mem _ U)
      rw [Sieve.mem_ofArrows_iff]
      exact ⟨ULift.up PUnit.unit, g, by simp⟩
    · exact Stacks.SheafOfModules.GlobalPresentationTransport.hasGlobalPresentation_overMap _
        ((Stacks.AlgebraicGeometry.Space.SpacesEtale.final_isTerminal T.schemeSite S T.scheme_mem X).from U) <|
        Stacks.SheafOfModules.HasGlobalPresentation.of_iso
        ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.finalSliceModuleEquivalence T X).counitIso.app _).symm
        (Stacks.AlgebraicGeometry.BigFppfSpaceSite.hasGlobalPresentation_associatedSheaf_isTerminalOfIso V₀ hV₀
          (W := Stacks.AlgebraicGeometry.Space.SpacesEtale.final T.schemeSite S T.scheme_mem X) e M)

/-! ### The morphism to the ringed point of global sections -/

/-- **The morphism `p : (X_{spaces,étale}, 𝒪_X) ⟶ (pt, Γ(X, 𝒪_X))`** to the ringed point of
global sections, at the final object `affinePoint`. -/
abbrev _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePointHom :
    Stacks.AlgebraicGeometry.RingedToposSiteHom
      (Stacks.AlgebraicGeometry.RingedSite.ringedTopos.{u + 1, u + 1, u + 1}
        (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedSite T.schemeSite S T.scheme_mem X))
      (Stacks.AlgebraicGeometry.RingedSite.ringedTopos.{u + 1, u + 1, u + 1} (Stacks.AlgebraicGeometry.RingedSite.globalPoint
        (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedSite T.schemeSite S T.scheme_mem X) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePoint T V₀ hV₀ e))) :=
  (Stacks.AlgebraicGeometry.RingedSite.toGlobalPoint (Stacks.AlgebraicGeometry.BigFppfSpaceSite.isTerminal_affinePoint T V₀ hV₀ e)).toRingedToposSiteHom

/-- **The pullback along `p` is `M ↦ M^a`** after evaluation at the point. -/
def _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePointHomPullbackIso :
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePointHom T V₀ hV₀ e).pullbackTopos ≅
      Stacks.AlgebraicGeometry.RingedSite.globalPointEvaluation _ _ ⋙ Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociated T V₀ hV₀ e :=
  Stacks.AlgebraicGeometry.RingedSite.toGlobalPointPullbackIso (Stacks.AlgebraicGeometry.BigFppfSpaceSite.isTerminal_affinePoint T V₀ hV₀ e)
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociatedAdjunction T V₀ hV₀ e) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociatedFullyFaithful T V₀ hV₀ e)

/-- **The pullback along `p` is exact.** -/
instance _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.preservesFiniteLimits_affinePointHom_pullbackTopos :
    PreservesFiniteLimits (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePointHom T V₀ hV₀ e).pullbackTopos := by
  have h₁ := Stacks.AlgebraicGeometry.BigFppfSpaceSite.preservesFiniteLimits_affineAssociated T V₀ hV₀ e
  have h₂ : PreservesFiniteLimits (Stacks.AlgebraicGeometry.RingedSite.globalPointEvaluation
      (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedSite T.schemeSite S T.scheme_mem X) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePoint T V₀ hV₀ e)) := by
    rw [← Stacks.AlgebraicGeometry.RingedSite.globalPointEvaluationEquivalence_functor (Stacks.AlgebraicGeometry.BigFppfSpaceSite.isTerminal_affinePoint T V₀ hV₀ e)
      (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociatedAdjunction T V₀ hV₀ e) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociatedFullyFaithful T V₀ hV₀ e)]
    infer_instance
  have h₃ := @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ h₂ h₁
  exact preservesFiniteLimits_of_natIso (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePointHomPullbackIso T V₀ hV₀ e).symm

/-- The pullback along `p` is right exact, being a left adjoint. -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.preservesFiniteColimits_affinePointHom_pullbackTopos :
    PreservesFiniteColimits (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePointHom T V₀ hV₀ e).pullbackTopos :=
  have :=
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePointHom T V₀ hV₀ e).pullbackPushforwardAdjunctionTopos.leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

attribute [local instance]
  Stacks.AlgebraicGeometry.BigFppfSpaceSite.preservesFiniteColimits_affinePointHom_pullbackTopos

/-- **The unit `M ⟶ p_*p^*M` is invertible.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.isIso_affinePointHom_unit :
    IsIso (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePointHom T V₀ hV₀ e).pullbackPushforwardAdjunctionTopos.unit :=
  Stacks.AlgebraicGeometry.RingedSite.isIso_toGlobalPoint_unit (Stacks.AlgebraicGeometry.BigFppfSpaceSite.isTerminal_affinePoint T V₀ hV₀ e)
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociatedAdjunction T V₀ hV₀ e) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociatedFullyFaithful T V₀ hV₀ e)

/-- **The counit `p^*p_*𝓕 ⟶ 𝓕` is invertible at every quasi-coherent `𝓕`.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.isIso_affinePointHom_counit_app (N : SheafOfModules.{u + 1} (Stacks.AlgebraicGeometry.BigFppfSpaceSite.spacesEtaleRing T X))
    (hN : (Stacks.SheafOfModules.IsQuasicoherentOnSite N)) :
    IsIso ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePointHom T V₀ hV₀ e).pullbackPushforwardAdjunctionTopos.counit.app N) := by
  obtain ⟨M, ⟨i⟩⟩ := Stacks.AlgebraicGeometry.BigFppfSpaceSite.exists_iso_affineAssociated_of_isQuasicoherentOnSite T V₀ hV₀ e N hN
  exact Stacks.AlgebraicGeometry.RingedSite.isIso_toGlobalPoint_counit_app_of_iso (Stacks.AlgebraicGeometry.BigFppfSpaceSite.isTerminal_affinePoint T V₀ hV₀ e)
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociatedAdjunction T V₀ hV₀ e) (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affineAssociatedFullyFaithful T V₀ hV₀ e) N M i

/-- **The pullback `p^*M` is quasi-coherent.** -/
theorem _root_.Stacks.AlgebraicGeometry.BigFppfSpaceSite.isQuasicoherentOnSite_affinePointHom_pullbackTopos_obj
    (M : SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.RingedSite.globalPoint (Stacks.AlgebraicGeometry.Space.spacesEtaleRingedSite T.schemeSite S T.scheme_mem X)
        (Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePoint T V₀ hV₀ e)).O)) :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePointHom T V₀ hV₀ e).pullbackTopos.obj M)) :=
  Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso ((Stacks.AlgebraicGeometry.BigFppfSpaceSite.affinePointHomPullbackIso T V₀ hV₀ e).app M).symm
    (Stacks.AlgebraicGeometry.BigFppfSpaceSite.isQuasicoherentOnSite_affineAssociated_obj T V₀ hV₀ e _)

end AlgebraicGeometry.BigFppfSpaceSite

end
