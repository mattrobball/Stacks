module

public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SiteReadingConditions

/-!
# The quotients of the site Quot functor of `𝒪^{⊕ r}/ℙⁿ_ℤ/ℤ` are the scheme-level ones

For a test scheme `T` of the Quot situation `𝒪^{⊕ r}/ℙⁿ_ℤ/ℤ` on the big fppf site
(`AlgebraicGeometry.ProjectiveQuot.quotSituation`), the members of `Quot_{F/X/B}(T)` of
Stacks 09TR — quotients of `F_T` that are quasi-coherent, of finite presentation, flat over `T` and
with support proper over `T` — correspond to the members of
`AlgebraicGeometry.ProjectiveQuot.families n r T`: quotients of `𝒪^{⊕ r}` on the scheme `ℙⁿ_T` of
finite presentation and flat over `T`.  The correspondence reads a quotient on `ℙⁿ_T`
(`AlgebraicGeometry.ProjectiveQuot.siteReading`), and the quotient of `𝒪^{⊕ r}` it produces is
the reading of the quotient of `F_T`.  The proper-support condition is automatic, `ℙⁿ_T ⟶ T`
being proper.

## Main definitions

* `AlgebraicGeometry.ProjectiveQuot.properlySupportedQuotientsEquiv`: the correspondence over a
  test scheme.
* `AlgebraicGeometry.ProjectiveQuot.quotFamilyOverEquiv`: the same over a scheme of the site,
  the morphism to the base being unique.

## Main results

* `AlgebraicGeometry.ProjectiveQuot.mem_properlySupportedQuotients_iff`: the conditions of
  Stacks 09TR are the conditions of `AlgebraicGeometry.ProjectiveQuot.families`.
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.hasCokernel_modules
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProjectiveQuot

universe u

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {n r : ℕ}

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

section TestScheme

variable (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y)

/-- `F_T` is quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherentOnSite_baseChangeModule :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).baseChangeModule T)) :=
  Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase _ _ (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).quasicoherent

/-- The subobject of `𝒪^{⊕ r}` on `ℙⁿ_T` corresponding to a subobject of `F_T`: the kernel of
`𝒪^{⊕ r} ≅ (F_T)_{ℙⁿ_T} ⟶ (F_T/K)_{ℙⁿ_T}`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.schemeSubobject (K : Subobject ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).baseChangeModule T)) :
    Subobject (Stacks.AlgebraicGeometry.ProjectiveQuot.freeModule n r ((𝒯).obj T.left)) :=
  Stacks.CategoryTheory.Adjunction.QuotientCorrespondence.rightSubobject (Stacks.AlgebraicGeometry.ProjectiveQuot.siteReadingFreeIso r T) K

/-- The quotient of `𝒪^{⊕ r}` by the corresponding subobject is the reading on `ℙⁿ_T` of the
quotient of `F_T`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.schemeSubobjectCokernelIso (K : Subobject ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).baseChangeModule T))
    (hK : (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow))) :
    cokernel (Stacks.AlgebraicGeometry.ProjectiveQuot.schemeSubobject T K).arrow ≅ (Stacks.AlgebraicGeometry.ProjectiveQuot.siteReading r T).obj (cokernel K.arrow) :=
  (Stacks.AlgebraicGeometry.ProjectiveQuot.quotientCorrespondence_siteReadingAdjunction T).rightCokernelIso
    (Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherentOnSite_baseChangeModule T) (Stacks.AlgebraicGeometry.ProjectiveQuot.siteReadingFreeIso r T) K hK

/-- **The quasi-coherent quotients of `F_T` and of `𝒪^{⊕ r}` on `ℙⁿ_T` correspond.** -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.qcohQuotientEquiv :
    {K : Subobject ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).baseChangeModule T) //
        (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow))} ≃
      {K' : Subobject (Stacks.AlgebraicGeometry.ProjectiveQuot.freeModule n r ((𝒯).obj T.left)) //
        SheafOfModules.IsQuasicoherent (cokernel K'.arrow)} :=
  haveI := Stacks.AlgebraicGeometry.ProjectiveQuot.isIso_siteReadingAdjunction_counit_app T _ (Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherentOnSite_baseChangeModule T)
  (Stacks.AlgebraicGeometry.ProjectiveQuot.quotientCorrespondence_siteReadingAdjunction T).subobjectEquiv
    (Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherentOnSite_baseChangeModule T) (Stacks.AlgebraicGeometry.ProjectiveQuot.siteReadingFreeIso r T)

/-- The subobject of `𝒪^{⊕ r}` that `qcohQuotientEquiv` assigns to `K` is `schemeSubobject T K`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.qcohQuotientEquiv_apply_coe
    (K : {K : Subobject ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).baseChangeModule T) //
      (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow))}) :
    (Stacks.AlgebraicGeometry.ProjectiveQuot.qcohQuotientEquiv T K).val = Stacks.AlgebraicGeometry.ProjectiveQuot.schemeSubobject T K.val :=
  rfl

/-- **The conditions of Stacks 09TR are the conditions of `families`.**  For a subobject `K` of
`F_T` with quasi-coherent quotient, the quotient is of finite presentation, flat over `T` and with
support proper over `T` exactly when the corresponding quotient of `𝒪^{⊕ r}` on `ℙⁿ_T` is of
finite presentation and flat over `T`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.mem_properlySupportedQuotients_iff
    (K : Subobject ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).baseChangeModule T))
    (hK : (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow))) :
    K ∈ (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).properlySupportedQuotients T ↔
      Stacks.AlgebraicGeometry.ProjectiveQuot.schemeSubobject T K ∈ Stacks.AlgebraicGeometry.ProjectiveQuot.families n r ((𝒯).obj T.left) := by
  let e := Stacks.AlgebraicGeometry.ProjectiveQuot.schemeSubobjectCokernelIso T K hK
  have hfp : Stacks.SheafOfModules.IsFinitePresentationOnSite (cokernel K.arrow) ↔
      (cokernel (Stacks.AlgebraicGeometry.ProjectiveQuot.schemeSubobject T K).arrow).IsFinitePresentation :=
    (Stacks.AlgebraicGeometry.ProjectiveQuot.isFinitePresentationOnSite_iff_siteReading T _ hK).trans
      ⟨fun h => Stacks.SheafOfModules.IsFinitePresentation.of_iso h e.symm,
        fun h => Stacks.SheafOfModules.IsFinitePresentation.of_iso h e⟩
  have hfl : Stacks.AlgebraicGeometry.Space.IsFlatOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space T).property ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).projection T).hom
        (cokernel K.arrow) ↔
      Stacks.AlgebraicGeometry.IsFlatOver
        (Stacks.AlgebraicGeometry.projectiveSpaceOver n ((𝒯).obj T.left) ↘ (𝒯).obj T.left).toLRSHom.toShHom
        (cokernel (Stacks.AlgebraicGeometry.ProjectiveQuot.schemeSubobject T K).arrow) :=
    (Stacks.AlgebraicGeometry.ProjectiveQuot.isFlatOver_iff_siteReading T _ hK).trans
      (forall_congr' fun x => (Stacks.AlgebraicGeometry.flatOverAt_iff_of_iso _ e x).symm)
  constructor
  · rintro ⟨⟨⟨_, hflat⟩, hfp'⟩, _⟩
    exact ⟨hfp.1 hfp', hfl.1 hflat⟩
  · rintro ⟨hfp', hflat⟩
    have := hfp.2 hfp'
    exact ⟨⟨⟨hK, hfl.2 hflat⟩, this⟩, Stacks.AlgebraicGeometry.ProjectiveQuot.isProperlySupportedOver_of_isFinitePresentationOnSite T _⟩

/-- The quotient of a member of `families` is quasi-coherent, being of finite presentation. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherent_of_mem_families {K' : Subobject (Stacks.AlgebraicGeometry.ProjectiveQuot.freeModule n r ((𝒯).obj T.left))}
    (h : K' ∈ Stacks.AlgebraicGeometry.ProjectiveQuot.families n r ((𝒯).obj T.left)) :
    SheafOfModules.IsQuasicoherent (cokernel K'.arrow) :=
  have : (Stacks.AlgebraicGeometry.ProjectiveQuot.quotient K').IsFinitePresentation := h.1
  Stacks.Modules.isQuasicoherent_of_isFinitePresentation (Stacks.AlgebraicGeometry.ProjectiveQuot.quotient K')

/-- **`Quot_{F/X/B}(T)` of Stacks 09TR is `families n r T`** for the Quot situation of
`𝒪^{⊕ r}/ℙⁿ_ℤ/ℤ`, through the reading on `ℙⁿ_T`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.properlySupportedQuotientsEquiv :
    (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).properlySupportedQuotients T ≃ Stacks.AlgebraicGeometry.ProjectiveQuot.families n r ((𝒯).obj T.left) where
  toFun K := ⟨Stacks.AlgebraicGeometry.ProjectiveQuot.schemeSubobject T K.val,
    (Stacks.AlgebraicGeometry.ProjectiveQuot.mem_properlySupportedQuotients_iff T K.val K.property.1.1.1).1 K.property⟩
  invFun K' := ⟨((Stacks.AlgebraicGeometry.ProjectiveQuot.qcohQuotientEquiv T).symm
      ⟨K'.val, Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherent_of_mem_families T K'.property⟩).val, by
    set K := (Stacks.AlgebraicGeometry.ProjectiveQuot.qcohQuotientEquiv T).symm ⟨K'.val, Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherent_of_mem_families T K'.property⟩
    have hK : Stacks.AlgebraicGeometry.ProjectiveQuot.schemeSubobject T K.val = K'.val :=
      congrArg Subtype.val ((Stacks.AlgebraicGeometry.ProjectiveQuot.qcohQuotientEquiv T).apply_symm_apply _)
    exact (Stacks.AlgebraicGeometry.ProjectiveQuot.mem_properlySupportedQuotients_iff T K.val K.property).2 (hK ▸ K'.property)⟩
  left_inv K := Subtype.ext (by
    have h :=
      congrArg Subtype.val ((Stacks.AlgebraicGeometry.ProjectiveQuot.qcohQuotientEquiv T).symm_apply_apply ⟨K.val, K.property.1.1.1⟩)
    exact h)
  right_inv K' := Subtype.ext (by
    have h := congrArg Subtype.val
      ((Stacks.AlgebraicGeometry.ProjectiveQuot.qcohQuotientEquiv T).apply_symm_apply
        ⟨K'.val, Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherent_of_mem_families T K'.property⟩)
    exact h)

/-- The member of `families` that `properlySupportedQuotientsEquiv` assigns to `K` is
`schemeSubobject T K`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.properlySupportedQuotientsEquiv_apply_coe
    (K : (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).properlySupportedQuotients T) :
    (Stacks.AlgebraicGeometry.ProjectiveQuot.properlySupportedQuotientsEquiv T K).val = Stacks.AlgebraicGeometry.ProjectiveQuot.schemeSubobject T K.val :=
  rfl

end TestScheme

/-! ### Over a scheme of the site -/

/-- A scheme of the site, read as a test scheme of the Quot situation through its unique morphism
to the base. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.siteTestScheme (T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y :=
  CostructuredArrow.mk (Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase B T))

/-- Over a scheme of the site, a section of the Quot presheaf is a member of `Quot_{F/X/B}` of the
canonical test scheme: the morphism to the base it lies over is unique. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.quotFamilyOverEquivProperlySupported (T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    Stacks.AlgebraicGeometry.Space.QuotFamilyOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r) T ≃
      (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).properlySupportedQuotients (Stacks.AlgebraicGeometry.ProjectiveQuot.siteTestScheme T) :=
  (Equiv.ofBijective (fun K => (⟨Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase B T), K.val, K.property⟩ :
      Stacks.AlgebraicGeometry.Space.QuotFamilyOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r) T)) ⟨fun a b h => by
        injection h with h1 h2
        exact Subtype.ext h2, by
        rintro ⟨b, K, hK⟩
        obtain rfl : b = Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase B T) :=
          (Stacks.AlgebraicGeometry.ProjectiveQuot.subsingleton_hom_schemeSpace_siteBase B _).elim _ _
        exact ⟨⟨K, hK⟩, rfl⟩⟩).symm

/-- **Over a scheme `T` of the site, the Quot presheaf of `𝒪^{⊕ r}/ℙⁿ_ℤ/ℤ` is
`families n r T`.** -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.quotFamilyOverEquiv (T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    Stacks.AlgebraicGeometry.Space.QuotFamilyOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r) T ≃ Stacks.AlgebraicGeometry.ProjectiveQuot.families n r ((𝒯).obj T) :=
  (Stacks.AlgebraicGeometry.ProjectiveQuot.quotFamilyOverEquivProperlySupported T).trans
    (Stacks.AlgebraicGeometry.ProjectiveQuot.properlySupportedQuotientsEquiv (Stacks.AlgebraicGeometry.ProjectiveQuot.siteTestScheme T))

end AlgebraicGeometry.ProjectiveQuot

end
