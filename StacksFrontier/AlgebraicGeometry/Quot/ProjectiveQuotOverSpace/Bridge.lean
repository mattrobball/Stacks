/-
Copyright (c) 2026 Stacks Project Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotOverSpace.Hilbert
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotOverSpace.IsoReading

/-!
# The quotients of `Quot_{F/X/B}(T)` read on `ℙⁿ_T`

Let `F/X/B` be a Quot situation over `Spec ℤ` with a projective frame `X = B × ℙⁿ_ℤ`
(`AlgebraicGeometry.ProjectiveQuotOverSpace.ProjectiveFrame`), and `T` a test scheme over `B`.
The base change `X_T` is the algebraic space of `ℙⁿ_T`, and the reading
`AlgebraicGeometry.ProjectiveQuotOverSpace.reading` of modules on `X_T` on the scheme `ℙⁿ_T` is an
equivalence on quasi-coherent modules (Stacks 03DX).  So the members of `Quot_{F/X/B}(T)` of
Stacks 09TR — quotients of `F_T` that are quasi-coherent, of finite presentation, flat over `T`
and with support proper over `T` — correspond to the quotients of the reading of `F_T` on `ℙⁿ_T`
that are of finite presentation and flat over `T`; the proper-support condition is automatic,
`X_T ⟶ T` being proper as a base change of `ℙⁿ_ℤ ⟶ Spec ℤ`.  The quotient of the reading is the
reading of the quotient, and the same correspondence matches `Quot^P_{F/X/B}(T)` with the
quotients whose fibres have Hilbert polynomial `P`.

## Main definitions

* `AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject`: the submodule of the reading of
  `F_T` corresponding to a submodule of `F_T`.
* `AlgebraicGeometry.ProjectiveQuotOverSpace.properlySupportedQuotientsEquiv`: the
  correspondence for `Quot_{F/X/B}(T)`.
* `AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertQuotientsEquiv`: the correspondence for
  `Quot^P_{F/X/B}(T)`.

## Main results

* `AlgebraicGeometry.ProjectiveQuotOverSpace.mem_properlySupportedQuotients_iff`: the conditions
  of Stacks 09TR are finite presentation and flatness of the quotient read on `ℙⁿ_T`.

## References

* [Stacks Project, Tag 09TR](https://stacks.math.columbia.edu/tag/09TR)
* [Stacks Project, Tag 0DPB](https://stacks.math.columbia.edu/tag/0DPB)
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.hasCokernel_modules
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProjectiveQuotOverSpace

open _root_.Stacks.AlgebraicGeometry.ProjectiveQuot

universe u

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {n : ℕ}
  {D : Stacks.AlgebraicGeometry.Space.QuotSituation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
  (E : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.ProjectiveFrame B n D)

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

/-! ### Proper support is automatic -/

include E in
/-- The projection `X_T ⟶ T` is proper, being a base change of `ℙⁿ_ℤ ⟶ Spec ℤ`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isProper_projection (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y) :
    Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (D.projection T).hom := by
  have hf : Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (quotSituation B n 0).f.hom :=
    (Stacks.AlgebraicGeometry.Space.isProper_yoneda_map_iff B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _).2
      (inferInstanceAs (IsProper (Stacks.AlgebraicGeometry.projectiveSpaceOver n Stacks.AlgebraicGeometry.integerBase ↘ Stacks.AlgebraicGeometry.integerBase)))
  exact (Stacks.AlgebraicGeometry.Space.isProper_isStableUnderBaseChange B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).of_isPullback
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isPullback_space E T) hf

include E in
/-- **Every quotient of finite presentation has support proper over the test scheme**: the
support is closed (Stacks 07TZ) and `X_T ⟶ T` is proper. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isProperlySupportedOver_of_isFinitePresentationOnSite (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y)
    (G : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (D.space T).obj
        (D.space T).property)
    [(Stacks.SheafOfModules.IsFinitePresentationOnSite G)] : D.IsProperlySupportedOver T G := by
  have hcl := Stacks.AlgebraicGeometry.Space.isClosed_supportOfSheaf_of_isFiniteTypeOnSite B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase (D.space T).obj (D.space T).property G
  exact ⟨hcl, Stacks.AlgebraicGeometry.Space.isProperOver_of_isProper B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ _ _ _
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isProper_projection E T) _ hcl⟩

/-! ### The objectwise correspondence -/

section TestScheme

variable (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y)

/-- The reading on `ℙⁿ_T` is the reading along `h_{ℙⁿ_T} ≅ X_T`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading_eq_isoReading : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T = Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isoReading (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E T) :=
  rfl

omit E in
/-- `F_T` is quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_baseChangeModule :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite (D.baseChangeModule T)) :=
  Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase _ _ D.quasicoherent

/-- **The submodule of the reading of `F_T` corresponding to a submodule `K` of `F_T`**: the
kernel of the reading of `F_T ⟶ F_T / K`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject (K : Subobject (D.baseChangeModule T)) :
    Subobject ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).obj (D.baseChangeModule T)) :=
  kernelSubobject ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).map (cokernel.π K.arrow))

/-- The reading of the projection onto a quasi-coherent quotient is an epimorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.epi_reading_map_cokernel_π (K : Subobject (D.baseChangeModule T))
    (hK : (Stacks.SheafOfModules.IsQuasicoherentOnSite (D.quotientModule T K))) :
    Epi ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).map (cokernel.π K.arrow)) := by
  have h := (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.quotientCorrespondence_isoReadingAdjunction (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E T)).epi_rightProjection
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_baseChangeModule T) (Iso.refl _) K hK
  rwa [Stacks.CategoryTheory.Adjunction.QuotientCorrespondence.rightProjection, Iso.refl_hom, Category.id_comp] at h

/-- **The quotient of the reading of `F_T` by the corresponding submodule is the reading of the
quotient** `F_T / K`, for a quasi-coherent quotient. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobjectCokernelIso (K : Subobject (D.baseChangeModule T))
    (hK : (Stacks.SheafOfModules.IsQuasicoherentOnSite (D.quotientModule T K))) :
    cokernel (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K).arrow ≅ (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).obj (D.quotientModule T K) :=
  haveI := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.epi_reading_map_cokernel_π E T K hK
  Stacks.CategoryTheory.Abelian.cokernelKernelSubobjectIso ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).map (cokernel.π K.arrow))

/-- The projection onto the quotient by the corresponding submodule is the reading of the
projection `F_T ⟶ F_T / K`, through `readingSubobjectCokernelIso`. -/
@[reassoc]
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.cokernel_π_comp_readingSubobjectCokernelIso_hom (K : Subobject (D.baseChangeModule T))
    (hK : (Stacks.SheafOfModules.IsQuasicoherentOnSite (D.quotientModule T K))) :
    cokernel.π (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K).arrow ≫ (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobjectCokernelIso E T K hK).hom =
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).map (cokernel.π K.arrow) := by
  have := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.epi_reading_map_cokernel_π E T K hK
  dsimp only [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobjectCokernelIso, Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject]
  rw [← Stacks.CategoryTheory.Abelian.cokernelKernelSubobjectIso_inv_comp ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).map (cokernel.π K.arrow))]
  simp

/-- **The quasi-coherent quotients of `F_T` and of its reading on `ℙⁿ_T` correspond.** -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv :
    {K : Subobject (D.baseChangeModule T) // (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow))} ≃
      {K' : Subobject ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).obj (D.baseChangeModule T)) //
        SheafOfModules.IsQuasicoherent (cokernel K'.arrow)} :=
  haveI := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isIso_isoReadingAdjunction_counit_app (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E T) _
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_baseChangeModule T)
  (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.quotientCorrespondence_isoReadingAdjunction (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E T)).subobjectEquiv
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_baseChangeModule T) (Iso.refl _)

/-- The correspondence `qcohQuotientEquiv` sends a submodule `K` of `F_T` to
`readingSubobject E T K`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv_apply_coe
    (K : {K : Subobject (D.baseChangeModule T) // (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow))}) :
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv E T K).val = Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K.val := by
  change kernelSubobject _ = kernelSubobject _
  congr 1

/-- **The conditions of Stacks 09TR are read on `ℙⁿ_T`.**  For a submodule `K` of `F_T` with
quasi-coherent quotient, the quotient is of finite presentation, flat over `T` and with support
proper over `T` exactly when the corresponding quotient of the reading of `F_T` on `ℙⁿ_T` is of
finite presentation and flat over `T`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_properlySupportedQuotients_iff (K : Subobject (D.baseChangeModule T))
    (hK : (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow))) :
    K ∈ D.properlySupportedQuotients T ↔
      IsFlatFamily (n := n) (T := (𝒯).obj T.left) (cokernel (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K).arrow) := by
  let e := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobjectCokernelIso E T K hK
  have hfp : Stacks.SheafOfModules.IsFinitePresentationOnSite (cokernel K.arrow) ↔
      (cokernel (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K).arrow).IsFinitePresentation :=
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFinitePresentationOnSite_iff_isoReading (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E T) _ hK).trans
      ⟨fun h => Stacks.SheafOfModules.IsFinitePresentation.of_iso h e.symm,
        fun h => Stacks.SheafOfModules.IsFinitePresentation.of_iso h e⟩
  have hfl : Stacks.AlgebraicGeometry.Space.IsFlatOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (D.space T).property
        (D.projection T).hom (cokernel K.arrow) ↔
      Stacks.AlgebraicGeometry.IsFlatOver
        (Stacks.AlgebraicGeometry.projectiveSpaceOver n ((𝒯).obj T.left) ↘ (𝒯).obj T.left).toLRSHom.toShHom
        (cokernel (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K).arrow) :=
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFlatOver_iff_isoReading (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E T) (D.projection T) (projectiveSiteStructure B n T.left)
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso_hom_projection E T) _ hK).trans
      (forall_congr' fun x => (Stacks.AlgebraicGeometry.flatOverAt_iff_of_iso _ e x).symm)
  constructor
  · rintro ⟨⟨⟨_, hflat⟩, hfp'⟩, _⟩
    exact ⟨hfp.1 hfp', hfl.1 hflat⟩
  · rintro ⟨hfp', hflat⟩
    have h := hfp.2 hfp'
    exact ⟨⟨⟨hK, hfl.2 hflat⟩, h⟩, Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isProperlySupportedOver_of_isFinitePresentationOnSite E T _⟩

/-- **The Hilbert polynomial condition is read on the corresponding quotient.** -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_hilbertQuotients_iff (P : Polynomial ℚ) (K : Subobject (D.baseChangeModule T))
    (hK : (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow))) :
    K ∈ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertQuotients E P T ↔
      IsFlatFamily (n := n) (T := (𝒯).obj T.left) (cokernel (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K).arrow) ∧
        HasFibreHilbertPolynomial (n := n) (T := (𝒯).obj T.left) P
          (cokernel (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K).arrow) := by
  let e := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobjectCokernelIso E T K hK
  constructor
  · rintro ⟨hm, hP⟩
    exact ⟨(Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_properlySupportedQuotients_iff E T K hK).1 hm, Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hasFibreHilbertPolynomial_of_iso
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFinitePresentation_reading E T _ hK hm.1.2) e.symm hP⟩
  · rintro ⟨hfl, hP⟩
    exact ⟨(Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_properlySupportedQuotients_iff E T K hK).2 hfl,
      Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hasFibreHilbertPolynomial_of_iso hfl.1 e hP⟩

/-- A flat family is quasi-coherent, being of finite presentation. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherent_of_isFlatFamily {G : (Stacks.AlgebraicGeometry.projectiveSpaceOver n ((𝒯).obj T.left)).Modules}
    (h : IsFlatFamily G) : SheafOfModules.IsQuasicoherent G :=
  have : G.IsFinitePresentation := h.1
  Stacks.Modules.isQuasicoherent_of_isFinitePresentation G

/-- The correspondence `qcohQuotientEquiv`, cut down to two conditions which match along it. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquivRestrict (S : Set (Subobject (D.baseChangeModule T)))
    (S' : Set (Subobject ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).obj (D.baseChangeModule T))))
    (hS : ∀ K ∈ S, (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow)))
    (hS' : ∀ K' ∈ S', SheafOfModules.IsQuasicoherent (cokernel K'.arrow))
    (h : ∀ K, (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow)) →
      (K ∈ S ↔ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K ∈ S')) : S ≃ S' where
  toFun K := ⟨Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K.val, (h K.val (hS _ K.property)).1 K.property⟩
  invFun K' := ⟨((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv E T).symm ⟨K'.val, hS' _ K'.property⟩).val, by
    set K := (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv E T).symm ⟨K'.val, hS' _ K'.property⟩
    have hK : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K.val = K'.val :=
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv_apply_coe E T K).symm.trans
        (congrArg Subtype.val ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv E T).apply_symm_apply _))
    exact (h K.val K.property).2 ((congrArg (· ∈ S') hK).mpr K'.property)⟩
  left_inv K := Subtype.ext (by
    have h1 :=
      congrArg Subtype.val ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv E T).symm_apply_apply ⟨K.val, hS _ K.property⟩)
    have h2 : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv E T ⟨K.val, hS _ K.property⟩ =
        ⟨Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K.val, hS' _ ((h K.val (hS _ K.property)).1 K.property)⟩ :=
      Subtype.ext (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv_apply_coe E T _)
    rwa [h2] at h1)
  right_inv K' := Subtype.ext (by
    have h1 :=
      congrArg Subtype.val ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv E T).apply_symm_apply ⟨K'.val, hS' _ K'.property⟩)
    rwa [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv_apply_coe] at h1)

/-- **`Quot_{F/X/B}(T)` of Stacks 09TR is read on `ℙⁿ_T`**: its members correspond to the
quotients of the reading of `F_T` that are of finite presentation and flat over `T`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.properlySupportedQuotientsEquiv :
    D.properlySupportedQuotients T ≃
      {K : Subobject ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).obj (D.baseChangeModule T)) //
        IsFlatFamily (n := n) (T := (𝒯).obj T.left) (cokernel K.arrow)} :=
  Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquivRestrict E T _ {K | IsFlatFamily (n := n) (T := (𝒯).obj T.left)
      (cokernel K.arrow)}
    (fun _ hK => hK.1.1.1) (fun _ hK' => Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherent_of_isFlatFamily T hK')
    (fun K hK => Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_properlySupportedQuotients_iff E T K hK)

/-- The correspondence `properlySupportedQuotientsEquiv` sends a submodule `K` of `F_T` to
`readingSubobject E T K`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.properlySupportedQuotientsEquiv_apply_coe (K : D.properlySupportedQuotients T) :
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.properlySupportedQuotientsEquiv E T K).val = Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K.val :=
  rfl

/-- **`Quot^P_{F/X/B}(T)` is read on `ℙⁿ_T`**: its members correspond to the quotients of the
reading of `F_T` that are of finite presentation, flat over `T` and whose fibres have Hilbert
polynomial `P`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertQuotientsEquiv (P : Polynomial ℚ) :
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertQuotients E P T ≃
      {K : Subobject ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).obj (D.baseChangeModule T)) //
        IsFlatFamily (n := n) (T := (𝒯).obj T.left) (cokernel K.arrow) ∧
          HasFibreHilbertPolynomial (n := n) (T := (𝒯).obj T.left) P (cokernel K.arrow)} :=
  Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquivRestrict E T _ {K | IsFlatFamily (n := n) (T := (𝒯).obj T.left)
      (cokernel K.arrow) ∧ HasFibreHilbertPolynomial (n := n) (T := (𝒯).obj T.left) P
        (cokernel K.arrow)}
    (fun _ hK => hK.1.1.1.1) (fun _ hK' => Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherent_of_isFlatFamily T hK'.1)
    (fun K hK => Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_hilbertQuotients_iff E T P K hK)

/-- The correspondence `hilbertQuotientsEquiv` sends a submodule `K` of `F_T` to
`readingSubobject E T K`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertQuotientsEquiv_apply_coe (P : Polynomial ℚ) (K : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertQuotients E P T) :
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertQuotientsEquiv E T P K).val = Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K.val :=
  rfl

end TestScheme

end AlgebraicGeometry.ProjectiveQuotOverSpace

end
