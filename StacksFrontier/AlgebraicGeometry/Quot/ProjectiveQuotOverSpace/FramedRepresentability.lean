/-
Copyright (c) 2026 Stacks Project Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotOverSpace.FramedReading
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotOverSpace.TwistedFreeFamilies
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SchemeRepresentation
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SiteRepresentable
public import StacksFrontier.AlgebraicGeometry.Quot.QuotSubfunctorRepresentedProper
public import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.ClopenLiftOverHenselianPair
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleSplitQuasiFiniteReduction

/-!
# `Quot^P` over a framed affine base is represented by a proper scheme

Let `F/X/B` be a Quot situation with a projective frame `X = B × ℙⁿ_ℤ` and an identification
`B ≅ h_W` with the algebraic space of a scheme `W`, and suppose `F` is pulled back from a module
`F₀` on `h_{ℙⁿ_W}` whose reading `G₀` on `ℙⁿ_W` is `𝒪(-d)^{⊕ r}`, `r ≥ 1`.  For a scheme `T` of the
site, a section of `Quot^P_{F/X/B}` over `T` is a morphism `a : T ⟶ W` together with a quotient of
`F_T`; reading the latter on `ℙⁿ_T ≅ X_T` as a quotient of `a^* G₀ ≅ 𝒪(-d)^{⊕ r}` and untwisting
by `d` (Stacks 0DP7) makes it a quotient of `𝒪^{⊕ r}` on `ℙⁿ_T`, flat over `T` with Hilbert
polynomial `t ↦ P(t + d)` (`AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead`).  This reading
is injective (Stacks 03DX) and natural in `T`.  With `X_{P(·+d)}` the proper scheme representing
these quotients of `𝒪^{⊕ r}` (the scheme-level Stacks 0DPA), `Quot^P_{F/X/B}` is therefore
represented by `X_{P(·+d)} ×_ℤ W`, which is proper over `W ≅ B`.

## Main results

* `AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead_injective`,
  `AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead_baseChange`: the objectwise reading.
* `AlgebraicGeometry.ProjectiveQuotOverSpace.isRepresentedProper_hilbertSubfunctor_framed`.

## References

* [Stacks Project, Tag 0DPA](https://stacks.math.columbia.edu/tag/0DPA)
* [Stacks Project, Tag 0DPB](https://stacks.math.columbia.edu/tag/0DPB)
* [Stacks Project, Tag 0DP7](https://stacks.math.columbia.edu/tag/0DP7)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.hasCokernel_modules

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local implicit_reducible] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite

namespace AlgebraicGeometry.ProjectiveQuotOverSpace

open _root_.Stacks.AlgebraicGeometry.ProjectiveQuot

universe u

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {n : ℕ}
  {D : Stacks.AlgebraicGeometry.Space.QuotSituation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
  (E : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.ProjectiveFrame B n D) {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
  (φ : Stacks.AlgebraicGeometry.schemeSpace W ≅ D.Y)

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

/-! ### The morphism to `W` -/

/-- The morphism `T ⟶ W` underlying a morphism `h_T ⟶ B ≅ h_W`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase {T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    (b : Stacks.AlgebraicGeometry.schemeSpace T ⟶ D.Y) : T ⟶ W :=
  Yoneda.fullyFaithful.preimage (b ≫ φ.inv).hom

/-- A morphism of the site is determined by the morphism of algebraic spaces it induces. -/
private theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.schemeSpaceMap_inj {T T' : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    {g g' : T ⟶ T'} (h : Stacks.AlgebraicGeometry.schemeSpaceMap g = Stacks.AlgebraicGeometry.schemeSpaceMap g') : g = g' :=
  Yoneda.fullyFaithful.map_injective (congrArg (·.hom) h)

/-- The morphism `h_T ⟶ h_W` induced by `framedBase φ b` is `b ≫ φ.inv`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.schemeSpaceMap_framedBase {T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    (b : Stacks.AlgebraicGeometry.schemeSpace T ⟶ D.Y) :
    Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase φ b) = b ≫ φ.inv :=
  ObjectProperty.hom_ext _ (Yoneda.fullyFaithful.map_preimage _)

/-- A morphism `b : h_T ⟶ B` factors as the morphism induced by `framedBase φ b` followed by
`φ.hom`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase_spec {T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    (b : Stacks.AlgebraicGeometry.schemeSpace T ⟶ D.Y) :
    b = Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase φ b) ≫ φ.hom := by
  simp [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.schemeSpaceMap_framedBase]

/-- `framedBase φ` sends the morphism `h_T ⟶ B` induced by `a : T ⟶ W` back to `a`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase_schemeSpaceMap {T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    (a : T ⟶ W) : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase φ (Stacks.AlgebraicGeometry.schemeSpaceMap a ≫ φ.hom) = a := by
  apply Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.schemeSpaceMap_inj
  rw [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.schemeSpaceMap_framedBase, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `framedBase φ` is compatible with precomposition by a morphism `g : T' ⟶ T`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase_comp {T T' : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase} (g : T' ⟶ T)
    (b : Stacks.AlgebraicGeometry.schemeSpace T ⟶ D.Y) :
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase φ (Stacks.AlgebraicGeometry.schemeSpaceMap g ≫ b) = g ≫ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase φ b := by
  apply Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.schemeSpaceMap_inj
  rw [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.schemeSpaceMap_framedBase, Stacks.AlgebraicGeometry.schemeSpaceMap_comp, Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.schemeSpaceMap_framedBase, Category.assoc]

/-! ### Quotients of `F_T` read as quotients of `𝒪^{⊕ r}` on `ℙⁿ_T` -/

variable (F₀ : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
  (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.repSpace (projectiveSite B n W)).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.repSpace (projectiveSite B n W)).property)
  (hF₀ : (Stacks.SheafOfModules.IsQuasicoherentOnSite F₀)) (κ : D.F ≅ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedModule E φ F₀)
  {d r : ℕ}

/-- The framed reading of `K` is the kernel of the reading of `F_T ⟶ F_T / K`, transported along
`AlgebraicGeometry.ProjectiveQuotOverSpace.framedReadingIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject_eq_subobjectIsoEquiv (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y)
    (m : projectiveSite B n T.left ⟶ projectiveSite B n W)
    (hm : (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY E T).hom ≫ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedProjection E φ T =
      Stacks.AlgebraicGeometry.Space.representedSpaceMap B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase m)
    (K : Subobject (D.baseChangeModule T)) :
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T m hm K =
      Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.subobjectIsoEquiv (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedReadingIso E φ F₀ hF₀ κ T m hm).symm
        (kernelSubobject ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingY E T).map (cokernel.π K.arrow))) :=
  (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.subobjectIsoEquiv_kernelSubobject (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedReadingIso E φ F₀ hF₀ κ T m hm).symm
    ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingY E T).map (cokernel.π K.arrow))).symm

/-- **The quotient by the framed reading of `K` is the reading of `F_T / K`**, for a quasi-coherent
quotient. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobjectCokernelIso (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y)
    (m : projectiveSite B n T.left ⟶ projectiveSite B n W)
    (hm : (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY E T).hom ≫ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedProjection E φ T =
      Stacks.AlgebraicGeometry.Space.representedSpaceMap B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase m)
    (K : Subobject (D.baseChangeModule T)) (hK : (Stacks.SheafOfModules.IsQuasicoherentOnSite (D.quotientModule T K))) :
    cokernel (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T m hm K).arrow ≅
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingY E T).obj (cokernel K.arrow) :=
  haveI := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.epi_readingY_map_cokernel_π E T K hK
  haveI : Epi ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedReadingIso E φ F₀ hF₀ κ T m hm).hom ≫
      (Stacks.AlgebraicGeometry.SmallEtale.restrictModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((𝒯).obj (projectiveSite B n T.left)) (projectiveSite B n T.left).left.property).map
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
          (projectiveSite B n T.left)).inverse.map
        ((Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY E T).hom).map
          (cokernel.π K.arrow)))) := epi_comp _ _
  Stacks.CategoryTheory.Abelian.cokernelKernelSubobjectIso ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedReadingIso E φ F₀ hF₀ κ T m hm).hom ≫
      (Stacks.AlgebraicGeometry.SmallEtale.restrictModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((𝒯).obj (projectiveSite B n T.left)) (projectiveSite B n T.left).left.property).map
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
          (projectiveSite B n T.left)).inverse.map
        ((Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY E T).hom).map
          (cokernel.π K.arrow))))

/-- **A submodule `K ⊆ F_T` read as a submodule of `𝒪^{⊕ r}` on `ℙⁿ_T`**, for `a : T ⟶ W` over
`B ≅ h_W`: the framed reading of `K` in `a^* G₀ ≅ a^* 𝒪(-d)^{⊕ r}`, untwisted by `d`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedFreeSubobject (ε : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀ ≅ twist (-(d : ℤ)) (freeModule n r ((𝒯).obj W)))
    (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y) (a : T.left ⟶ W)
    (ha : T.hom = Stacks.AlgebraicGeometry.schemeSpaceMap a ≫ φ.hom) (K : Subobject (D.baseChangeModule T)) :
    Subobject (freeModule n r ((𝒯).obj T.left)) :=
  Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistedFreeSubobjectEquiv (n := n) (r := r) (d := d) (W := (𝒯).obj W)
    (G := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀) ε ((𝒯).map a)
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T (projectiveSiteMap B n a)
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY_hom_framedProjection E φ T a ha) K)

/-- A quasi-coherent quotient of `F_T` is in `Quot_{F/X/B}(T)` exactly when its reading on `ℙⁿ_T`
is a flat family (Stacks 09TR read on `ℙⁿ_T`). -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_properlySupportedQuotients_iff_reading (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y)
    (K : Subobject (D.baseChangeModule T)) (hK : (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow))) :
    K ∈ D.properlySupportedQuotients T ↔
      IsFlatFamily (n := n) (T := (𝒯).obj T.left) ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).obj (D.quotientModule T K)) := by
  rw [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_properlySupportedQuotients_iff E T K hK]
  exact ⟨Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFlatFamily_of_iso (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobjectCokernelIso E T K hK),
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFlatFamily_of_iso (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobjectCokernelIso E T K hK).symm⟩

/-- **Membership in `Quot^P` is read on the framed reading**: a quasi-coherent quotient of `F_T` is
in `Quot^P(T)` exactly when the quotient of `a^* G₀` by its framed reading is a flat family with
fibrewise Hilbert polynomial `P`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_hilbertQuotients_iff_framedSubobject (p : Polynomial ℚ) (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y)
    (m : projectiveSite B n T.left ⟶ projectiveSite B n W)
    (hm : (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY E T).hom ≫ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedProjection E φ T =
      Stacks.AlgebraicGeometry.Space.representedSpaceMap B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase m)
    (K : Subobject (D.baseChangeModule T)) (hK : (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow))) :
    K ∈ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertQuotients E p T ↔
      IsFlatFamily (cokernel (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T m hm K).arrow) ∧
        HasFibreHilbertPolynomial p (cokernel (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T m hm K).arrow) := by
  let e : cokernel (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T m hm K).arrow ≅
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).obj (D.quotientModule T K) :=
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobjectCokernelIso E φ F₀ hF₀ κ T m hm K hK
  change K ∈ D.properlySupportedQuotients T ∧ _ ↔ _
  rw [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_properlySupportedQuotients_iff_reading E T K hK]
  exact ⟨fun ⟨hf, hh⟩ =>
      ⟨Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFlatFamily_of_iso e.symm hf, Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hasFibreHilbertPolynomial_of_iso hf.1 e.symm hh⟩,
    fun ⟨hf, hh⟩ => ⟨Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFlatFamily_of_iso e hf, Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hasFibreHilbertPolynomial_of_iso hf.1 e hh⟩⟩

/-- **Membership in `Quot^P` is read on `𝒪^{⊕ r}`**: a quasi-coherent quotient of `F_T` is in
`Quot^P(T)` exactly when the corresponding quotient of `𝒪^{⊕ r}` on `ℙⁿ_T` is a flat family with
fibrewise Hilbert polynomial `t ↦ P(t + d)`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_hilbertQuotients_iff_framedFreeSubobject
    (ε : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀ ≅ twist (-(d : ℤ)) (freeModule n r ((𝒯).obj W))) (p : Polynomial ℚ)
    (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y) (a : T.left ⟶ W) (ha : T.hom = Stacks.AlgebraicGeometry.schemeSpaceMap a ≫ φ.hom)
    (K : Subobject (D.baseChangeModule T)) (hK : (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow))) :
    K ∈ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertQuotients E p T ↔
      Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedFreeSubobject E φ F₀ hF₀ κ ε T a ha K ∈
        hilbertFamilies n r (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.shiftPolynomial p d) ((𝒯).obj T.left) :=
  (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_hilbertQuotients_iff_framedSubobject E φ F₀ hF₀ κ p T _
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY_hom_framedProjection E φ T a ha) K hK).trans
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_hilbertFamilies_twistedFreeSubobjectEquiv_iff (n := n) (r := r) (d := d)
      (W := (𝒯).obj W) (G := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀) ε ((𝒯).map a) p _)

/-- For equal functors `G = G'`, the kernel subobjects of `G.map f` and `G'.map f` are
heterogeneously equal. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.heq_kernelSubobject_map_of_eq {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [Abelian 𝒟]
    {G G' : 𝒞 ⥤ 𝒟} (h : G = G') {X Y : 𝒞} (f : X ⟶ Y) :
    HEq (kernelSubobject (G.map f)) (kernelSubobject (G'.map f)) := by
  subst h
  rfl

/-- The reading of `K` is the kernel of the reading of the projection `F_T ⟶ F_T / K`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject_eq_kernelSubobject (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y)
    (K : Subobject (D.baseChangeModule T)) :
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K = kernelSubobject ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingY E T).map (cokernel.π K.arrow)) :=
  eq_of_heq (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.heq_kernelSubobject_map_of_eq (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingY_eq E T).symm (cokernel.π K.arrow))

/-- **The framed reading is injective on quasi-coherent quotients** (Stacks 03DX). -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject_injective (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y)
    (m : projectiveSite B n T.left ⟶ projectiveSite B n W)
    (hm : (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY E T).hom ≫ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedProjection E φ T =
      Stacks.AlgebraicGeometry.Space.representedSpaceMap B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase m)
    {K K' : Subobject (D.baseChangeModule T)} (hK : (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow)))
    (hK' : (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K'.arrow)))
    (h : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T m hm K = Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T m hm K') :
    K = K' := by
  rw [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject_eq_subobjectIsoEquiv, Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject_eq_subobjectIsoEquiv] at h
  have h' := (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.subobjectIsoEquiv (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedReadingIso E φ F₀ hF₀ κ T m hm).symm).injective h
  rw [← Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject_eq_kernelSubobject, ← Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject_eq_kernelSubobject] at h'
  exact congrArg Subtype.val ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv E T).injective <|
    Subtype.ext ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv_apply_coe E T ⟨K, hK⟩).trans
      (h'.trans (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv_apply_coe E T ⟨K', hK'⟩).symm)))

/-- **Every quasi-coherent quotient of the framed reading comes from one of `F_T`**
(Stacks 03DX). -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.exists_framedSubobject_eq (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y)
    (m : projectiveSite B n T.left ⟶ projectiveSite B n W)
    (hm : (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY E T).hom ≫ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedProjection E φ T =
      Stacks.AlgebraicGeometry.Space.representedSpaceMap B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase m)
    (K₁ : Subobject ((Scheme.Modules.pullback (Stacks.AlgebraicGeometry.SmallEtale.schemeHom
        (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) m.left)).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀)))
    (hK₁ : SheafOfModules.IsQuasicoherent (cokernel K₁.arrow)) :
    ∃ (K : Subobject (D.baseChangeModule T)) (_ : (Stacks.SheafOfModules.IsQuasicoherentOnSite (cokernel K.arrow))),
      Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T m hm K = K₁ := by
  let e := (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedReadingIso E φ F₀ hF₀ κ T m hm).symm
  let K' : Subobject ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E T).obj (D.baseChangeModule T)) := (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.subobjectIsoEquiv e).symm K₁
  have hK'e : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.subobjectIsoEquiv e K' = K₁ := (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.subobjectIsoEquiv e).apply_symm_apply K₁
  obtain ⟨i⟩ := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.nonempty_cokernel_subobjectIsoEquiv_iso e K'
  rw [hK'e] at i
  have hqc : SheafOfModules.IsQuasicoherent (cokernel K'.arrow) :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso i hK₁
  let K := (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv E T).symm ⟨K', hqc⟩
  have hK : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject E T K.val = K' :=
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv_apply_coe E T K).symm.trans
      (congrArg Subtype.val ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.qcohQuotientEquiv E T).apply_symm_apply ⟨K', hqc⟩))
  refine ⟨K.val, K.property, ?_⟩
  rwa [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject_eq_subobjectIsoEquiv, ← Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingSubobject_eq_kernelSubobject, hK]

/-- The framed reading along equal morphisms `ℙⁿ_T ⟶ ℙⁿ_W`, compared through the identification
of the inverse images. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject_congr (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y)
    {m₁ m₂ : projectiveSite B n T.left ⟶ projectiveSite B n W} (h : m₁ = m₂)
    (hm₁ : (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY E T).hom ≫ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedProjection E φ T =
      Stacks.AlgebraicGeometry.Space.representedSpaceMap B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase m₁)
    (hm₂ : (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY E T).hom ≫ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedProjection E φ T =
      Stacks.AlgebraicGeometry.Space.representedSpaceMap B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase m₂)
    (K : Subobject (D.baseChangeModule T)) :
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T m₁ hm₁ K =
      Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.subobjectIsoEquiv ((Scheme.Modules.pullbackCongr
          (congrArg (fun m => Stacks.AlgebraicGeometry.SmallEtale.schemeHom
            (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) m.left) h.symm)).app (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀))
        (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T m₂ hm₂ K) := by
  subst h
  rw [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.subobjectIsoEquiv_apply]
  exact (Subobject.map_id _).symm

/-- The two spellings of the composition law of inverse images along `ℙⁿ_T ⟶ ℙⁿ_{T''} ⟶ ℙⁿ_W`
agree. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.pullbackComp_inv_eq_pullbackCompIso
    {T T'' : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase} (g : T ⟶ T'') (a'' : T'' ⟶ W)
    (h₁ : Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map g) ≫ Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map a'') =
      Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map (g ≫ a'')))
    (h𝒯 : (𝒯).map g ≫ (𝒯).map a'' = (𝒯).map (g ≫ a''))
    (G : (Stacks.AlgebraicGeometry.projectiveSpaceOver n ((𝒯).obj W)).Modules) :
    ((Scheme.Modules.pullbackCongr h₁).app G).inv ≫
        ((Scheme.Modules.pullbackComp (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map g))
          (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map a''))).app G).inv =
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.pullbackCompIso ((𝒯).map g) ((𝒯).map a'') h𝒯 G).hom := by
  unfold Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.pullbackCompIso
  have hepi := IsIso.epi_of_iso (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.pullbackCompCongrApp
    (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map g)) (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map a''))
    ((Stacks.AlgebraicGeometry.projectiveSpaceOverMap_comp n ((𝒯).map g) ((𝒯).map a'')).trans
      (congrArg (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n) h𝒯)) G)
  rw [Iso.symm_hom, asIso_inv, ← @cancel_epi _ _ _ _ _ (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.pullbackCompCongrApp
    (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map g)) (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map a''))
    ((Stacks.AlgebraicGeometry.projectiveSpaceOverMap_comp n ((𝒯).map g) ((𝒯).map a'')).trans
      (congrArg (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n) h𝒯)) G) hepi, IsIso.hom_inv_id]
  unfold Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.pullbackCompCongrApp
  rw [Category.assoc, Iso.app_inv, Iso.app_inv, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
  rfl

/-- **The reading on `𝒪^{⊕ r}` commutes with pullback of quotients**: for `g : T ⟶ T''` over
`a'' : T'' ⟶ W`, the submodule of `𝒪^{⊕ r}` on `ℙⁿ_T` corresponding to the pullback of `K` is the
base change of the one corresponding to `K`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedFreeSubobject_quotientPullback
    (ε : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀ ≅ twist (-(d : ℤ)) (freeModule n r ((𝒯).obj W)))
    {T T'' : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y} (g : T ⟶ T'') (a'' : T''.left ⟶ W)
    (ha'' : T''.hom = Stacks.AlgebraicGeometry.schemeSpaceMap a'' ≫ φ.hom)
    (ha : T.hom = Stacks.AlgebraicGeometry.schemeSpaceMap (g.left ≫ a'') ≫ φ.hom)
    (K : Subobject (D.baseChangeModule T'')) (hK : (Stacks.SheafOfModules.IsQuasicoherentOnSite (D.quotientModule T'' K))) :
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedFreeSubobject E φ F₀ hF₀ κ ε T (g.left ≫ a'') ha (D.quotientPullback g K) =
      baseChange ((𝒯).map g.left) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedFreeSubobject E φ F₀ hF₀ κ ε T'' a'' ha'' K) := by
  have hmm : projectiveSiteMap B n (g.left ≫ a'') =
      projectiveSiteMap B n g.left ≫ projectiveSiteMap B n a'' := projectiveSiteMap_comp _ _
  have hT := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY_hom_framedProjection E φ T'' a'' ha''
  have hTc : (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY E T).hom ≫ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedProjection E φ T =
      Stacks.AlgebraicGeometry.Space.representedSpaceMap B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (projectiveSiteMap B n g.left ≫ projectiveSiteMap B n a'') := by
    rw [← hmm]
    exact Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY_hom_framedProjection E φ T _ ha
  have h𝒯 : (𝒯).map g.left ≫ (𝒯).map a'' = (𝒯).map (g.left ≫ a'') := ((𝒯).map_comp _ _).symm
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistedFreeSubobjectEquiv_subobjectPullback (n := n) (r := r) (d := d)
    (W := (𝒯).obj W) (G := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀) ε ((𝒯).map g.left) ((𝒯).map a'') h𝒯
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T'' (projectiveSiteMap B n a'') hT K))
  unfold Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedFreeSubobject
  congr 1
  rw [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject_congr E φ F₀ hF₀ κ T hmm _ hTc,
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject_quotientPullback E φ F₀ hF₀ κ g (projectiveSiteMap B n a'') hT hTc K hK,
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.subobjectIsoEquiv_kernelSubobject]
  unfold Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.subobjectPullback
  apply Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.kernelSubobject_congr
  rw [← Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.pullbackComp_inv_eq_pullbackCompIso g.left a''
    (((Stacks.AlgebraicGeometry.projectiveSpaceOverMap_comp n ((𝒯).map g.left) ((𝒯).map a''))).trans
      (congrArg (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n) h𝒯)) h𝒯 (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀),
    Category.assoc, ← IsIso.Iso.inv_hom ((Scheme.Modules.pullbackComp
      (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map g.left))
      (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map a''))).app (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀))]
  -- Both sides are composites of the same three factors, with the morphisms of projective spaces
  -- spelled `schemeHom (projectiveSiteMap B n _).left` on the left and
  -- `projectiveSpaceOverMap n ((𝒯).map _)` on the right. The factors are identified one at a
  -- time first: compared inside the composites, they are evaluated by the kernel, which then runs
  -- out of heartbeats.
  have e₁ : ((Scheme.Modules.pullbackCongr (congrArg (fun m =>
      Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) m.left)
        hmm.symm)).app (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀)).inv =
      ((Scheme.Modules.pullbackCongr
        ((Stacks.AlgebraicGeometry.projectiveSpaceOverMap_comp n ((𝒯).map g.left) ((𝒯).map a'')).trans
          (congrArg (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n) h𝒯))).app (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀)).inv :=
    rfl
  have e₂ : inv ((Scheme.Modules.pullbackComp
      (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        (projectiveSiteMap B n g.left).left)
      (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        (projectiveSiteMap B n a'').left)).hom.app (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀)) =
      inv ((Scheme.Modules.pullbackComp (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map g.left))
        (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map a''))).app (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀)).hom :=
    rfl
  have e₃ : (Scheme.Modules.pullback
      (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        (projectiveSiteMap B n g.left).left)).map
        (cokernel.π (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T'' (projectiveSiteMap B n a'') hT K).arrow) =
      (Scheme.Modules.pullback (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map g.left))).map
        (cokernel.π (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T'' (projectiveSiteMap B n a'') hT K).arrow) :=
    rfl
  rw [e₁, e₂, e₃]
  rfl

/-- The submodule of `𝒪^{⊕ r}` corresponding to `K` does not depend on the proof that `T`
lies over `a`, and agrees for equal morphisms `a₁ = a₂ : T ⟶ W`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedFreeSubobject_congr
    (ε : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀ ≅ twist (-(d : ℤ)) (freeModule n r ((𝒯).obj W)))
    (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y) {a₁ a₂ : T.left ⟶ W} (h : a₁ = a₂)
    (ha₁ : T.hom = Stacks.AlgebraicGeometry.schemeSpaceMap a₁ ≫ φ.hom) (ha₂ : T.hom = Stacks.AlgebraicGeometry.schemeSpaceMap a₂ ≫ φ.hom)
    (K : Subobject (D.baseChangeModule T)) :
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedFreeSubobject E φ F₀ hF₀ κ ε T a₁ ha₁ K =
      Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedFreeSubobject E φ F₀ hF₀ κ ε T a₂ ha₂ K := by
  subst h
  rfl

/-! ### The objectwise reading of `Quot^P` -/

/-- **A section of `Quot^P` over a scheme `T` of the site, read on `𝒪^{⊕ r}`**: its morphism
`T ⟶ W` and the corresponding quotient of `𝒪^{⊕ r}` on `ℙⁿ_T`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead (ε : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀ ≅ twist (-(d : ℤ)) (freeModule n r ((𝒯).obj W)))
    {T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase} (x : Stacks.AlgebraicGeometry.Space.QuotFamilyOver D T) :
    (T ⟶ W) × Subobject (freeModule n r ((𝒯).obj T)) :=
  (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase φ x.toBase, Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedFreeSubobject E φ F₀ hF₀ κ ε (CostructuredArrow.mk x.toBase)
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase φ x.toBase) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase_spec φ x.toBase) x.subobject)

/-- **The objectwise reading is injective.** -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead_injective
    (ε : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀ ≅ twist (-(d : ℤ)) (freeModule n r ((𝒯).obj W)))
    {T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase} {x y : Stacks.AlgebraicGeometry.Space.QuotFamilyOver D T}
    (h : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead E φ F₀ hF₀ κ ε x = Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead E φ F₀ hF₀ κ ε y) : x = y := by
  obtain ⟨b, K, hK⟩ := x
  obtain ⟨b', K', hK'⟩ := y
  obtain rfl : b = b' := by
    rw [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase_spec φ b, Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase_spec φ b']
    exact congrArg (fun a => Stacks.AlgebraicGeometry.schemeSpaceMap a ≫ φ.hom) (congrArg Prod.fst h)
  have h₂ := congrArg Prod.snd h
  dsimp only [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead, Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedFreeSubobject] at h₂
  have h₃ := (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistedFreeSubobjectEquiv (n := n) (r := r) (d := d) (W := (𝒯).obj W)
    (G := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀) ε ((𝒯).map (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase φ b))).injective h₂
  obtain rfl := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject_injective E φ F₀ hF₀ κ _ _ _ hK.1.1.1 hK'.1.1.1 h₃
  rfl

/-- **The objectwise reading is natural**: pulling a section back along `g : T' ⟶ T` precomposes
its morphism to `W` with `g` and base changes its quotient of `𝒪^{⊕ r}` along `ℙⁿ_{T'} ⟶ ℙⁿ_T`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead_baseChange
    (ε : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀ ≅ twist (-(d : ℤ)) (freeModule n r ((𝒯).obj W)))
    {T T' : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase} (g : T' ⟶ T)
    (x : Stacks.AlgebraicGeometry.Space.QuotFamilyOver D T) :
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead E φ F₀ hF₀ κ ε (x.baseChange g) =
      (g ≫ (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead E φ F₀ hF₀ κ ε x).1,
        baseChange ((𝒯).map g) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead E φ F₀ hF₀ κ ε x).2) := by
  have hb : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase φ
      ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).map g ≫ x.toBase) =
      g ≫ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase φ x.toBase := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase_comp φ g x.toBase
  have ha : (CostructuredArrow.mk ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).map g ≫
      x.toBase) : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y).hom =
      Stacks.AlgebraicGeometry.schemeSpaceMap ((Stacks.AlgebraicGeometry.Space.QuotFamilyOver.restrict g x.toBase).left ≫ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase φ x.toBase) ≫
        φ.hom := by
    have h := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase_spec φ ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).map g ≫
      x.toBase)
    rwa [hb] at h
  exact Prod.ext hb <| (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedFreeSubobject_congr E φ F₀ hF₀ κ ε
    (CostructuredArrow.mk ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).map g ≫
      x.toBase)) hb (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase_spec φ _) ha _).trans <|
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedFreeSubobject_quotientPullback E φ F₀ hF₀ κ ε
    (Stacks.AlgebraicGeometry.Space.QuotFamilyOver.restrict g x.toBase) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase φ x.toBase)
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase_spec φ x.toBase) ha x.subobject x.mem.1.1.1

/-! ### Representability -/

include φ F₀ hF₀ κ in
/-- **Stacks 0DPB over a framed affine base, in terms of representability.**  Let `F/X/B` be a
Quot situation with a projective frame `X = B × ℙⁿ_ℤ` and `B ≅ h_W`, and suppose `F` is pulled
back from a module `F₀` on `h_{ℙⁿ_W}` read on `ℙⁿ_W` as `𝒪(-d)^{⊕ r}`, `r ≥ 1`.  Then
`Quot^P_{F/X/B}` is represented by the scheme `X_{P(·+d)} ×_ℤ W`, proper over `B`, where
`X_{P(·+d)}` represents the quotients of `𝒪^{⊕ r}` on `ℙⁿ` with Hilbert polynomial `t ↦ P(t + d)`
(the scheme-level Stacks 0DPA). -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isRepresentedProper_hilbertSubfunctor_framed {d r : ℕ} (hr : 1 ≤ r)
    (c : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀ ≅ twist (-(d : ℤ)) (freeModule n r ((𝒯).obj W)))
    (p : Polynomial ℚ) : D.IsRepresentedProper (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertSubfunctor E p) := by
  obtain ⟨X, hXp, ⟨hX⟩⟩ := exists_isProper_iso_hilbertFunctor.{u} n r hr (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.shiftPolynomial p d)
  have : IsProper (terminal.from X) := hXp
  let Zs := pullback (terminal.from X) (terminal.from ((𝒯).obj W))
  have hZs : B.Contains Zs := Stacks.AlgebraicGeometry.Space.contains_of_locallyOfFiniteType_of_quasiCompact B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase (Y₀ := W) (pullback.snd (terminal.from X) (terminal.from ((𝒯).obj W)))
  let Z : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase := Stacks.AlgebraicGeometry.CurveFamily.ofScheme Zs hZs
  let aZ : Z ⟶ W :=
    Stacks.AlgebraicGeometry.CurveFamily.homOfScheme (pullback.snd (terminal.from X) (terminal.from ((𝒯).obj W)))
  let ξ : (hilbertFunctor n r (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.shiftPolynomial p d)).obj (Opposite.op Zs) :=
    hX.inv.app (Opposite.op Zs) ⟨pullback.fst (terminal.from X) (terminal.from ((𝒯).obj W))⟩
  let T₀ : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y := CostructuredArrow.mk (Stacks.AlgebraicGeometry.schemeSpaceMap aZ ≫ φ.hom)
  have ha₀ : T₀.hom = Stacks.AlgebraicGeometry.schemeSpaceMap aZ ≫ φ.hom := rfl
  let tfse := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistedFreeSubobjectEquiv (n := n) (r := r) (d := d) (W := (𝒯).obj W)
    (G := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀) c ((𝒯).map aZ)
  let K₁ := tfse.symm ξ.val
  have hK₁ := (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_hilbertFamilies_twistedFreeSubobjectEquiv_iff (n := n) (r := r) (d := d)
    (W := (𝒯).obj W) (G := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBaseReading F₀) c ((𝒯).map aZ) p K₁).2
    (by
      change tfse (tfse.symm ξ.val) ∈ _
      exact (tfse.apply_symm_apply ξ.val).symm ▸ ξ.property)
  obtain ⟨K, hKqc, hK⟩ := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.exists_framedSubobject_eq E φ F₀ hF₀ κ T₀ (projectiveSiteMap B n aZ)
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIsoY_hom_framedProjection E φ T₀ aZ ha₀) K₁ (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherent_of_isFlatFamily T₀ hK₁.1)
  have hKmem : K ∈ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertQuotients E p T₀ :=
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_hilbertQuotients_iff_framedSubobject E φ F₀ hF₀ κ p T₀ _ _ K hKqc).2
      (by rwa [hK])
  let x₀ : Stacks.AlgebraicGeometry.Space.QuotFamilyOver D Z := ⟨Stacks.AlgebraicGeometry.schemeSpaceMap aZ ≫ φ.hom, K, hKmem.1⟩
  have hread₀ : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead E φ F₀ hF₀ κ c x₀ = (aZ, ξ.val) := by
    refine Prod.ext (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase_schemeSpaceMap φ aZ) ?_
    refine (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedFreeSubobject_congr E φ F₀ hF₀ κ c T₀ (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase_schemeSpaceMap φ aZ)
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase_spec φ _) ha₀ K).trans ?_
    change tfse (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedSubobject E φ F₀ hF₀ κ T₀ (projectiveSiteMap B n aZ) _ K) = ξ.val
    rw [hK]
    exact tfse.apply_symm_apply ξ.val
  let Q := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertSubfunctor E p
  let u : Q.toFunctor.obj (Opposite.op Z) := ⟨x₀, hKmem⟩
  have hreadψ : ∀ {T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase} (g : T ⟶ Z),
      Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead E φ F₀ hF₀ κ c (Q.toFunctor.map g.op u).val =
        (g ≫ aZ, baseChange ((𝒯).map g) ξ.val) := by
    intro T g
    change Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead E φ F₀ hF₀ κ c (x₀.baseChange g) = _
    rw [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead_baseChange, hread₀]
  have hξ : ∀ {S : Scheme.{u}} (h : S ⟶ Zs),
      baseChange h ξ.val = (hX.inv.app (Opposite.op S)
        ⟨h ≫ pullback.fst (terminal.from X) (terminal.from ((𝒯).obj W))⟩).val := fun h =>
    (congrArg Subtype.val (types_congr_hom (hX.inv.naturality h.op)
      ⟨pullback.fst (terminal.from X) (terminal.from ((𝒯).obj W))⟩)).symm
  have hbij : ∀ T : (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)ᵒᵖ,
      Function.Bijective (fun g : (yoneda.obj Z ⋙ uliftFunctor.{u + 1, u}).obj T =>
        Q.toFunctor.map g.down.op u) := by
    refine fun T => ⟨?_, ?_⟩
    · rintro ⟨g⟩ ⟨g'⟩ hgg
      have h1 := congrArg (fun w => Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead E φ F₀ hF₀ κ c w.val) hgg
      simp only at h1
      rw [hreadψ, hreadψ] at h1
      have h3' := (hξ ((𝒯).map g)).symm.trans ((congrArg Prod.snd h1).trans (hξ ((𝒯).map g')))
      have h5 := congrArg ULift.down
        ((asIso (hX.inv.app (Opposite.op ((𝒯).obj T.unop)))).toEquiv.injective (Subtype.ext h3'))
      have h6 : (𝒯).map g ≫ pullback.snd (terminal.from X) (terminal.from ((𝒯).obj W)) =
          (𝒯).map g' ≫ pullback.snd (terminal.from X) (terminal.from ((𝒯).obj W)) := by
        have := congrArg (𝒯).map (congrArg Prod.fst h1)
        simp only [Functor.map_comp] at this
        exact this
      exact congrArg ULift.up ((𝒯).map_injective (pullback.hom_ext h5 h6))
    · rintro ⟨x, hx⟩
      have hmem := (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.mem_hilbertQuotients_iff_framedFreeSubobject E φ F₀ hF₀ κ c p
        (CostructuredArrow.mk x.toBase) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase φ x.toBase) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase_spec φ _) x.subobject
        x.mem.1.1.1).1 hx
      let h : (𝒯).obj T.unop ⟶ X :=
        (hX.hom.app (Opposite.op ((𝒯).obj T.unop)) ⟨_, hmem⟩).down
      let g₀ : (𝒯).obj T.unop ⟶ Zs := pullback.lift h ((𝒯).map (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedBase φ x.toBase))
        (terminal.hom_ext _ _)
      let g : T.unop ⟶ Z := Stacks.AlgebraicGeometry.CurveFamily.homOfScheme g₀
      refine ⟨⟨g⟩, Subtype.ext (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead_injective E φ F₀ hF₀ κ c ?_)⟩
      change Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.framedRead E φ F₀ hF₀ κ c (Q.toFunctor.map g.op u).val = _
      rw [hreadψ]
      refine Prod.ext ?_ ?_
      · apply (𝒯).map_injective
        rw [Functor.map_comp]
        exact pullback.lift_snd _ _ _
      · refine (hξ g₀).trans ?_
        rw [pullback.lift_fst]
        exact congrArg Subtype.val (types_congr_hom
          (hX.hom_inv_id_app (Opposite.op ((𝒯).obj T.unop))) ⟨_, hmem⟩)
  let e : yoneda.obj Z ⋙ uliftFunctor.{u + 1, u} ≅ Q.toFunctor :=
    NatIso.ofComponents (fun T => Equiv.toIso (Equiv.ofBijective _ (hbij T))) (by
      intro T T' k
      ext ⟨g⟩
      change Q.toFunctor.map (k.unop ≫ g).op u = Q.toFunctor.map k (Q.toFunctor.map g.op u)
      rw [op_comp, Functor.map_comp]
      rfl)
  have hiso : IsIso φ.hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).mapIso φ).hom)
  refine ⟨Z, e, yoneda.map aZ ≫ φ.hom.hom, ?_,
    Stacks.AlgebraicGeometry.Space.isProper_comp' B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    _ _ (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase W) D.Y.property
    ((Stacks.AlgebraicGeometry.Space.isProper_yoneda_map_iff B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase aZ).2
      (inferInstanceAs (IsProper (pullback.snd (terminal.from X) (terminal.from ((𝒯).obj W))))))
    (@Stacks.AlgebraicGeometry.Space.isProper_of_isIso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ _ φ.hom.hom hiso)⟩
  ext T ⟨g⟩
  change ULift.up (yonedaEquiv ((Stacks.AlgebraicGeometry.schemeSpaceMap g ≫ Stacks.AlgebraicGeometry.schemeSpaceMap aZ ≫ φ.hom).hom)) =
    ULift.up ((yoneda.map aZ ≫ φ.hom.hom).app T g)
  congr 1

end AlgebraicGeometry.ProjectiveQuotOverSpace

end
