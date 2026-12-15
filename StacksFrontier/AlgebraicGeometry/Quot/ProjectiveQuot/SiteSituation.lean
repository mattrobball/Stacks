module

public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SiteBase
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.DirectImage
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits
public import StacksFrontier.AlgebraicGeometry.Quot.QuotFunctorPresheaf
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeModuleRelativeAmpleTransfer
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.ProjectiveSpaceContracted
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.QuasiAffineClosedInFinitePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.ClopenLiftOverHenselianPair
public import StacksFrontier.AlgebraicGeometry.Spaces.Deformations.DerivedExistenceHypotheses

/-!
# The Quot situation of `𝒪^{⊕ r}/ℙⁿ_ℤ/ℤ` on the big fppf site

Stacks 0DPA is a statement about the algebraic space `Quot^P_{𝒪^{⊕ r}/ℙⁿ_ℤ/ℤ}`: the subfunctor,
cut out by the Hilbert polynomial of the fibres, of the Quot functor of Stacks 09TR attached to the
free module of rank `r` on projective `n`-space over `Spec ℤ`.  This file builds that situation
on the big fppf site over `Spec ℤ` and the scheme models of its base changes.

* The base is `Spec ℤ`, the terminal object `AlgebraicGeometry.ProjectiveQuot.siteBase` of the
  site.
* The source is `ℙⁿ_ℤ`, read as the algebraic space it represents, and its morphism to the base is
  the structure morphism, of finite presentation.
* The module is `𝒪^{⊕ r}`, transported from the Zariski site of `ℙⁿ_ℤ` to the small étale site
  of the algebraic space by Stacks 03DX
  (`AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence`).

For a scheme `T` of the site over the base, the base change `X_T` of the situation is identified
with the algebraic space represented by `ℙⁿ_T`
(`AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso`), and its projection to `T` is proper,
so that the proper-support condition of Stacks 09TR holds for every quotient of finite presentation
(`AlgebraicGeometry.ProjectiveQuot.isProperlySupportedOver_of_isFinitePresentationOnSite`).

## Main definitions

* `AlgebraicGeometry.ProjectiveQuot.projectiveSite`: `ℙⁿ_T` as an object of the site.
* `AlgebraicGeometry.ProjectiveQuot.quotSituation`: the Quot situation of `𝒪^{⊕ r}/ℙⁿ_ℤ/ℤ`.
* `AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso`: `h_{ℙⁿ_T} ≅ X_T`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProjectiveQuot

universe u

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (n r : ℕ)

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

/-! ### Projective space over an object of the site -/

/-- `ℙⁿ_T` over an object `T` of the big fppf site over `Spec ℤ`, as an object of that site. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite (T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase :=
  Stacks.AlgebraicGeometry.CurveFamily.ofScheme (hZ := B.contains_integerBase) (Stacks.AlgebraicGeometry.projectiveSpaceOver n ((𝒯).obj T))
    (Stacks.AlgebraicGeometry.Space.contains_projectiveSpaceOver B _ T.left.property n)

/-- The structure morphism `ℙⁿ_T ⟶ T`, as a morphism of the site. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteStructure (T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T ⟶ T :=
  Stacks.AlgebraicGeometry.CurveFamily.homOfScheme (Stacks.AlgebraicGeometry.projectiveSpaceOver n ((𝒯).obj T) ↘ (𝒯).obj T)

/-- The morphism `ℙⁿ_{T'} ⟶ ℙⁿ_T` induced by a morphism `T' ⟶ T` of the site. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteMap {T' T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase} (g : T' ⟶ T) :
    Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T' ⟶ Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T :=
  Stacks.AlgebraicGeometry.CurveFamily.homOfScheme (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n ((𝒯).map g))

/-- **`ℙⁿ_{T'}` is the base change of `ℙⁿ_T` along `T' ⟶ T`, in the site.** -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isPullback_projectiveSite {T' T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    (g : T' ⟶ T) :
    IsPullback (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteMap B n g) (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteStructure B n T')
      (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteStructure B n T) g := by
  have H := Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap n ((𝒯).map g)
  refine Stacks.AlgebraicGeometry.CurveFamily.isPullback_of_isPullback_toScheme_map ?_ H
  exact (𝒯).map_injective (by simp only [Functor.map_comp]; exact H.w)

/-- The unique morphism of an object of the site to the base `Spec ℤ`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase (T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) : T ⟶ Stacks.AlgebraicGeometry.ProjectiveQuot.siteBase B :=
  (Stacks.AlgebraicGeometry.ProjectiveQuot.isTerminal_siteBase B).from T

/-! ### The situation -/

/-- `ℙⁿ_ℤ`, as an object of the site. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteBase : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase :=
  Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n (Stacks.AlgebraicGeometry.ProjectiveQuot.siteBase B)

/-- The free module `𝒪^{⊕ r}` on `ℙⁿ_ℤ` is quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherent_freeModule (T : Scheme.{u}) :
    SheafOfModules.IsQuasicoherent (Stacks.AlgebraicGeometry.ProjectiveQuot.freeModule n r T) :=
  Stacks.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_colimit _
    fun _ => Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _

/-- `𝒪^{⊕ r}` on the algebraic space represented by `ℙⁿ_ℤ`, as a quasi-coherent module: the
free module of the Zariski site of `ℙⁿ_ℤ` transported by Stacks 03DX. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.siteFreeModuleQcoh :=
  (Stacks.AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteBase B n)).functor.obj
      ⟨Stacks.AlgebraicGeometry.ProjectiveQuot.freeModule n r Stacks.AlgebraicGeometry.integerBase, Stacks.AlgebraicGeometry.ProjectiveQuot.isQuasicoherent_freeModule n r _⟩

/-- **The Quot situation of `𝒪^{⊕ r}/ℙⁿ_ℤ/ℤ`** (Stacks 09TR at the data of Stacks 0DPA): the
structure morphism `ℙⁿ_ℤ ⟶ Spec ℤ` of algebraic spaces, of finite presentation, with the free
module of rank `r`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation : Stacks.AlgebraicGeometry.Space.QuotSituation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase where
  X := Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteBase B n)
  Y := Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuot.siteBase B)
  f := Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteStructure B n (Stacks.AlgebraicGeometry.ProjectiveQuot.siteBase B))
  F := (Stacks.AlgebraicGeometry.ProjectiveQuot.siteFreeModuleQcoh B n r).obj
  quasicoherent := (Stacks.AlgebraicGeometry.ProjectiveQuot.siteFreeModuleQcoh B n r).property
  finitePresentation := Stacks.AlgebraicGeometry.Space.isFinitePresentation_yoneda_map B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    _ (Stacks.AlgebraicGeometry.ProjectiveQuot.finitePresentation_projectiveSpaceOver n Stacks.AlgebraicGeometry.integerBase)

/-! ### The base changes of the situation are projective spaces -/

variable {B n r}

/-- The morphism of a test scheme of the situation to the base is the one its object of the site
represents: there is only one. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.hom_eq_schemeSpaceMap (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y) :
    T.hom = Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase B T.left) :=
  (Stacks.AlgebraicGeometry.ProjectiveQuot.subsingleton_hom_schemeSpace_siteBase B _).elim _ _

/-- A morphism of the site represents the composite of the represented morphisms. -/
@[deprecated Stacks.AlgebraicGeometry.schemeSpaceMap_comp +typeChanged (since := "2026-10-27")]
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.schemeSpaceMap_comp {T'' T' T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    (a : T'' ⟶ T') (b : T' ⟶ T) :
    Stacks.AlgebraicGeometry.schemeSpaceMap (a ≫ b) = Stacks.AlgebraicGeometry.schemeSpaceMap a ≫ Stacks.AlgebraicGeometry.schemeSpaceMap b :=
  Stacks.AlgebraicGeometry.schemeSpaceMap_comp a b

/-- The morphisms of projective spaces compose. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteMap_comp {T'' T' T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
    (a : T'' ⟶ T') (b : T' ⟶ T) :
    Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteMap B n (a ≫ b) = Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteMap B n a ≫ Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteMap B n b :=
  (𝒯).map_injective (by
    simp only [Functor.map_comp]
    exact (Stacks.AlgebraicGeometry.projectiveSpaceOverMap_comp n _ _).symm)

/-- The base change `X_T` of the situation is the fibre product of the algebraic spaces, with its
two projections. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isPullback_space (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y) :
    IsPullback ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).sourceProjection T) ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).projection T)
      (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).f (Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase B T.left)) := by
  rw [← Stacks.AlgebraicGeometry.ProjectiveQuot.hom_eq_schemeSpaceMap T]
  exact Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).f T.hom

/-- `ℙⁿ_T` over `T`, read as algebraic spaces, is the base change of `ℙⁿ_ℤ` along `T ⟶ Spec ℤ`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isPullback_projectiveSiteSpace (T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    IsPullback (Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteMap B n (Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase B T)))
      (Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteStructure B n T))
      (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).f (Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase B T)) :=
  Stacks.AlgebraicGeometry.CurveFamily.isPullback_schemeSpaceMap_of_isPullback (Stacks.AlgebraicGeometry.ProjectiveQuot.isPullback_projectiveSite B n _)

variable (r) in
/-- **The base change `X_T` of the situation is the algebraic space of `ℙⁿ_T`.** -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y) :
    Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n T.left) ≅ (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space T :=
  (Stacks.AlgebraicGeometry.ProjectiveQuot.isPullback_projectiveSiteSpace (r := r) T.left).isoIsPullback _ _ (Stacks.AlgebraicGeometry.ProjectiveQuot.isPullback_space T)

/-- The isomorphism `h_{ℙⁿ_T} ≅ X_T` followed by the projection `X_T ⟶ ℙⁿ_ℤ` is the morphism
`ℙⁿ_T ⟶ ℙⁿ_ℤ` induced by `T ⟶ Spec ℤ`. -/
@[reassoc (attr := simp)]
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso_hom_sourceProjection
    (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y) :
    (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso r T).hom ≫ (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).sourceProjection T =
      Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteMap B n (Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase B T.left)) :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The isomorphism `h_{ℙⁿ_T} ≅ X_T` followed by the projection `X_T ⟶ T` is the structure
morphism `ℙⁿ_T ⟶ T`. -/
@[reassoc (attr := simp)]
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso_hom_projection (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y) :
    (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso r T).hom ≫ (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).projection T =
      Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteStructure B n T.left) :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- **The morphisms of base changes are the morphisms of projective spaces.** -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso_hom_relativeMap
    {T' T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y} (h : T' ⟶ T) :
    (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso r T').hom ≫ (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).relativeMap h =
      Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteMap B n h.left) ≫ (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso r T).hom := by
  refine Stacks.AlgebraicGeometry.Space.baseChange_hom_ext (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).f ?_ ?_
  · rw [Category.assoc, Stacks.AlgebraicGeometry.Space.baseChangeMap_comp_projection, Category.assoc,
      Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso_hom_sourceProjection, Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso_hom_sourceProjection]
    rw [(Stacks.AlgebraicGeometry.ProjectiveQuot.isTerminal_siteBase B).hom_ext (Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase B T'.left) (h.left ≫ Stacks.AlgebraicGeometry.ProjectiveQuot.toSiteBase B T.left),
      Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteMap_comp]
    exact Stacks.AlgebraicGeometry.schemeSpaceMap_comp _ _
  · rw [Category.assoc, Stacks.AlgebraicGeometry.Space.baseChangeMap_comp_inclusion, Category.assoc,
      Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso_hom_projection, ← Category.assoc,
      Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteSpaceIso_hom_projection]
    exact ((Stacks.AlgebraicGeometry.schemeSpaceMap_comp _ _).symm.trans
      (congrArg Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.isPullback_projectiveSite B n h.left).w.symm)).trans
      (Stacks.AlgebraicGeometry.schemeSpaceMap_comp _ _)

/-! ### Proper support is automatic -/

/-- The projection `X_T ⟶ T` of every base change of the situation is proper, being a base change
of `ℙⁿ_ℤ ⟶ Spec ℤ`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isProper_projection (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y) :
    Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).projection T).hom := by
  have hf : Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).f.hom :=
    (Stacks.AlgebraicGeometry.Space.isProper_yoneda_map_iff B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _).2
      (inferInstanceAs (IsProper (Stacks.AlgebraicGeometry.projectiveSpaceOver n Stacks.AlgebraicGeometry.integerBase ↘ Stacks.AlgebraicGeometry.integerBase)))
  exact (Stacks.AlgebraicGeometry.Space.isProper_isStableUnderBaseChange B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).of_isPullback
    (Stacks.AlgebraicGeometry.ProjectiveQuot.isPullback_space T) hf

/-- **Every quotient of finite presentation has support proper over the test scheme**: the
support is closed (Stacks 07TZ) and `X_T ⟶ T` is proper, so every closed subset of `|X_T|` is
proper over `T`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuot.isProperlySupportedOver_of_isFinitePresentationOnSite
    (T : Stacks.AlgebraicGeometry.Space.SchemesOver (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).Y)
    (G : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space T).obj ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space T).property)
    [(Stacks.SheafOfModules.IsFinitePresentationOnSite G)] : (Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).IsProperlySupportedOver T G := by
  have hcl := Stacks.AlgebraicGeometry.Space.isClosed_supportOfSheaf_of_isFiniteTypeOnSite B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space T).obj ((Stacks.AlgebraicGeometry.ProjectiveQuot.quotSituation B n r).space
        T).property G
  exact ⟨hcl, Stacks.AlgebraicGeometry.Space.isProperOver_of_isProper B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ _ _ _
    (Stacks.AlgebraicGeometry.ProjectiveQuot.isProper_projection T) _ hcl⟩

end AlgebraicGeometry.ProjectiveQuot

end
