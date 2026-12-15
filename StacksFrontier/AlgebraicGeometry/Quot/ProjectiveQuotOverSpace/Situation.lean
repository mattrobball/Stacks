/-
Copyright (c) 2026 Stacks Project Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SiteSituation

/-!
# The Quot situation of a module on `B × ℙⁿ_ℤ` over an algebraic space `B`

Stacks 0DPB is about an algebraic space `B`, the product `X = B × ℙⁿ_ℤ` and an `𝒪_X`-module `ℱ`
of finite presentation.  On the big fppf site over `Spec ℤ` (`AlgebraicGeometry.integerBase`)
this file builds that situation: `X` is the fibre product of the structure morphism
`ℙⁿ_ℤ ⟶ Spec ℤ` (the morphism of `AlgebraicGeometry.ProjectiveQuot.quotSituation`) with the
unique morphism `B ⟶ Spec ℤ`, and `X ⟶ B` is the second projection, of finite presentation as a
base change of `ℙⁿ_ℤ ⟶ Spec ℤ`.

For a test scheme `T` over `B` the base change `X_T = X ×_B T` is identified with the algebraic
space represented by the scheme `ℙⁿ_T`: both are base changes of `ℙⁿ_ℤ ⟶ Spec ℤ` along the unique
morphism `T ⟶ Spec ℤ` (pasting of cartesian squares).  Under these identifications the morphisms
of base changes induced by morphisms of test schemes are the morphisms of projective spaces.

## Main definitions

* `AlgebraicGeometry.ProjectiveQuotOverSpace.toBaseSpace`: the unique morphism `B ⟶ Spec ℤ`.
* `AlgebraicGeometry.ProjectiveQuotOverSpace.productSpace`: `X = B × ℙⁿ_ℤ`.
* `AlgebraicGeometry.ProjectiveQuotOverSpace.situation`: the Quot situation `ℱ/X/B` of
  Stacks 09TR at the data of Stacks 0DPB.
* `AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso`: `h_{ℙⁿ_T} ≅ X_T`.

## Main results

* `AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso_hom_relativeMap`: the morphisms of base
  changes are the morphisms of projective spaces.

## References

* [Stacks Project, Tag 0DPB](https://stacks.math.columbia.edu/tag/0DPB)
* [Stacks Project, Tag 09TR](https://stacks.math.columbia.edu/tag/09TR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProjectiveQuotOverSpace

open _root_.Stacks.AlgebraicGeometry.ProjectiveQuot

universe u

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} (n : ℕ)

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

/-! ### The product `B × ℙⁿ_ℤ` -/

/-- The presheaf represented by the base `Spec ℤ` is terminal among presheaves on the site. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isTerminal_yoneda_siteBase :
    IsTerminal (yoneda.obj (siteBase B)) :=
  IsTerminal.isTerminalObj yoneda _ (isTerminal_siteBase B)

/-- **The unique morphism `B ⟶ Spec ℤ`** of an algebraic space over `Spec ℤ`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.toBaseSpace (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    Y ⟶ Stacks.AlgebraicGeometry.schemeSpace (siteBase B) :=
  ObjectProperty.homMk (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isTerminal_yoneda_siteBase.from Y.obj)

/-- **`X = B × ℙⁿ_ℤ`**, the fibre product of `ℙⁿ_ℤ ⟶ Spec ℤ` with `B ⟶ Spec ℤ`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productSpace (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase :=
  Stacks.AlgebraicGeometry.AlgebraicSpaces.fiberProduct B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    (quotSituation B n 0).f (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.toBaseSpace Y)

/-- The first projection `B × ℙⁿ_ℤ ⟶ ℙⁿ_ℤ`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productFst (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productSpace n Y ⟶ (quotSituation B n 0).X :=
  ObjectProperty.homMk (pullback.fst _ _)

/-- The second projection `B × ℙⁿ_ℤ ⟶ B`, the morphism of the situation. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productSnd (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productSpace n Y ⟶ Y :=
  ObjectProperty.homMk (pullback.snd _ _)

/-- The square formed by the two projections of `B × ℙⁿ_ℤ`, the structure morphism
`ℙⁿ_ℤ ⟶ Spec ℤ` and the unique morphism `B ⟶ Spec ℤ` is cartesian. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isPullback_productSpace (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    IsPullback (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productFst n Y) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productSnd n Y) (quotSituation B n 0).f (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.toBaseSpace Y) :=
  Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ _

/-- The projection `B × ℙⁿ_ℤ ⟶ B` is of finite presentation, as a base change of
`ℙⁿ_ℤ ⟶ Spec ℤ`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFinitePresentation_productSnd (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :
    Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productSnd n Y).hom :=
  (Stacks.AlgebraicGeometry.Space.isFinitePresentation_isStableUnderBaseChange B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase).of_isPullback (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isPullback_productSpace n Y)
    (quotSituation B n 0).finitePresentation

/-- **The Quot situation of Stacks 0DPB**: the projection `X = B × ℙⁿ_ℤ ⟶ B` together with a
quasi-coherent `𝒪_X`-module `ℱ` (Stacks 09TR). -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.situation (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productSpace n Y).obj
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productSpace n Y).property) (hF : (Stacks.SheafOfModules.IsQuasicoherentOnSite F)) :
    Stacks.AlgebraicGeometry.Space.QuotSituation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase where
  X := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productSpace n Y
  Y := Y
  f := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productSnd n Y
  F := F
  quasicoherent := hF
  finitePresentation := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFinitePresentation_productSnd n Y

/-! ### Projective frames -/

variable (B) in
/-- **A projective frame** on a Quot situation `F/X/Y` over `Spec ℤ`: a cartesian square
exhibiting `X ⟶ Y` as the base change of `ℙⁿ_ℤ ⟶ Spec ℤ` along the unique morphism
`Y ⟶ Spec ℤ`, that is, an identification `X = Y × ℙⁿ_ℤ` over `Y`. -/
structure _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.ProjectiveFrame (D : Stacks.AlgebraicGeometry.Space.QuotSituation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) where
  /-- The projection `X ⟶ ℙⁿ_ℤ`. -/
  toProjective : D.X ⟶ (quotSituation B n 0).X
  /-- The square is cartesian. -/
  isPullback : IsPullback toProjective D.f (quotSituation B n 0).f (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.toBaseSpace D.Y)

/-- The situation of Stacks 0DPB carries its projective frame. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.situationFrame (Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productSpace n Y).obj
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productSpace n Y).property) (hF : (Stacks.SheafOfModules.IsQuasicoherentOnSite F)) :
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.ProjectiveFrame B n (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.situation n Y F hF) :=
  ⟨Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.productFst n Y, Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isPullback_productSpace n Y⟩

/-! ### The base changes are projective spaces -/

variable {n} {D : Stacks.AlgebraicGeometry.Space.QuotSituation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase}
  (E : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.ProjectiveFrame B n D)

/-- The composite `T ⟶ B ⟶ Spec ℤ` is the morphism represented by `T ⟶ Spec ℤ`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hom_comp_toBaseSpace (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y) :
    T.hom ≫ Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.toBaseSpace D.Y = Stacks.AlgebraicGeometry.schemeSpaceMap (toSiteBase B T.left) :=
  Subsingleton.elim (α := (Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase).obj T.left ⟶
    Stacks.AlgebraicGeometry.schemeSpace (siteBase B)) _ _

/-- `X_T ⟶ ℙⁿ_ℤ` and `X_T ⟶ T` exhibit `X_T` as the base change of `ℙⁿ_ℤ ⟶ Spec ℤ` along
`T ⟶ Spec ℤ` (pasting). -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isPullback_space (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y) :
    IsPullback (D.sourceProjection T ≫ E.toProjective)
      (D.projection T) (quotSituation B n 0).f
      (Stacks.AlgebraicGeometry.schemeSpaceMap (toSiteBase B T.left)) := by
  have h₁ : IsPullback (D.sourceProjection T)
      (D.projection T) (D.f) T.hom :=
    Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (D.f) T.hom
  rw [← Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hom_comp_toBaseSpace T]
  exact h₁.paste_horiz E.isPullback

/-- **The base change `X_T` of `X = B × ℙⁿ_ℤ` is the algebraic space of `ℙⁿ_T`.** -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y) :
    Stacks.AlgebraicGeometry.schemeSpace (projectiveSite B n T.left) ≅ D.space T :=
  (isPullback_projectiveSiteSpace (r := 0) T.left).isoIsPullback _ _ (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isPullback_space E T)

/-- Under `spaceIso`, the projection `X_T ⟶ X ⟶ ℙⁿ_ℤ` is the morphism `ℙⁿ_T ⟶ ℙⁿ_ℤ` induced by
`T ⟶ Spec ℤ`. -/
@[reassoc (attr := simp)]
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso_hom_sourceProjection_toProjective (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y) :
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E T).hom ≫ D.sourceProjection T ≫ E.toProjective =
      Stacks.AlgebraicGeometry.schemeSpaceMap (projectiveSiteMap B n (toSiteBase B T.left)) :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- Under `spaceIso`, the projection `X_T ⟶ T` is the structure morphism `ℙⁿ_T ⟶ T`. -/
@[reassoc (attr := simp)]
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso_hom_projection (T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y) :
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E T).hom ≫ D.projection T =
      Stacks.AlgebraicGeometry.schemeSpaceMap (projectiveSiteStructure B n T.left) :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- **The morphisms of base changes are the morphisms of projective spaces.** -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso_hom_relativeMap {T' T : Stacks.AlgebraicGeometry.Space.SchemesOver D.Y} (h : T' ⟶ T) :
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E T').hom ≫ D.relativeMap h =
      Stacks.AlgebraicGeometry.schemeSpaceMap (projectiveSiteMap B n h.left) ≫ (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E T).hom := by
  refine (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isPullback_space E T).hom_ext ?_ ?_
  · rw [Category.assoc, Stacks.AlgebraicGeometry.Space.baseChangeMap_comp_projection_assoc,
      Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso_hom_sourceProjection_toProjective, Category.assoc,
      Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso_hom_sourceProjection_toProjective]
    refine ObjectProperty.hom_ext _ ?_
    change yoneda.map _ = yoneda.map _ ≫ yoneda.map _
    rw [← Functor.map_comp, ← projectiveSiteMap_comp]
    exact congrArg (fun k => yoneda.map (projectiveSiteMap B n k))
      ((isTerminal_siteBase B).hom_ext _ _)
  · rw [Category.assoc, Stacks.AlgebraicGeometry.Space.baseChangeMap_comp_inclusion, ← Category.assoc,
      Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso_hom_projection, Category.assoc, Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso_hom_projection]
    refine ObjectProperty.hom_ext _ ?_
    change yoneda.map _ ≫ yoneda.map _ = yoneda.map _ ≫ yoneda.map _
    rw [← Functor.map_comp, ← Functor.map_comp, (isPullback_projectiveSite B n h.left).w]

end AlgebraicGeometry.ProjectiveQuotOverSpace

end
