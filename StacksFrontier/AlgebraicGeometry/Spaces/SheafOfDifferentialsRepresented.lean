module

public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleDifferentialsIso
public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleFiniteType
public import StacksFrontier.AlgebraicGeometry.Spaces.ModuleChartCorrespondence
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedModuleComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsMap
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace
public import StacksFrontier.CategoryTheory.Sites.YonedaRepresentableMorphism

/-!
# The sheaf of differentials of a morphism of represented algebraic spaces

Let `α : U ⟶ V` be a morphism of the big fppf site over a scheme `S`, and let
`ψ = schemeSpaceMap α : yoneda.obj U ⟶ yoneda.obj V` be the morphism of algebraic spaces it
represents.  This module compares the spaces-level sheaf of differentials `Ω_{ψ}` of Stacks 04CT
with the small-étale module `(Ω_{U/V})^a` associated to the Zariski sheaf of relative
differentials of the morphism of schemes underlying `α`.

Both objects corepresent a class of derivations of the structure sheaf of the small étale site:
`Ω_{ψ}` the `ψ♯`-derivations (`AlgebraicGeometry.Space.universalDerivation_isUniversal`), and
`(Ω_{U/V})^a` the derivations annihilating the functions pulled back from an open of `V`
(Stacks 04CS, `AlgebraicGeometry.SmallEtale.existsUnique_postcomp_associatedDerivation`).  The
comparison
is therefore a matter of matching the two classes, and the matching is the content of this file:
a derivation of `𝒪` on the small étale site of a represented algebraic space annihilates the
image of `ψ♯` exactly when it annihilates every *chartwise pullback of a regular function* from
the target.

## Main definitions

* `AlgebraicGeometry.Space.representedModuleSiteEquivalence` is the equivalence of the module
  categories of the two small étale sites, and
  `AlgebraicGeometry.Space.representedChartBase` is the structure morphism of an étale chart of
  a represented algebraic space, read as a morphism of the big fppf site over `S`.
* `AlgebraicGeometry.Space.representedOpenChart` reads an open of the scheme underlying `U` as
  an étale chart of `yoneda.obj U`, and
  `AlgebraicGeometry.Space.representedOpenChartDiagram` is the diagram of charts an open of the
  target and its preimage make up.
* `AlgebraicGeometry.Space.representedUniversalDerivation` is the canonical derivation `d^a` of
  Stacks 04CS read on the small étale site of the represented algebraic space, as a
  `ψ`-derivation, and `AlgebraicGeometry.Space.representedDifferentialsComparison` is the
  comparison map `(Ω_{U/V})^a ⟶ Ω_{ψ}` it produces.
* `AlgebraicGeometry.Space.sheafOfDifferentialsRepresentedIso` is **Stacks 04CS for a morphism
  of represented algebraic spaces**: the isomorphism `Ω_{ψ} ≅ (Ω_{U/V})^a`.

## Main results

* `AlgebraicGeometry.Space.isIso_representedDifferentialsComparison`: **the comparison map is an
  isomorphism.**  This is the deliverable: the canonical derivation `d^a` is a `ψ`-derivation
  and the universal `ψ`-derivation annihilates the functions pulled back from an open of the
  target, so the two corepresented classes of derivations coincide.
* `AlgebraicGeometry.Space.representedUniversalDerivation_d` and
  `AlgebraicGeometry.Space.restrictedUniversalDerivation_pullbackSection`: the two halves of
  that coincidence.
* `AlgebraicGeometry.Space.isZero_representedAssociatedModule_iff`: the comparison functor
  detects the zero object at a quasi-coherent module.
* `AlgebraicGeometry.Space.structureSharpInverseImageSet_comp_eq_of_chartPullback` and
  `AlgebraicGeometry.Space.chartPullback_eq_of_structureSharpInverseImageSet_comp_eq`: **two
  morphisms out of `𝒪_X` agree after `f♯ : f^{-1}𝒪_Y ⟶ 𝒪_X` if and only if they agree on every
  chartwise pullback of a regular function.**  This is the translation between the two
  descriptions of a relative derivation, in both directions.
* `AlgebraicGeometry.Space.chartBaseChangeMap_comp_representedChartBase`: the square of a chart
  index over a morphism of represented algebraic spaces commutes already in the big fppf site.
* `AlgebraicGeometry.Space.associatedDerivation_chartPullback`: **the canonical derivation `d^a`
  of Stacks 04CS annihilates every chartwise pullback of a regular function from the target.**

## Implementation notes

**Why `representedModuleSiteEquivalence` is built here rather than reused.**
`AlgebraicGeometry.Space.representedModuleEquivalence`
(`StacksFrontier/AlgebraicGeometry/Spaces/AffineChartSchemeModuleComparison.lean:189`) is the same
construction, universe-polymorphic in the module universe, and reusing it would be the right
thing.  It cannot be imported here: `AffineChartSchemeModuleComparison` drags
`ChartSpaceGlobalPresentation` into this file's import closure, and that makes
`StacksFrontier/AlgebraicGeometry/Spaces/UniversalThickeningFormallyEtale.lean:283` fail with
`stuck at solving universe constraint u + 1 =?= max (u + 1) ?u` while unifying
`Abelian (Modules …)` with `Abelian.{max (u + 1) ?u, …} (SheafOfModules.{max (u + 1) u ?u, …} …)`.
So the two constructions are deliberately kept apart until that constraint is fixed at its
source; neither is to be deleted in favour of the other meanwhile.

The sections of an inverse image `f^{-1}𝒪_Y` are not described by a formula anywhere in this
development, so the vanishing of a derivation on them is never checked sectionwise.  It is
checked in the direct-image form of the structure map, where
`AlgebraicGeometry.Space.moduleChartProjection_ext` presents the sections over an étale chart
`V` of `Y` as a limit over the étale charts of `X` above `X ×_Y V`, and
`AlgebraicGeometry.Space.moduleChartProjection_app_structureSharp` computes the chart projection
of `f♯` as `AlgebraicGeometry.Space.chartPullback`; the two forms of the structure map are
matched by `AlgebraicGeometry.Space.structureSharpInverseImage_of_structureSharpSetComp` and
`AlgebraicGeometry.Space.structureSharpSetComp_of_structureSharpInverseImage`.

This pin elaborates with strict transparency, and the terms of the small étale ringed site are
large.  Two consequences shape the statements below.  First, the naturality of a chart
projection is quoted through `Stacks.Sites.natTrans_app_apply`, an abstract restatement of
`CategoryTheory.NatTrans.naturality_apply`: applying the Mathlib lemma directly at the small
étale site is a deterministic `whnf` timeout, while applying the abstract one is immediate.
Second, `AlgebraicGeometry.Space.representedChartBase` exists so that the structure morphism of
a chart carries the type `AlgebraicGeometry.Space.chartBaseChangeMap` composes with; the Yoneda
element `yonedaEquiv V.1.hom` has a definitionally equal but syntactically different type, which
`rw` rejects.

## References

* [Stacks Project, Tag 04CS](https://stacks.math.columbia.edu/tag/04CS)
* [Stacks Project, Tag 04CT](https://stacks.math.columbia.edu/tag/04CT)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8), the structure map of a
  morphism of algebraic spaces in its two forms.
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU), the chartwise
  description of the direct image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Opposite

universe u v₁ v₂ u₁ u₂

namespace Stacks.Sites

/-- Naturality of a natural transformation of functors with values in types, on an element.

This is `CategoryTheory.NatTrans.naturality_apply` restated without the concrete-category
coercions; it is quoted rather than used directly because the Mathlib statement does not
elaborate at the small étale ringed site within the heartbeat budget. -/
theorem natTrans_app_apply {C : Type u₁} [Category.{v₁} C] {F G : C ⥤ Type u}
    (φ : F ⟶ G) {A E : C} (δ : A ⟶ E) (x : F.obj A) :
    φ.app E (F.map δ x) = G.map δ (φ.app A x) :=
  NatTrans.naturality_apply φ δ x

/-- Two equal morphisms of sheaves of types agree on sections. -/
theorem sheafHom_congr_app {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {A E : CategoryTheory.Sheaf J (Type u)} {m m' : A ⟶ E} (hm : m = m') (Z : Cᵒᵖ)
    (b : A.obj.obj Z) : m.hom.app Z b = m'.hom.app Z b := by rw [hm]

end Stacks.Sites

namespace PresheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)
  {R : Dᵒᵖ ⥤ CommRingCat.{u}} {M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)}
  {Base₀ : Dᵒᵖ ⥤ CommRingCat.{u}} {φ₀ : Base₀ ⟶ R}

/-- **A derivation of a presheaf of modules, read on the restriction along a functor, over an
arbitrary base.**  The underlying additive map, the Leibniz rule and the compatibility with
restriction are those of the given derivation; the vanishing on the new base is the hypothesis.

The restriction is `PresheafOfModules.pushforward` along the identity comparison of the
coefficient rings, which is the shape in which a transport along an equivalence of sites that
matches the two structure sheaves appears. -/
noncomputable def _root_.Stacks.PresheafOfModules.Derivation.pushforwardOfId (d : PresheafOfModulesOfCommRing.Derivation' M φ₀)
    {Base : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : Base ⟶ F.op ⋙ R)
    (hφ : ∀ (X : Cᵒᵖ) (a : Base.obj X),
      d.d (X := F.op.obj X) ((φ.app X).hom a) = 0) :
    PresheafOfModulesOfCommRing.Derivation' ((PresheafOfModules.pushforward
        (𝟙 ((F.op ⋙ R) ⋙ forget₂ CommRingCat.{u} RingCat.{u}))).obj M) φ where
  d {X} := d.d (X := F.op.obj X)
  d_mul {_X} a b := d.d_mul a b
  d_map {_X _Y} g x := d.d_map (F.op.map g) x
  d_app {X} a := hφ X a

end PresheafOfModules

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The equivalence of module categories of a represented algebraic space -/

/-- The first coherence identity of the two structure-sheaf comparisons of the equivalence of
small étale sites: both comparisons are identities and the counit of the equivalence does not
move the underlying scheme of an object. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedStructureMap_counit_coherence (C : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    Functor.whiskerRight (NatTrans.op (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS C).counit)
        (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj C) C.left.property).obj =
      (Stacks.AlgebraicGeometry.Space.representedStructureMapInverse B S hS C).hom ≫
        (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS C).inverse.op.whiskerLeft
          (Stacks.AlgebraicGeometry.Space.representedStructureMap B S hS C).hom := by
  ext : 2
  exact rfl

/-- The second coherence identity of the two structure-sheaf comparisons of the equivalence of
small étale sites. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedStructureMap_unit_coherence (C : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    (Stacks.AlgebraicGeometry.Space.representedStructureMap B S hS C).hom ≫
        (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS C).functor.op.whiskerLeft
          (Stacks.AlgebraicGeometry.Space.representedStructureMapInverse B S hS C).hom ≫
        Functor.whiskerRight (NatTrans.op (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS C).unit)
          (Stacks.AlgebraicGeometry.Space.ringStructureSheaf B S hS (yoneda.obj C)).obj =
      𝟙 (Stacks.AlgebraicGeometry.Space.ringStructureSheaf B S hS (yoneda.obj C)).obj := by
  ext : 2
  exact rfl

/-- **The modules on the small étale site of a represented algebraic space are the modules on
the small étale site of the representing scheme.**  The equivalence of sites matches the two
structure sheaves on the nose, so the two transports of modules along it,
`AlgebraicGeometry.Space.representedModulePushforward` and
`AlgebraicGeometry.Space.representedModuleRestriction`, are mutually inverse. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedModuleSiteEquivalence (C : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    SheafOfModules.{u} (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf
        (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj C) C.left.property) ≌
      SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringStructureSheaf B S hS (yoneda.obj C)) :=
  SheafOfModules.pushforwardPushforwardEquivalence
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS C)
    (Stacks.AlgebraicGeometry.Space.representedStructureMap B S hS C) (Stacks.AlgebraicGeometry.Space.representedStructureMapInverse B S hS C)
    (Stacks.AlgebraicGeometry.Space.representedStructureMap_counit_coherence B S hS C)
    (Stacks.AlgebraicGeometry.Space.representedStructureMap_unit_coherence B S hS C)

/-- The functor of `AlgebraicGeometry.Space.representedModuleSiteEquivalence` is
`AlgebraicGeometry.Space.representedModulePushforward`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedModuleSiteEquivalence_functor (C : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    (Stacks.AlgebraicGeometry.Space.representedModuleSiteEquivalence B S hS C).functor =
      Stacks.AlgebraicGeometry.Space.representedModulePushforward B S hS C :=
  rfl

/-- The inverse of `AlgebraicGeometry.Space.representedModuleSiteEquivalence` is
`AlgebraicGeometry.Space.representedModuleRestriction`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedModuleSiteEquivalence_inverse (C : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    (Stacks.AlgebraicGeometry.Space.representedModuleSiteEquivalence B S hS C).inverse =
      Stacks.AlgebraicGeometry.Space.representedModuleRestriction B S hS C :=
  rfl

variable {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-! ### The two descriptions of a relative derivation -/

/-- A chart projection of the structure map followed by a direct image is the morphism applied
to the chartwise pullback of regular functions. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleChartProjection_app_structureSharpSet (f : X ⟶ Y)
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op)
    {E : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Type u)}
    (δ : Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X ⟶ E)
    (b : (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS Y).obj.obj (op V))
    (x : (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f ⋙
      Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (op V)).obj
        (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X))
    (hx : (Stacks.AlgebraicGeometry.Space.moduleChartProjection B S hS f V j).app (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X) x =
      Stacks.AlgebraicGeometry.Space.chartPullback B S hS f V j b) :
    (Stacks.AlgebraicGeometry.Space.moduleChartProjection B S hS f V j).app E
        ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f ⋙
            Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (op V)).map δ x) =
      δ.hom.app j.right (Stacks.AlgebraicGeometry.Space.chartPullback B S hS f V j b) :=
  Eq.trans (Stacks.Sites.natTrans_app_apply (Stacks.AlgebraicGeometry.Space.moduleChartProjection B S hS f V j) δ x)
    (congrArg (δ.hom.app j.right) hx)

/-- **Two morphisms out of `𝒪_X` agree after `f♯ : f^{-1}𝒪_Y ⟶ 𝒪_X` as soon as they agree on
every chartwise pullback of a regular function.**

The sections of the direct image over an étale chart `V` of `Y` are a limit over the étale
charts of `X` above `X ×_Y V`, and the chart projection of `f♯` is pullback of regular
functions along the induced morphism of charts; so the hypothesis gives the identity in the
direct-image form of the structure map, which
`AlgebraicGeometry.Space.structureSharpInverseImage_of_structureSharpSetComp` carries back to
the inverse-image form. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.structureSharpInverseImageSet_comp_eq_of_chartPullback (f : X ⟶ Y)
    {E : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Type u)}
    (δ ε : Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X ⟶ E)
    (h : ∀ (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
      (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op)
      (b : (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS Y).obj.obj (op V)),
      δ.hom.app j.right (Stacks.AlgebraicGeometry.Space.chartPullback B S hS f V j b) =
        ε.hom.app j.right (Stacks.AlgebraicGeometry.Space.chartPullback B S hS f V j b)) :
    Stacks.AlgebraicGeometry.Space.structureSharpInverseImageSet B S hS f ≫ δ =
      Stacks.AlgebraicGeometry.Space.structureSharpInverseImageSet B S hS f ≫ ε := by
  refine Stacks.AlgebraicGeometry.Space.structureSharpInverseImage_of_structureSharpSetComp B S hS f δ ε ?_
  refine Stacks.CategoryTheory.Sheaf.hom_ext_sections (fun W b ↦ ?_)
  obtain ⟨V⟩ := W
  refine Stacks.AlgebraicGeometry.Space.moduleChartProjection_ext B S hS f V E (fun j ↦ ?_)
  refine Eq.trans (Stacks.AlgebraicGeometry.Space.moduleChartProjection_app_structureSharpSet B S hS f V j δ b _
    (Stacks.AlgebraicGeometry.Space.moduleChartProjection_app_structureSharp B S hS f V j b)) ?_
  exact Eq.trans (h V j b) (Stacks.AlgebraicGeometry.Space.moduleChartProjection_app_structureSharpSet B S hS f V j ε b _
    (Stacks.AlgebraicGeometry.Space.moduleChartProjection_app_structureSharp B S hS f V j b)).symm

/-- **Two morphisms out of `𝒪_X` which agree after `f♯ : f^{-1}𝒪_Y ⟶ 𝒪_X` agree on every
chartwise pullback of a regular function.**  This is the converse of
`AlgebraicGeometry.Space.structureSharpInverseImageSet_comp_eq_of_chartPullback`, obtained from
the same two computations read in the other direction. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartPullback_eq_of_structureSharpInverseImageSet_comp_eq (f : X ⟶ Y)
    {E : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Type u)}
    (δ ε : Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X ⟶ E)
    (h : Stacks.AlgebraicGeometry.Space.structureSharpInverseImageSet B S hS f ≫ δ =
      Stacks.AlgebraicGeometry.Space.structureSharpInverseImageSet B S hS f ≫ ε)
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V)) (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS X).op)
    (b : (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS Y).obj.obj (op V)) :
    δ.hom.app j.right (Stacks.AlgebraicGeometry.Space.chartPullback B S hS f V j b) =
      ε.hom.app j.right (Stacks.AlgebraicGeometry.Space.chartPullback B S hS f V j b) := by
  have hdi := Stacks.AlgebraicGeometry.Space.structureSharpSetComp_of_structureSharpInverseImage B S hS f δ ε h
  have hb : (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f ⋙
        Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (op V)).map δ
        ((Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS f).hom.app (op V) b) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f ⋙
        Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS Y.obj) (op V)).map ε
        ((Stacks.AlgebraicGeometry.Space.structureSharpSet B S hS f).hom.app (op V) b) :=
    Stacks.Sites.sheafHom_congr_app hdi (op V) b
  refine Eq.trans (Stacks.AlgebraicGeometry.Space.moduleChartProjection_app_structureSharpSet B S hS f V j δ b _
    (Stacks.AlgebraicGeometry.Space.moduleChartProjection_app_structureSharp B S hS f V j b)).symm ?_
  exact Eq.trans (congrArg ((Stacks.AlgebraicGeometry.Space.moduleChartProjection B S hS f V j).app E) hb)
    (Stacks.AlgebraicGeometry.Space.moduleChartProjection_app_structureSharpSet B S hS f V j ε b _
      (Stacks.AlgebraicGeometry.Space.moduleChartProjection_app_structureSharp B S hS f V j b))

/-! ### Charts of a represented algebraic space -/

/-- The structure morphism of an étale chart of a represented algebraic space, read as a
morphism of the big fppf site over `S`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedChartBase (C : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace C).obj) :
    (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS (Stacks.AlgebraicGeometry.schemeSpace C).obj).obj V ⟶ C :=
  yonedaEquiv V.obj.hom

/-- The Yoneda morphism of the structure morphism of a chart is the chart itself. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.yoneda_map_representedChartBase (C : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace C).obj) :
    yoneda.map (Stacks.AlgebraicGeometry.Space.representedChartBase B S hS C V) = V.obj.hom :=
  Stacks.CategoryTheory.yoneda_map_yonedaEquiv V.obj.hom

/-- The structure morphism of a chart of a represented algebraic space is étale on underlying
schemes: the chart is an object of the small étale site of the representing scheme, under
`AlgebraicGeometry.Space.representedSmallEtaleEquivalence`. -/
instance _root_.Stacks.AlgebraicGeometry.Space.etale_toScheme_representedChartBase (C : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace C).obj) :
    Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.representedChartBase B S hS C V)) :=
  Stacks.AlgebraicGeometry.SmallEtale.etale_objHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
    C.left.property ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS C).functor.obj V)

variable {U' V' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (α : U' ⟶ V')

/-- **The square of a chart index over a morphism of represented algebraic spaces commutes in
the big fppf site.**  Over a represented algebraic space a chart and its structure morphism are
a morphism of the big fppf site, and the commuting triangle of
`AlgebraicGeometry.Space.chartDiagramOfIndex` is the Yoneda image of this square. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartBaseChangeMap_comp_representedChartBase
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace V').obj)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap α) V))
      (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS (Stacks.AlgebraicGeometry.schemeSpace U')).op) :
    Stacks.AlgebraicGeometry.Space.chartBaseChangeMap B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap α) V j ≫ Stacks.AlgebraicGeometry.Space.representedChartBase B S hS V' V =
      Stacks.AlgebraicGeometry.Space.representedChartBase B S hS U' j.right.unop ≫ α := by
  refine yoneda.map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, Stacks.AlgebraicGeometry.Space.yoneda_map_representedChartBase,
    Stacks.AlgebraicGeometry.Space.yoneda_map_representedChartBase]
  exact ((Stacks.AlgebraicGeometry.Space.chartDiagramOfIndex B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap α) V j).comm).symm

/-- **The canonical derivation `d^a` of Stacks 04CS annihilates every chartwise pullback of a
regular function from the target.**

The chartwise pullback is pullback of a function on the scheme underlying a chart `V` of the
target along the morphism of schemes which the chart index induces, and that morphism commutes
with the two structure morphisms to the scheme underlying `V'`
(`AlgebraicGeometry.Space.chartBaseChangeMap_comp_representedChartBase`).  The chart `V` is
étale over that scheme, so this is
`AlgebraicGeometry.SmallEtale.associatedDerivation_etaleBase_eq_zero`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.associatedDerivation_chartPullback
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace V').obj)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap α) V))
      (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS (Stacks.AlgebraicGeometry.schemeSpace U')).op)
    (b : (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace V')).obj.obj (op V)) :
    (Stacks.AlgebraicGeometry.SmallEtale.associatedDerivation (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        U'.left.property ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α)).d
        (X := op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U').functor.obj j.right.unop))
      (Stacks.AlgebraicGeometry.Space.chartPullback B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap α) V j b) = 0 :=
  Stacks.AlgebraicGeometry.SmallEtale.associatedDerivation_etaleBase_eq_zero (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
    U'.left.property ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α)
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.representedChartBase B S hS V' V))
    (op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U').functor.obj j.right.unop))
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.chartBaseChangeMap B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap α) V j))
    (Eq.trans
      (Eq.trans ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_comp _ _).symm
        (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
          (Stacks.AlgebraicGeometry.Space.chartBaseChangeMap_comp_representedChartBase B S hS α V j)))
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_comp _ _))
    b


/-! ### The canonical derivation `d^a` as a `ψ♯`-derivation -/

/-- The small-étale module associated to the Zariski sheaf of relative differentials of the
morphism of schemes underlying `α`, read on the small étale site of the represented algebraic
space `yoneda.obj U`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.representedRelativeDifferentials :
    SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace U')) :=
  (Stacks.AlgebraicGeometry.Space.representedAssociatedModule B S hS U' (Stacks.AlgebraicGeometry.schemeSpace U').property).obj
    (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α))

/-- The canonical derivation `d^a` of Stacks 04CS on the small étale site of the scheme
underlying `U`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation :=
  Stacks.AlgebraicGeometry.SmallEtale.associatedDerivation (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
    U'.left.property ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α)

/-- **The canonical derivation `d^a`, read on the small étale site of the represented algebraic
space, as a morphism of the underlying sheaves of sets.** -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedAssociatedDerivationHom :
    Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace U') ⟶
      Stacks.AlgebraicGeometry.Space.moduleSetSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace U')
        (Stacks.AlgebraicGeometry.Space.representedRelativeDifferentials B S hS α) :=
  Stacks.CategoryTheory.Sheaf.unaryOpHom
    (fun Z a ↦ (Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation B S hS α).d
      (X := op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U').functor.obj Z.unop)) a)
    (fun {_Z _W} g a ↦ ((Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation B S hS α).d_map
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U').functor.map g.unop).op a).symm)

/-- The value of `AlgebraicGeometry.Space.representedAssociatedDerivationHom` on a section. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedAssociatedDerivationHom_app
    (Z : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace U').obj)ᵒᵖ)
    (a : (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace U')).obj.obj Z) :
    (Stacks.AlgebraicGeometry.Space.representedAssociatedDerivationHom B S hS α).hom.app Z a =
      (Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation B S hS α).d
        (X := op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U').functor.obj Z.unop)) a :=
  rfl

/-- **The canonical derivation `d^a` annihilates the image of `ψ♯ : ψ^{-1}𝒪 ⟶ 𝒪`, in the form
of an identity of morphisms of sheaves of sets.**  By
`AlgebraicGeometry.Space.structureSharpInverseImageSet_comp_eq_of_chartPullback` it is enough
that it annihilate every chartwise pullback of a regular function, which is
`AlgebraicGeometry.Space.associatedDerivation_chartPullback`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.structureSharpInverseImageSet_comp_representedAssociatedDerivationHom :
    Stacks.AlgebraicGeometry.Space.structureSharpInverseImageSet B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap α) ≫
        Stacks.AlgebraicGeometry.Space.representedAssociatedDerivationHom B S hS α =
      Stacks.AlgebraicGeometry.Space.structureSharpInverseImageSet B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap α) ≫
        Stacks.AlgebraicGeometry.Space.zeroDerivationHom (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace U'))
          (Stacks.AlgebraicGeometry.Space.representedRelativeDifferentials B S hS α) :=
  Stacks.AlgebraicGeometry.Space.structureSharpInverseImageSet_comp_eq_of_chartPullback B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap α) _ _
    (fun V j b ↦ Stacks.AlgebraicGeometry.Space.associatedDerivation_chartPullback B S hS α V j b)

/-- **The canonical derivation `d^a` annihilates the image of `ψ♯ : ψ^{-1}𝒪 ⟶ 𝒪`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation_structureSharpInverseImage
    (Z : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace U').obj)ᵒᵖ)
    (a : (Stacks.AlgebraicGeometry.Space.inverseImageStructureSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap α)).obj.obj Z) :
    (Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation B S hS α).d
        (X := op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U').functor.obj Z.unop))
      (((Stacks.AlgebraicGeometry.Space.structureSharpInverseImage B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap α)).hom.app Z).hom a) = 0 :=
  Stacks.Sites.sheafHom_congr_app
    (Stacks.AlgebraicGeometry.Space.structureSharpInverseImageSet_comp_representedAssociatedDerivationHom B S hS α) Z a

/-- **The canonical derivation `d^a` of Stacks 04CS is a `ψ`-derivation of the structure sheaf
of the small étale site of the represented algebraic space.** -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedUniversalDerivation :
    PresheafOfModulesOfCommRing.Derivation' (Stacks.AlgebraicGeometry.Space.representedRelativeDifferentials B S hS α).val
      (Stacks.AlgebraicGeometry.Space.structureSharpInverseImage B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap α)).hom :=
  Stacks.PresheafOfModules.Derivation.pushforwardOfId
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U').functor
    (Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation B S hS α)
    (Stacks.AlgebraicGeometry.Space.structureSharpInverseImage B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap α)).hom
    (Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation_structureSharpInverseImage B S hS α)

/-- The value of the `ψ`-derivation of
`AlgebraicGeometry.Space.representedUniversalDerivation` is the value of `d^a`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedUniversalDerivation_d
    (Z : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace U').obj)ᵒᵖ)
    (a : (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace U')).obj.obj Z) :
    (Stacks.AlgebraicGeometry.Space.representedUniversalDerivation B S hS α).d a =
      (Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation B S hS α).d
        (X := op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U').functor.obj Z.unop)) a :=
  rfl

/-! ### Chart diagrams over a morphism of represented algebraic spaces -/

/-- **A square in the big fppf site over `S` is a diagram of étale scheme charts over the
morphism of represented algebraic spaces it induces.**  This is the converse of
`AlgebraicGeometry.Space.chartBaseChangeMap_comp_representedChartBase`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedChartDiagram
    (Z : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace U').obj) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace V').obj)
    (g : (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS (Stacks.AlgebraicGeometry.schemeSpace U').obj).obj Z ⟶
      (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS (Stacks.AlgebraicGeometry.schemeSpace V').obj).obj V)
    (hg : Stacks.AlgebraicGeometry.Space.representedChartBase B S hS U' Z ≫ α = g ≫ Stacks.AlgebraicGeometry.Space.representedChartBase B S hS V' V) :
    Stacks.AlgebraicGeometry.Space.ChartDiagram B S hS (Stacks.AlgebraicGeometry.schemeSpace U').obj (Stacks.AlgebraicGeometry.schemeSpace V').obj (Stacks.AlgebraicGeometry.schemeSpaceMap α).hom where
  U := Z
  V := V
  g := g
  comm := by
    rw [← Stacks.AlgebraicGeometry.Space.yoneda_map_representedChartBase B S hS U' Z,
      ← Stacks.AlgebraicGeometry.Space.yoneda_map_representedChartBase B S hS V' V,
      show (Stacks.AlgebraicGeometry.schemeSpaceMap α).hom = yoneda.map α from rfl]
    exact Eq.trans (yoneda.map_comp _ _).symm
      (Eq.trans (congrArg yoneda.map hg) (yoneda.map_comp _ _))

/-! ### Opens of the chart as charts of the represented algebraic space -/

/-- An open of the scheme underlying an object `C` of the big fppf site, read as an étale chart
of the represented algebraic space `yoneda.obj C`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedOpenChart (C : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj C).Opens) :
    Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace C).obj :=
  (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS C).inverse.obj
    ((Stacks.AlgebraicGeometry.SmallEtale.opensToSmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj C) C.left.property).obj W)

/-- The structure morphism to `S` of the chart attached to an open is the open immersion
followed by the structure morphism of `C`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.inclusion_map_representedOpenChart_hom (C : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj C).Opens) :
    B.inclusion.map ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS (Stacks.AlgebraicGeometry.schemeSpace C).obj).obj
        (Stacks.AlgebraicGeometry.Space.representedOpenChart B S hS C W)).hom =
      W.ι ≫ B.inclusion.map C.hom :=
  rfl

/-- The structure morphism of the chart attached to an open is the open immersion. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toScheme_representedChartBase_representedOpenChart (C : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj C).Opens) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
        (Stacks.AlgebraicGeometry.Space.representedChartBase B S hS C (Stacks.AlgebraicGeometry.Space.representedOpenChart B S hS C W)) =
      W.ι := by
  have h : Stacks.AlgebraicGeometry.Space.representedChartBase B S hS C (Stacks.AlgebraicGeometry.Space.representedOpenChart B S hS C W) =
      Over.homMk (ObjectProperty.homMk W.ι) rfl := yonedaEquiv_yoneda_map _
  rw [h]
  rfl

/-- A morphism of the big fppf site over `S` is compatible with the structure morphisms to
`S`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toScheme_map_comp_inclusion_map_hom :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α ≫ B.inclusion.map V'.hom =
      B.inclusion.map U'.hom :=
  congrArg B.inclusion.map (Over.w α)

/-- **The restriction of `α` to the preimage of an open is compatible with the structure
morphisms to `S`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.resLE_comp_open_ι_comp (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V').Opens) :
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α).resLE W
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α ⁻¹ᵁ W) le_rfl ≫
        (W.ι ≫ B.inclusion.map V'.hom) =
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α ⁻¹ᵁ W).ι ≫ B.inclusion.map U'.hom := by
  rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
    Stacks.AlgebraicGeometry.Space.toScheme_map_comp_inclusion_map_hom]

/-- The restriction of `α` to the preimage of an open, as a morphism of the big fppf site over
`S` between the charts the two opens define. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedOpenChartMap
    (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V').Opens) :
    (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS (Stacks.AlgebraicGeometry.schemeSpace U').obj).obj
        (Stacks.AlgebraicGeometry.Space.representedOpenChart B S hS U'
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α ⁻¹ᵁ W)) ⟶
      (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS (Stacks.AlgebraicGeometry.schemeSpace V').obj).obj (Stacks.AlgebraicGeometry.Space.representedOpenChart B S hS V' W) :=
  Over.homMk (ObjectProperty.homMk
      (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α).resLE W
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α ⁻¹ᵁ W) le_rfl))
    (B.inclusion.map_injective
      (Eq.trans (Functor.map_comp _ _ _) (Stacks.AlgebraicGeometry.Space.resLE_comp_open_ι_comp B S hS α W)))

/-- The morphism of schemes underlying `AlgebraicGeometry.Space.representedOpenChartMap` is the
restriction of `α` to the preimage of the open. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toScheme_representedOpenChartMap
    (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V').Opens) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.representedOpenChartMap B S hS α W) =
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α).resLE W
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α ⁻¹ᵁ W) le_rfl :=
  rfl
/-! ### The Zariski restriction of the universal `ψ`-derivation -/

/-- **A function pulled back along the restriction of a morphism of schemes to the preimage of
an open is the pullback of the function along the morphism, read on the open subscheme.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.resLE_appTop_topIso_inv {X₀ Y₀ : Scheme.{u}} (f : X₀ ⟶ Y₀) (W : Y₀.Opens)
    (b : Γ(Y₀, W)) :
    ((f.resLE W (f ⁻¹ᵁ W) le_rfl).appTop).hom ((W.topIso.inv).hom b) =
      (((f ⁻¹ᵁ W).topIso.inv).hom ((f.app W).hom b)) := by
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Scheme.Hom.appLE_eq_app]
  change ((f ⁻¹ᵁ W).topIso.inv).hom ((f.app W).hom ((W.topIso.hom).hom
    ((W.topIso.inv).hom b))) = _
  rw [show (W.topIso.hom).hom ((W.topIso.inv).hom b) = b from
    ConcreteCategory.congr_hom W.topIso.inv_hom_id b]

/-- The diagram of étale scheme charts attached to an open `W` of the scheme underlying `V'`
and its preimage under `α`.

Both charts are the ones a *represented* algebraic space carries on an open of its own
representing scheme, `AlgebraicGeometry.Space.representedOpenChart`, so the diagram is
determined by `W` alone.  It is not an instance of
`AlgebraicGeometry.Space.openChartDiagram` of
`StacksFrontier/AlgebraicGeometry/Spaces/SheafOfDifferentialsSchemeVanishing.lean`, which cuts a
diagram out of an open of the scheme of an *arbitrary* chart `W` of the source together with a
morphism `w` presenting that chart; that construction lives in a module importing this one, so
it is not available here. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedOpenChartDiagram (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V').Opens) :
    Stacks.AlgebraicGeometry.Space.ChartDiagram B S hS (Stacks.AlgebraicGeometry.schemeSpace U').obj (Stacks.AlgebraicGeometry.schemeSpace V').obj (Stacks.AlgebraicGeometry.schemeSpaceMap α).hom :=
  Stacks.AlgebraicGeometry.Space.representedChartDiagram B S hS α
    (Stacks.AlgebraicGeometry.Space.representedOpenChart B S hS U' ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α ⁻¹ᵁ W))
    (Stacks.AlgebraicGeometry.Space.representedOpenChart B S hS V' W) (Stacks.AlgebraicGeometry.Space.representedOpenChartMap B S hS α W)
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
      (Eq.trans (Functor.map_comp _ _ _)
        (Eq.trans
          (congrArg (fun m ↦ m ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α)
            (Stacks.AlgebraicGeometry.Space.toScheme_representedChartBase_representedOpenChart B S hS U'
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α ⁻¹ᵁ W)))
          (Eq.trans (Scheme.Hom.resLE_comp_ι _ _).symm
            (Eq.trans
              (congrArg (fun m ↦ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
                  (Stacks.AlgebraicGeometry.Space.representedOpenChartMap B S hS α W) ≫ m)
                (Stacks.AlgebraicGeometry.Space.toScheme_representedChartBase_representedOpenChart B S hS V' W).symm)
              (Functor.map_comp _ _ _).symm)))))

/-- The chartwise pullback of a regular function along the diagram of
`AlgebraicGeometry.Space.representedOpenChartDiagram` is pullback along the restriction of `α`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartDiagramPullback_representedOpenChartDiagram
    (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V').Opens)
    (b : ((Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS (Stacks.AlgebraicGeometry.schemeSpace V').obj
      (Stacks.AlgebraicGeometry.schemeSpace V').property).O)).obj.obj (op (Stacks.AlgebraicGeometry.Space.representedOpenChart B S hS V' W))) :
    Stacks.AlgebraicGeometry.Space.chartDiagramPullback B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap α) (Stacks.AlgebraicGeometry.Space.representedOpenChartDiagram B S hS α W) b =
      ((((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α).resLE W
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map α ⁻¹ᵁ W) le_rfl).appTop).hom b :=
  rfl
section ZeroHom

variable {C₀ : Type u₁} [Category.{v₁} C₀] {J₀ : GrothendieckTopology C₀}
    [J₀.HasSheafCompose (forget RingCat.{u})] [J₀.HasSheafCompose (forget AddCommGrpCat.{u})]
    {R₀ : Sheaf J₀ RingCat.{u}} {G₀ : SheafOfModules.{u} R₀}

/-- The zero morphism from the sheaf of sets underlying a sheaf of rings to the one underlying a
module vanishes on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.zeroDerivationHom_hom_app (Z : C₀ᵒᵖ) (x : (Stacks.CategoryTheory.Sheaf.ringSheaf R₀).obj.obj Z) :
    (Stacks.AlgebraicGeometry.Space.zeroDerivationHom R₀ G₀).hom.app Z x = (0 : G₀.val.obj Z) :=
  Eq.trans (Stacks.AlgebraicGeometry.Space.map_zeroDerivationHom R₀ G₀ (Stacks.CategoryTheory.Sheaf.sectionsFunctor J₀ Z) x)
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_moduleZeroHom R₀ G₀ Z default)

end ZeroHom

variable {U'' V'' : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (β : U'' ⟶ V'')

/-- The universal `Y`-derivation, as a morphism of the underlying sheaves of sets, on a
section. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.universalDerivationHom_hom_app {X₁ Y₁ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (p : X₁ ⟶ Y₁)
    (Z : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X₁.obj)ᵒᵖ)
    (x : (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS X₁).obj.obj Z) :
    (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS p).hom.app Z x = (Stacks.AlgebraicGeometry.Space.universalDerivation B S hS p).d x :=
  rfl

/-- **The universal `ψ`-derivation annihilates every chartwise pullback of a regular function
from the target.**  This is the vanishing clause of `d_{ψ}` read through
`AlgebraicGeometry.Space.chartPullback_eq_of_structureSharpInverseImageSet_comp_eq`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.universalDerivation_chartPullback
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace V'').obj)
    (j : StructuredArrow (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β) V))
      (Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS (Stacks.AlgebraicGeometry.schemeSpace U'')).op)
    (b : (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace V'')).obj.obj (op V)) :
    (Stacks.AlgebraicGeometry.Space.universalDerivation B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)).d (X := j.right)
        (Stacks.AlgebraicGeometry.Space.chartPullback B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β) V j b) = 0 := by
  refine Eq.trans (Stacks.AlgebraicGeometry.Space.universalDerivationHom_hom_app B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β) j.right
    (Stacks.AlgebraicGeometry.Space.chartPullback B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β) V j b)).symm ?_
  refine Eq.trans (Stacks.AlgebraicGeometry.Space.chartPullback_eq_of_structureSharpInverseImageSet_comp_eq B S hS
    (Stacks.AlgebraicGeometry.schemeSpaceMap β) (Stacks.AlgebraicGeometry.Space.universalDerivationHom B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β))
    (Stacks.AlgebraicGeometry.Space.zeroDerivationHom (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace U''))
      (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)))
    (Stacks.AlgebraicGeometry.Space.structureSharpInverseImageSet_comp_universalDerivationHom B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β))
    V j b) ?_
  exact Stacks.AlgebraicGeometry.Space.zeroDerivationHom_hom_app (R₀ := Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace U''))
    (G₀ := Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)) j.right
    (Stacks.AlgebraicGeometry.Space.chartPullback B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β) V j b)

/-- **The universal `ψ`-derivation of `Ω_{ψ}`, read on the small étale site of the scheme
underlying `U'`.**  Its value over an object of that site is the value of `d_{ψ}` over the chart
of the represented algebraic space that the object defines. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.restrictedUniversalDerivation :=
  Stacks.PresheafOfModules.Derivation.pushforwardOfId
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').inverse
    (Stacks.AlgebraicGeometry.Space.universalDerivation B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β))
    (Functor.whiskerLeft (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').inverse.op
      (Stacks.AlgebraicGeometry.Space.structureSharpInverseImage B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)).hom)
    (fun _T a ↦ (Stacks.AlgebraicGeometry.Space.universalDerivation B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)).d_app a)

/-- **The Zariski restriction of the universal `ψ`-derivation annihilates every function pulled
back from an open of the scheme underlying `V'`.**  The open and its preimage make up a diagram
of étale scheme charts over `ψ`, and the chartwise pullback of regular functions along that
diagram is exactly the function pulled back along the restriction of `α`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.restrictedUniversalDerivation_d
    (T : Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U'') U''.left.property)
    (x : (Stacks.AlgebraicGeometry.SmallEtale.commRingStructurePresheaf (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U'') U''.left.property).obj (op T)) :
    (Stacks.AlgebraicGeometry.Space.restrictedUniversalDerivation B S hS β).d (X := op T) x =
      (Stacks.AlgebraicGeometry.Space.universalDerivation B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)).d
        (X := op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').inverse.obj T)) x :=
  rfl

/-- **The Zariski restriction of the universal `ψ`-derivation annihilates every function pulled
back from an open of the scheme underlying `V'`.**  The open and its preimage make up a diagram
of étale scheme charts over `ψ`, and the chartwise pullback of regular functions along that
diagram is exactly the function pulled back along the restriction of `α`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.restrictedUniversalDerivation_pullbackSection
    (W : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V'').Opens)
    (b : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V'', W)) :
    (Stacks.AlgebraicGeometry.Space.restrictedUniversalDerivation B S hS β).d
      (Stacks.AlgebraicGeometry.SmallEtale.pullbackSection (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        U''.left.property ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β) W b) = 0 := by
  have hb : Stacks.AlgebraicGeometry.Space.chartPullback B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β) (Stacks.AlgebraicGeometry.Space.representedOpenChart B S hS V'' W)
        (Stacks.AlgebraicGeometry.Space.indexOfChartDiagram B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β) (Stacks.AlgebraicGeometry.Space.representedOpenChartDiagram B S hS β W))
        ((W.topIso.inv).hom b) =
      Stacks.AlgebraicGeometry.SmallEtale.pullbackSection (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        U''.left.property ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β) W b :=
    Eq.trans (Stacks.AlgebraicGeometry.Space.chartPullback_indexOfChartDiagram B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)
        (Stacks.AlgebraicGeometry.Space.representedOpenChartDiagram B S hS β W) _)
      (Eq.trans (Stacks.AlgebraicGeometry.Space.chartDiagramPullback_representedOpenChartDiagram B S hS β W _)
        (Stacks.AlgebraicGeometry.Space.resLE_appTop_topIso_inv ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β) W b))
  refine Eq.trans (Stacks.AlgebraicGeometry.Space.restrictedUniversalDerivation_d B S hS β _ _) ?_
  refine Eq.trans (congrArg
    (f := fun z : (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace U'')).obj.obj
        (op (Stacks.AlgebraicGeometry.Space.representedOpenChart B S hS U''
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β ⁻¹ᵁ W))) ↦
      (Stacks.AlgebraicGeometry.Space.universalDerivation B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)).d
        (X := op (Stacks.AlgebraicGeometry.Space.representedOpenChart B S hS U''
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β ⁻¹ᵁ W))) z) hb).symm ?_
  exact Stacks.AlgebraicGeometry.Space.universalDerivation_chartPullback B S hS β (Stacks.AlgebraicGeometry.Space.representedOpenChart B S hS V'' W)
    (Stacks.AlgebraicGeometry.Space.indexOfChartDiagram B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β) (Stacks.AlgebraicGeometry.Space.representedOpenChartDiagram B S hS β W))
    ((W.topIso.inv).hom b)
/-! ### The comparison isomorphism -/

/-- **The universal `ψ`-derivation of `Ω_{ψ}`, read on the small étale site of the scheme
underlying `U'` over the constant presheaf of rings `ℤ`:** the same values as
`AlgebraicGeometry.Space.restrictedUniversalDerivation`, with only the Leibniz rule recorded.

This is the form in which the scheme-level development of Stacks 04CS consumes a derivation:
`AlgebraicGeometry.SmallEtale.associatedDerivation_postcomp_differentialsComparison` and
`AlgebraicGeometry.SmallEtale.existsUnique_postcomp_associatedDerivation` are stated over
`AlgebraicGeometry.SmallEtale.siteConstIntMap`, the weakest base available, while
`AlgebraicGeometry.Space.restrictedUniversalDerivation` is taken over the structure map
`ψ♯` of the morphism of small étale ringed topoi.  Only the base differs; the values, and hence
`AlgebraicGeometry.SmallEtale.differentialsComparison`, are unchanged, so the two readings are
interchangeable wherever the vanishing condition over `ψ♯` is not itself used. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.restrictedUniversalIntDerivation :
    PresheafOfModulesOfCommRing.Derivation'
      (R := (Stacks.AlgebraicGeometry.SmallEtale.commRingStructureSheaf (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U'') U''.left.property).obj)
      ((Stacks.AlgebraicGeometry.Space.representedModuleRestriction B S hS U'').obj
        (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β))).val
      (Stacks.AlgebraicGeometry.SmallEtale.siteConstIntMap (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        U''.left.property _) where
  d := (Stacks.AlgebraicGeometry.Space.restrictedUniversalDerivation B S hS β).d
  d_mul := (Stacks.AlgebraicGeometry.Space.restrictedUniversalDerivation B S hS β).d_mul
  d_map := (Stacks.AlgebraicGeometry.Space.restrictedUniversalDerivation B S hS β).d_map
  d_app {V} a :=
    Stacks.AlgebraicGeometry.SmallEtale.siteConstIntMap_app_eq_zero
      (P := (Stacks.AlgebraicGeometry.SmallEtale.commRingStructureSheaf (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U'') U''.left.property).obj)
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U''.left.property
      (Stacks.AlgebraicGeometry.Space.restrictedUniversalDerivation B S hS β).d
      ((Stacks.AlgebraicGeometry.Space.restrictedUniversalDerivation B S hS β).d_one V) a

/-- **The comparison map of Stacks 04CS at `Ω_{ψ}`, on the small étale site of the scheme
underlying `U'`.** -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.schemeDifferentialsComparison :
    Stacks.AlgebraicGeometry.SmallEtale.associatedRelativeDifferentials (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        U''.left.property ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β) ⟶
      (Stacks.AlgebraicGeometry.Space.representedModuleRestriction B S hS U'').obj
        (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)) :=
  Stacks.AlgebraicGeometry.SmallEtale.differentialsComparison (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
    U''.left.property ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β)
    (F := (Stacks.AlgebraicGeometry.Space.representedModuleRestriction B S hS U'').obj
      (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)))
    (Stacks.AlgebraicGeometry.Space.restrictedUniversalIntDerivation B S hS β)
    (Stacks.AlgebraicGeometry.Space.restrictedUniversalDerivation_pullbackSection B S hS β)

/-- **The comparison map `(Ω_{U/V})^a ⟶ Ω_{ψ}` on the small étale site of the represented
algebraic space.** -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedDifferentialsComparison :
    Stacks.AlgebraicGeometry.Space.representedRelativeDifferentials B S hS β ⟶
      Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β) :=
  (Stacks.AlgebraicGeometry.Space.representedModulePushforward B S hS U'').map (Stacks.AlgebraicGeometry.Space.schemeDifferentialsComparison B S hS β) ≫
    (Stacks.AlgebraicGeometry.Space.representedModuleSiteEquivalence B S hS U'').counit.app
      (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β))
/-- The comparison map on sections: the scheme-level comparison at the corresponding object of
the small étale site of the scheme, followed by the counit of the equivalence of module
categories. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedDifferentialsComparison_val_app
    (Z : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace U'').obj)ᵒᵖ)
    (y : (Stacks.AlgebraicGeometry.Space.representedRelativeDifferentials B S hS β).val.obj Z) :
    (Stacks.AlgebraicGeometry.Space.representedDifferentialsComparison B S hS β).val.app Z y =
      (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)).val.map
          ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').unit.app Z.unop).op
        ((Stacks.AlgebraicGeometry.Space.schemeDifferentialsComparison B S hS β).val.app
          (op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').functor.obj Z.unop)) y) :=
  rfl

/-- **The comparison map carries the canonical derivation `d^a` to the universal
`ψ`-derivation.**  Over the chart attached to an object of the small étale site of the scheme it
is the scheme-level statement
`AlgebraicGeometry.SmallEtale.associatedDerivation_postcomp_differentialsComparison` of
Stacks 04CS, read on a section, and the counit of the equivalence of module categories is
restriction along the unit of the equivalence of sites, which does not move a regular
function. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedDifferentialsComparison_representedUniversalDerivation
    (Z : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace U'').obj)ᵒᵖ)
    (x : (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace U'')).obj.obj Z) :
    (Stacks.AlgebraicGeometry.Space.representedDifferentialsComparison B S hS β).val.app Z
        ((Stacks.AlgebraicGeometry.Space.representedUniversalDerivation B S hS β).d x) =
      (Stacks.AlgebraicGeometry.Space.universalDerivation B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)).d x := by
  refine Eq.trans (Stacks.AlgebraicGeometry.Space.representedDifferentialsComparison_val_app B S hS β Z _) ?_
  refine Eq.trans (congrArg (fun z ↦
      (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)).val.map
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').unit.app Z.unop).op z)
    (Eq.trans
      (PresheafOfModulesOfCommRing.Derivation.congr_d
        (X := op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').functor.obj Z.unop))
        (Stacks.AlgebraicGeometry.SmallEtale.associatedDerivation_postcomp_differentialsComparison
          (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U''.left.property
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β)
          (F := (Stacks.AlgebraicGeometry.Space.representedModuleRestriction B S hS U'').obj
            (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)))
          (Stacks.AlgebraicGeometry.Space.restrictedUniversalIntDerivation B S hS β)
          (Stacks.AlgebraicGeometry.Space.restrictedUniversalDerivation_pullbackSection B S hS β)) x)
      (Stacks.AlgebraicGeometry.Space.restrictedUniversalDerivation_d B S hS β
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').functor.obj Z.unop) x))) ?_
  exact ((Stacks.AlgebraicGeometry.Space.universalDerivation B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)).d_map
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').unit.app Z.unop).op x).symm
/-! ### The comparison map is an isomorphism -/

section Injective

/-- Restriction along an isomorphism of a presheaf of modules is injective on sections. -/
theorem _root_.Stacks.PresheafOfModules.map_injective_of_isIso {C : Type u₁} [Category.{v₁} C]
    {R : Cᵒᵖ ⥤ RingCat.{u}} (P : PresheafOfModules.{u} R) {Z₁ Z₂ : Cᵒᵖ} (g : Z₁ ⟶ Z₂)
    [IsIso g] {a b : P.obj Z₁} (h : P.map g a = P.map g b) : a = b :=
  (ConcreteCategory.bijective_of_isIso
    (((PresheafOfModules.toPresheaf R).obj P).map g)).1 h

end Injective

/-- Transport of modules along the equivalence of small étale sites is full. -/
instance _root_.Stacks.AlgebraicGeometry.Space.full_representedModulePushforward (C : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    (Stacks.AlgebraicGeometry.Space.representedModulePushforward B S hS C).Full :=
  inferInstanceAs ((Stacks.AlgebraicGeometry.Space.representedModuleSiteEquivalence B S hS C).functor).Full

/-- Transport of modules along the equivalence of small étale sites is faithful. -/
instance _root_.Stacks.AlgebraicGeometry.Space.faithful_representedModulePushforward (C : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    (Stacks.AlgebraicGeometry.Space.representedModulePushforward B S hS C).Faithful :=
  inferInstanceAs ((Stacks.AlgebraicGeometry.Space.representedModuleSiteEquivalence B S hS C).functor).Faithful

/-- Two derivations of a presheaf of modules are equal when their values agree on sections. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.derivation_ext_of_d_eq {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {F : C ⥤ D} {R : Dᵒᵖ ⥤ CommRingCat.{u}} {S₀ : Cᵒᵖ ⥤ CommRingCat.{u}}
    {M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)} {φ : S₀ ⟶ F.op ⋙ R}
    {d d' : PresheafOfModulesOfCommRing.Derivation M φ}
    (h : ∀ (Z : Dᵒᵖ) (x : R.obj Z), d.d x = d'.d x) : d = d' :=
  PresheafOfModulesOfCommRing.Derivation.ext (funext fun Z ↦ AddMonoidHom.ext (h Z))

/-- **A morphism out of `(Ω_{U/V})^a` is determined by its values on the canonical differentials
over the objects of the small étale site coming from charts of the represented algebraic
space.**  Every object of that site is isomorphic to one of them, by the counit of the
equivalence of sites, and restriction along an isomorphism is injective on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.eq_of_representedAssociatedDerivation
    {P : SheafOfModules.{u} (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U'') U''.left.property)}
    (u₁ u₂ : Stacks.AlgebraicGeometry.SmallEtale.associatedRelativeDifferentials
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U''.left.property
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β) ⟶ P)
    (h : ∀ (Z : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace U'').obj)
      (x : (Stacks.AlgebraicGeometry.SmallEtale.commRingStructurePresheaf (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U'') U''.left.property).obj
          (op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').functor.obj Z))),
      u₁.val.app (op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').functor.obj Z))
          ((Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation B S hS β).d x) =
        u₂.val.app (op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').functor.obj Z))
          ((Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation B S hS β).d x)) :
    u₁ = u₂ := by
  have hall : ∀ (T : Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U'') U''.left.property)
      (x : (Stacks.AlgebraicGeometry.SmallEtale.commRingStructurePresheaf (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U'') U''.left.property).obj (op T)),
      u₁.val.app (op T) ((Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation B S hS β).d x) =
        u₂.val.app (op T) ((Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation B S hS β).d x) := by
    intro T x
    have key : ∀ (u : Stacks.AlgebraicGeometry.SmallEtale.associatedRelativeDifferentials
          (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U''.left.property
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β) ⟶ P),
        P.val.map ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').counit.app T).op
            (u.val.app (op T) ((Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation B S hS β).d x)) =
          u.val.app (op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').functor.obj
              ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').inverse.obj T)))
            ((Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation B S hS β).d
              ((Stacks.AlgebraicGeometry.SmallEtale.commRingStructurePresheaf
                (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U'')
                U''.left.property).map
                ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').counit.app T).op x)) := by
      intro u
      refine Eq.trans (PresheafOfModules.naturality_apply u.val
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').counit.app T).op
        ((Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation B S hS β).d x)).symm ?_
      exact congrArg (u.val.app _)
        ((Stacks.AlgebraicGeometry.Space.representedAssociatedDerivation B S hS β).d_map
          ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').counit.app T).op x).symm
    let : IsIso ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').counit.app T) :=
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').counitIso.app T).isIso_hom
    refine (Stacks.PresheafOfModules.map_injective_of_isIso P.val
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').counit.app T).op) ?_
    exact Eq.trans (key u₁)
      (Eq.trans (h ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U'').inverse.obj T) _)
        (key u₂).symm)
  have hDa := Stacks.AlgebraicGeometry.SmallEtale.associatedDerivation_pullbackSection_eq_zero
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U''.left.property ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β)
  obtain ⟨_g, -, huniq⟩ :=
    Stacks.AlgebraicGeometry.SmallEtale.existsUnique_postcomp_associatedDerivation
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U''.left.property ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β) (F := P)
      ((Stacks.AlgebraicGeometry.SmallEtale.associatedDerivation (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        U''.left.property ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β)).postcomp u₁.val)
      (Stacks.AlgebraicGeometry.SmallEtale.postcomp_pullbackSection_eq_zero (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        U''.left.property ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β) _ hDa u₁)
  exact Eq.trans (huniq u₁ rfl) (huniq u₂ (Stacks.AlgebraicGeometry.Space.derivation_ext_of_d_eq
    fun Z x ↦ (hall Z.unop x).symm)).symm
/-- An isomorphism may be cancelled on the right. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.eq_of_comp_inv_eq {C₁ : Type u₁} [Category.{v₁} C₁] {A T₁ T₂ : C₁}
    {u v : A ⟶ T₂} (e : T₁ ≅ T₂) (h : u ≫ e.inv = v ≫ e.inv) : u = v := by
  rw [← Category.comp_id u, ← e.inv_hom_id, ← Category.assoc, h, Category.assoc,
    e.inv_hom_id, Category.comp_id]

/-- **A morphism out of the transported module `(Ω_{U/V})^a` is determined by its values on the
canonical derivation.**  The target is the image under the equivalence of module categories of
its own reading on the small étale site of the scheme, and there this is
`AlgebraicGeometry.Space.eq_of_representedAssociatedDerivation`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.eq_of_representedUniversalDerivation
    {G : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace U''))}
    (u₁ u₂ : Stacks.AlgebraicGeometry.Space.representedRelativeDifferentials B S hS β ⟶ G)
    (h : ∀ (Z : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace U'').obj)
      (x : (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace U'')).obj.obj (op Z)),
      u₁.val.app (op Z) ((Stacks.AlgebraicGeometry.Space.representedUniversalDerivation B S hS β).d x) =
        u₂.val.app (op Z) ((Stacks.AlgebraicGeometry.Space.representedUniversalDerivation B S hS β).d x)) :
    u₁ = u₂ := by
  set i := (Stacks.AlgebraicGeometry.Space.representedModuleSiteEquivalence B S hS U'').counitIso.app G
  have hm : ∀ u : Stacks.AlgebraicGeometry.Space.representedRelativeDifferentials B S hS β ⟶ G,
      (Stacks.AlgebraicGeometry.Space.representedModulePushforward B S hS U'').map
        ((Stacks.AlgebraicGeometry.Space.representedModulePushforward B S hS U'').preimage (u ≫ i.inv)) = u ≫ i.inv :=
    fun _ ↦ (Stacks.AlgebraicGeometry.Space.representedModulePushforward B S hS U'').map_preimage _
  have hkey : (Stacks.AlgebraicGeometry.Space.representedModulePushforward B S hS U'').preimage (u₁ ≫ i.inv) =
      (Stacks.AlgebraicGeometry.Space.representedModulePushforward B S hS U'').preimage (u₂ ≫ i.inv) := by
    refine Stacks.AlgebraicGeometry.Space.eq_of_representedAssociatedDerivation B S hS β _ _ (fun Z x ↦ ?_)
    refine Eq.trans (congrArg (fun m ↦ m.val.app (op Z)
      ((Stacks.AlgebraicGeometry.Space.representedUniversalDerivation B S hS β).d x)) (hm u₁)) ?_
    refine Eq.trans ?_ (congrArg (fun m ↦ m.val.app (op Z)
      ((Stacks.AlgebraicGeometry.Space.representedUniversalDerivation B S hS β).d x)) (hm u₂)).symm
    exact congrArg (i.inv.val.app (op Z)) (h Z x)
  exact Stacks.AlgebraicGeometry.Space.eq_of_comp_inv_eq i
    (Eq.trans (hm u₁).symm (Eq.trans (congrArg (Stacks.AlgebraicGeometry.Space.representedModulePushforward B S hS U'').map hkey)
      (hm u₂)))

/-! ### Stacks 04CS for a morphism of represented algebraic spaces -/

/-- **The comparison map `(Ω_{U/V})^a ⟶ Ω_{ψ}` is an isomorphism.**

The sheaf of differentials `Ω_{ψ}` corepresents the `ψ`-derivations of `𝒪` on the small étale
site of `yoneda.obj U`, and `(Ω_{U/V})^a` corepresents the derivations annihilating the
functions pulled back from an open of the scheme underlying `V` (Stacks 04CS).  The canonical
derivation `d^a` is a `ψ`-derivation
(`AlgebraicGeometry.Space.representedUniversalDerivation`) and the universal `ψ`-derivation
annihilates the pulled-back functions
(`AlgebraicGeometry.Space.restrictedUniversalDerivation_pullbackSection`), so the two
corepresented classes agree and the two comparison maps are mutually inverse. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_representedDifferentialsComparison :
    IsIso (Stacks.AlgebraicGeometry.Space.representedDifferentialsComparison B S hS β) := by
  obtain ⟨c, hc, -⟩ := Stacks.AlgebraicGeometry.Space.universalDerivation_isUniversal B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)
    (Stacks.AlgebraicGeometry.Space.representedRelativeDifferentials B S hS β) (Stacks.AlgebraicGeometry.Space.representedUniversalDerivation B S hS β)
  have hcd : ∀ (Z : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.schemeSpace U'').obj)ᵒᵖ)
      (x : (Stacks.AlgebraicGeometry.Space.structureSetSheaf B S hS (Stacks.AlgebraicGeometry.schemeSpace U'')).obj.obj Z),
      c.val.app Z ((Stacks.AlgebraicGeometry.Space.universalDerivation B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)).d x) =
        (Stacks.AlgebraicGeometry.Space.representedUniversalDerivation B S hS β).d x :=
    fun _Z x ↦ PresheafOfModulesOfCommRing.Derivation.congr_d hc x
  refine ⟨c, ?_, ?_⟩
  · refine Stacks.AlgebraicGeometry.Space.eq_of_representedUniversalDerivation B S hS β _ _ (fun Z x ↦ ?_)
    refine Eq.trans (congrArg (c.val.app (op Z))
      (Stacks.AlgebraicGeometry.Space.representedDifferentialsComparison_representedUniversalDerivation B S hS β
        (op Z) x)) ?_
    exact hcd (op Z) x
  · obtain ⟨_g, -, hu⟩ := Stacks.AlgebraicGeometry.Space.universalDerivation_isUniversal B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β)
      (Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β))
      (Stacks.AlgebraicGeometry.Space.universalDerivation B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β))
    refine Eq.trans (hu _ ?_) (hu _ (Stacks.AlgebraicGeometry.Space.derivation_ext_of_d_eq fun _ _ ↦ rfl)).symm
    refine Stacks.AlgebraicGeometry.Space.derivation_ext_of_d_eq fun Z x ↦ ?_
    refine Eq.trans (congrArg
      ((Stacks.AlgebraicGeometry.Space.representedDifferentialsComparison B S hS β).val.app Z) (hcd Z x)) ?_
    exact Stacks.AlgebraicGeometry.Space.representedDifferentialsComparison_representedUniversalDerivation B S hS β Z x

/-- **Stacks 04CS for a morphism of represented algebraic spaces.**  The sheaf of differentials
of the morphism of algebraic spaces represented by a morphism `α : U ⟶ V` of the big fppf site
over `S` is the small-étale module associated to the Zariski sheaf of relative differentials of
the morphism of schemes underlying `α`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.sheafOfDifferentialsRepresentedIso :
    Stacks.AlgebraicGeometry.Space.sheafOfDifferentials B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap β) ≅
      (Stacks.AlgebraicGeometry.Space.representedAssociatedModule B S hS U'' (Stacks.AlgebraicGeometry.schemeSpace U'').property).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β)) :=
  (@asIso _ _ _ _ _ (Stacks.AlgebraicGeometry.Space.isIso_representedDifferentialsComparison B S hS β)).symm
/-! ### Zero objects and the comparison functor -/

/-- **The comparison functor to the small étale site of a represented algebraic space detects
the zero object** at a quasi-coherent module.  It preserves the zero object because it is
additive, and it reflects it because the associated-module functor of the small étale site of a
scheme does at a quasi-coherent module (Stacks 08H8) and because transport along the
equivalence of sites is an equivalence of module categories. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isZero_representedAssociatedModule_iff (C : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (N : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj C).Modules) [N.IsQuasicoherent] :
    CategoryTheory.Limits.IsZero
        ((Stacks.AlgebraicGeometry.Space.representedAssociatedModule B S hS C (Stacks.AlgebraicGeometry.schemeSpace C).property).obj N) ↔
      CategoryTheory.Limits.IsZero N := by
  have := Stacks.AlgebraicGeometry.Space.additive_representedAssociatedModule B S hS C (Stacks.AlgebraicGeometry.schemeSpace C).property
  refine ⟨fun h ↦ ?_, fun h ↦ Functor.map_isZero _ h⟩
  refine Stacks.AlgebraicGeometry.SmallEtale.isZero_of_isZero_associatedModule
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj C) C.left.property N ?_
  exact CategoryTheory.Limits.IsZero.of_iso
    (Functor.map_isZero (Stacks.AlgebraicGeometry.Space.representedModuleRestriction B S hS C) h)
    ((Stacks.AlgebraicGeometry.Space.representedModuleSiteEquivalence B S hS C).unitIso.app _)

end AlgebraicGeometry.Space

end
