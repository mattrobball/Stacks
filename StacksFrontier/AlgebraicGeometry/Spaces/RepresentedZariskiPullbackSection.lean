module

public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.SmallEtaleRestrictModulePullback
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartProjectionSpellingAgreement
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleBaseChangeChartUnitTransport
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedZariskiModulePullback
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackSpellingBridge
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartSchemeRestrictionBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedModulePushforwardSquareSections
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentablePushforwardChartSections

/-!
# The base-change comparison of the represented Zariski reading, on pulled-back sections

For `g : T' ⟶ T` in the big fppf category over `S` and a quasi-coherent module `P` on the small
étale site of `yoneda.obj T`, `AlgebraicGeometry.Space.representedZariskiModulePullbackIso`
identifies `r^*(P|_{T_Zar})` with `(φ^*P)|_{T'_Zar}`, where `r` is the morphism of schemes and `φ`
the morphism of represented algebraic spaces underlying `g`. Both sides are built from adjunctions,
and nothing computed the identification on sections.  This file computes it on a pulled-back
global section: it is a restriction of the chart section
`AlgebraicGeometry.Space.modulePullbackChartSection` of `φ^*` at the base-changed chart.

## Main results

* `AlgebraicGeometry.SmallEtale.unit_comp_pushforward_map_restrictModulePullbackObjIso_hom`: the
  adjunct of `r^*(𝒢|_{Y_Zar}) ≅ (ε_a^*𝒢)|_{X_Zar}` along `r^* ⊣ r_*` is the Zariski restriction of
  the unit of `ε_a^* ⊣ ε_{a*}`, and
  `AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso_hom_app_pullbackSection` its value on
  a pulled-back global section.
* `AlgebraicGeometry.Space.representedUnitTransport_eq`: the scheme-side unit transported through
  `AlgebraicGeometry.Space.representedModulePullbackIso` is the space-side unit.
* `AlgebraicGeometry.Space.representedModulePushforwardSquareIso_inv_spaceUnit`: the inverse of the
  square of direct images on the space-side unit is the chart section at the base-changed chart.
* `AlgebraicGeometry.Space.representedZariskiModulePullbackIso_hom_pullbackSection_eq_restrict`:
  **the comparison on a pulled-back global section is a restriction of the chart section.**

## Implementation notes

The objects of the small étale sites are built from pullbacks and from the comparison equivalence
of the small étale sites of `yoneda.obj T` and of `T`; when a type check has to compare two
spellings of an object, the unifier unfolds those constructions.  Every step is therefore a
declaration of its own with an explicit statement, and the steps that compare sections across the
square of direct images are elaborated with `AlgebraicGeometry.Space.smallBaseChange`,
`AlgebraicGeometry.Space.representedSmallEtaleEquivalence` and the structure sheaves locally
irreducible, which none of those comparisons needs to unfold.

The sections of the modules involved are sealed, the inverse image of modules ending in a sealed
sheafification, so an identification of the sections of
`(representedSmallEtaleModuleEquivalence B S hS T).functor.obj N` with those of `N` is not left to
unification at a concrete `N`. It is made once, for a variable module, by
`Stacks.SheafOfModules.reindexEquivalence_inverse_hom_val_app_apply` and its spelling
`AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence_inverse_hom_val_app_apply`, and
`AlgebraicGeometry.Space.representedUnitTransport_top` is read off the morphism-level
`AlgebraicGeometry.Space.representedUnitTransport_counitInv_comp` through it. The four
restriction maps of `AlgebraicGeometry.Space.representedTopBaseChange_restrict` are given
explicitly, and the comparison on a pulled-back global section is a single chain of equations:
unifying the restriction maps, or rewriting, re-checked the sealed sections at every step.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace Stacks.SheafOfModules

universe w u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
  (R : Sheaf J RingCat.{w})

/-- The inverse counit of the module equivalence along a site equivalence, followed by the
restriction along the inverse counit of the site equivalence, is the identity. -/
theorem reindexEquivalence_counitInv_restrict (P : _root_.SheafOfModules.{w} (reindexRing J' e R))
    (V : C) (y : P.val.obj (op (e.inverse.obj V))) :
    ((reindexEquivalence e R).inverse.obj P).val.map (e.counitInv.app V).op
      (((reindexEquivalence e R).counitInv.app P).val.app (op (e.inverse.obj V)) y) = y := by
  change P.val.map (e.inverse.map (e.counitInv.app V)).op
    (P.val.map (e.unitInv.app (e.inverse.obj V)).op y) = y
  rw [← PresheafOfModules.map_comp_apply]
  refine (PresheafOfModules.congr_map_apply P.val (show
    (e.unitInv.app (e.inverse.obj V)).op ≫ (e.inverse.map (e.counitInv.app V)).op = 𝟙 _ by
      rw [← op_comp]; simp) y).trans ?_
  rw [P.val.map_id]
  rfl

/-- **A morphism out of the inverse transport, on sections.** Let `f` be a morphism out of the
inverse transport of `P`, and let `z` be the value at `e.inverse.obj V` of its transpose
`counitInv ≫ functor.map f` on a section `y`. Then the value of `f` over `V` on `y` is the
restriction of `z` along the inverse counit of `e`.

The section `z` is a section of the transported module; taking it as an argument lets a consumer
pass the section in its own spelling, so that the identification of the sections of
`(reindexEquivalence e R).functor.obj N` with those of `N` happens here, for a variable `N`. -/
theorem reindexEquivalence_inverse_hom_val_app_apply
    {P : _root_.SheafOfModules.{w} (reindexRing J' e R)} {N : _root_.SheafOfModules.{w} R}
    (f : (reindexEquivalence e R).inverse.obj P ⟶ N) (V : C)
    (y : P.val.obj (op (e.inverse.obj V)))
    (z : ((reindexEquivalence e R).functor.obj N).val.obj (op (e.inverse.obj V)))
    (hz : ((reindexEquivalence e R).counitInv.app P ≫
      (reindexEquivalence e R).functor.map f).val.app (op (e.inverse.obj V)) y = z) :
    f.val.app (op V) y = N.val.map (e.counitInv.app V).op z := by
  refine (congrArg (f.val.app (op V)) (reindexEquivalence_counitInv_restrict e R P V y).symm).trans
    ?_
  exact (PresheafOfModules.naturality_apply f.val (e.counitInv.app V).op _).trans
    (congrArg (N.val.map (e.counitInv.app V).op) hz)

end Stacks.SheafOfModules

namespace AlgebraicGeometry.SmallEtale

variable (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) {X Y : B.Scheme} (a : X ⟶ Y)

/-- **The adjunct of `r^*(𝒢|_{Y_Zar}) ≅ (ε_a^*𝒢)|_{X_Zar}`** along `r^* ⊣ r_*`: it is the
restriction to `Y_Zar` of the unit of `ε_a^* ⊣ ε_{a*}`, followed by the comparison of the two
composite restrictions. -/
theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.unit_comp_pushforward_map_restrictModulePullbackObjIso_hom
    (M : SheafOfModules.{u} (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B Y.obj Y.property)) (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M)) :
    (Scheme.Modules.pullbackPushforwardAdjunction (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).unit.app
          ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M) ≫
        (Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).map
          (Stacks.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso B a M hM).hom =
      (Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).map
          ((SheafOfModules.pullbackPushforwardAdjunction.{u}
            (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).unit.app M) ≫
        (Stacks.AlgebraicGeometry.SmallEtale.baseChangeRestrictIso B a).hom.app
          ((SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).obj M) := by
  have hdef : (Stacks.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso B a M hM).hom =
      (Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction B X.obj X.property).unit.app
          ((Scheme.Modules.pullback (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).obj
            ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M)) ≫
        (Stacks.AlgebraicGeometry.SmallEtale.restrictModule B X.obj X.property).map
          ((Stacks.AlgebraicGeometry.SmallEtale.associatedModuleObjBaseChangeIso B a ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M)).hom ≫
            (SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).map
              ((Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction B Y.obj Y.property).counit.app M)) := rfl
  have hz : (Scheme.Modules.pullbackPushforwardAdjunction (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).unit.app
          ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M) ≫
        (Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).map
          ((Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction B X.obj X.property).unit.app
            ((Scheme.Modules.pullback (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).obj
              ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M))) =
      (Stacks.AlgebraicGeometry.SmallEtale.zariskiRouteAdjunction B a).unit.app ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M) :=
    (Adjunction.comp_unit_app _ _ _).symm
  have he : (Stacks.AlgebraicGeometry.SmallEtale.etaleRouteAdjunction B a).unit.app ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M) =
      (Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction B Y.obj Y.property).unit.app
          ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M) ≫
        (Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).map
          ((SheafOfModules.pullbackPushforwardAdjunction.{u}
            (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).unit.app
            ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule B Y.obj Y.property).obj
              ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M))) :=
    Adjunction.comp_unit_app _ _ _
  have hbc := Stacks.AlgebraicGeometry.SmallEtale.unit_comp_associatedModuleObjBaseChangeIso B a
    ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M)
  have hnat := (Stacks.AlgebraicGeometry.SmallEtale.baseChangeRestrictIso B a).hom.naturality
    ((SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).map
      ((Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction B Y.obj Y.property).counit.app M))
  have hunit := (SheafOfModules.pullbackPushforwardAdjunction.{u}
    (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).unit.naturality
      ((Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction B Y.obj Y.property).counit.app M)
  have htri := (Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction B Y.obj Y.property).right_triangle_components M
  have hbc' : (Stacks.AlgebraicGeometry.SmallEtale.zariskiRouteAdjunction B a).unit.app ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M) ≫
      (Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).map ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B X.obj X.property).map
        (Stacks.AlgebraicGeometry.SmallEtale.associatedModuleObjBaseChangeIso B a ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M)).hom) =
      (Stacks.AlgebraicGeometry.SmallEtale.etaleRouteAdjunction B a).unit.app ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M) ≫
        (Stacks.AlgebraicGeometry.SmallEtale.baseChangeRestrictIso B a).hom.app
          ((SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).obj
            ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule B Y.obj Y.property).obj
              ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M))) := hbc
  have hnat' : (Stacks.AlgebraicGeometry.SmallEtale.baseChangeRestrictIso B a).hom.app
          ((SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).obj
            ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule B Y.obj Y.property).obj
              ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M))) ≫
        (Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).map ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B X.obj X.property).map
          ((SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).map
            ((Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction B Y.obj Y.property).counit.app M))) =
      (Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).map
          ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).map
            ((SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).map
              ((Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction B Y.obj Y.property).counit.app M))) ≫
        (Stacks.AlgebraicGeometry.SmallEtale.baseChangeRestrictIso B a).hom.app
          ((SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).obj M) := hnat.symm
  have hunit' : (SheafOfModules.pullbackPushforwardAdjunction.{u}
          (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).unit.app
          ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule B Y.obj Y.property).obj
            ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M)) ≫
        (SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).map
          ((SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).map
            ((Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction B Y.obj Y.property).counit.app M)) =
      (Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction B Y.obj Y.property).counit.app M ≫
        (SheafOfModules.pullbackPushforwardAdjunction.{u}
          (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).unit.app M := hunit.symm
  rw [hdef, Functor.map_comp, ← Category.assoc, hz, Functor.map_comp, Functor.map_comp,
    ← Category.assoc, hbc', Category.assoc, hnat', he, Category.assoc, ← Category.assoc
      ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).map _), ← Functor.map_comp, hunit', Functor.map_comp,
    ← Category.assoc, ← Category.assoc, htri]
  exact congrArg (· ≫ _) (Category.id_comp _)

/-- The restriction maps of the Zariski restriction of a module on the small étale site are its
restriction maps along the inclusion of opens. -/
theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.restrictModule_obj_val_map {Z : B.Scheme}
    (N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B Z.obj Z.property)) {U V : Z.obj.Opens}
    (h : U ⟶ V) (z : N.val.obj (op ((Stacks.AlgebraicGeometry.SmallEtale.opensToSmallEtale B Z.obj Z.property).obj V))) :
    ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Z.obj Z.property).obj N).val.map h.op z =
      N.val.map ((Stacks.AlgebraicGeometry.SmallEtale.opensToSmallEtale B Z.obj Z.property).map h).op z :=
  rfl

/-- Restricting to the top object of `X` after the base-change identification. -/
theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.restrictModule_map_topBaseChange
    (N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B X.obj X.property))
    (w : N.val.obj (op ((Stacks.AlgebraicGeometry.smallEtaleBaseChange B a).obj (Stacks.AlgebraicGeometry.SmallEtale.opensObj B Y.obj Y.property ⊤)))) :
    ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B X.obj X.property).obj N).val.map
        (homOfLE (le_top : (⊤ : X.obj.Opens) ≤ Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a ⁻¹ᵁ ⊤)).op
        (N.val.map (Stacks.AlgebraicGeometry.SmallEtale.baseChangeOpensObjIso B a ⊤).hom.op w) =
      N.val.map ((Stacks.AlgebraicGeometry.SmallEtale.baseChangeOpensObjIso B a ⊤).hom.op ≫
        ((Stacks.AlgebraicGeometry.SmallEtale.opensToSmallEtale B X.obj X.property).map
          (homOfLE (le_top : (⊤ : X.obj.Opens) ≤ Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a ⁻¹ᵁ ⊤))).op) w :=
  (Stacks.AlgebraicGeometry.SmallEtale.restrictModule_obj_val_map B N (homOfLE (le_top : (⊤ : X.obj.Opens) ≤ Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a ⁻¹ᵁ ⊤))
    (N.val.map (Stacks.AlgebraicGeometry.SmallEtale.baseChangeOpensObjIso B a ⊤).hom.op w)).trans
    (PresheafOfModules.map_comp_apply N.val (Stacks.AlgebraicGeometry.SmallEtale.baseChangeOpensObjIso B a ⊤).hom.op
      ((Stacks.AlgebraicGeometry.SmallEtale.opensToSmallEtale B X.obj X.property).map
        (homOfLE (le_top : (⊤ : X.obj.Opens) ≤ Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a ⁻¹ᵁ ⊤))).op w).symm

/-- The comparison at the preimage of the top open, on the unit. -/
theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso_hom_unit_top
    (M : SheafOfModules.{u} (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B Y.obj Y.property)) (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M))
    (s : ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M).val.obj (op ⊤)) :
    (Stacks.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso B a M hM).hom.val.app (op (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a ⁻¹ᵁ ⊤))
        ((((Scheme.Modules.pullbackPushforwardAdjunction (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).unit.app
          ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M))).val.app (op ⊤) s) =
      ((SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).obj M).val.map
        (Stacks.AlgebraicGeometry.SmallEtale.baseChangeOpensObjIso B a ⊤).hom.op
        (((SheafOfModules.pullbackPushforwardAdjunction.{u}
          (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).unit.app M).val.app
          (op (Stacks.AlgebraicGeometry.SmallEtale.opensObj B Y.obj Y.property ⊤)) s) :=
  congrArg (fun φ => φ.val.app (op ⊤) s)
    (Stacks.AlgebraicGeometry.SmallEtale.unit_comp_pushforward_map_restrictModulePullbackObjIso_hom B a M hM)

/-- The comparison on a pulled-back section, by naturality. -/
theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso_hom_app_pullbackSection_eq
    (M : SheafOfModules.{u} (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B Y.obj Y.property)) (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M))
    (s : ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M).val.obj (op ⊤)) :
    (Stacks.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso B a M hM).hom.app ⊤
        (Stacks.AlgebraicGeometry.pullbackSectionHom (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a) ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M) ⊤ ⊤
          le_top s) =
      ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B X.obj X.property).obj
          ((SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).obj M)).val.map
        (homOfLE (le_top : (⊤ : X.obj.Opens) ≤ Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a ⁻¹ᵁ ⊤)).op
        ((Stacks.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso B a M hM).hom.val.app (op (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a ⁻¹ᵁ ⊤))
          ((((Scheme.Modules.pullbackPushforwardAdjunction (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).unit.app
            ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M))).val.app (op ⊤) s)) :=
  PresheafOfModules.naturality_apply (Stacks.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso B a M hM).hom.val
    (homOfLE (le_top : (⊤ : X.obj.Opens) ≤ Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a ⁻¹ᵁ ⊤)).op
    ((((Scheme.Modules.pullbackPushforwardAdjunction (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).unit.app
      ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M))).val.app (op ⊤) s)

/-- **`r^*(𝒢|_{Y_Zar}) ≅ (ε_a^*𝒢)|_{X_Zar}` on a pulled-back global section**: it is the unit of
`ε_a^* ⊣ ε_{a*}` at the top object, restricted to the top object of `X`. -/
theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso_hom_app_pullbackSection
    (M : SheafOfModules.{u} (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B Y.obj Y.property)) (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M))
    (s : ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M).val.obj (op ⊤)) :
    (Stacks.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso B a M hM).hom.app ⊤
        (Stacks.AlgebraicGeometry.pullbackSectionHom (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a) ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).obj M) ⊤ ⊤
          le_top s) =
      ((SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).obj M).val.map
        ((Stacks.AlgebraicGeometry.SmallEtale.baseChangeOpensObjIso B a ⊤).hom.op ≫
          ((Stacks.AlgebraicGeometry.SmallEtale.opensToSmallEtale B X.obj X.property).map
          (homOfLE (le_top : (⊤ : X.obj.Opens) ≤ Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a ⁻¹ᵁ ⊤))).op)
        (((SheafOfModules.pullbackPushforwardAdjunction.{u}
          (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).unit.app M).val.app
          (op (Stacks.AlgebraicGeometry.SmallEtale.opensObj B Y.obj Y.property ⊤)) s) :=
  (Stacks.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso_hom_app_pullbackSection_eq B a M hM s).trans
    ((congrArg (fun z => ((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B X.obj X.property).obj
      ((SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).obj M)).val.map
        (homOfLE (le_top : (⊤ : X.obj.Opens) ≤ Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a ⁻¹ᵁ ⊤)).op z)
      (Stacks.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso_hom_unit_top B a M hM s)).trans
      (Stacks.AlgebraicGeometry.SmallEtale.restrictModule_map_topBaseChange B a
        ((SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).obj M) _))

end AlgebraicGeometry.SmallEtale

namespace AlgebraicGeometry.Space

/-- Four restriction maps of a presheaf of modules compose. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.presheafOfModules_map_comp₄_apply {C : Type*} [Category C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    (M : PresheafOfModules.{u} R) {X₀ X₁ X₂ X₃ X₄ : C} (a : X₁ ⟶ X₀) (b : X₂ ⟶ X₁)
    (c : X₃ ⟶ X₂) (d : X₄ ⟶ X₃) (x : M.obj (op X₀)) :
    M.map d.op (M.map c.op (M.map b.op (M.map a.op x))) = M.map (d ≫ c ≫ b ≫ a).op x := by
  rw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply,
    ← PresheafOfModules.map_comp_apply]
  rfl

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section RepresentedEquivalence

variable (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS)

/-- `Stacks.SheafOfModules.reindexEquivalence_inverse_hom_val_app_apply` for the comparison
equivalence of the modules on the small étale sites of `yoneda.obj T` and of the scheme
underlying `T`, stated at the spelling `representedSmallEtaleModuleEquivalence` that the
consumers below use, so that instantiating it compares no two spellings. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence_inverse_hom_val_app_apply
    {P : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.representedStructureRingSheaf B S hS T)}
    {N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.representedSchemeStructureSheaf B S hS T)}
    (f : (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).inverse.obj P ⟶ N)
    (V : Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T) T.left.property)
    (y : P.val.obj (op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj V)))
    (z : ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).functor.obj N).val.obj
      (op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj V)))
    (hz : ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).counitInv.app P ≫
      (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).functor.map f).val.app
        (op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj V)) y = z) :
    f.val.app (op V) y =
      N.val.map ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).counitInv.app V).op z :=
  Stacks.SheafOfModules.reindexEquivalence_inverse_hom_val_app_apply
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T) (Stacks.AlgebraicGeometry.Space.representedSchemeStructureSheaf B S hS T)
    f V y z hz

end RepresentedEquivalence

section ChartIso

variable {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y) (hrep : yoneda.relativelyRepresentable f.hom)

/-- The chart diagram of the base change of a chart along a representable morphism. -/
def _root_.Stacks.AlgebraicGeometry.Space.chartDiagramOfSmallBaseChange (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    Stacks.AlgebraicGeometry.Space.ChartDiagram B S hS X.obj Y.obj f.hom where
  U := (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hrep).obj V
  V := V
  g := hrep.snd V.obj.hom
  comm := hrep.w V.obj.hom

/-- **The unit of `f^* ⊣ f_*` read across the chart comparison of the direct images is the chart
section at the base-changed chart.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso_hom_unit_val_app (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property)
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) (x : M.val.obj (op V)) :
    ((Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS f hrep).hom.app ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS f).obj M)).val.app
        (op V) (((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS f).unit.app M).val.app (op V) x) =
      Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS f M (Stacks.AlgebraicGeometry.Space.chartDiagramOfSmallBaseChange f hrep V) x := by
  refine (Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso_hom_app_chartSetProj B S hS f hrep _ V _).trans ?_
  refine (Stacks.AlgebraicGeometry.Space.chartSetProj_modulePullbackAdjunction_unit B S hS f hrep M V x).trans ?_
  refine (Stacks.AlgebraicGeometry.Space.chartSetProj_eq_moduleChartProjection B S hS f hrep _ V _).trans ?_
  rfl

end ChartIso

section Represented

attribute [local implicit_reducible] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite

variable {T' T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : T' ⟶ T)
  (hg : yoneda.relativelyRepresentable (yoneda.map g))
  (P : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.representedStructureRingSheaf B S hS T))

/-- The unit of `ε^* ⊣ ε_*` followed by the direct image of the inverse of
`representedModulePullbackIso`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.representedUnitTransport :
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).inverse.obj P ⟶
      (SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.representedSchemeStructureMapRing B S hS g)).obj
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse.obj
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P)) :=
  (SheafOfModules.pullbackPushforwardAdjunction.{u}
      (Stacks.AlgebraicGeometry.Space.representedSchemeStructureMapRing B S hS g)).unit.app
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).inverse.obj P) ≫
    (SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.representedSchemeStructureMapRing B S hS g)).map
      ((Stacks.AlgebraicGeometry.Space.representedModulePullbackIso B S hS g hg).inv.app P)

/-- **The scheme-side unit transported, read on `yoneda.obj T`, is the space-side unit.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedUnitTransport_eq :
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).counitInv.app P ≫
      (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).functor.map
        ((SheafOfModules.pullbackPushforwardAdjunction.{u}
          (Stacks.AlgebraicGeometry.Space.representedSchemeStructureMapRing B S hS g)).unit.app
          ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).inverse.obj P)) ≫
      (SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.representedSchemeStructureMapRing B S hS g) ⋙
          (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).functor).map
        ((Stacks.AlgebraicGeometry.Space.representedModulePullbackIso B S hS g hg).inv.app P) ≫
      (Stacks.AlgebraicGeometry.Space.representedModulePushforwardSquareIso B S hS g hg).hom.app
        ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ⋙
          (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse).obj P) =
    (Stacks.AlgebraicGeometry.Space.representedSpaceRouteAdjunction B S hS g).unit.app P := by
  have h := NatTrans.congr_app (Stacks.AlgebraicGeometry.Space.unit_comp_representedModulePullbackIso_inv B S hS g hg) P
  have hsch : (Stacks.AlgebraicGeometry.Space.representedSchemeRouteAdjunction B S hS g hg).unit.app P =
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).counitInv.app P ≫
        (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).functor.map
          ((SheafOfModules.pullbackPushforwardAdjunction.{u}
            (Stacks.AlgebraicGeometry.Space.representedSchemeStructureMapRing B S hS g)).unit.app
            ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).inverse.obj P))) ≫
        (Stacks.AlgebraicGeometry.Space.representedModulePushforwardSquareIso B S hS g hg).hom.app
          ((SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.Space.representedSchemeStructureMapRing B S hS g)).obj
            ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).inverse.obj P)) :=
    rfl
  have hnat := (Stacks.AlgebraicGeometry.Space.representedModulePushforwardSquareIso B S hS g hg).hom.naturality
    (show (SheafOfModules.pullback.{u} (Stacks.AlgebraicGeometry.Space.representedSchemeStructureMapRing B S hS g)).obj
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).inverse.obj P) ⟶
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ⋙
          (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse).obj P from
      (Stacks.AlgebraicGeometry.Space.representedModulePullbackIso B S hS g hg).inv.app P)
  refine Eq.trans ?_ h
  refine Eq.trans ?_ (congrArg (· ≫ (Functor.whiskerRight
    (Stacks.AlgebraicGeometry.Space.representedModulePullbackIso B S hS g hg).inv
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').functor ⋙
        Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))).app P) hsch).symm
  exact (whisker_eq _ (whisker_eq _ hnat)).trans
    ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm)

/-- **The transpose of the transported unit is the space-side unit, followed by the square of
direct images.** This is `AlgebraicGeometry.Space.representedUnitTransport_eq` with the inverse of
`AlgebraicGeometry.Space.representedModulePushforwardSquareIso` moved to the right. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedUnitTransport_counitInv_comp :
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).counitInv.app P ≫
        (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).functor.map
          (Stacks.AlgebraicGeometry.Space.representedUnitTransport g hg P) =
      (Stacks.AlgebraicGeometry.Space.representedSpaceRouteAdjunction B S hS g).unit.app P ≫
        (Stacks.AlgebraicGeometry.Space.representedModulePushforwardSquareIso B S hS g hg).inv.app
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ⋙
            (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse).obj P) := by
  rw [← Stacks.AlgebraicGeometry.Space.representedUnitTransport_eq g hg P, Category.assoc, Category.assoc, Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id, Stacks.AlgebraicGeometry.Space.representedUnitTransport, Functor.map_comp]
  rfl

/-- The étale object of the scheme of `T` cut out by the top open. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.topEtaleObj (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T) T.left.property :=
  (Stacks.AlgebraicGeometry.SmallEtale.opensToSmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T) T.left.property).obj ⊤

/-- The chart of `yoneda.obj T` which the top open becomes. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.topRepChart (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T) :=
  (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj (Stacks.AlgebraicGeometry.Space.topEtaleObj T)

end Represented

section RepresentedSections

attribute [local irreducible] Stacks.AlgebraicGeometry.Space.smallBaseChange
  Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence
  Stacks.AlgebraicGeometry.Space.structurePresheaf Stacks.AlgebraicGeometry.Space.structureSheaf
  Stacks.AlgebraicGeometry.Space.structureSheaf'

variable {T' T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : T' ⟶ T)
  (hg : yoneda.relativelyRepresentable (yoneda.map g))
  (P : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.representedStructureRingSheaf B S hS T))

/-- **The transported unit on the top étale object.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedUnitTransport_top (s : P.val.obj (op (Stacks.AlgebraicGeometry.Space.topRepChart T))) :
    (Stacks.AlgebraicGeometry.Space.representedUnitTransport g hg P).val.app (op (Stacks.AlgebraicGeometry.Space.topEtaleObj T)) s =
      ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.representedSchemeStructureMapRing B S hS g)).obj
          ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse.obj
            ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P))).val.map
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).counitInv.app (Stacks.AlgebraicGeometry.Space.topEtaleObj T)).op
        (((Stacks.AlgebraicGeometry.Space.representedModulePushforwardSquareIso B S hS g hg).inv.app
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ⋙
            (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse).obj P)).val.app
          (op (Stacks.AlgebraicGeometry.Space.topRepChart T))
          (((Stacks.AlgebraicGeometry.Space.representedSpaceRouteAdjunction B S hS g).unit.app P).val.app
            (op (Stacks.AlgebraicGeometry.Space.topRepChart T)) s)) :=
  Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence_inverse_hom_val_app_apply T
    (Stacks.AlgebraicGeometry.Space.representedUnitTransport g hg P) (Stacks.AlgebraicGeometry.Space.topEtaleObj T) s _
    (congrArg (fun m => m.val.app (op (Stacks.AlgebraicGeometry.Space.topRepChart T)) s)
      (Stacks.AlgebraicGeometry.Space.representedUnitTransport_counitInv_comp g hg P))

/-- **The comparison `r^*(F|_{T_Zar}) ≅ (φ^*F)|_{T'_Zar}` on a pulled-back global section**: the
transported unit at the top étale object, restricted to the top étale object of `T'`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackIso_hom_app_pullbackSection
    (hP : (Stacks.SheafOfModules.IsQuasicoherentOnSite P)) (s : P.val.obj (op (Stacks.AlgebraicGeometry.Space.topRepChart T))) :
    (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackIso B S hS g hg P hP).hom.app ⊤
        (Stacks.AlgebraicGeometry.pullbackSectionHom
          (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left)
          (Stacks.AlgebraicGeometry.Space.representedZariskiModule B S hS T P) ⊤ ⊤ le_top s) =
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse.obj
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P)).val.map
        ((Stacks.AlgebraicGeometry.SmallEtale.baseChangeOpensObjIso (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
            g.left ⊤).hom.op ≫
          ((Stacks.AlgebraicGeometry.SmallEtale.opensToSmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T') T'.left.property).map
            (homOfLE (le_top : (⊤ : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').Opens) ≤
              Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left ⁻¹ᵁ
                ⊤))).op)
        ((Stacks.AlgebraicGeometry.Space.representedUnitTransport g hg P).val.app (op (Stacks.AlgebraicGeometry.Space.topEtaleObj T)) s) := by
  have hA :=
    Stacks.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso_hom_app_pullbackSection
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).inverse.obj P)
      (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleInverse B S hS T P hP) s
  have h1 := congrArg (fun z => ((Stacks.AlgebraicGeometry.Space.representedModulePullbackIso B S hS g hg).inv.app P).val.app
    (op ((Stacks.AlgebraicGeometry.SmallEtale.opensToSmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T') T'.left.property).obj ⊤)) z) hA
  exact h1.trans (PresheafOfModules.naturality_apply
    ((Stacks.AlgebraicGeometry.Space.representedModulePullbackIso B S hS g hg).inv.app P).val _ _)

/-- The space-side unit, on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedSpaceRouteAdjunction_unit_val_app (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
    (s : P.val.obj (op V)) :
    ((Stacks.AlgebraicGeometry.Space.representedSpaceRouteAdjunction B S hS g).unit.app P).val.app (op V) s =
      ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).map
          ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').counitInv.app
            ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P))).val.app (op V)
        (((Stacks.AlgebraicGeometry.Space.modulePullbackAdjunction B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).unit.app P).val.app
          (op V) s) :=
  rfl

/-- The chart comparison of the direct images is natural. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso_hom_counitInv (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
    (w : ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P)).val.obj (op V)) :
    ((Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).hom.app
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').functor.obj
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ⋙
            (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse).obj P))).val.app (op V)
        (((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).map
          ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').counitInv.app
            ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P))).val.app (op V) w) =
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P).val.map
          ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').unitInv.app
            ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).obj V)).op
        (((Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).hom.app
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P)).val.app (op V) w) :=
  congrArg (fun m => m.val.app (op V) w)
    ((Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).hom.naturality
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').counitInv.app
        ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P)))

/-- **The inverse square of direct images on the space-side unit is the chart section at the
base-changed chart**, restricted along the two identifications of the base change. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedModulePushforwardSquareIso_inv_spaceUnit (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
    (s : P.val.obj (op V)) :
    ((Stacks.AlgebraicGeometry.Space.representedModulePushforwardSquareIso B S hS g hg).inv.app
        ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ⋙
          (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse).obj P)).val.app (op V)
        (((Stacks.AlgebraicGeometry.Space.representedSpaceRouteAdjunction B S hS g).unit.app P).val.app (op V) s) =
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ⋙
          (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse).obj P).val.map
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg).inv.app V).op
        (((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P).val.map
          ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').unitInv.app
            ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).obj V)).op
          (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) P
            (Stacks.AlgebraicGeometry.Space.chartDiagramOfSmallBaseChange (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg V) s)) := by
  refine (Stacks.AlgebraicGeometry.Space.representedModulePushforwardSquareIso_inv_app_val_app g hg _ V _).trans ?_
  refine congrArg (fun z => ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ⋙
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse).obj P).val.map
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg).inv.app V).op z) ?_
  refine (congrArg (fun z => ((Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)
    hg).hom.app ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').functor.obj
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ⋙
        (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse).obj P))).val.app (op V) z)
    (Stacks.AlgebraicGeometry.Space.representedSpaceRouteAdjunction_unit_val_app g P V s)).trans ?_
  refine (Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso_hom_counitInv g hg P V _).trans ?_
  exact congrArg (fun z => ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P).val.map
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').unitInv.app
      ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).obj V)).op z)
    (Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso_hom_unit_val_app (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg P V s)

/-- The chart morphism from the top chart of `yoneda.obj T'` to the base change of the top chart
of `yoneda.obj T`, along which the comparison restricts. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.representedTopBaseChangeChartHom :
    Stacks.AlgebraicGeometry.Space.topRepChart T' ⟶ (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).obj
      (Stacks.AlgebraicGeometry.Space.topRepChart T) :=
  (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').inverse.map
      ((Stacks.AlgebraicGeometry.SmallEtale.opensToSmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T') T'.left.property).map
        (homOfLE (le_top : (⊤ : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').Opens) ≤
          Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left ⁻¹ᵁ ⊤)) ≫
        (Stacks.AlgebraicGeometry.SmallEtale.baseChangeOpensObjIso (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
          g.left ⊤).hom) ≫
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').inverse.map
      ((Stacks.AlgebraicGeometry.smallEtaleBaseChange (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left).map
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).counitInv.app (Stacks.AlgebraicGeometry.Space.topEtaleObj T))) ≫
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').inverse.map
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg).inv.app (Stacks.AlgebraicGeometry.Space.topRepChart T)) ≫
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').unitInv.app
      ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).obj (Stacks.AlgebraicGeometry.Space.topRepChart T))

/-- The four restrictions of the comparison, as one restriction. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedTopBaseChange_restrict
    (x : ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P).val.obj
      (op ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).obj (Stacks.AlgebraicGeometry.Space.topRepChart T)))) :
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse.obj
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P)).val.map
        ((Stacks.AlgebraicGeometry.SmallEtale.baseChangeOpensObjIso (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
            g.left ⊤).hom.op ≫
          ((Stacks.AlgebraicGeometry.SmallEtale.opensToSmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T') T'.left.property).map
            (homOfLE (le_top : (⊤ : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').Opens) ≤
              Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left ⁻¹ᵁ
                ⊤))).op)
        (((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.representedSchemeStructureMapRing B S hS g)).obj
          ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse.obj
            ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P))).val.map
          ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).counitInv.app (Stacks.AlgebraicGeometry.Space.topEtaleObj T)).op
          (((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ⋙
              (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse).obj P).val.map
            ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg).inv.app (Stacks.AlgebraicGeometry.Space.topRepChart T)).op
            (((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P).val.map
              ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').unitInv.app
                ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).obj
                  (Stacks.AlgebraicGeometry.Space.topRepChart T))).op x))) =
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P).val.map
        (Stacks.AlgebraicGeometry.Space.representedTopBaseChangeChartHom g hg).op x :=
  Stacks.AlgebraicGeometry.Space.presheafOfModules_map_comp₄_apply
    ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P).val
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').unitInv.app
      ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).obj (Stacks.AlgebraicGeometry.Space.topRepChart T)))
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').inverse.map
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg).inv.app (Stacks.AlgebraicGeometry.Space.topRepChart T)))
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').inverse.map
      ((Stacks.AlgebraicGeometry.smallEtaleBaseChange (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left).map
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).counitInv.app (Stacks.AlgebraicGeometry.Space.topEtaleObj T))))
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').inverse.map
      ((Stacks.AlgebraicGeometry.SmallEtale.opensToSmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T') T'.left.property).map
        (homOfLE (le_top : (⊤ : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').Opens) ≤
          Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left ⁻¹ᵁ ⊤)) ≫
        (Stacks.AlgebraicGeometry.SmallEtale.baseChangeOpensObjIso (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
          g.left ⊤).hom))
    x

/-- **The comparison `r^*(F|_{T_Zar}) ≅ (φ^*F)|_{T'_Zar}` on a pulled-back global section is a
restriction of the chart section at the base-changed chart.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackIso_hom_pullbackSection_eq_restrict
    (hP : (Stacks.SheafOfModules.IsQuasicoherentOnSite P)) (s : P.val.obj (op (Stacks.AlgebraicGeometry.Space.topRepChart T))) :
    (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackIso B S hS g hg P hP).hom.app ⊤
        (Stacks.AlgebraicGeometry.pullbackSectionHom
          (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left)
          (Stacks.AlgebraicGeometry.Space.representedZariskiModule B S hS T P) ⊤ ⊤ le_top s) =
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P).val.map
        (Stacks.AlgebraicGeometry.Space.representedTopBaseChangeChartHom g hg).op
        (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) P
          (Stacks.AlgebraicGeometry.Space.chartDiagramOfSmallBaseChange (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg (Stacks.AlgebraicGeometry.Space.topRepChart T)) s) :=
  (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackIso_hom_app_pullbackSection g hg P hP s).trans <|
    (congrArg (((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse.obj
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P)).val.map
        ((Stacks.AlgebraicGeometry.SmallEtale.baseChangeOpensObjIso (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
            g.left ⊤).hom.op ≫
          ((Stacks.AlgebraicGeometry.SmallEtale.opensToSmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T') T'.left.property).map
            (homOfLE (le_top : (⊤ : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T').Opens) ≤
              Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left ⁻¹ᵁ
                ⊤))).op))
      ((Stacks.AlgebraicGeometry.Space.representedUnitTransport_top g hg P s).trans
        (congrArg (((SheafOfModules.pushforward.{u}
            (Stacks.AlgebraicGeometry.Space.representedSchemeStructureMapRing B S hS g)).obj
          ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T').inverse.obj
            ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj P))).val.map
          ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).counitInv.app (Stacks.AlgebraicGeometry.Space.topEtaleObj T)).op)
          (Stacks.AlgebraicGeometry.Space.representedModulePushforwardSquareIso_inv_spaceUnit g hg P (Stacks.AlgebraicGeometry.Space.topRepChart T) s)))).trans
    (Stacks.AlgebraicGeometry.Space.representedTopBaseChange_restrict g hg P _)

end RepresentedSections

end AlgebraicGeometry.Space

end
