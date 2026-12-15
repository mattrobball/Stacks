module

public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleBaseChangeChartUnitTransport
public import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsComp

/-!
# The unit of étale restriction of modules against the unit of étale restriction of sheaves of sets

Let `f : X ⟶ Y` be an étale *representable* morphism of algebraic spaces over a scheme `S` in a
big fppf site `B`.  Restriction of `𝒪`-modules along `f` and restriction of sheaves of sets along
`f` are the same operation on underlying sheaves — both are restriction of sections along
postcomposition of charts — and their direct images likewise agree on underlying sheaves.  The two
adjunctions `AlgebraicGeometry.Space.etaleModulePullbackAdjunction` (Stacks 03LU read through
Stacks 03LW) and `AlgebraicGeometry.Space.smallEtaleSetRestrictionAdjunction` therefore have units
living in the same place, and this file proves that they are **equal**.

That is not formal: the unit of Stacks 03LU is the unit of the inverse image of Stacks 03D6, which
carries an extension of scalars, read through the identification of Stacks 03LW.  What makes the
comparison available is **(†)** of
`StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleBaseChangeChartUnitTransport.lean`: its
ingredient `AlgebraicGeometry.Space.chartSetProj_etaleModulePullbackAdjunction_unit` says that the
chart projection of the module unit is restriction of sections along the cartesian projection
`V ×_Y X ⟶ V`, and `AlgebraicGeometry.Space.chartSetProj_setRestrictionAdjunction_unit` says the
same of the set-level unit.  The chart projection is an isomorphism, hence injective, so the two
units agree.

## Main results

* `AlgebraicGeometry.Space.chartSetProj_injective`: the chart projection of a section of the
  direct image of sheaves of sets is injective — it is the projection of a limit over a category
  with an initial object, read through an isomorphism.
* `AlgebraicGeometry.Space.etaleModulePullbackAdjunction_unit_val_app_eq`: **the unit of
  Stacks 03LU and the unit of étale restriction of sheaves of sets agree on sections.**
* `AlgebraicGeometry.Space.moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit`: the same,
  as an equality of morphisms of sheaves of sets.  This is the form in which the set-level
  composition law `AlgebraicGeometry.Space.smallEtaleSetRestrictionAdjunction_unit_comp_app` can
  be fed module-level data.
The identification of the composition comparison of the direct images of modules with the
geometric comparison of Stacks 03G2, part (3), on sections, is *not* here: it is
`AlgebraicGeometry.Space.modulePushforwardCompIso_hom_app_val_app` in
`StacksFrontier/AlgebraicGeometry/Spaces/ModulePushforwardCompIsoSheafTransfer.lean`, where
Stacks 03M8 states it.
* `AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction_unit_app`: the unit of the
  adjunction of étale restriction along a composite assembled from the two factors, written out.

## What is not done

The next step of the route to Stacks 03LY — the chart projection of the unit of
`AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction`, and with it the square
`AlgebraicGeometry.Space.SmallBaseChangeModulePushforwardCompSquare` — is **not** taken here.
What it needs is
`AlgebraicGeometry.Space.modulePushforward_map_eq_directImage_map` instantiated at the unit of
Stacks 03LU at `h`, so that
`AlgebraicGeometry.Space.smallEtaleSetRestrictionAdjunction_unit_comp_app` — the set-level
composition law, which the tree already proves — applies to the composite unit.  That
instantiation does not elaborate: writing the resulting statement forces the elaborator to
reconcile `(Sheaf.moduleSheafFunctor _).obj ((modulePushforward h).obj N)` with
`(smallEtaleDirectImage h).obj (moduleSetSheaf N)` *and*
`moduleSetSheaf ((etaleModulePullback h hh).obj M)` with
`(smallEtaleSetRestriction h hh).obj (moduleSetSheaf M)` inside one declaration, each of which
costs a large fraction of the heartbeat budget on its own.  Splitting the statement moves the
cost but does not remove it: every spelling of the step mentions both reconciliations, because
the direct image along `g` is applied to a morphism whose source and target are the two sides of
the second one.  The obstruction is elaboration, not mathematics.

## Implementation notes

The reconciliations that do not fit the heartbeat budget are performed at *variables*, in the
auxiliary namespace `Stacks.ChartUnitComp`: `Stacks.ChartUnitComp.moduleSheafFunctor_map_eq`
takes the sectionwise identity and the two morphisms as hypotheses, so that the passage from an
equality of sections to an equality of morphisms of sheaves of sets never has to be decided at the
concrete units.  Written directly at the concrete units — with `CategoryTheory.Sheaf.hom_ext` and
`funext`, or with `CategoryTheory.Sheaf.hom_ext_sections` — it does not elaborate.

For the same reason the unit of the composite adjunction is written out in three steps, each the
transport lemma of one of the three adjunction constructions it is built from.  Taking the whole
decomposition by `rfl`, or by `simp only` with the three lemmas, exceeds the budget: the composite
adjunction is `CategoryTheory.Adjunction.mk'`, whose unit does not reduce cheaply.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open Stacks.Sheaves.RingedToposModules

namespace Stacks.ChartUnitComp

universe w v uu

variable {CC : Type uu} [Category.{v} CC] {J : GrothendieckTopology CC}
    {R : Sheaf J RingCat.{w}}

/-- The underlying sheaf of sets of a morphism of sheaves of modules acts on sections as the
morphism itself. -/
theorem moduleSheafFunctor_map_hom_app_apply {M N : SheafOfModules.{w} R} (psi : M ⟶ N)
    (W : CCᵒᵖ) (s : M.val.obj W) :
    ((CategoryTheory.Sheaf.moduleSheafFunctor R).map psi).hom.app W s = psi.val.app W s := rfl

/-- **A morphism of sheaves of modules has a prescribed underlying morphism of sheaves of sets as
soon as the two agree on sections.**  The two morphisms are hypotheses rather than terms built in
the statement, so that the reconciliation of the sections of a sheaf of modules with the sections
of its underlying sheaf of sets is decided here, at variables; see the implementation notes. -/
theorem moduleSheafFunctor_map_eq {M N : SheafOfModules.{w} R} (psi : M ⟶ N)
    (chi : (CategoryTheory.Sheaf.moduleSheafFunctor R).obj M ⟶ (CategoryTheory.Sheaf.moduleSheafFunctor R).obj N)
    (hps : ∀ (W : CCᵒᵖ) (s : ((CategoryTheory.Sheaf.moduleSheafFunctor R).obj M).obj.obj W),
      ((CategoryTheory.Sheaf.moduleSheafFunctor R).map psi).hom.app W s = chi.hom.app W s) :
    (CategoryTheory.Sheaf.moduleSheafFunctor R).map psi = chi := by
  apply Sheaf.hom_ext
  ext W s
  exact hps W s

end Stacks.ChartUnitComp

namespace AlgebraicGeometry.Space

universe u

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The two units of étale restriction -/

section Single

variable {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : Stacks.AlgebraicGeometry.Space.IsEtale B S hS f.hom)
    (hrep : yoneda.relativelyRepresentable f.hom)

/-- **The chart projection of a section of the direct image is injective.**  It is the projection
of the limit of the sections over the charts above the base-changed chart to its initial index,
read through the comparison of the direct image with its right Kan extension form; both are
isomorphisms. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartSetProj_injective
    (F : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) (Type u)) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    Function.Injective (Stacks.AlgebraicGeometry.Space.chartSetProj B S hS f hrep F V) :=
  Function.Injective.comp
    ((CategoryTheory.isIso_iff_bijective (Stacks.AlgebraicGeometry.Space.chartRanApp B S hS f hrep F.obj V)).mp
      inferInstance).1
    ((CategoryTheory.isIso_iff_bijective
      (((Stacks.AlgebraicGeometry.Space.smallEtaleComparisonRanIso B S hS X).hom.app F).hom.app
        (op (Stacks.AlgebraicGeometry.Space.chartBaseChange B S hS f V)))).mp inferInstance).1

include hrep in
/-- The unit of `etaleModulePullbackAdjunction` and the unit of
`smallEtaleSetRestrictionAdjunction` agree on sections: for an `𝒪_Y`-module `M` and an object `V`
of the small étale site of `Y`, both send a section of `M` over `V` to the same section of the
pullback over `V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction_unit_val_app_eq
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (x : M.val.obj (op V)) :
    (((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS f hf).unit.app M).val.app (op V) x : _) =
      ((Stacks.AlgebraicGeometry.Space.smallEtaleSetRestrictionAdjunction B S hS f hf).unit.app
        (Stacks.AlgebraicGeometry.Space.moduleSetSheaf B S hS Y M)).hom.app (op V) x :=
  Stacks.AlgebraicGeometry.Space.chartSetProj_injective B S hS f hrep
    (Stacks.AlgebraicGeometry.Space.moduleSetSheaf B S hS X ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS f hf).obj M)) V
    ((Stacks.AlgebraicGeometry.Space.chartSetProj_etaleModulePullbackAdjunction_unit B S hS f hf hrep M V x).trans
      (Stacks.AlgebraicGeometry.Space.chartSetProj_setRestrictionAdjunction_unit B S hS f hf hrep
        (Stacks.AlgebraicGeometry.Space.moduleSetSheaf B S hS Y M) V x).symm)

include hrep in
/-- `AlgebraicGeometry.Space.etaleModulePullbackAdjunction_unit_val_app_eq` with the left-hand
side read on the underlying sheaf of sets, which is the spelling
`Stacks.ChartUnitComp.moduleSheafFunctor_map_eq` consumes. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit_hom_app
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property) (V : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)ᵒᵖ)
    (x : M.val.obj V) :
    ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor.{u, u, u + 1} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y)).map
          ((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS f hf).unit.app M)).hom.app V x =
      ((Stacks.AlgebraicGeometry.Space.smallEtaleSetRestrictionAdjunction B S hS f hf).unit.app
        (Stacks.AlgebraicGeometry.Space.moduleSetSheaf B S hS Y M)).hom.app V x :=
  (Stacks.ChartUnitComp.moduleSheafFunctor_map_hom_app_apply
      ((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS f hf).unit.app M) V x).trans
    (Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction_unit_val_app_eq B S hS f hf hrep M V.unop x)

include hrep in
/-- **The underlying morphism of sheaves of sets of the unit of Stacks 03LU is the unit of étale
restriction of sheaves of sets.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property) :
    (show Stacks.AlgebraicGeometry.Space.moduleSetSheaf B S hS Y M ⟶
        (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS f).obj
          (Stacks.AlgebraicGeometry.Space.moduleSetSheaf B S hS X ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS f hf).obj M)) from
      (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor.{u, u, u + 1} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y)).map
        ((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS f hf).unit.app M)) =
      (Stacks.AlgebraicGeometry.Space.smallEtaleSetRestrictionAdjunction B S hS f hf).unit.app
        (Stacks.AlgebraicGeometry.Space.moduleSetSheaf B S hS Y M) :=
  Stacks.ChartUnitComp.moduleSheafFunctor_map_eq
    ((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS f hf).unit.app M)
    ((Stacks.AlgebraicGeometry.Space.smallEtaleSetRestrictionAdjunction B S hS f hf).unit.app (Stacks.AlgebraicGeometry.Space.moduleSetSheaf B S hS Y M))
    (fun V x ↦ Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit_hom_app
      B S hS f hf hrep M V x)

end Single

/-! ### The unit of étale restriction along a composite -/

section Comp

variable {A C D : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (h : D ⟶ A) (g : A ⟶ C)
    (hh : Stacks.AlgebraicGeometry.Space.IsEtale B S hS h.hom) (hg : Stacks.AlgebraicGeometry.Space.IsEtale B S hS g.hom)
    (hhg : Stacks.AlgebraicGeometry.Space.IsEtale B S hS (h ≫ g).hom)
    (hreph : yoneda.relativelyRepresentable h.hom)
    (hrepg : yoneda.relativelyRepresentable g.hom)
    (hrephg : yoneda.relativelyRepresentable (h ≫ g).hom)

/-- The unit of `AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction` is the unit of its
composite adjunction followed by the strict composition of étale restrictions: the first of the
three transports the definition performs. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction_unit_eq :
    (Stacks.AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction B S hS h g hh hg hhg).unit =
      (((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS g hg).comp
          (Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS h hh)).ofNatIsoRight
            (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS h g)).unit ≫
        Functor.whiskerRight (Stacks.AlgebraicGeometry.Space.etaleModulePullbackComp B S hS h g hh hg hhg).hom
          (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (h ≫ g)) :=
  Adjunction.ofNatIsoLeft_unit _ _

/-- The second transport: reading the right adjoint of the composite adjunction through the
composition comparison of the direct images composes that comparison onto the unit. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ofNatIsoRight_comp_unit_eq :
    (((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS g hg).comp
        (Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS h hh)).ofNatIsoRight
          (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS h g)).unit =
      ((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS g hg).comp
          (Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS h hh)).unit ≫
        Functor.whiskerLeft
          (Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS g hg ⋙
            Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS h hh)
          (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS h g).hom :=
  Adjunction.ofNatIsoRight_unit _ _

/-- The third: the unit of a composite of adjunctions is the unit of the outer one followed by
the direct image of the unit of the inner one. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.comp_unit_app_eq (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS C.obj C.property) :
    ((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS g hg).comp
        (Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS h hh)).unit.app M =
      (Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS g hg).unit.app M ≫
        (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS g).map
          ((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS h hh).unit.app
            ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS g hg).obj M)) :=
  Adjunction.comp_unit_app _ _ M

/-- The unit of the composite adjunction read through the composition comparison, written
out. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ofNatIsoRight_comp_unit_app_eq (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS C.obj C.property) :
    (((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS g hg).comp
        (Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS h hh)).ofNatIsoRight
          (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS h g)).unit.app M =
      ((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS g hg).unit.app M ≫
          (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS g).map
            ((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS h hh).unit.app
              ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS g hg).obj M))) ≫
        (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS h g).hom.app
          ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS g hg ⋙
            Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS h hh).obj M) :=
  (CategoryTheory.NatTrans.congr_app
      (Stacks.AlgebraicGeometry.Space.ofNatIsoRight_comp_unit_eq B S hS h g hh hg) M).trans
    (Stacks.CategoryTheory.proj_congr (Stacks.AlgebraicGeometry.Space.comp_unit_app_eq B S hS h g hh hg M)
      (fun m ↦ m ≫ (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS h g).hom.app
        ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS g hg ⋙
          Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS h hh).obj M)))

/-- **The unit of étale restriction along a composite, written out**: the unit at `g`, the direct
image along `g` of the unit at `h`, the composition comparison of the direct images, and the
strict composition of the étale restrictions. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction_unit_app (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS C.obj C.property) :
    (Stacks.AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction B S hS h g hh hg hhg).unit.app M =
      (((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS g hg).unit.app M ≫
            (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS g).map
              ((Stacks.AlgebraicGeometry.Space.etaleModulePullbackAdjunction B S hS h hh).unit.app
                ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS g hg).obj M))) ≫
          (Stacks.AlgebraicGeometry.Space.modulePushforwardCompIso B S hS h g).hom.app
            ((Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS g hg ⋙
              Stacks.AlgebraicGeometry.Space.etaleModulePullback.{u, u} B S hS h hh).obj M)) ≫
        (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (h ≫ g)).map
          ((Stacks.AlgebraicGeometry.Space.etaleModulePullbackComp B S hS h g hh hg hhg).hom.app M) :=
  (CategoryTheory.NatTrans.congr_app
      (Stacks.AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction_unit_eq B S hS h g hh hg hhg) M).trans
    (Stacks.CategoryTheory.proj_congr
      (Stacks.AlgebraicGeometry.Space.ofNatIsoRight_comp_unit_app_eq B S hS h g hh hg M)
      (fun m ↦ m ≫ (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (h ≫ g)).map
        ((Stacks.AlgebraicGeometry.Space.etaleModulePullbackComp B S hS h g hh hg hhg).hom.app M)))

/-- The direct image of modules acts on sections as the direct image of the underlying sheaves
of sets.  Stated at a variable morphism, where the two spellings reduce to one another. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePushforward_map_val_app_setSheaf {N N' : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS A.obj A.property}
    (al : N ⟶ N') (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS C.obj)ᵒᵖ)
    (z : ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS g).obj N).val.obj W) :
    ((((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS g).map al).val.app W z : _) : _) =
      ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS g).map
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor.{u, u, u + 1} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS A)).map
          al)).hom.app W z := rfl

/-- **The direct image along `g` of a morphism of modules, on sections, is the direct image of
any morphism of sheaves of sets that the morphism underlies.**  Everything is a variable, so the
reconciliation of the sections of a direct image of modules with those of the direct image of
the underlying sheaf of sets is decided here and never again. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePushforward_map_eq_directImage_map {N N' : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS A.obj A.property}
    (al : N ⟶ N')
    {chi : (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor.{u, u, u + 1} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS A)).obj N ⟶
      (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor.{u, u, u + 1} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS A)).obj N'}
    (e : (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor.{u, u, u + 1} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS A)).map al = chi)
    (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS C.obj)ᵒᵖ)
    (z : ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS g).obj N).val.obj W) :
    ((((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS g).map al).val.app W z : _) : _) =
      ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImage B S hS g).map chi).hom.app W z := by
  rw [← e]
  exact Stacks.AlgebraicGeometry.Space.modulePushforward_map_val_app_setSheaf B S hS g al W z

end Comp

end AlgebraicGeometry.Space

end
