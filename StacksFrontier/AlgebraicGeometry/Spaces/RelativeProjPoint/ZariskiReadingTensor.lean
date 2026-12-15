module

public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleRestrictModuleTensorSections
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartSchemeIdEtaleChartTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeProjPoint.Algebra
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeProjPoint.ZariskiReadingAdjunction

/-!
# The Zariski reading of a tensor product, on pure tensors

Let `U` be an object of the big fppf site with underlying scheme `T`. The Zariski reading of an
`𝒪`-module on the small étale site of the algebraic space `yoneda.obj U` is its direct image along
`AlgebraicGeometry.Space.selfOpensFunctor`: the inclusion of the Zariski opens of `T` into the
small étale site of `T`, followed by the inverse of the comparison of Stacks 04M0. This file
builds the comparison `𝓟|_T ⊗ 𝓠|_T ⟶ (𝓟 ⊗ 𝓠)|_T` of the reading with tensor products and
computes its two halves on pure tensors.

## Main results

* `Stacks.SheafOfModules.tensorCounitComposite_reindex_val_app_unit_tmul`: the lax comparison
  of the inverse of a reindexing along an equivalence of sites (its unit, Stacks 03EL at the
  reindexing, its two counits) sends `x ⊗ y` to `x ⊗ y`;
  `Stacks.SheafOfModules.isIso_tensorCounitComposite_reindex`: it is an isomorphism.
* `AlgebraicGeometry.Space.representedSmallEtaleModuleInverseTensorHom` and
  `representedSmallEtaleModuleInverseTensorHom_val_app_unit_tmul`: that comparison at the
  equivalence of Stacks 04M0, on pure tensors.
* `AlgebraicGeometry.Space.zariskiReadingTensor_comp_val_app_unit_tmul`: the composite of the
  identifications of the reading with the Zariski restriction, the inverse of
  `AlgebraicGeometry.SmallEtale.restrictModuleTensorIso`, and the restriction of
  `AlgebraicGeometry.Space.representedSmallEtaleModuleInverseTensorHom` sends `x ⊗ y` to
  `x ⊗ y`.
* `AlgebraicGeometry.Space.zariskiReadingTensorHom`: **the comparison
  `𝓟|_T ⊗ 𝓠|_T ⟶ (𝓟 ⊗ 𝓠)|_T` of the reading with tensor products**, for quasi-coherent modules;
  `isIso_zariskiReadingTensorHom`: it is an isomorphism;
  `zariskiReadingTensorHom_val_app_unit_tmul`: it sends `x ⊗ y` to `x ⊗ y`.

## Implementation notes

The étale-site half of the comparison is
`AlgebraicGeometry.RingedSite.HomGeneral.tensorCounitComposite` at the reindexing, with the
structure map of the reindexing spelled `Stacks.SheafOfModules.reindexBackSharp` of the
structure sheaf of rings of the small étale site of `T`. Its value on a pure tensor is stated
over the structure sheaf of the algebraic space; the generic statement is over the transported
structure sheaf `Stacks.SheafOfModules.reindexCommRing`, with its value read through
`PresheafOfModules.tensorSheafUnit`. The two structure sheaves agree definitionally
(`tensorSheafUnit_reindexCommRing_app_tmul`), and the source of the unit is respelled through the
reindexing equivalence by the `rfl` lemma
`sheafificationUnit_representedSmallEtaleModuleEquivalence_inverse_tmul` before the generic
statement (`Stacks.SheafOfModules.val_app_unit_tmul_of_eq_tensorCounitComposite_reindex`) is
applied, its site, equivalence and ring sheaf given before the morphism, so that its instance
arguments are fixed when the morphism is unified.

The composite of the four pieces mixes morphisms of `Scheme.Modules` (whose morphisms are
`AlgebraicGeometry.Scheme.Modules.Hom`) with morphisms of sheaves of modules over the ring sheaf
of the Zariski ringed site. Its value on a pure tensor can only be computed from the composite
as `zariskiReadingTensor_comp_val_app_unit_tmul` elaborates it; a definition elaborating the same
composite separately produces a term whose comparison with that one exhausts the heartbeat budget.
So `zariskiReadingTensorHom` is the composite chosen through
`exists_zariskiReadingTensorHom`, whose witness is assigned by unification from the statement of
`zariskiReadingTensor_comp_val_app_unit_tmul`; it is determined by its values on pure tensors.
That value is computed one factor at a time, each factor's value being the conclusion of a lemma,
so that the sections in between are assigned by unification rather than compared across two
elaborations: with the tensor products sheafified by the sealed
`Stacks.SheafOfModules.Tensor.sheafification`, such a comparison also exhausts the heartbeat
budget.

**No `@[stacks]` attribute.** Tags 03EL, 03DU and 04M0 are registered on the declarations this
file composes.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.Sheaves.RingedToposModules Stacks.PresheafOfModules.ChangeOfRings
open scoped TensorProduct

namespace Stacks.SheafOfModules

section Reindex

universe u v w

variable {C : Type u} [Category.{v} C] {C' : Type u} [Category.{v} C']
  {J : GrothendieckTopology C} (J' : GrothendieckTopology C')
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J'.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
  (O : Sheaf J CommRingCat.{w})
  [hmos : IsMorphismOfSites.{w} e.inverse J J']
  [J.HasSheafCompose (forget RingCat.{w})] [J'.HasSheafCompose (forget RingCat.{w})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})] [J'.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w} C] [LocallySmall.{w} C']

/-- **The lax comparison of the inverse of the reindexing on pure tensors**: it sends `x ⊗ y` to
`x ⊗ y`. -/
theorem tensorCounitComposite_reindex_val_app_unit_tmul
    (P Q : _root_.SheafOfModules.{w} (Tensor.ringSheaf (reindexCommRing J' e O)))
    (V : Cᵒᵖ)
    (x : ((reindexEquivalence.{w, w, u, v, u, v} e (Tensor.ringSheaf O)).inverse.obj P).val.obj V)
    (y : ((reindexEquivalence.{w, w, u, v, u, v} e (Tensor.ringSheaf O)).inverse.obj Q).val.obj V) :
    ((reindexRingedSiteHom J' e O).tensorCounitComposite (pullbackModulesReindexIso J' e O)
      (φ := reindexBackSharp e (Tensor.ringSheaf O))
      (reindexEquivalence.{w, w, u, v, u, v} e (Tensor.ringSheaf O)).toAdjunction P Q).val.app V
        (_root_.PresheafOfModules.Hom.app
            ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
            O).unit.app
          (PresheafOfModules.tensorObj (O := O.obj)
            ((reindexEquivalence.{w, w, u, v, u, v} e (Tensor.ringSheaf O)).inverse.obj P).val
            ((reindexEquivalence.{w, w, u, v, u, v} e (Tensor.ringSheaf O)).inverse.obj Q).val)) V
          (x ⊗ₜ[(O.obj ⋙ forget₂ CommRingCat RingCat).obj V] y)) =
      _root_.PresheafOfModules.Hom.app ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
          (reindexCommRing J' e O)).unit.app
        (PresheafOfModules.tensorObj (O := (reindexCommRing J' e O).obj) P.val Q.val))
        (e.inverse.op.obj V)
        (x ⊗ₜ[((reindexCommRing J' e O).obj ⋙ forget₂ CommRingCat RingCat).obj
          (e.inverse.op.obj V)] y) :=
  (reindexRingedSiteHom J' e O).tensorCounitComposite_val_app_unit_tmul
      (pullbackModulesReindexIso J' e O)
      (φ := reindexBackSharp e (Tensor.ringSheaf O))
      (reindexEquivalence.{w, w, u, v, u, v} e (Tensor.ringSheaf O)).toAdjunction
      (fun F V x => (reindexRingedSiteHom J' e O)
        |>.pullbackModulesToposIsoGeneral_trans_leftAdjointUniq_inv_app_val_app_unit
          (reindexEquivalence.{w, w, u, v, u, v} e (Tensor.ringSheaf O)).toAdjunction F V x)
      P Q V x y

/-- `Stacks.SheafOfModules.tensorCounitComposite_reindex_val_app_unit_tmul` for any morphism `t`
equal to the lax comparison, its source and target spelled through the inverse of the reindexing
equivalence, with the value read through `PresheafOfModules.tensorSheafUnit`. -/
theorem val_app_unit_tmul_of_eq_tensorCounitComposite_reindex
    (P Q : _root_.SheafOfModules.{w} (Tensor.ringSheaf (reindexCommRing J' e O)))
    (t : ((Tensor.sheafTensor O).obj ((reindexEquivalence.{w, w, u, v, u, v} (J' := J') e
        (Tensor.ringSheaf O)).inverse.obj P)).obj
        ((reindexEquivalence.{w, w, u, v, u, v} (J' := J') e (Tensor.ringSheaf O)).inverse.obj Q) ⟶
      (reindexEquivalence.{w, w, u, v, u, v} (J' := J') e (Tensor.ringSheaf O)).inverse.obj
        (((Tensor.sheafTensor (reindexCommRing J' e O)).obj P).obj Q))
    (ht : t = (reindexRingedSiteHom J' e O).tensorCounitComposite (pullbackModulesReindexIso J' e O)
      (φ := reindexBackSharp e (Tensor.ringSheaf O))
      (reindexEquivalence.{w, w, u, v, u, v} e (Tensor.ringSheaf O)).toAdjunction P Q)
    (V : Cᵒᵖ)
    (x : ((reindexEquivalence.{w, w, u, v, u, v} (J' := J') e (Tensor.ringSheaf O)).inverse.obj
      P).val.obj V)
    (y : ((reindexEquivalence.{w, w, u, v, u, v} (J' := J') e (Tensor.ringSheaf O)).inverse.obj
      Q).val.obj V) :
    t.val.app V
        (_root_.PresheafOfModules.Hom.app
            ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
            O).unit.app
          (PresheafOfModules.tensorObj (O := O.obj)
            ((reindexEquivalence.{w, w, u, v, u, v} (J' := J') e (Tensor.ringSheaf O)).inverse.obj
              P).val
            ((reindexEquivalence.{w, w, u, v, u, v} (J' := J') e (Tensor.ringSheaf O)).inverse.obj
              Q).val)) V
          (x ⊗ₜ[(O.obj ⋙ forget₂ CommRingCat RingCat).obj V] y)) =
      (PresheafOfModules.tensorSheafUnit (Osharp := reindexCommRing J' e O) P Q).app
        (e.inverse.op.obj V)
        ((x : P.val.obj (e.inverse.op.obj V)) ⊗ₜ (y : Q.val.obj (e.inverse.op.obj V))) := by
  subst ht
  exact (tensorCounitComposite_reindex_val_app_unit_tmul J' e O P Q V x y).trans
    (Tensor.sheafificationForgetAdjunction_unit_app_app_apply _ _ _ _)

/-- **The lax comparison of the inverse of the reindexing is an isomorphism**: its unit and its
two counits are those of an equivalence, and Stacks 03EL is an isomorphism. -/
theorem isIso_tensorCounitComposite_reindex
    (P Q : _root_.SheafOfModules.{w} (Tensor.ringSheaf (reindexCommRing J' e O))) :
    IsIso ((reindexRingedSiteHom J' e O).tensorCounitComposite (pullbackModulesReindexIso J' e O)
      (φ := reindexBackSharp e (Tensor.ringSheaf O))
      (reindexEquivalence.{w, w, u, v, u, v} e (Tensor.ringSheaf O)).toAdjunction P Q) := by
  have hu : ∀ X, IsIso ((reindexEquivalence.{w, w, u, v, u, v} (J' := J') e
      (Tensor.ringSheaf O)).toAdjunction.unit.app X) := fun X => by
    rw [Equivalence.toAdjunction_unit]
    infer_instance
  have hc : ∀ X, IsIso ((reindexEquivalence.{w, w, u, v, u, v} (J' := J') e
      (Tensor.ringSheaf O)).toAdjunction.counit.app X) := fun X => by
    rw [Equivalence.toAdjunction_counit]
    infer_instance
  unfold AlgebraicGeometry.RingedSite.HomGeneral.tensorCounitComposite
  refine IsIso.comp_isIso' (hu _) (@Functor.map_isIso _ _ _ _ _ _ _ _ ?_)
  refine IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' ?_ ?_)
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ (hc Q)
  · exact @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ (hc P)) _

end Reindex

end Stacks.SheafOfModules

namespace AlgebraicGeometry.Space

universe u

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)

/-- **The inverse of the comparison of Stacks 04M0 preserves quasi-coherence**: for a
quasi-coherent `𝒪`-module `𝓟` on the small étale site of `yoneda.obj U`, the module it is read as
on the small étale site of the scheme underlying `U` is quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleModuleEquivalence_inverse_obj
    (P : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (hP : (Stacks.SheafOfModules.IsQuasicoherentOnSite P)) :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P)) :=
  (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS U
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P)).1
    (Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).counitIso.app P).symm hP)

/-- **The lax comparison of the inverse of the comparison of Stacks 04M0 with tensor products**:
`E⁻¹𝓟 ⊗ E⁻¹𝓠 ⟶ E⁻¹(𝓟 ⊗ 𝓠)` on the small étale site of the scheme underlying `U`, for the
equivalence `E` of `AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence`. It is
`AlgebraicGeometry.RingedSite.HomGeneral.tensorCounitComposite` at the reindexing: the unit of
`E`, Stacks 03EL at the reindexing, and the two counits of `E`. -/
def _root_.Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleInverseTensorHom
    (P Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)) :
    ((Stacks.SheafOfModules.Tensor.sheafTensor
    (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U)).obj
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P)).obj
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q) ⟶
      (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj
        (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
          (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U)
            (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))).obj P).obj Q) :=
  (Stacks.SheafOfModules.reindexRingedSiteHom (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U))
      (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U)
      (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U)).tensorCounitComposite
    (Stacks.SheafOfModules.pullbackModulesReindexIso (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U))
      (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U)
      (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U))
    (φ := Stacks.SheafOfModules.reindexBackSharp (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U)
      (Stacks.AlgebraicGeometry.Space.representedSchemeStructureSheaf B S hS U))
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).toAdjunction P Q

/-- The map exhibiting the tensor product of two `𝒪`-modules on the small étale site of
`yoneda.obj U` as a sheafification, on a pure tensor, is the same whether the structure sheaf is
spelled as the structure sheaf of the algebraic space or as the structure sheaf of the scheme
underlying `U` transported along the comparison of Stacks 04M0: the two are equal by `rfl`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.tensorSheafUnit_reindexCommRing_app_tmul
    (P Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj U))ᵒᵖ) (a : P.val.obj W) (b : Q.val.obj W) :
    (Stacks.PresheafOfModules.tensorSheafUnit (Osharp := Stacks.SheafOfModules.reindexCommRing
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U)) (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U)
      (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U)) P Q).app W (a ⊗ₜ b) =
    (Stacks.PresheafOfModules.tensorSheafUnit (Osharp := (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))) P Q).app W (a ⊗ₜ b) := rfl

/-- The map exhibiting a tensor product on the small étale site of the scheme underlying `U` as
a sheafification, on a pure tensor of sections of two modules read through the inverse of the
comparison of Stacks 04M0, is the same whether that inverse is spelled as
`AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence` or as the reindexing
equivalence it is defined to be. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sheafificationUnit_representedSmallEtaleModuleEquivalence_inverse_tmul
    (P Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (W : (Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U) U.left.property)ᵒᵖ)
    (a : ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P).val.obj W)
    (b : ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q).val.obj W) :
    _root_.PresheafOfModules.Hom.app ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
        (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U)).unit.app
      (Stacks.PresheafOfModules.tensorObj (O := (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U).obj)
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P).val
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q).val)) W
      (a ⊗ₜ[((Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U).obj ⋙
        forget₂ CommRingCat RingCat).obj W] b) =
    _root_.PresheafOfModules.Hom.app ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
        (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U)).unit.app
      (Stacks.PresheafOfModules.tensorObj (O := (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U).obj)
        ((Stacks.SheafOfModules.reindexEquivalence.{u, u, u + 1, u, u + 1, u}
          (J' := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U)
          (Stacks.SheafOfModules.Tensor.ringSheaf
            (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U))).inverse.obj P).val
        ((Stacks.SheafOfModules.reindexEquivalence.{u, u, u + 1, u, u + 1, u}
          (J' := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U)
          (Stacks.SheafOfModules.Tensor.ringSheaf
            (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U))).inverse.obj Q).val)) W
      (a ⊗ₜ[((Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U).obj ⋙
        forget₂ CommRingCat RingCat).obj W] b) := rfl

/-- **The lax comparison of the inverse of the comparison of Stacks 04M0 on pure tensors**: it
sends `a ⊗ b` to `a ⊗ b`, a local section over the étale scheme `W` being a local section over the
corresponding object of the small étale site of `yoneda.obj U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleInverseTensorHom_val_app_unit_tmul
    (P Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (W : (Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U) U.left.property)ᵒᵖ)
    (a : ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P).val.obj W)
    (b : ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q).val.obj W) :
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleInverseTensorHom B S hS U P Q).val.app W
        (_root_.PresheafOfModules.Hom.app
            ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
            (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U)).unit.app
          (Stacks.PresheafOfModules.tensorObj (O := (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U).obj)
            ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P).val
            ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q).val)) W
          (a ⊗ₜ[((Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U).obj ⋙
            forget₂ CommRingCat RingCat).obj W] b)) =
      (Stacks.PresheafOfModules.tensorSheafUnit (Osharp := (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))) P Q).app
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).inverse.op.obj W)
        ((a : P.val.obj ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).inverse.op.obj W)) ⊗ₜ
          (b : Q.val.obj ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).inverse.op.obj W))) := by
  rw [Stacks.AlgebraicGeometry.Space.sheafificationUnit_representedSmallEtaleModuleEquivalence_inverse_tmul]
  exact Stacks.SheafOfModules.val_app_unit_tmul_of_eq_tensorCounitComposite_reindex
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U)) (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U)
    (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U) P Q
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleInverseTensorHom B S hS U P Q) rfl W a b

/-- The value on a section of a composite of four morphisms of sheaves of modules, from the values
of its four factors. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.comp_comp_comp_val_app_eq {C : Type*} {_ : Category C}
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M₀ M₁ M₂ M₃ M₄ : SheafOfModules.{u} R} (f₁ : M₀ ⟶ M₁) (f₂ : M₁ ⟶ M₂) (f₃ : M₂ ⟶ M₃)
    (f₄ : M₃ ⟶ M₄) (V : Cᵒᵖ) {z₀ : M₀.val.obj V} {z₁ : M₁.val.obj V} {z₂ : M₂.val.obj V}
    {z₃ : M₃.val.obj V} {z₄ : M₄.val.obj V} (h₁ : f₁.val.app V z₀ = z₁)
    (h₂ : f₂.val.app V z₁ = z₂) (h₃ : f₃.val.app V z₂ = z₃) (h₄ : f₄.val.app V z₃ = z₄) :
    (f₁ ≫ f₂ ≫ f₃ ≫ f₄).val.app V z₀ = z₄ := by
  subst h₁ h₂ h₃ h₄
  rfl

/-- The value on a pure tensor of the composite of the identifications of the Zariski reading
with the Zariski restriction (`AlgebraicGeometry.Space.selfOpensPushforwardIso`), the inverse of
`AlgebraicGeometry.SmallEtale.restrictModuleTensorIso`, and the Zariski restriction of a morphism
`t` sending `a ⊗ b` to `a ⊗ b` (`ht`), such as the lax comparison
`AlgebraicGeometry.Space.representedSmallEtaleModuleInverseTensorHom`: it sends `x ⊗ y` to
`x ⊗ y`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.zariskiReadingTensor_comp_val_app_unit_tmul
    (P Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (hP' : (Stacks.SheafOfModules.IsQuasicoherentOnSite ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P)))
    (hQ' : (Stacks.SheafOfModules.IsQuasicoherentOnSite ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q)))
    (t : ((Stacks.SheafOfModules.Tensor.sheafTensor
    (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U)).obj
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P)).obj
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q) ⟶
      (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj
      (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))).obj P).obj Q))
    (ht : ∀ (W : (Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U) U.left.property)ᵒᵖ)
        (a : ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P).val.obj W)
        (b : ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q).val.obj W),
      t.val.app W
          (_root_.PresheafOfModules.Hom.app
              ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
              (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U)).unit.app
            (Stacks.PresheafOfModules.tensorObj
              (O := (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U).obj)
              ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P).val
              ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q).val)) W
            (a ⊗ₜ[((Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U).obj ⋙
              forget₂ CommRingCat RingCat).obj W] b)) =
        (Stacks.PresheafOfModules.tensorSheafUnit (Osharp := (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U)
            (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))) P Q).app
          ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).inverse.op.obj W)
          ((a : P.val.obj ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).inverse.op.obj W)) ⊗ₜ
            (b : Q.val.obj ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).inverse.op.obj W))))
    (V : ((Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U))).Cᵒᵖ)
    (x : ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj P).val.obj V)
    (y : ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj Q).val.obj V) :
    (((Functor.uncurry.obj
      (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).toRingedTopos.O)).mapIso
      (Iso.prod (Stacks.AlgebraicGeometry.Space.selfOpensPushforwardIso B S hS U P).symm
        (Stacks.AlgebraicGeometry.Space.selfOpensPushforwardIso B S hS U Q).symm)).hom ≫
      (Stacks.AlgebraicGeometry.SmallEtale.restrictModuleTensorIso (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U) U.left.property
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P)
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q) hP' hQ').inv ≫
      (Stacks.AlgebraicGeometry.SmallEtale.restrictModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U) U.left.property).map t ≫
      (Stacks.AlgebraicGeometry.Space.selfOpensPushforwardIso B S hS U
        (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))).obj P).obj Q)).hom).val.app V
        (_root_.PresheafOfModules.Hom.app
            ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
            (Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).toRingedTopos.O).unit.app
          (Stacks.PresheafOfModules.tensorObj
          (O := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).toRingedTopos.O.obj)
            ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj P).val
            ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj Q).val)) V
          (x ⊗ₜ[((Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).toRingedTopos.O.obj ⋙
          forget₂ CommRingCat RingCat).obj V]
            y)) =
      (Stacks.PresheafOfModules.tensorSheafUnit (Osharp := (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))) P Q).app
        ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor B S hS U).op.obj V)
        ((x : P.val.obj ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor B S hS U).op.obj V)) ⊗ₜ
          (y : Q.val.obj ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor B S hS U).op.obj V))) := by
  apply Stacks.AlgebraicGeometry.Space.comp_comp_comp_val_app_eq
  case h₁ =>
    exact Stacks.SheafOfModules.sheafTensor_uncurry_map_val_app_unit_tmul_forget₂
      (X := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).toRingedTopos)
      (Stacks.AlgebraicGeometry.Space.selfOpensPushforwardIso B S hS U P).inv (Stacks.AlgebraicGeometry.Space.selfOpensPushforwardIso B S hS U Q).inv V x y
  case h₂ =>
    exact Stacks.AlgebraicGeometry.SmallEtale.restrictModuleTensorIso_inv_val_app_unit_tmul
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U) U.left.property
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P)
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q)
      hP' hQ' V ((Stacks.AlgebraicGeometry.Space.selfOpensPushforwardIso B S hS U P).inv.val.app V x)
      ((Stacks.AlgebraicGeometry.Space.selfOpensPushforwardIso B S hS U Q).inv.val.app V y)
  case h₃ => exact ht _ _ _
  case h₄ => rfl

/-- **The comparison of the Zariski reading with tensor products exists**: for quasi-coherent
`𝒪`-modules `𝓟`, `𝓠` on the small étale site of `yoneda.obj U` there is an isomorphism
`𝓟|_T ⊗ 𝓠|_T ⟶ (𝓟 ⊗ 𝓠)|_T` on the Zariski site of the scheme `T` of `U` sending `x ⊗ y` to
`x ⊗ y`. It is the composite computed by
`AlgebraicGeometry.Space.zariskiReadingTensor_comp_val_app_unit_tmul`, whose middle factor is the
Zariski restriction of the lax comparison
`AlgebraicGeometry.Space.representedSmallEtaleModuleInverseTensorHom`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_zariskiReadingTensorHom
    (P Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (hP : (Stacks.SheafOfModules.IsQuasicoherentOnSite P)) (hQ : (Stacks.SheafOfModules.IsQuasicoherentOnSite Q)) :
    ∃ c : ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).toRingedTopos.O).obj
      ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj P)).obj
      ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj Q) ⟶
      (SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj
      (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))).obj P).obj Q), IsIso c ∧
      ∀ (V : ((Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U))).Cᵒᵖ)
        (x : ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj P).val.obj V)
        (y : ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj Q).val.obj V),
        c.val.app V
            (_root_.PresheafOfModules.Hom.app
                ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
                (Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).toRingedTopos.O).unit.app
              (Stacks.PresheafOfModules.tensorObj
              (O := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).toRingedTopos.O.obj)
              ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj P).val
              ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj Q).val)) V
              (x ⊗ₜ[((Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).toRingedTopos.O.obj ⋙
              forget₂ CommRingCat RingCat).obj V] y)) =
          (Stacks.PresheafOfModules.tensorSheafUnit (Osharp := (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))) P Q).app
            ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor B S hS U).op.obj V)
            ((x : P.val.obj ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor B S hS U).op.obj V)) ⊗ₜ
              (y : Q.val.obj ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor B S hS U).op.obj V))) := by
  refine ⟨_, ?_, fun V x y => Stacks.AlgebraicGeometry.Space.zariskiReadingTensor_comp_val_app_unit_tmul B S hS U P Q
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleModuleEquivalence_inverse_obj B S hS U P hP)
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleModuleEquivalence_inverse_obj B S hS U Q hQ)
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleInverseTensorHom B S hS U P Q)
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleInverseTensorHom_val_app_unit_tmul B S hS U P Q) V x y⟩
  have hm : IsIso (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleInverseTensorHom B S hS U P Q) :=
    Stacks.SheafOfModules.isIso_tensorCounitComposite_reindex
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U)) (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U)
      (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U) P Q
  exact IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' (Iso.isIso_inv _)
    (IsIso.comp_isIso' (((Stacks.AlgebraicGeometry.SmallEtale.restrictModule
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U) U.left.property).mapIso
        (@asIso _ _ _ _ (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleInverseTensorHom B S hS U P Q) hm)).isIso_hom)
      (Iso.isIso_hom _)))

/-- **The comparison of the Zariski reading with tensor products**: for quasi-coherent
`𝒪`-modules `𝓟`, `𝓠` on the small étale site of the algebraic space `yoneda.obj U`, the
isomorphism `𝓟|_T ⊗ 𝓠|_T ⟶ (𝓟 ⊗ 𝓠)|_T` on the Zariski site of the scheme `T` of `U` sending
`x ⊗ y` to `x ⊗ y`, where `(-)|_T` is the direct image along
`AlgebraicGeometry.Space.selfOpensFunctor`. It is determined by its values on pure tensors
(`AlgebraicGeometry.Space.zariskiReadingTensorHom_val_app_unit_tmul`), which generate. -/
def _root_.Stacks.AlgebraicGeometry.Space.zariskiReadingTensorHom
    (P Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (hP : (Stacks.SheafOfModules.IsQuasicoherentOnSite P)) (hQ : (Stacks.SheafOfModules.IsQuasicoherentOnSite Q)) :
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    (Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).toRingedTopos.O).obj
    ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj P)).obj
    ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj Q) ⟶
    (SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj
    (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U)
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))).obj P).obj Q) :=
  (Stacks.AlgebraicGeometry.Space.exists_zariskiReadingTensorHom B S hS U P Q hP hQ).choose

/-- The comparison of the Zariski reading with tensor products is an isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_zariskiReadingTensorHom
    (P Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (hP : (Stacks.SheafOfModules.IsQuasicoherentOnSite P)) (hQ : (Stacks.SheafOfModules.IsQuasicoherentOnSite Q)) :
    IsIso (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorHom B S hS U P Q hP hQ) :=
  (Stacks.AlgebraicGeometry.Space.exists_zariskiReadingTensorHom B S hS U P Q hP hQ).choose_spec.1

attribute [local instance] Stacks.AlgebraicGeometry.Space.isIso_zariskiReadingTensorHom

/-- **The comparison of the Zariski reading with tensor products on pure tensors**: it sends
`x ⊗ y` to `x ⊗ y`, a local section over the Zariski open `V` being a local section over the
corresponding étale chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.zariskiReadingTensorHom_val_app_unit_tmul
    (P Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (hP : (Stacks.SheafOfModules.IsQuasicoherentOnSite P)) (hQ : (Stacks.SheafOfModules.IsQuasicoherentOnSite Q))
    (V : ((Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U))).Cᵒᵖ)
    (x : ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj P).val.obj V)
    (y : ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj Q).val.obj V) :
    (Stacks.AlgebraicGeometry.Space.zariskiReadingTensorHom B S hS U P Q hP hQ).val.app V
        (_root_.PresheafOfModules.Hom.app
            ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
            (Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).toRingedTopos.O).unit.app
          (Stacks.PresheafOfModules.tensorObj
          (O := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).toRingedTopos.O.obj)
          ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj P).val
          ((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.selfOpensStructureMap B S hS U)).obj Q).val)) V
          (x ⊗ₜ[((Stacks.AlgebraicGeometry.Scheme.zariskiRingedSite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U)).toRingedTopos.O.obj ⋙
          forget₂ CommRingCat RingCat).obj V] y)) =
      (Stacks.PresheafOfModules.tensorSheafUnit (Osharp := (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))) P Q).app
        ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor B S hS U).op.obj V)
        ((x : P.val.obj ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor B S hS U).op.obj V)) ⊗ₜ
          (y : Q.val.obj ((Stacks.AlgebraicGeometry.Space.selfOpensFunctor B S hS U).op.obj V))) :=
  (Stacks.AlgebraicGeometry.Space.exists_zariskiReadingTensorHom B S hS U P Q hP hQ).choose_spec.2 V x y

end AlgebraicGeometry.Space


end
