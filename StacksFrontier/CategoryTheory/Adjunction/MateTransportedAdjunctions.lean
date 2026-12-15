module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import StacksFrontier.CategoryTheory.Adjunction.ConjugateCompTransfer

/-!
# Conjugates and mates across transported adjunctions

Two facts of adjunction calculus, used to compare base change maps built from different, but
isomorphic, adjunctions.

* The conjugate of the inverse of the comparison `CategoryTheory.Adjunction.leftAdjointUniq` of two
  left adjoints of isomorphic functors is the isomorphism of the right adjoints it was built from
  (the companion of `Stacks.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom`).
* Mates commute with transporting the adjunctions along isomorphisms of their left and right
  adjoints: the mate of a 2-cell across transported adjunctions is the mate across the original
  adjunctions of the transported 2-cell, whiskered by the transporting isomorphisms.

## Main results

* `CategoryTheory.Adjunction.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_inv`.
* `CategoryTheory.Adjunction.mateEquiv_symm_ofNatIsoLeft_ofNatIsoRight`,
  `CategoryTheory.Adjunction.mateEquiv_symm_whisker` and
  `CategoryTheory.Adjunction.isIso_mateEquiv_symm_of_transport`: inverse mates across transported
  adjunctions and side functors.
* `CategoryTheory.Adjunction.isIso_mateEquiv_symm_natTrans_of_isIso`: an inverse mate is
  invertible as soon as the mate across the other pair of adjunctions of the square is.
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory.Adjunction
open scoped _root_.CategoryTheory _root_.CategoryTheory.Adjunction

open _root_.CategoryTheory.Category CategoryTheory.Functor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Conjugate

variable {C : Type u₁} {D : Type u₂} [CategoryTheory.Category.{v₁} C] [CategoryTheory.Category.{v₂} D]
  {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}

/-- The conjugate of the inverse of the comparison of two left adjoints of isomorphic functors is
the isomorphism of the right adjoints. -/
theorem conjugateEquiv_leftAdjointUniq_ofNatIsoRight_inv (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (θ : R₁ ≅ R₂) :
    CategoryTheory.conjugateEquiv adj₁ adj₂ (CategoryTheory.Adjunction.leftAdjointUniq (adj₁.ofNatIsoRight θ) adj₂).inv = θ.hom := by
  have h : CategoryTheory.conjugateEquiv (adj₁.ofNatIsoRight θ) adj₂
      (CategoryTheory.Adjunction.leftAdjointUniq (adj₁.ofNatIsoRight θ) adj₂).inv = 𝟙 _ := by
    simp [CategoryTheory.Adjunction.leftAdjointUniq]
  rw [Stacks.CategoryTheory.conjugateEquiv_ofNatIsoRight_left] at h
  rw [← CategoryTheory.cancel_epi θ.inv, h, CategoryTheory.Iso.inv_hom_id]

end Conjugate

section Mate

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {F : Type u₄}
  [CategoryTheory.Category.{v₁} C] [CategoryTheory.Category.{v₂} D] [CategoryTheory.Category.{v₃} E] [CategoryTheory.Category.{v₄} F]
  {G : C ⥤ E} {H : D ⥤ F} {L₁ L₁' : C ⥤ D} {R₁ R₁' : D ⥤ C} {L₂ L₂' : E ⥤ F} {R₂ R₂' : F ⥤ E}

/-- **Mates across transported adjunctions.**  Transport `L₁ ⊣ R₁` and `L₂ ⊣ R₂` along
isomorphisms `i₁ : L₁ ≅ L₁'`, `j₁ : R₁ ≅ R₁'`, `i₂ : L₂ ≅ L₂'`, `j₂ : R₂ ≅ R₂'`.  The inverse mate
across the transported adjunctions of a 2-cell `β : R₁' ⋙ G ⟶ H ⋙ R₂'` is the inverse mate across
the original adjunctions of the transported 2-cell, whiskered by `i₂` and `i₁`. -/
theorem mateEquiv_symm_ofNatIsoLeft_ofNatIsoRight (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (i₁ : L₁ ≅ L₁') (j₁ : R₁ ≅ R₁') (i₂ : L₂ ≅ L₂') (j₂ : R₂ ≅ R₂')
    (β : R₁' ⋙ G ⟶ H ⋙ R₂') :
    ((CategoryTheory.mateEquiv ((adj₁.ofNatIsoLeft i₁).ofNatIsoRight j₁)
      ((adj₂.ofNatIsoLeft i₂).ofNatIsoRight j₂)).symm (CategoryTheory.TwoSquare.mk _ _ _ _ β)) =
      whiskerLeft G i₂.inv ≫
        ((CategoryTheory.mateEquiv adj₁ adj₂).symm (CategoryTheory.TwoSquare.mk _ _ _ _
          (whiskerRight j₁.hom G ≫ β ≫ whiskerLeft H j₂.inv))) ≫
        whiskerRight i₁.hom H := by
  ext X
  have h₁ : G.map (R₁'.map (i₁.hom.app X)) ≫ β.app (L₁'.obj X) =
      β.app (L₁.obj X) ≫ R₂'.map (H.map (i₁.hom.app X)) := β.naturality (i₁.hom.app X)
  have h₂ : R₂'.map (H.map (i₁.hom.app X)) ≫ j₂.inv.app (H.obj (L₁'.obj X)) =
      j₂.inv.app (H.obj (L₁.obj X)) ≫ R₂.map (H.map (i₁.hom.app X)) :=
    j₂.inv.naturality (H.map (i₁.hom.app X))
  have h₃ : L₂.map (R₂.map (H.map (i₁.hom.app X))) ≫ adj₂.counit.app (H.obj (L₁'.obj X)) =
      adj₂.counit.app (H.obj (L₁.obj X)) ≫ H.map (i₁.hom.app X) :=
    adj₂.counit.naturality (H.map (i₁.hom.app X))
  simp [CategoryTheory.mateEquiv_symm_apply, CategoryTheory.Adjunction.ofNatIsoLeft, CategoryTheory.Adjunction.ofNatIsoRight, -map_comp,
    ← map_comp_assoc]
  have h₂' : L₂.map (R₂'.map (H.map (i₁.hom.app X))) ≫ L₂.map (j₂.inv.app (H.obj (L₁'.obj X))) ≫
      adj₂.counit.app (H.obj (L₁'.obj X)) = L₂.map (j₂.inv.app (H.obj (L₁.obj X))) ≫
        adj₂.counit.app (H.obj (L₁.obj X)) ≫ H.map (i₁.hom.app X) := by
    rw [← map_comp_assoc, h₂, map_comp_assoc, h₃]
  simp only [map_comp, assoc, reassoc_of% h₁, h₂']

/-- **Inverse mates are natural in the side functors**: replacing `G` and `H` by isomorphic
functors changes the inverse mate by whiskering with the isomorphisms. -/
theorem mateEquiv_symm_whisker {G' : C ⥤ E} {H' : D ⥤ F} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (g : G ≅ G') (k : H ≅ H') (β : R₁ ⋙ G ⟶ H ⋙ R₂) :
    ((CategoryTheory.mateEquiv adj₁ adj₂).symm (CategoryTheory.TwoSquare.mk _ _ _ _
      (whiskerLeft R₁ g.inv ≫ β ≫ whiskerRight k.hom R₂))) =
      whiskerRight g.inv L₂ ≫ ((CategoryTheory.mateEquiv adj₁ adj₂).symm (CategoryTheory.TwoSquare.mk _ _ _ _ β)) ≫
        whiskerLeft L₁ k.hom := by
  ext X
  have h₁ : G'.map (adj₁.unit.app X) ≫ g.inv.app (R₁.obj (L₁.obj X)) =
      g.inv.app X ≫ G.map (adj₁.unit.app X) := g.inv.naturality (adj₁.unit.app X)
  have h₂ : L₂.map (R₂.map (k.hom.app (L₁.obj X))) ≫ adj₂.counit.app (H'.obj (L₁.obj X)) =
      adj₂.counit.app (H.obj (L₁.obj X)) ≫ k.hom.app (L₁.obj X) :=
    adj₂.counit.naturality (k.hom.app (L₁.obj X))
  dsimp [CategoryTheory.mateEquiv]
  simp only [map_comp, assoc, map_id, id_comp, comp_id]
  rw [← map_comp_assoc L₂ (G'.map (adj₁.unit.app X)), h₁, map_comp_assoc, h₂]

/-- **Invertibility transfers across transported adjunctions.**  If the inverse mate of `β'`
across `(adj₁.ofNatIsoLeft i₁).ofNatIsoRight j₁` and `(adj₂.ofNatIsoLeft i₂).ofNatIsoRight j₂`
is invertible, and `β` corresponds to `β'` under `j₁`, `j₂` and isomorphisms `g : G ≅ G'`,
`k : H ≅ H'` of the side functors, then the inverse mate of `β` across `adj₁` and `adj₂` is
invertible. -/
theorem isIso_mateEquiv_symm_of_transport {G' : C ⥤ E} {H' : D ⥤ F} (adj₁ : L₁ ⊣ R₁)
    (adj₂ : L₂ ⊣ R₂) (i₁ : L₁ ≅ L₁') (j₁ : R₁ ≅ R₁') (i₂ : L₂ ≅ L₂') (j₂ : R₂ ≅ R₂')
    (g : G ≅ G') (k : H ≅ H') (β : R₁ ⋙ G ⟶ H ⋙ R₂) (β' : R₁' ⋙ G' ⟶ H' ⋙ R₂')
    (hβ : β = whiskerLeft R₁ g.hom ≫ whiskerRight j₁.hom G' ≫ β' ≫ whiskerLeft H' j₂.inv ≫
      whiskerRight k.inv R₂)
    [CategoryTheory.IsIso ((CategoryTheory.mateEquiv ((adj₁.ofNatIsoLeft i₁).ofNatIsoRight j₁)
      ((adj₂.ofNatIsoLeft i₂).ofNatIsoRight j₂)).symm (CategoryTheory.TwoSquare.mk _ _ _ _ β'))] :
    CategoryTheory.IsIso ((CategoryTheory.mateEquiv adj₁ adj₂).symm (CategoryTheory.TwoSquare.mk _ _ _ _ β)) := by
  have e₁ := mateEquiv_symm_ofNatIsoLeft_ofNatIsoRight adj₁ adj₂ i₁ j₁ i₂ j₂ β'
  have e₂ := mateEquiv_symm_whisker adj₁ adj₂ g.symm k.symm
    (whiskerRight j₁.hom G' ≫ β' ≫ whiskerLeft H' j₂.inv)
  have hβ' : whiskerLeft R₁ g.symm.inv ≫ (whiskerRight j₁.hom G' ≫ β' ≫ whiskerLeft H' j₂.inv) ≫
      whiskerRight k.symm.hom R₂ = β := by
    rw [hβ, CategoryTheory.Iso.symm_inv, CategoryTheory.Iso.symm_hom]
    simp only [assoc]
  rw [hβ'] at e₂
  have : CategoryTheory.IsIso ((CategoryTheory.mateEquiv adj₁ adj₂).symm (CategoryTheory.TwoSquare.mk _ _ _ _
      (whiskerRight j₁.hom G' ≫ β' ≫ whiskerLeft H' j₂.inv))) := by
    have hM : ((CategoryTheory.mateEquiv adj₁ adj₂).symm (CategoryTheory.TwoSquare.mk _ _ _ _
        (whiskerRight j₁.hom G' ≫ β' ≫ whiskerLeft H' j₂.inv))) =
        whiskerLeft G' i₂.hom ≫ ((CategoryTheory.mateEquiv ((adj₁.ofNatIsoLeft i₁).ofNatIsoRight j₁)
          ((adj₂.ofNatIsoLeft i₂).ofNatIsoRight j₂)).symm (CategoryTheory.TwoSquare.mk _ _ _ _ β')) ≫
          whiskerRight i₁.inv H' := by
      rw [e₁]
      ext X
      simp only [CategoryTheory.NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, assoc,
        CategoryTheory.Iso.hom_inv_id_app_assoc, ← map_comp, CategoryTheory.Iso.hom_inv_id_app, map_id]
      exact (comp_id _).symm
    rw [hM]
    infer_instance
  rw [e₂]
  infer_instance

end Mate

section Iterated

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {F : Type u₄}
  [CategoryTheory.Category.{v₁} C] [CategoryTheory.Category.{v₂} D] [CategoryTheory.Category.{v₃} E] [CategoryTheory.Category.{v₄} F]
  {Eu : C ⥤ D} {Ru : D ⥤ C} {Eu' : E ⥤ F} {Ru' : F ⥤ E} {Pt' : C ⥤ E} {Ft' : E ⥤ C}
  {Pt : D ⥤ F} {Ft : F ⥤ D}

/-- **An inverse mate is invertible as soon as the mate across the other pair of adjunctions
is.**  For a square of four left adjoints `Eu`, `Eu'`, `Pt`, `Pt'` and a 2-cell
`σ : Ru ⋙ Pt' ⟶ Pt ⋙ Ru'`, the inverse mate `Pt' ⋙ Eu' ⟶ Eu ⋙ Pt` of `σ` across `Eu ⊣ Ru`,
`Eu' ⊣ Ru'` has as conjugate the mate `Ft ⋙ Ru ⟶ Ru' ⋙ Ft'` of `σ` across `Pt ⊣ Ft`,
`Pt' ⊣ Ft'`, so it is invertible if that is. -/
theorem isIso_mateEquiv_symm_natTrans_of_isIso (adjU : Eu ⊣ Ru) (adjU' : Eu' ⊣ Ru')
    (adjT : Pt ⊣ Ft) (adjT' : Pt' ⊣ Ft') (σ : CategoryTheory.TwoSquare Ru Pt Pt' Ru')
    [CategoryTheory.IsIso (CategoryTheory.mateEquiv adjT adjT' σ)] :
    CategoryTheory.IsIso ((CategoryTheory.mateEquiv adjU adjU').symm σ) := by
  have h := CategoryTheory.iterated_mateEquiv_conjugateEquiv adjU adjU' adjT' adjT ((CategoryTheory.mateEquiv adjU adjU').symm σ)
  rw [Equiv.apply_symm_apply] at h
  have : CategoryTheory.IsIso (CategoryTheory.conjugateEquiv (adjU.comp adjT) (adjT'.comp adjU')
      ((CategoryTheory.mateEquiv adjU adjU').symm σ)) := by
    rw [← h]
    infer_instance
  exact CategoryTheory.conjugateEquiv_of_iso (adjU.comp adjT) (adjT'.comp adjU') _

end Iterated

end CategoryTheory.Adjunction
end Stacks
