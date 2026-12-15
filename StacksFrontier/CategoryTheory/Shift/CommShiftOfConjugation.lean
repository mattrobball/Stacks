module

public import StacksFrontier.CategoryTheory.Shift.DetectingCommShift

/-!
# Shift-compatibility of a transformation conjugate to an ambient one

* `CategoryTheory.NatTrans.commShift_of_conj_app` and
  `CategoryTheory.NatTrans.commShift_of_conj_lift`: a transformation between functors into a
  subcategory is shift-compatible when, after the inclusion, its components are those of a
  shift-compatible ambient transformation conjugated by shift-compatible comparison isomorphisms.
  Their instance arguments are named, so that they can be supplied explicitly when the ambient
  functors are spelled in two ways.

Both reduce, through `CategoryTheory.NatTrans.commShift_of_whiskerRight`, to the criteria of
`StacksFrontier.CategoryTheory.Shift.DetectingCommShift`.
-/

namespace Stacks
@[expose] public section

universe v u v' u' v'' u''

namespace CategoryTheory.NatTrans
open scoped _root_.CategoryTheory _root_.CategoryTheory.NatTrans

/-- **A transformation which, after a faithful functor commuting with the shift, is a
shift-compatible transformation conjugated by shift-compatible isomorphisms, is
shift-compatible.** This is the form in which a transformation between functors into a full
subcategory is compared with one between functors into the ambient category. -/
theorem commShift_of_conj_app {C : Type u} [CategoryTheory.Category.{v} C] {H : Type u'} [CategoryTheory.Category.{v'} H]
    {E : Type u''} [CategoryTheory.Category.{v''} E] {M : Type*} [AddMonoid M]
    [CategoryTheory.HasShift C M] [CategoryTheory.HasShift H M] [CategoryTheory.HasShift E M] (ι : H ⥤ E) [ι.Faithful] [ι.CommShift M]
    {F G : C ⥤ H} [hF : F.CommShift M] [hG : G.CommShift M] {F' G' : C ⥤ E}
    [hF' : F'.CommShift M] [hG' : G'.CommShift M] (eF : F ⋙ ι ≅ F') (eG : G ⋙ ι ≅ G')
    [heF : CategoryTheory.NatTrans.CommShift eF.hom M] [heG : CategoryTheory.NatTrans.CommShift eG.hom M] (θ : F' ⟶ G')
    [hθ : CategoryTheory.NatTrans.CommShift θ M] (τ : F ⟶ G)
    (h : ∀ K, ι.map (τ.app K) = eF.hom.app K ≫ θ.app K ≫ eG.inv.app K) :
    CategoryTheory.NatTrans.CommShift τ M := by
  refine commShift_of_whiskerRight τ ι ?_
  refine commShift_of_eq_conj eF eG θ ?_
  ext K
  simp [h K]

/-- **The square form of `CategoryTheory.NatTrans.commShift_of_conj_app`**: a transformation
`τ : T₁ ⋙ P ⟶ P ⋙ T₂` between functors into a subcategory, which after the inclusion `ι₂` is a
shift-compatible `β : T₁' ⋙ L ⟶ L ⋙ T₂'` between ambient functors conjugated by the
shift-compatible comparisons of `P`, `T₁`, `T₂` with `L`, `T₁'`, `T₂'`, is shift-compatible. -/
theorem commShift_of_conj_lift {C₁ C₂ D₁ D₂ : Type*}
    [CategoryTheory.Category C₁] [CategoryTheory.Category C₂] [CategoryTheory.Category D₁] [CategoryTheory.Category D₂] {M : Type*} [AddMonoid M]
    [CategoryTheory.HasShift C₁ M] [CategoryTheory.HasShift C₂ M] [CategoryTheory.HasShift D₁ M] [CategoryTheory.HasShift D₂ M]
    {ι₁ : C₁ ⥤ D₁} {ι₂ : C₂ ⥤ D₂} [ι₂.Faithful] {T₁ : C₁ ⥤ C₁} {P : C₁ ⥤ C₂} {T₂ : C₂ ⥤ C₂}
    {T₁' : D₁ ⥤ D₁} {L : D₁ ⥤ D₂} {T₂' : D₂ ⥤ D₂}
    [hι₁ : ι₁.CommShift M] [hι₂ : ι₂.CommShift M] [hT₁ : T₁.CommShift M] [hP : P.CommShift M]
    [hT₂ : T₂.CommShift M] [hT₁' : T₁'.CommShift M] [hL : L.CommShift M] [hT₂' : T₂'.CommShift M]
    (eP : P ⋙ ι₂ ≅ ι₁ ⋙ L) (e₁ : T₁ ⋙ ι₁ ≅ ι₁ ⋙ T₁') (e₂ : T₂ ⋙ ι₂ ≅ ι₂ ⋙ T₂')
    [heP : CategoryTheory.NatTrans.CommShift eP.hom M] [he₁ : CategoryTheory.NatTrans.CommShift e₁.hom M]
    [he₂ : CategoryTheory.NatTrans.CommShift e₂.hom M]
    (β : T₁' ⋙ L ⟶ L ⋙ T₂') [hβ : CategoryTheory.NatTrans.CommShift β M] (τ : T₁ ⋙ P ⟶ P ⋙ T₂)
    (h : ∀ K, ι₂.map (τ.app K) = eP.hom.app (T₁.obj K) ≫ L.map (e₁.hom.app K) ≫
      β.app (ι₁.obj K) ≫ T₂'.map (eP.inv.app K) ≫ e₂.inv.app (P.obj K)) :
    CategoryTheory.NatTrans.CommShift τ M := by
  refine commShift_of_whiskerRight _ ι₂ ?_
  have e : CategoryTheory.Functor.whiskerRight τ ι₂ =
      (CategoryTheory.Functor.associator _ _ _).hom ≫ CategoryTheory.Functor.whiskerLeft T₁ eP.hom ≫
        (CategoryTheory.Functor.associator _ _ _).inv ≫ CategoryTheory.Functor.whiskerRight e₁.hom L ≫
          (CategoryTheory.Functor.associator _ _ _).hom ≫ CategoryTheory.Functor.whiskerLeft ι₁ β ≫
            (CategoryTheory.Functor.associator _ _ _).inv ≫ CategoryTheory.Functor.whiskerRight eP.inv T₂' ≫
              (CategoryTheory.Functor.associator _ _ _).hom ≫ CategoryTheory.Functor.whiskerLeft P e₂.inv ≫
                (CategoryTheory.Functor.associator _ _ _).inv := by
    ext K
    simp [h K]
  rw [e]
  infer_instance

end CategoryTheory.NatTrans

end
end Stacks
