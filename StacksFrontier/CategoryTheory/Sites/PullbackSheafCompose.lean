module

public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import StacksFrontier.CategoryTheory.Functor.KanExtension.Postcomposition

/-!
# Pullback of sheaves and change of coefficient category

Let `F : C ⥤ D` be a continuous functor between sites and let `G : A ⥤ B` be a functor between
coefficient categories along which sheaves may be composed. Pushforward of sheaves is
postcomposition on underlying presheaves, so it commutes with `G` on the nose; the adjoint
transpose of that identity is a canonical comparison `F^*(G ∘ S) ⟶ G ∘ F^*(S)` between the two
ways of pulling back a sheaf and changing coefficients. It is an isomorphism as soon as `G`
preserves the colimits computing the presheaf-level left Kan extension along `F.op` and
preserves sheafification, because both sides are then sheafifications of the same presheaf.

## Main definitions

* `CategoryTheory.Functor.sheafPullbackPresheafUnit` is the universal map from the presheaf-level
  left Kan extension of a sheaf along `F.op` to the underlying presheaf of its sheaf pullback.
* `CategoryTheory.Functor.sheafPullbackHomEquivPresheaf` is the bijection it induces on
  morphisms, which expresses the sheaf pullback as a sheafification of the presheaf pullback.
* `CategoryTheory.Functor.sheafPullbackSheafComposeHom` is the comparison
  `F^*(G ∘ S) ⟶ G ∘ F^*(S)`, and
  `CategoryTheory.Functor.sheafPullbackSheafComposeIso` is it as an isomorphism.

## Main results

* `CategoryTheory.Functor.W_sheafPullbackPresheafUnit`: the universal map above is a local
  isomorphism.
* `CategoryTheory.Functor.unit_comp_pushforward_map_sheafPullbackSheafComposeHom` characterises
  the comparison by its adjoint transpose, namely `G` applied to the unit of the
  pullback/pushforward adjunction.
* `CategoryTheory.Functor.sheafPullbackPresheafUnit_comp_sheafPullbackSheafComposeHom`
  identifies the comparison, on underlying presheaves, with the comparison
  `CategoryTheory.Functor.lanCompRightIso` for left Kan extensions.
* `CategoryTheory.Functor.isIso_sheafPullbackSheafComposeHom`: the comparison is an isomorphism.

## Implementation notes

Everything is phrased for `CategoryTheory.Functor.sheafPullback`, which is a *chosen* left
adjoint of the pushforward rather than an explicit construction, so no step unfolds it; the only
inputs used about it are the adjunction `sheafAdjunctionContinuous` and the identity
`sheafPushforwardContinuous ⋙ sheafToPresheaf = sheafToPresheaf ⋙ (- ∘ F.op)`.

## References

* [Stacks Project, Tag 00WX](https://stacks.math.columbia.edu/tag/00WX)
-/

@[expose] public section

namespace Stacks
open CategoryTheory.Limits

namespace CategoryTheory.Functor
open scoped _root_.CategoryTheory _root_.CategoryTheory.Functor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} {D : Type u₂} [CategoryTheory.Category.{v₁} C] [CategoryTheory.Category.{v₂} D] (F : C ⥤ D)
  (A : Type u₃) [CategoryTheory.Category.{v₃} A] (J : CategoryTheory.GrothendieckTopology C) (K : CategoryTheory.GrothendieckTopology D)
  [F.IsContinuous J K] [CategoryTheory.HasWeakSheafify K A] [∀ P : Cᵒᵖ ⥤ A, F.op.HasLeftKanExtension P]

/-- The universal map from the presheaf-level left Kan extension of a sheaf `S` along `F.op` to
the underlying presheaf of the sheaf pullback of `S`: the adjoint transpose of the unit of the
pullback/pushforward adjunction on sheaves. -/
noncomputable def sheafPullbackPresheafUnit (S : CategoryTheory.Sheaf J A) :
    F.op.lan.obj S.obj ⟶ ((F.sheafPullback A J K).obj S).obj :=
  ((F.op.lanAdjunction A).homEquiv _ _).symm
    ((CategoryTheory.sheafToPresheaf J A).map ((F.sheafAdjunctionContinuous A J K).unit.app S))

/-- The sheaf pullback of `S` is a sheafification of the presheaf-level left Kan extension of `S`
along `F.op`: morphisms from it to a sheaf `T` are morphisms of presheaves from that left Kan
extension to `T`. -/
noncomputable def sheafPullbackHomEquivPresheaf (S : CategoryTheory.Sheaf J A) (T : CategoryTheory.Sheaf K A) :
    ((F.sheafPullback A J K).obj S ⟶ T) ≃ (F.op.lan.obj S.obj ⟶ T.obj) :=
  ((F.sheafAdjunctionContinuous A J K).homEquiv S T).trans
    (CategoryTheory.Sheaf.homEquiv.trans ((F.op.lanAdjunction A).homEquiv S.obj T.obj).symm)

/-- The bijection `sheafPullbackHomEquivPresheaf` is composition with
`sheafPullbackPresheafUnit`. -/
lemma sheafPullbackHomEquivPresheaf_apply (S : CategoryTheory.Sheaf J A) (T : CategoryTheory.Sheaf K A)
    (g : (F.sheafPullback A J K).obj S ⟶ T) :
    (Functor.sheafPullbackHomEquivPresheaf F A J K S T g) =
      (Functor.sheafPullbackPresheafUnit F A J K S) ≫ (CategoryTheory.sheafToPresheaf K A).map g :=
  (F.op.lanAdjunction A).homEquiv_naturality_right_symm
    ((CategoryTheory.sheafToPresheaf J A).map ((F.sheafAdjunctionContinuous A J K).unit.app S))
    ((CategoryTheory.sheafToPresheaf K A).map g)

/-- The adjoint transpose of `sheafPullbackHomEquivPresheaf g` is the underlying morphism of
presheaves of the adjoint transpose of `g` for the pullback/pushforward adjunction on sheaves. -/
lemma lanAdjunction_homEquiv_sheafPullbackHomEquivPresheaf (S : CategoryTheory.Sheaf J A) (T : CategoryTheory.Sheaf K A)
    (g : (F.sheafPullback A J K).obj S ⟶ T) :
    (F.op.lanAdjunction A).homEquiv _ _ ((Functor.sheafPullbackHomEquivPresheaf F A J K S T g)) =
      (CategoryTheory.sheafToPresheaf J A).map ((F.sheafAdjunctionContinuous A J K).homEquiv S T g) :=
  Equiv.apply_symm_apply _ _

section

variable (S : CategoryTheory.Sheaf J A)

/-- The unit of an adjunction followed by the right adjoint of a transpose is the original map. -/
private lemma unit_app_comp_map_homEquiv_symm {E E' : Type*} [CategoryTheory.Category E] [CategoryTheory.Category E']
    {L : E ⥤ E'} {R : E' ⥤ E} (adj : L ⊣ R) {X : E} {Y : E'} (f : X ⟶ R.obj Y) :
    adj.unit.app X ≫ R.map ((adj.homEquiv X Y).symm f) = f :=
  (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- The morphism from the sheafification of the presheaf-level left Kan extension of `S` to the
sheaf pullback of `S` induced by `sheafPullbackPresheafUnit`. -/
noncomputable def sheafPullbackSheafifyComparison :
    (CategoryTheory.presheafToSheaf K A).obj (F.op.lan.obj S.obj) ⟶ (F.sheafPullback A J K).obj S :=
  ((CategoryTheory.sheafificationAdjunction K A).homEquiv _ _).symm ((Functor.sheafPullbackPresheafUnit F A J K S))

/-- The unit of sheafification followed by `sheafPullbackSheafifyComparison` is
`sheafPullbackPresheafUnit`. -/
lemma unit_comp_sheafPullbackSheafifyComparison :
    (CategoryTheory.sheafificationAdjunction K A).unit.app (F.op.lan.obj S.obj) ≫
        (CategoryTheory.sheafToPresheaf K A).map ((Functor.sheafPullbackSheafifyComparison F A J K S)) =
      (Functor.sheafPullbackPresheafUnit F A J K S) :=
  unit_app_comp_map_homEquiv_symm (CategoryTheory.sheafificationAdjunction K A) _

/-- The inverse of `sheafPullbackSheafifyComparison`, obtained from the universal property of the
sheaf pullback applied to the unit of sheafification. -/
noncomputable def sheafPullbackSheafifyComparisonInv :
    (F.sheafPullback A J K).obj S ⟶ (CategoryTheory.presheafToSheaf K A).obj (F.op.lan.obj S.obj) :=
  ((Functor.sheafPullbackHomEquivPresheaf F A J K S _)).symm
    ((CategoryTheory.sheafificationAdjunction K A).unit.app (F.op.lan.obj S.obj))

/-- `sheafPullbackPresheafUnit` followed by `sheafPullbackSheafifyComparisonInv` is the unit of
sheafification. -/
lemma sheafPullbackPresheafUnit_comp_inv :
    (Functor.sheafPullbackPresheafUnit F A J K S) ≫
        (CategoryTheory.sheafToPresheaf K A).map ((Functor.sheafPullbackSheafifyComparisonInv F A J K S)) =
      (CategoryTheory.sheafificationAdjunction K A).unit.app (F.op.lan.obj S.obj) := by
  rw [← (Functor.sheafPullbackHomEquivPresheaf_apply F A J K), sheafPullbackSheafifyComparisonInv,
    Equiv.apply_symm_apply]

/-- The comparison `sheafPullbackSheafifyComparison` is an isomorphism, with inverse
`sheafPullbackSheafifyComparisonInv`. -/
instance : CategoryTheory.IsIso ((Functor.sheafPullbackSheafifyComparison F A J K S)) := by
  refine ⟨(Functor.sheafPullbackSheafifyComparisonInv F A J K S), ?_, ?_⟩
  · apply ((CategoryTheory.sheafificationAdjunction K A).homEquiv _ _).injective
    rw [CategoryTheory.Adjunction.homEquiv_unit, CategoryTheory.Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Category.assoc, unit_comp_sheafPullbackSheafifyComparison,
      sheafPullbackPresheafUnit_comp_inv]
    simp
  · apply ((Functor.sheafPullbackHomEquivPresheaf F A J K S _)).injective
    rw [sheafPullbackHomEquivPresheaf_apply, sheafPullbackHomEquivPresheaf_apply,
      CategoryTheory.Functor.map_comp, ← CategoryTheory.Category.assoc, sheafPullbackPresheafUnit_comp_inv,
      unit_comp_sheafPullbackSheafifyComparison]
    simp

/-- The universal map to the underlying presheaf of a sheaf pullback is a local isomorphism. -/
lemma W_sheafPullbackPresheafUnit : K.W ((Functor.sheafPullbackPresheafUnit F A J K S)) := by
  rw [← unit_comp_sheafPullbackSheafifyComparison, K.W_iff, CategoryTheory.Functor.map_comp]
  have h : CategoryTheory.IsIso ((CategoryTheory.presheafToSheaf K A).map
      ((CategoryTheory.sheafificationAdjunction K A).unit.app (F.op.lan.obj S.obj))) := by
    rw [← K.W_iff]
    exact K.W_adj_unit_app (CategoryTheory.sheafificationAdjunction K A) _
  infer_instance

/-- A local isomorphism from the presheaf-level left Kan extension of `S` to a sheaf `T` exhibits
`T` as a sheaf pullback of `S`. -/
lemma isIso_of_W_sheafPullbackHomEquivPresheaf_symm (T : CategoryTheory.Sheaf K A)
    (w : F.op.lan.obj S.obj ⟶ T.obj) (hw : K.W w) :
    CategoryTheory.IsIso (((Functor.sheafPullbackHomEquivPresheaf F A J K S T)).symm w) := by
  have hcomp : (Functor.sheafPullbackPresheafUnit F A J K S) ≫ (CategoryTheory.sheafToPresheaf K A).map
      (((Functor.sheafPullbackHomEquivPresheaf F A J K S T)).symm w) = w := by
    rw [← (Functor.sheafPullbackHomEquivPresheaf_apply F A J K), Equiv.apply_symm_apply]
  rw [← K.W_sheafToPresheaf_map_iff_isIso]
  have h₁ := (Functor.W_sheafPullbackPresheafUnit F A J K S)
  rw [K.W_iff] at h₁ hw ⊢
  rw [← hcomp, CategoryTheory.Functor.map_comp] at hw
  exact CategoryTheory.IsIso.of_isIso_comp_left
    ((CategoryTheory.presheafToSheaf K A).map ((Functor.sheafPullbackPresheafUnit F A J K S)))
    ((CategoryTheory.presheafToSheaf K A).map ((CategoryTheory.sheafToPresheaf K A).map
      (((Functor.sheafPullbackHomEquivPresheaf F A J K S T)).symm w)))

end

section

variable {B : Type u₄} [CategoryTheory.Category.{v₄} B] (G : A ⥤ B)
  [CategoryTheory.HasWeakSheafify K B] [∀ P : Cᵒᵖ ⥤ B, F.op.HasLeftKanExtension P]
  [J.HasSheafCompose G] [K.HasSheafCompose G]

/-- Pushforward of sheaves along a continuous functor is postcomposition of underlying
presheaves, so it commutes with a change of coefficient category on the nose. -/
noncomputable def sheafComposeSheafPushforwardIso :
    CategoryTheory.sheafCompose K G ⋙ F.sheafPushforwardContinuous B J K ≅
      F.sheafPushforwardContinuous A J K ⋙ CategoryTheory.sheafCompose J G :=
  CategoryTheory.Iso.refl _

variable (S : CategoryTheory.Sheaf J A)

/-- The canonical comparison `F^*(G ∘ S) ⟶ G ∘ F^*(S)` between pulling back a sheaf along a
continuous functor and changing its coefficient category along `G`: the adjoint transpose of `G`
applied to the unit of the pullback/pushforward adjunction. -/
noncomputable def sheafPullbackSheafComposeHom :
    (F.sheafPullback B J K).obj ((CategoryTheory.sheafCompose J G).obj S) ⟶
      (CategoryTheory.sheafCompose K G).obj ((F.sheafPullback A J K).obj S) :=
  ((F.sheafAdjunctionContinuous B J K).homEquiv _ _).symm
    ((CategoryTheory.sheafCompose J G).map ((F.sheafAdjunctionContinuous A J K).unit.app S) ≫
      ((Functor.sheafComposeSheafPushforwardIso F A J K G)).inv.app ((F.sheafPullback A J K).obj S))

/-- The comparison `sheafPullbackSheafComposeHom` is the unique morphism whose adjoint transpose
is `G` applied to the unit of the pullback/pushforward adjunction. -/
lemma unit_comp_pushforward_map_sheafPullbackSheafComposeHom :
    (F.sheafAdjunctionContinuous B J K).unit.app ((CategoryTheory.sheafCompose J G).obj S) ≫
        (F.sheafPushforwardContinuous B J K).map
          ((Functor.sheafPullbackSheafComposeHom F A J K G S)) =
      (CategoryTheory.sheafCompose J G).map ((F.sheafAdjunctionContinuous A J K).unit.app S) ≫
        ((Functor.sheafComposeSheafPushforwardIso F A J K G)).inv.app ((F.sheafPullback A J K).obj S) :=
  unit_app_comp_map_homEquiv_symm (F.sheafAdjunctionContinuous B J K) _

/-- Composing the comparison with a change of coefficients of an adjoint transpose: the
comparison carries the `A`-valued adjoint transpose of `ψ` to the `B`-valued one. -/
lemma sheafPullbackSheafComposeHom_comp_sheafCompose_map (T : CategoryTheory.Sheaf K A)
    (ψ : S ⟶ (F.sheafPushforwardContinuous A J K).obj T) :
    (Functor.sheafPullbackSheafComposeHom F A J K G S) ≫ (CategoryTheory.sheafCompose K G).map
        (((F.sheafAdjunctionContinuous A J K).homEquiv S T).symm ψ) =
      ((F.sheafAdjunctionContinuous B J K).homEquiv _ _).symm
        ((CategoryTheory.sheafCompose J G).map ψ ≫
          ((Functor.sheafComposeSheafPushforwardIso F A J K G)).inv.app T) := by
  rw [sheafPullbackSheafComposeHom, ← CategoryTheory.Adjunction.homEquiv_naturality_right_symm]
  congr 1
  have hnat := ((Functor.sheafComposeSheafPushforwardIso F A J K G)).inv.naturality
    (((F.sheafAdjunctionContinuous A J K).homEquiv S T).symm ψ)
  dsimp at hnat
  rw [CategoryTheory.Category.assoc, ← hnat, ← CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp,
    unit_app_comp_map_homEquiv_symm]

variable [∀ P : Cᵒᵖ ⥤ A, CategoryTheory.Functor.HasPointwiseLeftKanExtension F.op P]
  [∀ Y : Dᵒᵖ, PreservesColimitsOfShape (CategoryTheory.CostructuredArrow F.op Y) G]

/-- Transporting a morphism out of a presheaf-level left Kan extension along `lanCompRightIso`
multiplies its adjoint transpose by `G`. -/
lemma lanAdjunction_homEquiv_lanCompRightIso_comp_whiskerRight
    {P : Cᵒᵖ ⥤ A} {Q : Dᵒᵖ ⥤ A} (β : F.op.lan.obj P ⟶ Q) :
    (F.op.lanAdjunction B).homEquiv _ _
        ((lanCompRightIso F.op P G).hom ≫ CategoryTheory.Functor.whiskerRight β G) =
      CategoryTheory.Functor.whiskerRight ((F.op.lanAdjunction A).homEquiv P Q β) G ≫
        (CategoryTheory.Functor.associator F.op Q G).hom := by
  ext X
  have hL := lanUnit_app_app_lanCompRightIso_hom_app F.op P G X
  simp only [CategoryTheory.Adjunction.homEquiv_unit, CategoryTheory.Functor.lanAdjunction_unit]
  dsimp at hL ⊢
  rw [← CategoryTheory.Category.assoc, hL, ← G.map_comp]
  simp

/-- On underlying presheaves the comparison `sheafPullbackSheafComposeHom` is the comparison
`lanCompRightIso` for left Kan extensions followed by `G` applied to the universal map of the
sheaf pullback. -/
lemma sheafPullbackPresheafUnit_comp_sheafPullbackSheafComposeHom :
    (Functor.sheafPullbackPresheafUnit F B J K ((CategoryTheory.sheafCompose J G).obj S)) ≫
        (CategoryTheory.sheafToPresheaf K B).map ((Functor.sheafPullbackSheafComposeHom F A J K G S)) =
      (lanCompRightIso F.op S.obj G).hom ≫
        CategoryTheory.Functor.whiskerRight ((Functor.sheafPullbackPresheafUnit F A J K S)) G := by
  refine ((Functor.sheafPullbackHomEquivPresheaf_apply F B J K _ _ _)).symm.trans ?_
  have step : CategoryTheory.Sheaf.homEquiv ((CategoryTheory.sheafCompose J G).map
        ((F.sheafAdjunctionContinuous A J K).unit.app S) ≫
      ((Functor.sheafComposeSheafPushforwardIso F A J K G)).inv.app ((F.sheafPullback A J K).obj S)) =
      (F.op.lanAdjunction B).homEquiv _ _ ((lanCompRightIso F.op S.obj G).hom ≫
        CategoryTheory.Functor.whiskerRight ((Functor.sheafPullbackPresheafUnit F A J K S)) G) :=
    ((congrArg (fun α : S.obj ⟶ F.op ⋙ ((F.sheafPullback A J K).obj S).obj =>
          CategoryTheory.Functor.whiskerRight α G ≫
            (CategoryTheory.Functor.associator F.op ((F.sheafPullback A J K).obj S).obj G).hom)
        (Equiv.apply_symm_apply
          ((F.op.lanAdjunction A).homEquiv S.obj ((F.sheafPullback A J K).obj S).obj)
          ((CategoryTheory.sheafToPresheaf J A).map ((F.sheafAdjunctionContinuous A J K).unit.app S)))).symm.trans
      ((lanAdjunction_homEquiv_lanCompRightIso_comp_whiskerRight F A G
        ((Functor.sheafPullbackPresheafUnit F A J K S)))).symm)
  exact (congrArg _ (congrArg CategoryTheory.Sheaf.homEquiv
      (Equiv.apply_symm_apply ((F.sheafAdjunctionContinuous B J K).homEquiv
          ((CategoryTheory.sheafCompose J G).obj S) ((CategoryTheory.sheafCompose K G).obj ((F.sheafPullback A J K).obj S)))
        ((CategoryTheory.sheafCompose J G).map ((F.sheafAdjunctionContinuous A J K).unit.app S) ≫
          ((Functor.sheafComposeSheafPushforwardIso F A J K G)).inv.app
            ((F.sheafPullback A J K).obj S))))).trans
    ((congrArg _ step).trans (Equiv.symm_apply_apply _ _))

variable [K.PreservesSheafification G]

/-- If `G` preserves sheafification and the colimits computing the presheaf-level left Kan
extension along `F.op`, then the comparison `sheafPullbackSheafComposeHom` is an isomorphism. -/
instance isIso_sheafPullbackSheafComposeHom :
    CategoryTheory.IsIso ((Functor.sheafPullbackSheafComposeHom F A J K G S)) := by
  have key := (Functor.sheafPullbackPresheafUnit_comp_sheafPullbackSheafComposeHom F A J K G S)
  have hw : K.W ((lanCompRightIso F.op S.obj G).hom ≫
      CategoryTheory.Functor.whiskerRight ((Functor.sheafPullbackPresheafUnit F A J K S)) G) := by
    have h₂ : K.W (CategoryTheory.Functor.whiskerRight ((Functor.sheafPullbackPresheafUnit F A J K S)) G) :=
      K.W_of_preservesSheafification G _ ((Functor.W_sheafPullbackPresheafUnit F A J K S))
    rw [K.W_iff] at h₂ ⊢
    rw [CategoryTheory.Functor.map_comp]
    infer_instance
  have hres := (Functor.isIso_of_W_sheafPullbackHomEquivPresheaf_symm F B J K ((CategoryTheory.sheafCompose J G).obj S)
    ((CategoryTheory.sheafCompose K G).obj ((F.sheafPullback A J K).obj S))
    ((lanCompRightIso F.op S.obj G).hom ≫
      CategoryTheory.Functor.whiskerRight ((Functor.sheafPullbackPresheafUnit F A J K S)) G) hw)
  have heq : ((Functor.sheafPullbackHomEquivPresheaf F B J K ((CategoryTheory.sheafCompose J G).obj S)
      ((CategoryTheory.sheafCompose K G).obj ((F.sheafPullback A J K).obj S)))).symm
      ((lanCompRightIso F.op S.obj G).hom ≫
        CategoryTheory.Functor.whiskerRight ((Functor.sheafPullbackPresheafUnit F A J K S)) G) =
      (Functor.sheafPullbackSheafComposeHom F A J K G S) :=
    ((Functor.sheafPullbackHomEquivPresheaf F B J K _ _)).injective
      ((Equiv.apply_symm_apply _ _).trans
        (((Functor.sheafPullbackHomEquivPresheaf_apply F B J K _ _ _)).trans key).symm)
  exact heq ▸ hres

/-- Pulling back a sheaf along a continuous functor commutes with changing the coefficient
category along a functor which preserves sheafification and the colimits computing the
presheaf-level left Kan extension. -/
noncomputable def sheafPullbackSheafComposeIso :
    (F.sheafPullback B J K).obj ((CategoryTheory.sheafCompose J G).obj S) ≅
      (CategoryTheory.sheafCompose K G).obj ((F.sheafPullback A J K).obj S) :=
  CategoryTheory.asIso ((Functor.sheafPullbackSheafComposeHom F A J K G S))

end

end CategoryTheory.Functor
end Stacks
