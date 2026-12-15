module

public import StacksFrontier.CategoryTheory.Sites.PullbackSheafCompose

/-!
# Supplement to `StacksFrontier/CategoryTheory/Sites/PullbackSheafCompose`

Declarations used by the pro-étale comparison of Stacks 09B1 and 09A6, kept in their own module
so that `StacksFrontier.CategoryTheory.Sites.PullbackSheafCompose` is unchanged.
-/

namespace Stacks
@[expose] public section
open CategoryTheory.Limits

namespace CategoryTheory.Functor
open scoped _root_.CategoryTheory _root_.CategoryTheory.Functor
universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄
variable {C : Type u₁} {D : Type u₂} [CategoryTheory.Category.{v₁} C] [CategoryTheory.Category.{v₂} D] (F : C ⥤ D)
  (A : Type u₃) [CategoryTheory.Category.{v₃} A] (J : CategoryTheory.GrothendieckTopology C) (K : CategoryTheory.GrothendieckTopology D)
  [F.IsContinuous J K] [CategoryTheory.HasWeakSheafify K A] [∀ P : Cᵒᵖ ⥤ A, F.op.HasLeftKanExtension P]

section
variable {B : Type u₄} [CategoryTheory.Category.{v₄} B] (G : A ⥤ B)
  [CategoryTheory.HasWeakSheafify K B] [∀ P : Cᵒᵖ ⥤ B, F.op.HasLeftKanExtension P]
  [J.HasSheafCompose G] [K.HasSheafCompose G]
variable (S : CategoryTheory.Sheaf J A)
variable [∀ P : Cᵒᵖ ⥤ A, CategoryTheory.Functor.HasPointwiseLeftKanExtension F.op P]
  [∀ Y : Dᵒᵖ, PreservesColimitsOfShape (CategoryTheory.CostructuredArrow F.op Y) G]
variable [K.PreservesSheafification G]

omit [∀ P : Cᵒᵖ ⥤ A, CategoryTheory.Functor.HasPointwiseLeftKanExtension F.op P]
  [∀ Y : Dᵒᵖ, PreservesColimitsOfShape (CategoryTheory.CostructuredArrow F.op Y) G]
  [K.PreservesSheafification G] in
/-- The counit of the pullback/pushforward adjunction for the coefficient category `B`, at
`G ∘ T`, is the comparison isomorphism followed by `G` applied to the counit for `A` at `T`. -/
lemma sheafAdjunctionContinuous_counit_app_sheafCompose (T : CategoryTheory.Sheaf K A) :
    (F.sheafAdjunctionContinuous B J K).counit.app ((CategoryTheory.sheafCompose K G).obj T) =
      (sheafPullbackSheafComposeHom F A J K G ((F.sheafPushforwardContinuous A J K).obj T)) ≫
        (CategoryTheory.sheafCompose K G).map ((F.sheafAdjunctionContinuous A J K).counit.app T) := by
  have h := (sheafPullbackSheafComposeHom_comp_sheafCompose_map F A J K G
    ((F.sheafPushforwardContinuous A J K).obj T) T (𝟙 _))
  simp only [CategoryTheory.Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp] at h
  rw [h]
  simp only [sheafComposeSheafPushforwardIso, CategoryTheory.Iso.refl_inv, CategoryTheory.NatTrans.id_app]
  exact (CategoryTheory.Category.id_comp _).symm.trans (by rw [← CategoryTheory.Functor.map_id]; rfl)

/-- The counit of the pullback/pushforward adjunction is invertible at `T` if and only if it is
invertible at `G ∘ T` for the coefficient category `B`, provided changing coefficients along `G`
reflects isomorphisms of sheaves. -/
lemma isIso_sheafAdjunctionContinuous_counit_app_iff_sheafCompose
    [(CategoryTheory.sheafCompose K G).ReflectsIsomorphisms] (T : CategoryTheory.Sheaf K A) :
    CategoryTheory.IsIso ((F.sheafAdjunctionContinuous A J K).counit.app T) ↔
      CategoryTheory.IsIso ((F.sheafAdjunctionContinuous B J K).counit.app ((CategoryTheory.sheafCompose K G).obj T)) := by
  have hκ : CategoryTheory.IsIso ((sheafPullbackSheafComposeHom F A J K G
      ((F.sheafPushforwardContinuous A J K).obj T))) :=
    (isIso_sheafPullbackSheafComposeHom F A J K G _)
  rw [(Functor.sheafAdjunctionContinuous_counit_app_sheafCompose F A J K G T)]
  refine ⟨fun _ => @CategoryTheory.IsIso.comp_isIso _ _ _ _ _ _ _ hκ inferInstance, fun h => ?_⟩
  have : CategoryTheory.IsIso ((CategoryTheory.sheafCompose K G).map ((F.sheafAdjunctionContinuous A J K).counit.app T)) :=
    @CategoryTheory.IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hκ h
  exact CategoryTheory.isIso_of_reflects_iso _ (CategoryTheory.sheafCompose K G)

/-- The unit of the pullback/pushforward adjunction is invertible at a sheaf `S` as soon as it is
invertible at `G ∘ S` for the coefficient category `B`, provided changing coefficients along `G`
reflects isomorphisms of sheaves: changing coefficients carries the one unit to the other, up to
the comparison isomorphism. -/
lemma isIso_sheafAdjunctionContinuous_unit_app_of_sheafCompose
    [(CategoryTheory.sheafCompose J G).ReflectsIsomorphisms]
    (h : CategoryTheory.IsIso ((F.sheafAdjunctionContinuous B J K).unit.app ((CategoryTheory.sheafCompose J G).obj S))) :
    CategoryTheory.IsIso ((F.sheafAdjunctionContinuous A J K).unit.app S) := by
  have : CategoryTheory.IsIso ((CategoryTheory.sheafCompose J G).map ((F.sheafAdjunctionContinuous A J K).unit.app S) ≫
      ((sheafComposeSheafPushforwardIso F A J K G)).inv.app ((F.sheafPullback A J K).obj S)) := by
    rw [← (unit_comp_pushforward_map_sheafPullbackSheafComposeHom F A J K G S)]
    infer_instance
  have : CategoryTheory.IsIso ((CategoryTheory.sheafCompose J G).map ((F.sheafAdjunctionContinuous A J K).unit.app S)) :=
    CategoryTheory.IsIso.of_isIso_comp_right _
      (((sheafComposeSheafPushforwardIso F A J K G)).inv.app ((F.sheafPullback A J K).obj S))
  exact CategoryTheory.isIso_of_reflects_iso _ (CategoryTheory.sheafCompose J G)

end
end CategoryTheory.Functor
end
end Stacks
