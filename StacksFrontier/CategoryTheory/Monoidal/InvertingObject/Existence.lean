module

public import StacksFrontier.CategoryTheory.Monoidal.BraidedEquivalenceInverse
public import StacksFrontier.CategoryTheory.Monoidal.InvertingObject
public import StacksFrontier.CategoryTheory.Monoidal.InvertingObject.Pairs

/-!
# Existence of the braided extension

We prove (E) of `StacksFrontier.CategoryTheory.Monoidal.InvertingObject`. With `V` an inverse of
`F(L)`, the first projection `Pairs.pr₁` of the category of pairs of
`StacksFrontier.CategoryTheory.Monoidal.InvertingObject.Pairs` is a braided equivalence onto `ℳ`,
and the extension is its inverse followed by the second projection.

## Main definitions

* `CategoryTheory.InvertingObject.Pairs.pr₁Equiv`: the first projection, as an equivalence.
* `CategoryTheory.InvertingObject.Pairs.ext`: the extension `ℳ ⥤ 𝒞` of `F`.
* `CategoryTheory.InvertingObject.Pairs.extIso`: the monoidal isomorphism `K ⋙ ext ≅ F`.

## Main results

* `CategoryTheory.InvertingObject.existence`: (E).
-/

@[expose] public noncomputable section

namespace Stacks
universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.InvertingObject
open scoped _root_.CategoryTheory

open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.BraidedCategory _root_.CategoryTheory.Functor.LaxMonoidal _root_.CategoryTheory.Functor.OplaxMonoidal _root_.CategoryTheory.Functor.Monoidal
open Expr

variable {𝒜 : Type u₁} [CategoryTheory.Category.{v₁} 𝒜] [CategoryTheory.MonoidalCategory 𝒜] [CategoryTheory.SymmetricCategory 𝒜]
  {ℳ : Type u₂} [CategoryTheory.Category.{v₂} ℳ] [CategoryTheory.MonoidalCategory ℳ] [CategoryTheory.SymmetricCategory ℳ]
  {𝒞 : Type u₃} [CategoryTheory.Category.{v₃} 𝒞] [CategoryTheory.MonoidalCategory 𝒞] [CategoryTheory.SymmetricCategory 𝒞]
  (K : 𝒜 ⥤ ℳ) [K.Braided] (F : 𝒜 ⥤ 𝒞) [F.Braided] {L : 𝒜} {T : ℳ}
  (ℓ : K.obj L ⊗ T ≅ 𝟙_ ℳ) (hL : MonoidalCategory.HasInverse (F.obj L))

namespace Pairs

/-- The atoms, as objects of `Pairs`. -/
abbrev ι : 𝒜 ⥤ Pairs K F ℓ hL := Graph.ι _ _ _ _

/-- `ι` followed by the first projection is `K`. -/
def ιPr₁ : ι K F ℓ hL ⋙ pr₁ K F ℓ hL ≅ K :=
  CategoryTheory.NatIso.ofComponents (fun A => CategoryTheory.Iso.refl (K.obj A))
    (fun _ => (CategoryTheory.Category.comp_id _).trans (CategoryTheory.Category.id_comp _).symm)

/-- `ι` followed by the second projection is `F`. -/
def ιPr₂ : ι K F ℓ hL ⋙ pr₂ K F ℓ hL ≅ F :=
  CategoryTheory.NatIso.ofComponents (fun A => CategoryTheory.Iso.refl (F.obj A))
    (fun _ => (CategoryTheory.Category.comp_id _).trans (CategoryTheory.Category.id_comp _).symm)

/-- The isomorphism `ιPr₁` is monoidal. -/
instance : CategoryTheory.NatTrans.IsMonoidal (ιPr₁ K F ℓ hL).hom where
  unit := by
    change ((𝟙 _ ≫ (𝟙 _ : _ ⟶ _)) ≫ (ε (K.prod' F)).1) ≫ 𝟙 _ = ε K
    rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp, CategoryTheory.Functor.prod'_ε_fst]
  tensor A B := by
    change ((𝟙 _ ≫ (𝟙 _ : _ ⟶ _)) ≫ (μ (K.prod' F) A B).1) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ K A B
    rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp, id_tensorHom_id, CategoryTheory.Category.id_comp,
      CategoryTheory.Functor.prod'_μ_fst]

/-- The isomorphism `ιPr₂` is monoidal. -/
instance : CategoryTheory.NatTrans.IsMonoidal (ιPr₂ K F ℓ hL).hom where
  unit := by
    change ((𝟙 _ ≫ (𝟙 _ : _ ⟶ _)) ≫ (ε (K.prod' F)).2) ≫ 𝟙 _ = ε F
    rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp, CategoryTheory.Functor.prod'_ε_snd]
  tensor A B := by
    change ((𝟙 _ ≫ (𝟙 _ : _ ⟶ _)) ≫ (μ (K.prod' F) A B).2) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F A B
    rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp, id_tensorHom_id, CategoryTheory.Category.id_comp,
      CategoryTheory.Functor.prod'_μ_snd]

variable [K.Full] [K.Faithful]
  (hess : ∀ M : ℳ, ∃ (A : 𝒜) (n : ℕ), Nonempty (M ≅ K.obj A ⊗ MonoidalCategory.tensorPow T n))

include hess in
/-- The first projection `pr₁` is an equivalence of categories. -/
theorem pr₁_isEquivalence : (pr₁ K F ℓ hL).IsEquivalence where
  essSurj := pr₁_essSurj K F ℓ hL hess

/-- The first projection, as an equivalence. -/
def pr₁Equiv : Pairs K F ℓ hL ≌ ℳ :=
  @CategoryTheory.Functor.asEquivalence _ _ _ _ (pr₁ K F ℓ hL) (pr₁_isEquivalence K F ℓ hL hess)

/-- The functor of `pr₁Equiv` is braided. -/
instance : (pr₁Equiv K F ℓ hL hess).functor.Braided := inferInstanceAs (pr₁ K F ℓ hL).Braided

attribute [local instance] CategoryTheory.Equivalence.inverseMonoidal Equivalence.inverseBraided

/-- **The extension of `F` along `K`**: the inverse of the first projection, followed by the
second projection. -/
abbrev ext : ℳ ⥤ 𝒞 := (pr₁Equiv K F ℓ hL hess).inverse ⋙ pr₂ K F ℓ hL

/-- `ι` followed by the equivalence is `K`. -/
def ιPr₁' : ι K F ℓ hL ⋙ (pr₁Equiv K F ℓ hL hess).functor ≅ K := ιPr₁ K F ℓ hL

/-- The isomorphism `ιPr₁'` is monoidal. -/
instance : CategoryTheory.NatTrans.IsMonoidal (ιPr₁' K F ℓ hL hess).hom :=
  inferInstanceAs (CategoryTheory.NatTrans.IsMonoidal (ιPr₁ K F ℓ hL).hom)

/-- The isomorphism `K ⋙ ext ≅ F`. -/
def extIso : K ⋙ ext K F ℓ hL hess ≅ F :=
  CategoryTheory.Functor.isoWhiskerRight (ιPr₁' K F ℓ hL hess).symm _ ≪≫ CategoryTheory.Functor.associator _ _ _ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft _ ((CategoryTheory.Functor.associator _ _ _).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight (pr₁Equiv K F ℓ hL hess).unitIso.symm _ ≪≫ CategoryTheory.Functor.leftUnitor _) ≪≫
    ιPr₂ K F ℓ hL

/-- The isomorphism `extIso` is monoidal. -/
instance : CategoryTheory.NatTrans.IsMonoidal (extIso K F ℓ hL hess).hom := by
  have i₁ : CategoryTheory.NatTrans.IsMonoidal (CategoryTheory.Functor.whiskerRight (ιPr₁' K F ℓ hL hess).inv
      (ext K F ℓ hL hess) ≫ (CategoryTheory.Functor.associator _ _ _).hom) := inferInstance
  have i₂ : CategoryTheory.NatTrans.IsMonoidal ((CategoryTheory.Functor.associator (pr₁Equiv K F ℓ hL hess).functor
      (pr₁Equiv K F ℓ hL hess).inverse (pr₂ K F ℓ hL)).inv ≫
        CategoryTheory.Functor.whiskerRight (pr₁Equiv K F ℓ hL hess).unitIso.inv (pr₂ K F ℓ hL) ≫
          (pr₂ K F ℓ hL).leftUnitor.hom) := inferInstance
  have i₃ : CategoryTheory.NatTrans.IsMonoidal (CategoryTheory.Functor.whiskerLeft (ι K F ℓ hL)
      ((CategoryTheory.Functor.associator (pr₁Equiv K F ℓ hL hess).functor
      (pr₁Equiv K F ℓ hL hess).inverse (pr₂ K F ℓ hL)).inv ≫
        CategoryTheory.Functor.whiskerRight (pr₁Equiv K F ℓ hL hess).unitIso.inv (pr₂ K F ℓ hL) ≫
          (pr₂ K F ℓ hL).leftUnitor.hom) ≫ (ιPr₂ K F ℓ hL).hom) := inferInstance
  have h : (extIso K F ℓ hL hess).hom =
      CategoryTheory.Functor.whiskerRight (ιPr₁' K F ℓ hL hess).inv _ ≫ (CategoryTheory.Functor.associator _ _ _).hom ≫
        CategoryTheory.Functor.whiskerLeft _ ((CategoryTheory.Functor.associator _ _ _).inv ≫
          CategoryTheory.Functor.whiskerRight (pr₁Equiv K F ℓ hL hess).unitIso.inv _ ≫
            (CategoryTheory.Functor.leftUnitor _).hom) ≫ (ιPr₂ K F ℓ hL).hom := rfl
  rw [h, ← CategoryTheory.Category.assoc]
  infer_instance

end Pairs

section

attribute [local instance] CategoryTheory.Equivalence.inverseMonoidal Equivalence.inverseBraided

variable (𝒞 : Type u₃) [CategoryTheory.Category.{v₃} 𝒞] [CategoryTheory.MonoidalCategory 𝒞] [CategoryTheory.SymmetricCategory 𝒞]
  (K : 𝒜 ⥤ ℳ) [K.Braided] [K.Full] [K.Faithful] (L : 𝒜) (T : ℳ)

/-- **(E)**: the existence statement `CategoryTheory.InvertingObject.Existence` holds. -/
theorem existence : Existence 𝒞 K L T := by
  intro ℓ _ hess F _ hF
  obtain ⟨hL⟩ := hF
  exact ⟨Pairs.ext K F ℓ hL hess, inferInstance, Pairs.extIso K F ℓ hL hess, inferInstance⟩

end

end CategoryTheory.InvertingObject
end Stacks
