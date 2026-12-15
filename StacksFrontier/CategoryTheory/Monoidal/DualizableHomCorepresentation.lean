module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Morphisms out of a dualizable object into an inverse image

Let `F : C ⥤ D` be a functor between monoidal categories with a right adjoint `G`, and with
`F (𝟙_ C) ≅ 𝟙_ D`. Let `E` be an object of `D` with a right dual `E'`, let `Q` be an object of
`C` with a right dual `Q'`, and let `H : M ⥤ C` be a functor such that

`G (F (H m) ⊗ E') ≅ Q ⊗ H m`

naturally in `m` (a projection formula, read along `H`). Then morphisms out of `E` into the
inverse image of `H m` are morphisms out of `Q'` into `H m`:

`Hom_D(E, F (H m)) ≃ Hom_C(Q', H m)`,

naturally in `m`. The bijection is the composite of the duality of `E`
(`CategoryTheory.tensorRightHomEquiv`), the adjunction at the unit, the projection formula and
the duality of `Q` (`CategoryTheory.tensorLeftHomEquiv`).

This is the formal core of the identification, for a perfect complex `E` on a scheme `X` proper
and flat over `Spec R`, of `Hom(E, O_X ⊗_R M)` with `Hom(Q', M)` for a perfect complex `Q'` of
`R`-modules, which is how the source proves [Stacks, Tag 0D2Q].

## Main definitions

* `CategoryTheory.MonoidalCategory.dualHomEquiv`: the bijection
  `Hom_D(E, F (H m)) ≃ Hom_C(Q', H m)`.

## Main results

* `CategoryTheory.MonoidalCategory.dualHomEquiv_naturality`: it is natural in `m`.

## References

* [Stacks Project, Tag 0D2Q](https://stacks.math.columbia.edu/tag/0D2Q)
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory.MonoidalCategory
open scoped _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} {D : Type u₂} {M : Type u₃} [CategoryTheory.Category.{v₁} C] [CategoryTheory.Category.{v₂} D]
  [CategoryTheory.Category.{v₃} M] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (eF : F.obj (𝟙_ C) ≅ 𝟙_ D) (H : M ⥤ C)
  (E E' : D) [CategoryTheory.ExactPairing E E'] (Q Q' : C) [CategoryTheory.ExactPairing Q Q']
  (p : H ⋙ F ⋙ CategoryTheory.MonoidalCategory.tensorRight E' ⋙ G ≅ H ⋙ CategoryTheory.MonoidalCategory.tensorLeft Q)

/-- `(tensorLeftHomEquiv X Y Y' Z).symm` is natural in `Z`. -/
lemma tensorLeftHomEquiv_symm_comp_whiskerLeft {X Y Y' Z Z' : C} [CategoryTheory.ExactPairing Y Y']
    (f : X ⟶ Y ⊗ Z) (g : Z ⟶ Z') :
    (CategoryTheory.tensorLeftHomEquiv X Y Y' Z').symm (f ≫ Y ◁ g) =
      (CategoryTheory.tensorLeftHomEquiv X Y Y' Z).symm f ≫ g := by
  rw [Equiv.symm_apply_eq, CategoryTheory.tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply]

/-- **Morphisms out of a dualizable object into an inverse image.** For `E` with right dual
`E'`, `Q` with right dual `Q'`, and a projection formula `G (F (H m) ⊗ E') ≅ Q ⊗ H m` natural
in `m`, the bijection `Hom_D(E, F (H m)) ≃ Hom_C(Q', H m)`. -/
def dualHomEquiv (m : M) : (E ⟶ F.obj (H.obj m)) ≃ (Q' ⟶ H.obj m) :=
  ((λ_ E).homCongr (CategoryTheory.Iso.refl _)).symm.trans <|
    (CategoryTheory.tensorRightHomEquiv (𝟙_ D) E E' _).trans <|
    (eF.homCongr (CategoryTheory.Iso.refl _)).symm.trans <|
    (adj.homEquiv _ _).trans <|
    ((CategoryTheory.Iso.refl _).homCongr (p.app m)).trans <|
    (CategoryTheory.tensorLeftHomEquiv (𝟙_ C) Q Q' (H.obj m)).symm.trans <|
    (ρ_ Q').homCongr (CategoryTheory.Iso.refl _)

/-- `dualHomEquiv` is natural in `m`. -/
lemma dualHomEquiv_naturality {m m' : M} (g : m ⟶ m') (φ : E ⟶ F.obj (H.obj m)) :
    dualHomEquiv adj eF H E E' Q Q' p m' (φ ≫ F.map (H.map g)) =
      dualHomEquiv adj eF H E E' Q Q' p m φ ≫ H.map g := by
  have hp : G.map (F.map (H.map g) ▷ E') ≫ p.hom.app m' = p.hom.app m ≫ Q ◁ H.map g :=
    p.hom.naturality g
  simp only [dualHomEquiv, Equiv.trans_apply, CategoryTheory.Iso.homCongr_symm, CategoryTheory.Iso.homCongr_apply,
    CategoryTheory.Iso.refl_hom, CategoryTheory.Iso.refl_inv, CategoryTheory.Iso.symm_hom, CategoryTheory.Iso.symm_inv, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp,
    CategoryTheory.Iso.app_hom, CategoryTheory.Category.assoc]
  rw [← CategoryTheory.Category.assoc (λ_ E).hom φ, CategoryTheory.tensorRightHomEquiv_naturality, ← CategoryTheory.Category.assoc eF.hom,
    adj.homEquiv_naturality_right, CategoryTheory.Category.assoc, hp, ← CategoryTheory.Category.assoc _ (p.hom.app m),
    tensorLeftHomEquiv_symm_comp_whiskerLeft]

end CategoryTheory.MonoidalCategory
end Stacks
