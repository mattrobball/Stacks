module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# The change of universe of `Ext` respects composition

Mathlib's `CategoryTheory.Abelian.Ext.chgUniv` identifies `Ext.{w} X Y n` with `Ext.{w'} X Y n`.
This identification commutes with composition and sends `Ext.mk₀ f` to `Ext.mk₀ f`.

## Main results

* `CategoryTheory.Abelian.Ext.chgUniv_comp`: the identification commutes with composition.
* `CategoryTheory.Abelian.Ext.chgUniv_mk₀`: it sends `Ext.mk₀ f` to `Ext.mk₀ f`.
* `CategoryTheory.Abelian.Ext.chgUniv_add` and `CategoryTheory.Abelian.Ext.chgUnivAddEquiv`: the
  identification is additive.
* `CategoryTheory.Abelian.Ext.chgUniv_mapExactFunctor`: it commutes with the action of an exact
  functor.
-/

namespace Stacks
@[expose] public section

universe w w' w₁ w₂ v u v₂ u₂

namespace CategoryTheory.Abelian.Ext
open scoped _root_.CategoryTheory _root_.CategoryTheory.Abelian _root_.CategoryTheory.Abelian.Ext

variable {C : Type u} [CategoryTheory.Category.{v} C] [CategoryTheory.Abelian C] [CategoryTheory.HasExt.{w} C] [CategoryTheory.HasExt.{w'} C] {X Y Z : C}

/-- **The change of universe of `Ext` commutes with composition.** -/
lemma chgUniv_comp {a b c : ℕ} (α : CategoryTheory.Abelian.Ext.{w} X Y a) (β : CategoryTheory.Abelian.Ext.{w} Y Z b) (h : a + b = c) :
    CategoryTheory.Abelian.Ext.chgUniv.{w'} (α.comp β h) = (CategoryTheory.Abelian.Ext.chgUniv.{w'} α).comp (CategoryTheory.Abelian.Ext.chgUniv.{w'} β) h := by
  let := HasDerivedCategory.standard C
  ext
  rw [CategoryTheory.Abelian.Ext.comp_hom]
  change CategoryTheory.Abelian.Ext.homEquiv (CategoryTheory.Abelian.Ext.chgUniv.{w'} (α.comp β h)) =
    (CategoryTheory.Abelian.Ext.homEquiv (CategoryTheory.Abelian.Ext.chgUniv.{w'} α)).comp (CategoryTheory.Abelian.Ext.homEquiv (CategoryTheory.Abelian.Ext.chgUniv.{w'} β)) _
  rw [CategoryTheory.Abelian.Ext.homEquiv_chgUniv, CategoryTheory.Abelian.Ext.homEquiv_chgUniv, CategoryTheory.Abelian.Ext.homEquiv_chgUniv]
  exact CategoryTheory.Abelian.Ext.comp_hom α β h

/-- **The change of universe of `Ext` sends `Ext.mk₀ f` to `Ext.mk₀ f`.** -/
lemma chgUniv_mk₀ (f : X ⟶ Y) : CategoryTheory.Abelian.Ext.chgUniv.{w'} (CategoryTheory.Abelian.Ext.mk₀.{w} f) = CategoryTheory.Abelian.Ext.mk₀.{w'} f := by
  let := HasDerivedCategory.standard C
  ext
  change CategoryTheory.Abelian.Ext.homEquiv (CategoryTheory.Abelian.Ext.chgUniv.{w'} (CategoryTheory.Abelian.Ext.mk₀.{w} f)) = CategoryTheory.Abelian.Ext.homEquiv (CategoryTheory.Abelian.Ext.mk₀.{w'} f)
  rw [CategoryTheory.Abelian.Ext.homEquiv_chgUniv]
  change (CategoryTheory.Abelian.Ext.mk₀.{w} f).hom = (CategoryTheory.Abelian.Ext.mk₀.{w'} f).hom
  rw [CategoryTheory.Abelian.Ext.mk₀_hom, CategoryTheory.Abelian.Ext.mk₀_hom]

/-- **The change of universe of `Ext` is additive.** -/
lemma chgUniv_add {n : ℕ} (α β : CategoryTheory.Abelian.Ext.{w} X Y n) :
    CategoryTheory.Abelian.Ext.chgUniv.{w'} (α + β) = CategoryTheory.Abelian.Ext.chgUniv.{w'} α + CategoryTheory.Abelian.Ext.chgUniv.{w'} β := by
  let := HasDerivedCategory.standard C
  ext
  rw [CategoryTheory.Abelian.Ext.add_hom]
  change CategoryTheory.Abelian.Ext.homEquiv (CategoryTheory.Abelian.Ext.chgUniv.{w'} (α + β)) =
    CategoryTheory.Abelian.Ext.homEquiv (CategoryTheory.Abelian.Ext.chgUniv.{w'} α) + CategoryTheory.Abelian.Ext.homEquiv (CategoryTheory.Abelian.Ext.chgUniv.{w'} β)
  rw [CategoryTheory.Abelian.Ext.homEquiv_chgUniv, CategoryTheory.Abelian.Ext.homEquiv_chgUniv, CategoryTheory.Abelian.Ext.homEquiv_chgUniv]
  exact CategoryTheory.Abelian.Ext.add_hom α β

/-- The change of universe of `Ext`, as an additive equivalence. -/
noncomputable def chgUnivAddEquiv {n : ℕ} : CategoryTheory.Abelian.Ext.{w} X Y n ≃+ CategoryTheory.Abelian.Ext.{w'} X Y n :=
  { CategoryTheory.Abelian.Ext.chgUniv.{w'} with map_add' := chgUniv_add }

/-- **The change of universe of `Ext` commutes with the action of an exact functor.** -/
lemma chgUniv_mapExactFunctor {D : Type u₂} [CategoryTheory.Category.{v₂} D] [CategoryTheory.Abelian D] (F : C ⥤ D)
    [F.Additive] [CategoryTheory.Limits.PreservesFiniteLimits F] [CategoryTheory.Limits.PreservesFiniteColimits F]
    [CategoryTheory.HasExt.{w₁} D] [CategoryTheory.HasExt.{w₂} D] {n : ℕ} (e : CategoryTheory.Abelian.Ext.{w} X Y n) :
    CategoryTheory.Abelian.Ext.chgUniv.{w₂} (CategoryTheory.Abelian.Ext.mapExactFunctor.{w, w₁} F e) =
      (CategoryTheory.Abelian.Ext.mapExactFunctor.{w', w₂} F (CategoryTheory.Abelian.Ext.chgUniv.{w'} e)) := by
  let := HasDerivedCategory.standard C
  let := HasDerivedCategory.standard D
  ext
  change CategoryTheory.Abelian.Ext.homEquiv (CategoryTheory.Abelian.Ext.chgUniv.{w₂} (CategoryTheory.Abelian.Ext.mapExactFunctor.{w, w₁} F e)) =
    CategoryTheory.Abelian.Ext.homEquiv (CategoryTheory.Abelian.Ext.mapExactFunctor.{w', w₂} F (CategoryTheory.Abelian.Ext.chgUniv.{w'} e))
  rw [CategoryTheory.Abelian.Ext.homEquiv_chgUniv]
  change (CategoryTheory.Abelian.Ext.mapExactFunctor.{w, w₁} F e).hom =
    (CategoryTheory.Abelian.Ext.mapExactFunctor.{w', w₂} F (CategoryTheory.Abelian.Ext.chgUniv.{w'} e)).hom
  rw [CategoryTheory.Abelian.Ext.mapExactFunctor_hom, CategoryTheory.Abelian.Ext.mapExactFunctor_hom]
  congr 3
  change CategoryTheory.Abelian.Ext.homEquiv e = CategoryTheory.Abelian.Ext.homEquiv (CategoryTheory.Abelian.Ext.chgUniv.{w'} e)
  rw [CategoryTheory.Abelian.Ext.homEquiv_chgUniv]

end CategoryTheory.Abelian.Ext

end
end Stacks
