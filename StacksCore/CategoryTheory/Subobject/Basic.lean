module

public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Subobject.Basic
import StacksCore.Tactic.StacksAttribute

/-! ## Subobjects. -/

@[expose] public section

namespace Stacks
namespace CategoryTheory.Subobject
open scoped _root_.CategoryTheory _root_.CategoryTheory.Subobject

open _root_.CategoryTheory.Limits

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- If two monomorphisms into `B` define the same subobject, then any morphism relating
them is an isomorphism. This is the contrapositive of `Subobject.mk_lt_mk_iff_of_comm`. -/
lemma isIso_of_mk_eq_mk {B A₁ A₂ : C} {i₁ : A₁ ⟶ B} {i₂ : A₂ ⟶ B} [CategoryTheory.Mono i₁] [CategoryTheory.Mono i₂]
    (f : A₁ ⟶ A₂) (fac : f ≫ i₂ = i₁) (h : CategoryTheory.Subobject.mk i₁ = CategoryTheory.Subobject.mk i₂) : CategoryTheory.IsIso f :=
  not_not.mp ((CategoryTheory.Subobject.mk_lt_mk_iff_of_comm f fac).not.mp (by rw [h]; exact lt_irrefl _))

/-- An equivalence of categories induces an order isomorphism of subobject lattices. -/
noncomputable def orderIsoCongr (e : C ≌ D) (X : C) :
    CategoryTheory.Subobject X ≃o CategoryTheory.Subobject (e.functor.obj X) :=
  (CategoryTheory.Subobject.lowerEquivalence (CategoryTheory.MonoOver.congr X e)).toOrderIso

/-- Pushing `A`, viewed as a subobject of `B`, forward along `B ↪ X` recovers `A`. -/
lemma map_arrow_mk_ofLE {X : C} {A B : CategoryTheory.Subobject X} (h : A ≤ B) :
    (CategoryTheory.Subobject.map B.arrow).obj (CategoryTheory.Subobject.mk (CategoryTheory.Subobject.ofLE A B h)) = A := by
  rw [CategoryTheory.Subobject.map_mk]
  exact (CategoryTheory.Subobject.mk_eq_mk_of_comm _ A.arrow (CategoryTheory.Iso.refl _) (by simp)).trans (CategoryTheory.Subobject.mk_arrow A)

/-- The adjunction `exists f ⊣ pullback f` between subobject lattices, in `≤` form:
`f(X') ⊆ Y'` if and only if `X' ⊆ f⁻¹(Y')`. -/
lemma exists_le_iff_le_pullback [HasImages C] [HasPullbacks C] {X Y : C} (f : X ⟶ Y)
    (X' : CategoryTheory.Subobject X) (Y' : CategoryTheory.Subobject Y) :
    (CategoryTheory.Subobject.«exists» f).obj X' ≤ Y' ↔ X' ≤ (CategoryTheory.Subobject.pullback f).obj Y' :=
  (CategoryTheory.Subobject.existsPullbackAdj f).gc.le_iff_le

end CategoryTheory.Subobject
end Stacks
