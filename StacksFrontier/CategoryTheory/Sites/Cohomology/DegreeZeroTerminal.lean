module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Degree-zero cohomology at two terminal objects

`H⁰(F) ≅ F(T)` (`CategoryTheory.Sheaf.H.equiv₀`) depends on the choice of a terminal object `T`
of the site. For two terminal objects `T₁`, `T₂` the two identifications differ by restriction
along the unique morphism `T₂ ⟶ T₁`.

## Main results

* `CategoryTheory.Sheaf.H.equiv₀_eq_map_of_isTerminal`
* `CategoryTheory.Sheaf.H.equiv₀_mk₀`
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory
open scoped _root_.CategoryTheory

open _root_.CategoryTheory.Limits Opposite

universe w w' v u

variable {C : Type u} [CategoryTheory.Category.{v} C] {J : CategoryTheory.GrothendieckTopology C}
  [CategoryTheory.HasSheafify J AddCommGrpCat.{w}] [CategoryTheory.HasExt.{w'} (CategoryTheory.Sheaf J AddCommGrpCat.{w})]

omit [CategoryTheory.HasExt.{w'} (CategoryTheory.Sheaf J AddCommGrpCat.{w})] in
/-- The unit of `constantSheaf ⊣ Γ(T, -)` at two terminal objects differ by restriction along
the unique morphism `T₂ ⟶ T₁`. -/
theorem constantSheafAdj_unit_app_comp_map {T₁ T₂ : C} (h₁ : IsTerminal T₁) (h₂ : IsTerminal T₂)
    (A : AddCommGrpCat.{w}) :
    (CategoryTheory.constantSheafAdj J AddCommGrpCat.{w} h₁).unit.app A ≫
        ((CategoryTheory.constantSheaf J AddCommGrpCat.{w}).obj A).obj.map (h₁.from T₂).op =
      (CategoryTheory.constantSheafAdj J AddCommGrpCat.{w} h₂).unit.app A := by
  have h := (CategoryTheory.toSheafify J ((CategoryTheory.Functor.const Cᵒᵖ).obj A)).naturality (h₁.from T₂).op
  simp only [CategoryTheory.constantSheafAdj, CategoryTheory.Adjunction.comp_unit_app, CategoryTheory.constantPresheafAdj_unit_app,
    CategoryTheory.sheafificationAdjunction_unit_app, CategoryTheory.Functor.const_obj_map, CategoryTheory.Category.id_comp] at h ⊢
  exact h.symm

/-- `H⁰(F) ≅ F(T)` on the class of a morphism `ℤ ⟶ F`: the transpose of the morphism, evaluated
at `1`. -/
theorem Sheaf.H.equiv₀_mk₀ {T : C} (hT : IsTerminal T) {F : CategoryTheory.Sheaf J AddCommGrpCat.{w}}
    (f : (CategoryTheory.constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ F) :
    CategoryTheory.Sheaf.H.equiv₀ F hT (CategoryTheory.Abelian.Ext.mk₀ f) = AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((CategoryTheory.constantSheafAdj J AddCommGrpCat.{w} hT).homEquiv _ F f) := by
  change AddCommGrpCat.uliftZMultiplesAddEquiv _ ((CategoryTheory.constantSheafAdj J AddCommGrpCat.{w} hT).homEquiv
    _ F (CategoryTheory.Abelian.Ext.addEquiv₀ (CategoryTheory.Abelian.Ext.addEquiv₀.symm f))) = _
  rw [AddEquiv.apply_symm_apply]

/-- **`H⁰(F) ≅ F(T)` at two terminal objects**: the identification at `T₂` is the one at `T₁`
followed by restriction along the unique morphism `T₂ ⟶ T₁`. -/
theorem Sheaf.H.equiv₀_eq_map_of_isTerminal {T₁ T₂ : C} (h₁ : IsTerminal T₁)
    (h₂ : IsTerminal T₂) (F : CategoryTheory.Sheaf J AddCommGrpCat.{w}) (x : CategoryTheory.Sheaf.H F 0) :
    CategoryTheory.Sheaf.H.equiv₀ F h₂ x = F.obj.map (h₁.from T₂).op (CategoryTheory.Sheaf.H.equiv₀ F h₁ x) := by
  set f := CategoryTheory.Abelian.Ext.addEquiv₀ x
  have key : (CategoryTheory.constantSheafAdj J AddCommGrpCat.{w} h₂).homEquiv _ F f =
      (CategoryTheory.constantSheafAdj J AddCommGrpCat.{w} h₁).homEquiv _ F f ≫ F.obj.map (h₁.from T₂).op := by
    rw [CategoryTheory.Adjunction.homEquiv_unit, CategoryTheory.Adjunction.homEquiv_unit, CategoryTheory.Category.assoc,
      ← constantSheafAdj_unit_app_comp_map h₁ h₂]
    exact congrArg (fun t => (CategoryTheory.constantSheafAdj J AddCommGrpCat.{w} h₁).unit.app _ ≫ t)
      (f.hom.naturality (h₁.from T₂).op)
  change AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((CategoryTheory.constantSheafAdj J AddCommGrpCat.{w} h₂).homEquiv _ F f) =
    F.obj.map (h₁.from T₂).op (AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((CategoryTheory.constantSheafAdj J AddCommGrpCat.{w} h₁).homEquiv _ F f))
  rw [key]
  rfl

end CategoryTheory
end Stacks
