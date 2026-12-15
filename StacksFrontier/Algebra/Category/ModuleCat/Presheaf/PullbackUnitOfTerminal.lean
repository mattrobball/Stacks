module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# The pullback of the unit module along a functor preserving a terminal object

Let `F : C ⥤ D` be a functor, `φ : S ⟶ F.op ⋙ R` a morphism of presheaves of rings, and suppose
the pushforward of presheaves of modules along `φ` has a left adjoint `pullback φ`. If `C` has a
terminal object `t` whose image `F(t)` is terminal in `D`, then the mate of the canonical map
`unit S ⟶ (pushforward φ).obj (unit R)` (which is `φ` on sections) is an isomorphism
`(pullback φ).obj (unit S) ≅ unit R`.

Both objects corepresent the same functor: `unit R` corepresents the sections of a presheaf of
`R`-modules `M`, which are its value at the terminal object of `D`; and `(pullback φ).obj (unit S)`
corepresents the sections of `(pushforward φ).obj M`, which are the value of `M` at `F(t)`.

## Main results

* `PresheafOfModules.isIso_homEquiv_symm_unit`
-/

@[expose] public section

namespace Stacks
open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace PresheafOfModules
open scoped _root_.PresheafOfModules

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ D}
  {R : Dᵒᵖ ⥤ RingCat.{u}} {S : Cᵒᵖ ⥤ RingCat.{u}} (φ : S ⟶ F.op ⋙ R)

/-- The restriction of sections along `F`, from the sections of `M` to the sections of its
pushforward along `φ`, is a bijection when `F` sends a terminal object to a terminal object. -/
theorem bijective_sectionsRestriction {t : C} (ht : IsTerminal t) (hFt : IsTerminal (F.obj t))
    (M : PresheafOfModules.{v} R) :
    Function.Bijective (fun s : M.sections =>
      (((_root_.PresheafOfModules.pushforward.{v} φ).obj M).sectionsMk (fun X => s.val (op (F.obj X.unop)))
        (fun X Y f => by
          change M.map (F.map f.unop).op (s.val _) = s.val _
          exact _root_.PresheafOfModules.sections_property s _) : ((_root_.PresheafOfModules.pushforward.{v} φ).obj M).sections)) := by
  refine ⟨fun s s' hss' => ?_, fun σ => ?_⟩
  · have h0 : s.val (op (F.obj t)) = s'.val (op (F.obj t)) :=
      congrArg (fun σ : ((_root_.PresheafOfModules.pushforward.{v} φ).obj M).sections => σ.val (op t)) hss'
    refine _root_.PresheafOfModules.sections_ext _ _ fun Y => ?_
    rw [← _root_.PresheafOfModules.sections_property s (hFt.from Y.unop).op, ← _root_.PresheafOfModules.sections_property s' (hFt.from Y.unop).op,
      h0]
  · let a : M.obj (op (F.obj t)) := σ.val (op t)
    let s : M.sections := M.sectionsMk (fun Y => M.map (hFt.from Y.unop).op a)
      (fun Y Y' g => by
        have e : (hFt.from Y.unop).op ≫ g = (hFt.from Y'.unop).op :=
          Quiver.Hom.unop_inj (hFt.hom_ext _ _)
        exact (ConcreteCategory.congr_hom (M.presheaf.map_comp _ g) a).symm.trans
          (by rw [e]))
    refine ⟨s, _root_.PresheafOfModules.sections_ext _ _ fun X => ?_⟩
    change M.map (hFt.from (F.obj X.unop)).op a = σ.val X
    rw [show hFt.from (F.obj X.unop) = F.map (ht.from X.unop) from hFt.hom_ext _ _]
    exact _root_.PresheafOfModules.sections_property σ (ht.from X.unop).op

variable [(_root_.PresheafOfModules.pushforward.{u} φ).IsRightAdjoint]

/-- **The pullback of the unit module is the unit module**, when `F` sends a terminal object to a
terminal object: the mate of any map `unit S ⟶ (pushforward φ).obj (unit R)` which is `φ` on
sections is an isomorphism. -/
theorem isIso_homEquiv_symm_unit {t : C} (ht : IsTerminal t) (hFt : IsTerminal (F.obj t))
    (ρ : _root_.PresheafOfModules.unit S ⟶ (_root_.PresheafOfModules.pushforward.{u} φ).obj (_root_.PresheafOfModules.unit R))
    (hρ : ∀ X, ρ.app X (show (_root_.PresheafOfModules.unit S).obj X from (1 : S.obj X)) =
      (show (_root_.PresheafOfModules.unit R).obj (op (F.obj X.unop)) from (1 : R.obj (op (F.obj X.unop))))) :
    IsIso (((_root_.PresheafOfModules.pullbackPushforwardAdjunction.{u} φ).homEquiv _ _).symm ρ) := by
  let adj := _root_.PresheafOfModules.pullbackPushforwardAdjunction.{u} φ
  refine isIso_of_coyoneda_map_bijective _ fun M => ?_
  refine (Function.Bijective.of_comp_iff'
    (Equiv.bijective ((adj.homEquiv _ M).trans (_root_.PresheafOfModules.unitHomEquiv ((_root_.PresheafOfModules.pushforward.{u} φ).obj M)))) _).1 ?_
  refine (congrArg Function.Bijective ?_).mpr
    ((bijective_sectionsRestriction φ ht hFt M).comp (_root_.PresheafOfModules.unitHomEquiv M).bijective)
  funext x
  refine _root_.PresheafOfModules.sections_ext _ _ fun X => ?_
  simp only [Function.comp_apply, Equiv.trans_apply]
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
  change ((_root_.PresheafOfModules.pushforward.{u} φ).map x).app X (ρ.app X (show (_root_.PresheafOfModules.unit S).obj X from (1 : S.obj X))) =
    x.app (op (F.obj X.unop)) (show (_root_.PresheafOfModules.unit R).obj (op (F.obj X.unop)) from
      (1 : R.obj (op (F.obj X.unop))))
  rw [hρ X]
  rfl

end PresheafOfModules
end Stacks
