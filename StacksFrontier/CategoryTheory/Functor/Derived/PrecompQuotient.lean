module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-!
# Left derived functors along a localization that factors through a quotient

Mathlib's `CategoryTheory.Functor.isRightKanExtension_iff_precomp` compares a right Kan
extension along `L : C ⥤ D` with the one along `G ⋙ L` when `G` is an *equivalence*. The
situation this file covers is the other one that occurs for differential graded modules: `G` is
a quotient functor `q : C' ⥤ C`, which is not an equivalence, but for which precomposition of
natural transformations, `(whiskeringLeft C' C H).obj q`, is fully faithful. That is exactly
enough for the comparison, because the index category of the Kan extension only sees
`CostructuredArrow` along that whiskering.

The consequence this file is written for: a total left derived functor along `L` for `W` is the
total left derived functor along `q ⋙ L` for any class `W'` that `q ⋙ L` localizes. For
differential graded modules `q` is the quotient by homotopy, `L` is the localization of the
homotopy category at the quasi-isomorphisms, and `W'` is the class of quasi-isomorphisms of
differential graded modules.

## Main results

* `CategoryTheory.Functor.isRightKanExtension_precomp_whiskering`: a right Kan extension along
  `L` is one along `q ⋙ L`, when precomposition with `q` is fully faithful.
* `CategoryTheory.Functor.isLeftDerivedFunctor_precomp_whiskering`: **the same for total left
  derived functors**, with the class of morphisms replaced by one that `q ⋙ L` localizes.
-/

namespace Stacks
@[expose] public section

namespace CategoryTheory.Functor
open scoped _root_.CategoryTheory _root_.CategoryTheory.Functor

open _root_.CategoryTheory.Limits

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} {C' : Type u₂} {D : Type u₃} {H : Type u₄}
  [CategoryTheory.Category.{v₁} C] [CategoryTheory.Category.{v₂} C'] [CategoryTheory.Category.{v₃} D] [CategoryTheory.Category.{v₄} H]

/-- **A right Kan extension along `L` is a right Kan extension along `q ⋙ L`**, as soon as
precomposition with `q` is fully faithful on natural transformations with values in `H`. -/
theorem isRightKanExtension_precomp_whiskering (q : C' ⥤ C)
    [((CategoryTheory.Functor.whiskeringLeft C' C H).obj q).Full] [((CategoryTheory.Functor.whiskeringLeft C' C H).obj q).Faithful]
    {L : C ⥤ D} {F : C ⥤ H} (LF : D ⥤ H) (α : L ⋙ LF ⟶ F) [LF.IsRightKanExtension α] :
    LF.IsRightKanExtension ((CategoryTheory.Functor.associator q L LF).hom ≫ CategoryTheory.Functor.whiskerLeft q α) := by
  have : (CategoryTheory.Functor.RightExtension.precomp L F q).IsEquivalence := by
    apply CategoryTheory.CostructuredArrow.isEquivalenceMap₂
  let e : (CategoryTheory.Functor.RightExtension.mk LF α).IsUniversal ≃
      (CategoryTheory.Functor.RightExtension.mk LF ((CategoryTheory.Functor.associator q L LF).hom ≫ CategoryTheory.Functor.whiskerLeft q α)).IsUniversal :=
    (IsTerminal.isTerminalIffObj (CategoryTheory.Functor.RightExtension.precomp L F q)
      (CategoryTheory.Functor.RightExtension.mk LF α)).trans
      (IsTerminal.equivOfIso (CategoryTheory.CostructuredArrow.isoMk (CategoryTheory.Iso.refl _)))
  exact ⟨⟨e (CategoryTheory.Functor.isUniversalOfIsRightKanExtension LF α)⟩⟩

/-- **A total left derived functor along `L` is a total left derived functor along `q ⋙ L`**,
for any class of morphisms of `C'` that `q ⋙ L` localizes, as soon as precomposition with `q`
is fully faithful on natural transformations with values in `H`. -/
theorem isLeftDerivedFunctor_precomp_whiskering (q : C' ⥤ C)
    [((CategoryTheory.Functor.whiskeringLeft C' C H).obj q).Full] [((CategoryTheory.Functor.whiskeringLeft C' C H).obj q).Faithful]
    {L : C ⥤ D} {F : C ⥤ H} (LF : D ⥤ H) (α : L ⋙ LF ⟶ F)
    (W : CategoryTheory.MorphismProperty C) [L.IsLocalization W] [LF.IsLeftDerivedFunctor α W]
    (W' : CategoryTheory.MorphismProperty C') [(q ⋙ L).IsLocalization W'] :
    LF.IsLeftDerivedFunctor ((CategoryTheory.Functor.associator q L LF).hom ≫ CategoryTheory.Functor.whiskerLeft q α) W' := by
  have := CategoryTheory.Functor.IsLeftDerivedFunctor.isRightKanExtension LF α W
  rw [CategoryTheory.Functor.isLeftDerivedFunctor_iff_isRightKanExtension]
  exact isRightKanExtension_precomp_whiskering q LF α

end CategoryTheory.Functor

end
end Stacks
