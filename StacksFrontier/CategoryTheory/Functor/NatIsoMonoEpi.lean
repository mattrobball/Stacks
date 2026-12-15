module

public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.NatIso

/-!
# Naturally isomorphic functors agree on monomorphy and epimorphy

If `F ≅ G` then `F.map f` is a monomorphism exactly when `G.map f` is, and likewise for
epimorphisms: conjugating by the isomorphism's components changes a map only by isomorphisms on
either side. These are the `Mono` and `Epi` companions of
`CategoryTheory.NatIso.isIso_map_iff`.
-/

namespace Stacks
@[expose] public section

namespace CategoryTheory
open scoped _root_.CategoryTheory

universe v₁ v₂ u₁ u₂

/-- Naturally isomorphic functors send a morphism to an epimorphism, or not, together. This is
the `Epi` companion of `CategoryTheory.NatIso.isIso_map_iff`. -/
public theorem NatIso.epi_map_iff {C : Type u₁} [CategoryTheory.Category.{v₁} C] {D : Type u₂} [CategoryTheory.Category.{v₂} D]
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (f : A ⟶ B) : CategoryTheory.Epi (F.map f) ↔ CategoryTheory.Epi (G.map f) := by
  constructor <;> intro h
  · rw [show G.map f = e.inv.app A ≫ F.map f ≫ e.hom.app B by simp]
    have : CategoryTheory.Epi (e.inv.app A) := CategoryTheory.IsIso.epi_of_iso _
    have : CategoryTheory.Epi (e.hom.app B) := CategoryTheory.IsIso.epi_of_iso _
    exact CategoryTheory.epi_comp _ _
  · rw [show F.map f = e.hom.app A ≫ G.map f ≫ e.inv.app B by simp]
    have : CategoryTheory.Epi (e.hom.app A) := CategoryTheory.IsIso.epi_of_iso _
    have : CategoryTheory.Epi (e.inv.app B) := CategoryTheory.IsIso.epi_of_iso _
    exact CategoryTheory.epi_comp _ _

/-- Naturally isomorphic functors send a morphism to a monomorphism, or not, together. -/
public theorem NatIso.mono_map_iff {C : Type u₁} [CategoryTheory.Category.{v₁} C] {D : Type u₂} [CategoryTheory.Category.{v₂} D]
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (f : A ⟶ B) : CategoryTheory.Mono (F.map f) ↔ CategoryTheory.Mono (G.map f) := by
  constructor <;> intro h
  · rw [show G.map f = e.inv.app A ≫ F.map f ≫ e.hom.app B by simp]
    have : CategoryTheory.Mono (e.inv.app A) := CategoryTheory.IsIso.mono_of_iso _
    have : CategoryTheory.Mono (e.hom.app B) := CategoryTheory.IsIso.mono_of_iso _
    exact CategoryTheory.mono_comp _ _
  · rw [show F.map f = e.hom.app A ≫ G.map f ≫ e.inv.app B by simp]
    have : CategoryTheory.Mono (e.hom.app A) := CategoryTheory.IsIso.mono_of_iso _
    have : CategoryTheory.Mono (e.inv.app B) := CategoryTheory.IsIso.mono_of_iso _
    exact CategoryTheory.mono_comp _ _

end CategoryTheory

end
end Stacks
