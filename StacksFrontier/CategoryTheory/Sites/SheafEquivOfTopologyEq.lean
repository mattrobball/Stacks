module

public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Sheaves for equal Grothendieck topologies

Two Grothendieck topologies on a category which are equal but not definitionally equal have the
same sheaves. This file records the equivalence of sheaf categories, built so that it does not
change the underlying presheaf of a sheaf, which a transport along the equality by `Eq.mp` or by
`cases` would only do propositionally.

## Main definitions

* `CategoryTheory.sheafEquivOfTopologyEq`: the equivalence `Sheaf J A ≌ Sheaf K A` for `J = K`.

## Implementation notes

Both functors are the inclusions `ObjectProperty.ιOfLE` of full subcategories of presheaves, so
`((sheafEquivOfTopologyEq h A).functor.obj F).obj = F.obj` holds by `rfl`, and so do the unit
and the counit.
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory
open scoped _root_.CategoryTheory

/-- Sheaves for two equal Grothendieck topologies are the same: the equivalence leaves the
underlying presheaf of every sheaf unchanged. -/
def sheafEquivOfTopologyEq {C : Type*} [CategoryTheory.Category C] {J K : CategoryTheory.GrothendieckTopology C} (h : J = K)
    (A : Type*) [CategoryTheory.Category A] : CategoryTheory.Sheaf J A ≌ CategoryTheory.Sheaf K A where
  functor := CategoryTheory.ObjectProperty.ιOfLE fun _ hF ↦ h ▸ hF
  inverse := CategoryTheory.ObjectProperty.ιOfLE fun _ hF ↦ h ▸ hF
  unitIso := CategoryTheory.Iso.refl _
  counitIso := CategoryTheory.Iso.refl _

end CategoryTheory
end Stacks
