module

public import StacksFrontier.CategoryTheory.Sites.Stack.Transport.SetoidTransport

/-!
# The stack property transports along an equivalence over the base

Let `(𝒞, J)` be a site and let `𝒳`, `𝒴` be categories over `𝒞` which are equivalent as categories
over `𝒞`, that is `BasedCategory.Equivalence 𝒳 𝒴`. Then `𝒳` is a stack over `𝒞` if and only if `𝒴`
is, and `𝒳` is a stack in setoids over `𝒞` if and only if `𝒴` is. The two categories over `𝒞` may
live in different object and morphism universes.

## Main results

* `CategoryTheory.BasedCategory.isStack_iff_of_equivalence`: `𝒳` is a stack if and only if `𝒴` is.
* `CategoryTheory.BasedCategory.isStackInSetoids_iff_of_equivalence`: `𝒳` is a stack in setoids if
  and only if `𝒴` is.
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory
open scoped _root_.CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {𝒞 : Type u₁} [CategoryTheory.Category.{v₁} 𝒞] {𝒳 : CategoryTheory.BasedCategory.{v₂, u₂} 𝒞}
  {𝒴 : CategoryTheory.BasedCategory.{v₃, u₃} 𝒞}

/-- Let `(𝒞, J)` be a site and let `𝒳`, `𝒴` be categories over `𝒞`. If `𝒳` and `𝒴` are equivalent
as categories over `𝒞`, then `𝒳` is a stack over `𝒞` if and only if `𝒴` is. -/
@[stacks 042W]
theorem BasedCategory.isStack_iff_of_equivalence
    (e : BasedCategory.Equivalence 𝒳 𝒴) (J : CategoryTheory.GrothendieckTopology 𝒞) :
    (Functor.IsStack 𝒳.p J) ↔ (Functor.IsStack 𝒴.p J) :=
  ⟨e.isStack J, e.symm.isStack J⟩

/-- Let `(𝒞, J)` be a site and let `𝒳`, `𝒴` be categories over `𝒞`. If `𝒳` and `𝒴` are equivalent
as categories over `𝒞`, then `𝒳` is a stack in setoids over `𝒞` if and only if `𝒴` is. -/
@[stacks 0431]
theorem BasedCategory.isStackInSetoids_iff_of_equivalence
    (e : BasedCategory.Equivalence 𝒳 𝒴) (J : CategoryTheory.GrothendieckTopology 𝒞) :
    (Functor.IsStackInSetoids 𝒳.p J) ↔ (Functor.IsStackInSetoids 𝒴.p J) :=
  ⟨e.isStackInSetoids J, e.symm.isStackInSetoids J⟩

end CategoryTheory
end Stacks
