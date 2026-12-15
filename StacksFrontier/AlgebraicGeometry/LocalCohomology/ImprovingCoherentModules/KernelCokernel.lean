module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import StacksCore.CategoryTheory.Abelian.SerreClass.Weak
public import StacksCore.Tactic.StacksAttribute

/-!
# Kernels and cokernels of coherent sheaves of modules

On a ringed space, both the kernel and the cokernel of a morphism between coherent sheaves of
modules are coherent.

## Main results

* `SheafOfModules.kernel_isCoherent` states closure of coherent modules under kernels.
* `SheafOfModules.cokernel_isCoherent` states closure of coherent modules under cokernels.
* `SheafOfModules.coherentModules_isWeakSerreClass`: coherent modules form a weak Serre
  subcategory.

## Implementation notes

Kernels and cokernels are the categorical ones in the category of sheaves of modules, and
coherence is the predicate `SheafOfModules.IsCoherent`.

Two definitionally identical coherence predicates on sheaves of modules are in scope:
`SheafOfModules.IsCoherent` and `Stacks.SheafOfModules.IsCoherent`. They are declared
independently and so are distinct constants, but they have the same two fields, hence
`SheafOfModules.isCoherent_iff`, which lets the closure results proved for the second be read as
results about the first.

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace SheafOfModules

variable {X : Type u} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The two coherence predicates on sheaves of modules over a ringed space have the same two
fields, so they agree. -/
theorem _root_.Stacks.SheafOfModules.isCoherent_iff (M : SheafOfModules.{u} R) :
    (Stacks.Root.SheafOfModules.IsCoherent M) ↔ Stacks.SheafOfModules.IsCoherent M :=
  ⟨fun h => ⟨h.isFiniteType, h.kernel_isFiniteType⟩,
    fun h => ⟨h.isFiniteType, h.kernel_isFiniteType⟩⟩

/-- A kernel of a morphism of coherent sheaves of modules is coherent. -/
@[stacks 01BY "kernel_coherent", ega "0 5.3.4" "Ker(u) coherent"]
instance _root_.Stacks.SheafOfModules.kernel_isCoherent {F G : SheafOfModules.{u} R} [(Stacks.Root.SheafOfModules.IsCoherent F)] [(Stacks.Root.SheafOfModules.IsCoherent G)]
    (f : F ⟶ G) : (Stacks.Root.SheafOfModules.IsCoherent (kernel f)) := by
  have hF := (Stacks.SheafOfModules.isCoherent_iff F).mp ‹(Stacks.Root.SheafOfModules.IsCoherent F)›
  have hG := (Stacks.SheafOfModules.isCoherent_iff G).mp ‹(Stacks.Root.SheafOfModules.IsCoherent G)›
  exact (Stacks.SheafOfModules.isCoherent_iff _).mpr (Stacks.SheafOfModules.isCoherent_kernel f)

/-- The cokernel of a morphism of coherent sheaves of modules is coherent. -/
@[stacks 01BY "cokernel_coherent", instance, ega "0 5.3.4" "Coker(u) coherent"]
theorem _root_.Stacks.SheafOfModules.cokernel_isCoherent {F G : SheafOfModules.{u} R} [(Stacks.Root.SheafOfModules.IsCoherent F)] [(Stacks.Root.SheafOfModules.IsCoherent G)]
    (f : F ⟶ G) : (Stacks.Root.SheafOfModules.IsCoherent (cokernel f)) := by
  have hF := (Stacks.SheafOfModules.isCoherent_iff F).mp ‹(Stacks.Root.SheafOfModules.IsCoherent F)›
  have hG := (Stacks.SheafOfModules.isCoherent_iff G).mp ‹(Stacks.Root.SheafOfModules.IsCoherent G)›
  exact (Stacks.SheafOfModules.isCoherent_iff _).mpr
    (ObjectProperty.prop_cokernel (P := fun M => Stacks.SheafOfModules.IsCoherent M) f hF hG)

/-- The two coherence predicates are equal as object properties. -/
theorem _root_.Stacks.SheafOfModules.coherentModules_eq :
    (fun M : SheafOfModules.{u} R => (Stacks.Root.SheafOfModules.IsCoherent M)) =
      (fun M : SheafOfModules.{u} R => Stacks.SheafOfModules.IsCoherent M) := by
  funext M
  exact propext (Stacks.SheafOfModules.isCoherent_iff M)

/-- **Stacks Project, Tag 01BY (5).** Coherent sheaves of modules on a ringed space form a weak
Serre subcategory of all sheaves of modules. -/
instance _root_.Stacks.Root.SheafOfModules.coherentModules_isWeakSerreClass :
    Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass (fun M : SheafOfModules.{u} R => (Stacks.Root.SheafOfModules.IsCoherent M)) :=
  (Stacks.SheafOfModules.coherentModules_eq (X := X) (R := R)) ▸
    (Stacks.SheafOfModules.coherentModules_isWeakSerreClass (X := X) (R := R))

end SheafOfModules
