module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import StacksCore.Tactic.EgaSgaAttribute

/-!
# Points with finite residue field are closed

Let `X` be a scheme locally of finite type over a field `k`. A point `x` of `X` whose residue
field is finite is closed.

## Main results

* `AlgebraicGeometry.isClosed_singleton_of_finite_residueField`: a point with finite residue
  field of a scheme locally of finite type over a field is closed.
-/

@[expose] public section

namespace Stacks
open CategoryTheory

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- **A point with finite residue field of a scheme locally of finite type over a field is
closed.** -/
@[ega "IV 10.4.11.1" "(i), special case"]
theorem isClosed_singleton_of_finite_residueField {X : AlgebraicGeometry.Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ AlgebraicGeometry.Spec (.of k)) [AlgebraicGeometry.LocallyOfFiniteType f] (x : X) [Finite (X.residueField x)] :
    IsClosed ({x} : Set X) := by
  have : JacobsonSpace X := AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace f
  rw [AlgebraicGeometry.isClosed_singleton_iff_locallyOfFiniteType]
  have h : AlgebraicGeometry.LocallyOfFiniteType (X.fromSpecResidueField x ≫ f) := by
    obtain ⟨φ, hφ⟩ := AlgebraicGeometry.Spec.map_surjective (X.fromSpecResidueField x ≫ f)
    rw [← hφ, AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.LocallyOfFiniteType)]
    let := φ.hom.toAlgebra
    have : Module.Finite k (X.residueField x) := Module.Finite.of_finite
    exact (inferInstance : Algebra.FiniteType k (X.residueField x))
  exact AlgebraicGeometry.HasRingHomProperty.of_comp (P := @AlgebraicGeometry.LocallyOfFiniteType)
    (fun _ _ h => RingHom.FiniteType.of_comp_finiteType h) h

end AlgebraicGeometry
end Stacks
