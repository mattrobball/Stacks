module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Separatedness of a coproduct of affine schemes

A disjoint union of affine schemes is a separated scheme.

## Main results

* `AlgebraicGeometry.Scheme.IsSeparated.of_iso`: separatedness of a scheme is invariant under
  isomorphism.
* `AlgebraicGeometry.isSeparated_sigma_of_isAffine`: a coproduct of affine schemes is a
  separated scheme.
-/

namespace Stacks
@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

universe u

/-- Separatedness of a scheme is invariant under isomorphism. -/
theorem Scheme.IsSeparated.of_iso {X Y : AlgebraicGeometry.Scheme.{u}} (e : X ≅ Y) [AlgebraicGeometry.Scheme.IsSeparated X] :
    AlgebraicGeometry.Scheme.IsSeparated Y :=
  ⟨(Subsingleton.elim (e.inv ≫ terminal.from X) (terminal.from Y)) ▸
    (inferInstance : AlgebraicGeometry.IsSeparated (e.inv ≫ terminal.from X))⟩

/-- A coproduct of affine schemes is a separated scheme. -/
theorem isSeparated_sigma_of_isAffine {J : Type u}
    (Y : J → AlgebraicGeometry.Scheme.{u}) (hY : ∀ j, AlgebraicGeometry.IsAffine (Y j)) :
    AlgebraicGeometry.Scheme.IsSeparated (∐ Y) := by
  let (j : J) : AlgebraicGeometry.IsAffine (Y j) := hY j
  let R : J → CommRingCat := fun j ↦ (Y j).presheaf.obj (Opposite.op ⊤)
  let e : (∐ Y) ≅ ∐ (fun j ↦ AlgebraicGeometry.Spec (R j)) := Sigma.mapIso (fun j ↦ (Y j).isoSpec)
  have hc : AlgebraicGeometry.IsSeparated (e.hom ≫ AlgebraicGeometry.sigmaSpec R ≫ terminal.from (AlgebraicGeometry.Spec (.of <| Π j, R j))) :=
    inferInstance
  exact ⟨(Subsingleton.elim (e.hom ≫ AlgebraicGeometry.sigmaSpec R ≫
    terminal.from (AlgebraicGeometry.Spec (.of <| Π j, R j))) (terminal.from (∐ Y))) ▸ hc⟩

end AlgebraicGeometry

end
end Stacks
