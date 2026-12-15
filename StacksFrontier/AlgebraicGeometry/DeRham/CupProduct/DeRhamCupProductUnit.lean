module

public import StacksFrontier.AlgebraicGeometry.DeRham.DifferentialGradedAlgebra.ClassMorphismComposition
public import StacksFrontier.AlgebraicGeometry.DeRham.CupProduct.DeRhamCupProductLaws

/-!
# The unit of the cup product on de Rham cohomology

Let `φ : A ⟶ 𝒪_X` be a morphism of sheaves of commutative rings on a ringed space `X` and let
`Ω^•` be the relative de Rham complex. The class `1 ∈ H^0_{dR}` of the global section `1` of `Ω^0`
is a two-sided unit for the cup product of Section 50.4: `1 ∪ η = η = η ∪ 1`.

## Main results

* `AlgebraicGeometry.SheafOfModules.deRhamCohomologyCup_one_left`: `1 ∪ η = η`.
* `AlgebraicGeometry.SheafOfModules.deRhamCohomologyCup_one_right`: `η ∪ 1 = η`.

Both are stated with the product transported from degree `0 + m`, respectively `m + 0`, to
degree `m`.

## References

* [Stacks Project, Tag 0FM3](https://stacks.math.columbia.edu/tag/0FM3)
* [Stacks Project, Tag 0FU7](https://stacks.math.columbia.edu/tag/0FU7)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Stacks.Cohomology.RealizationShift (shiftHomologyIsoU)
open scoped Stacks.StandardDerivedModel

universe u

namespace Stacks.Cohomology.RealizationShift

variable {C : Type*} [Category* C] [HasShift C ℤ] {B : Type*} [Category* B] [Abelian B]
  [HasDerivedCategory B] (F : C ⥤ DerivedCategory B) [F.CommShift ℤ]

/-- In every degree `m`, the map induced on `Hᵐ(F(-))` by the identity `X ⟶ X[0]`, read through
`Hᵐ(F(X[0])) = Hᵐ(F X)`, is the identity. -/
theorem homologyMap_mk₀_id_shiftHomologyIsoU_of_degree (X : C) (m : ℤ) :
    (DerivedCategory.homologyFunctor B m).map (F.map (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 X))) ≫
        (shiftHomologyIsoU F X 0 m m (zero_add m)).hom = 𝟙 _ := by
  rw [shiftHomologyIsoU_zero_hom, ← Functor.map_comp, ← Functor.map_comp]
  simp [ShiftedHom.mk₀, shiftFunctorZero']

end Stacks.Cohomology.RealizationShift

namespace AlgebraicGeometry.SheafOfModules

variable {X : RingedSpace.{u, u}} {A : TopCat.Sheaf CommRingCat.{u} X.carrier} {φ : A ⟶ X.sheaf}
  (B : Stacks.SheafOfModules.TensorExteriorSymmetricAlgebras
    (Opens.grothendieckTopology X.carrier) (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials.{u, u, u} φ))
  (D : Stacks.AlgebraicGeometry.SheafOfModules.DeRhamDifferential B)

/-- Transporting along two equalities of degrees is transporting along their composite. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology_reindexDeRhamCohomology {l m n : ℤ} (h : l = m) (h' : m = n)
    (x : Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomology B D l) :
    Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology B D h' (Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology B D h x) =
      Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology B D (h.trans h') x := by
  subst h h'
  rfl

/-- Transporting along an equality of degrees is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology_add {m n : ℤ} (h : m = n) (x y : Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomology B D m) :
    Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology B D h (x + y) =
      Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology B D h x + Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology B D h y := by
  subst h
  rfl

/-- Transporting along an equality of degrees commutes with the scalar action of `ℤ`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology_zsmul {m n : ℤ} (h : m = n) (c : ℤ) (x : Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomology B D m) :
    Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology B D h (c • x) = c • Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology B D h x := by
  subst h
  rfl

/-- The identification `H^m(X, Ω^•[0]) = H^k_{dR}` for `0 + m = k`, read in degree `m` after
transport. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology_deRhamShiftHomologyIso_zero {m k : ℤ} (h : 0 + m = k) (e : k = m)
    (y : (DerivedCategory.homologyFunctor
        (ModuleCat.{u} ((Stacks.AlgebraicGeometry.SheafOfModules.underlyingRingSheaf A).obj.obj (op ⊤))) m).obj
      ((Stacks.AlgebraicGeometry.SheafOfModules.derivedSectionsBase A).obj ((Stacks.AlgebraicGeometry.SheafOfModules.deRhamDerivedObject B D)⟦(0 : ℤ)⟧))) :
    Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology B D e ((Stacks.AlgebraicGeometry.SheafOfModules.deRhamShiftHomologyIso B D 0 m k h).hom y) =
      (Stacks.AlgebraicGeometry.SheafOfModules.deRhamShiftHomologyIso B D 0 m m (zero_add m)).hom y := by
  subst e
  rfl

/-- The morphism `Ω^• ⟶ Ω^•[0]` attached to the unit induces, through
`H^m(X, Ω^•[0]) = H^m_{dR}`, the identity of `H^m_{dR}`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.deRhamShiftHomologyIso_homologyMap_mk₀_id (m : ℤ) (η : Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomology B D m) :
    (Stacks.AlgebraicGeometry.SheafOfModules.deRhamShiftHomologyIso B D 0 m m (zero_add m)).hom
        ((DerivedCategory.homologyFunctor
            (ModuleCat.{u} ((Stacks.AlgebraicGeometry.SheafOfModules.underlyingRingSheaf A).obj.obj (op ⊤))) m).map
          ((Stacks.AlgebraicGeometry.SheafOfModules.derivedSectionsBase A).map
            (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (Stacks.AlgebraicGeometry.SheafOfModules.deRhamDerivedObject B D)))) η) =
      η :=
  ConcreteCategory.congr_hom
    (Stacks.Cohomology.RealizationShift.homologyMap_mk₀_id_shiftHomologyIsoU_of_degree
      (Stacks.Cohomology.DerivedSectionsLeray.derivedSectionsOverOpen (Stacks.AlgebraicGeometry.SheafOfModules.baseRingedSpace A) ⊤)
      (Stacks.AlgebraicGeometry.SheafOfModules.deRhamDerivedObject (X := X) (A := A) (φ := φ) B D) m) η

/-- The unit is a left unit for the cup product: `1 ∪ η = η` for `η ∈ H^m_{dR}`, the product
read in degree `m`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyCup_one_left (m : ℤ) (η : Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomology B D m) :
    Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology B D (zero_add m)
        (Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyCup B D 0 m (Stacks.AlgebraicGeometry.SheafOfModules.deRhamOneClass B D) η) = η := by
  rw [Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyCup_eq_deRhamClassMorphism, Stacks.AlgebraicGeometry.SheafOfModules.deRhamClassMorphism_one,
    Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology_deRhamShiftHomologyIso_zero]
  exact Stacks.AlgebraicGeometry.SheafOfModules.deRhamShiftHomologyIso_homologyMap_mk₀_id B D m η

/-- The unit is a right unit for the cup product: `η ∪ 1 = η` for `η ∈ H^m_{dR}`, the product
read in degree `m`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyCup_one_right (m : ℤ) (η : Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomology B D m) :
    Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology B D (add_zero m)
        (Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyCup B D m 0 η (Stacks.AlgebraicGeometry.SheafOfModules.deRhamOneClass B D)) = η := by
  rw [Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyCup_comm, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul,
    Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology_reindexDeRhamCohomology]
  exact Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyCup_one_left B D m η

end AlgebraicGeometry.SheafOfModules
