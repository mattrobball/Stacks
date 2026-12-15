module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import StacksCore.Tactic.StacksAttribute

/-!
# Forgetting the differential of a differential graded module commutes with colimits

Let `R` be a sheaf of rings on a site and let `A` be a sheaf of differential graded
`R`-algebras, i.e. a cochain complex `A.complex` of sheaves of modules together with an
`R`-bilinear, restriction-compatible multiplication, a global unit in degree `0`, and the signed
Leibniz rule. A right differential graded `A`-module is a cochain complex with a compatible
right action, and `SheafOfModules.forgetToGradedModule A` sends it to the right graded module
over `A.toGradedAlgebra` obtained by forgetting the differential.

This file proves that this functor commutes with all colimits, by exhibiting it as a **left**
adjoint: its right adjoint sends a graded module `N` to the *cofree* differential graded module
on `N`, which is `Nⁿ ⊕ Nⁿ⁺¹` in degree `n` with differential `(x, y) ↦ (y, 0)`.

## Main definitions

* `SheafOfModules.DifferentialGradedAlgebra` is a sheaf of differential graded algebras over a
  sheaf of rings, and `SheafOfModules.DifferentialGradedAlgebra.toGradedAlgebra` forgets its
  differential.
* `SheafOfModules.DifferentialGradedModule` is a right differential graded module over such an
  algebra; these form a category.
* `SheafOfModules.forgetToGradedModule` forgets the differential of a right differential graded
  module, landing in the category `SheafOfModules.GradedModule` of right graded modules.
* `SheafOfModules.Cofree.cofree` is the cofree differential graded module on a graded module.
* `SheafOfModules.homSections` is the additive map on sections induced by a morphism of sheaves
  of modules, and `SheafOfModules.biprodFst`, `biprodSnd`, `biprodInl`, `biprodInr` are the four
  coordinate maps of a binary biproduct on sections.
* `SheafOfModules.castHom` transports sections along an equality of degrees.

## Main results

* `SheafOfModules.forgetToGradedModule_preservesColimits`: forgetting the differential commutes
  with all colimits.
* `SheafOfModules.forgetToGradedModule_preservesColimitsOfSize` is the same statement for
  colimits of every size.
* `SheafOfModules.forgetAdjunction` is the adjunction, and `SheafOfModules.Cofree.homEquiv` the
  hom-bijection `Hom(forget M, N) ≃ Hom(M, cofree N)` behind it.
* `SheafOfModules.DifferentialGradedAlgebra.one_closed` says the unit of a differential graded
  algebra is closed.

## References

* [Stacks Project, Tag 0FRJ](https://stacks.math.columbia.edu/tag/0FRJ)
* [Stacks Project, Tag 0FRF](https://stacks.math.columbia.edu/tag/0FRF)
* [Stacks Project, Tag 0FRI](https://stacks.math.columbia.edu/tag/0FRI)
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe t a m v u s₁ s₂
namespace SheafOfModules
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- Sheaves of modules have binary products. -/
instance _root_.Stacks.SheafOfModules.hasBinProd : HasBinaryProducts (SheafOfModules.{m} R) := inferInstance
/-- Sheaves of modules have binary biproducts. -/
instance _root_.Stacks.SheafOfModules.hasBinBiprod : HasBinaryBiproducts (SheafOfModules.{m} R) :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-- The additive map on sections over `U` induced by a morphism of sheaves of modules. -/
def _root_.Stacks.Root.SheafOfModules.homSections {M N : SheafOfModules.{m} R} (f : M ⟶ N) (U : Cᵒᵖ) :
    M.val.obj U →+ N.val.obj U := (f.val.app U).hom.toAddMonoidHom

/-- `homSections f U` is evaluation of the component of `f` at `U`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.homSections_apply {M N : SheafOfModules.{m} R} (f : M ⟶ N) (U : Cᵒᵖ)
    (x : M.val.obj U) : Stacks.Root.SheafOfModules.homSections f U x = f.val.app U x := rfl

/-- The map on sections of a composite is the composite of the maps on sections. -/
@[simp] theorem _root_.Stacks.SheafOfModules.homSections_comp {M N P : SheafOfModules.{m} R} (f : M ⟶ N) (g : N ⟶ P) (U : Cᵒᵖ)
    (x : M.val.obj U) : Stacks.Root.SheafOfModules.homSections (f ≫ g) U x = Stacks.Root.SheafOfModules.homSections g U (Stacks.Root.SheafOfModules.homSections f U x) := rfl

/-- The identity morphism induces the identity on sections. -/
@[simp] theorem _root_.Stacks.SheafOfModules.homSections_id {M : SheafOfModules.{m} R} (U : Cᵒᵖ) (x : M.val.obj U) :
    Stacks.Root.SheafOfModules.homSections (𝟙 M) U x = x := rfl

/-- The zero morphism induces the zero map on sections. -/
@[simp] theorem _root_.Stacks.SheafOfModules.homSections_zero {M N : SheafOfModules.{m} R} (U : Cᵒᵖ) (x : M.val.obj U) :
    Stacks.Root.SheafOfModules.homSections (0 : M ⟶ N) U x = 0 := rfl

/-- The map on sections of a sum of morphisms is the sum of the maps on sections. -/
@[simp] theorem _root_.Stacks.SheafOfModules.homSections_add {M N : SheafOfModules.{m} R} (f g : M ⟶ N) (U : Cᵒᵖ)
    (x : M.val.obj U) : Stacks.Root.SheafOfModules.homSections (f + g) U x = Stacks.Root.SheafOfModules.homSections f U x + Stacks.Root.SheafOfModules.homSections g U x := rfl

/-- The map on sections is linear over the sections of the sheaf of rings. -/
@[simp] theorem _root_.Stacks.SheafOfModules.homSections_smul {M N : SheafOfModules.{m} R} (f : M ⟶ N) (U : Cᵒᵖ)
    (r : R.obj.obj U) (x : M.val.obj U) :
    Stacks.Root.SheafOfModules.homSections f U (r • x) = r • Stacks.Root.SheafOfModules.homSections f U x := (f.val.app U).hom.map_smul r x

/-- The map on sections commutes with restriction. -/
theorem _root_.Stacks.SheafOfModules.homSections_naturality {M N : SheafOfModules.{m} R} (f : M ⟶ N) {U V : Cᵒᵖ} (g : U ⟶ V)
    (x : M.val.obj U) :
    N.val.map g (Stacks.Root.SheafOfModules.homSections f U x) = Stacks.Root.SheafOfModules.homSections f V (M.val.map g x) :=
  (PresheafOfModules.naturality_apply f.val g x).symm

/-- Equal morphisms induce equal maps on sections. -/
theorem _root_.Stacks.SheafOfModules.homSections_congr {M N : SheafOfModules.{m} R} {f g : M ⟶ N} (h : f = g) (U : Cᵒᵖ)
    (x : M.val.obj U) : Stacks.Root.SheafOfModules.homSections f U x = Stacks.Root.SheafOfModules.homSections g U x := by rw [h]

/-- Morphisms inducing the same maps on all sections are equal. -/
theorem _root_.Stacks.SheafOfModules.homSections_ext {M N : SheafOfModules.{m} R} {f g : M ⟶ N}
    (h : ∀ (U : Cᵒᵖ) (x : M.val.obj U), Stacks.Root.SheafOfModules.homSections f U x = Stacks.Root.SheafOfModules.homSections g U x) : f = g := by
  ext U x
  exact h U x

/-- Equal composites induce equal iterated maps on sections. -/
private theorem _root_.Stacks.SheafOfModules.homSections_comp_congr {X Y Z W : SheafOfModules.{m} R} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ W} {g' : W ⟶ Z} (h : f ≫ g = f' ≫ g') (U : Cᵒᵖ) (z : X.val.obj U) :
    Stacks.Root.SheafOfModules.homSections g U (Stacks.Root.SheafOfModules.homSections f U z) = Stacks.Root.SheafOfModules.homSections g' U (Stacks.Root.SheafOfModules.homSections f' U z) :=
  (Stacks.SheafOfModules.homSections_comp f g U z).symm.trans
    ((Stacks.SheafOfModules.homSections_congr h U z).trans (Stacks.SheafOfModules.homSections_comp f' g' U z))

/-- The first projection of a binary biproduct of sheaves of modules, on sections over `U`. -/
noncomputable abbrev _root_.Stacks.SheafOfModules.biprodFst (M N : SheafOfModules.{m} R) (U : Cᵒᵖ) :=
  Stacks.Root.SheafOfModules.homSections (biprod.fst : M ⊞ N ⟶ M) U
/-- The second projection of a binary biproduct of sheaves of modules, on sections over `U`. -/
noncomputable abbrev _root_.Stacks.SheafOfModules.biprodSnd (M N : SheafOfModules.{m} R) (U : Cᵒᵖ) :=
  Stacks.Root.SheafOfModules.homSections (biprod.snd : M ⊞ N ⟶ N) U
/-- The first inclusion into a binary biproduct of sheaves of modules, on sections over `U`. -/
noncomputable abbrev _root_.Stacks.SheafOfModules.biprodInl (M N : SheafOfModules.{m} R) (U : Cᵒᵖ) :=
  Stacks.Root.SheafOfModules.homSections (biprod.inl : M ⟶ M ⊞ N) U
/-- The second inclusion into a binary biproduct of sheaves of modules, on sections over `U`. -/
noncomputable abbrev _root_.Stacks.SheafOfModules.biprodInr (M N : SheafOfModules.{m} R) (U : Cᵒᵖ) :=
  Stacks.Root.SheafOfModules.homSections (biprod.inr : N ⟶ M ⊞ N) U

variable (M N : SheafOfModules.{m} R)

/-- The first coordinate of `inl x` is `x`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.biprodFst_inl (U : Cᵒᵖ) (x : M.val.obj U) :
    Stacks.SheafOfModules.biprodFst M N U (Stacks.SheafOfModules.biprodInl M N U x) = x := by
  rw [← Stacks.SheafOfModules.homSections_comp]; exact Stacks.SheafOfModules.homSections_congr biprod.inl_fst U x
/-- The second coordinate of `inl x` is zero. -/
@[simp] theorem _root_.Stacks.SheafOfModules.biprodSnd_inl (U : Cᵒᵖ) (x : M.val.obj U) :
    Stacks.SheafOfModules.biprodSnd M N U (Stacks.SheafOfModules.biprodInl M N U x) = 0 := by
  rw [← Stacks.SheafOfModules.homSections_comp, Stacks.SheafOfModules.homSections_congr biprod.inl_snd U x]; exact Stacks.SheafOfModules.homSections_zero U x
/-- The first coordinate of `inr y` is zero. -/
@[simp] theorem _root_.Stacks.SheafOfModules.biprodFst_inr (U : Cᵒᵖ) (y : N.val.obj U) :
    Stacks.SheafOfModules.biprodFst M N U (Stacks.SheafOfModules.biprodInr M N U y) = 0 := by
  rw [← Stacks.SheafOfModules.homSections_comp, Stacks.SheafOfModules.homSections_congr biprod.inr_fst U y]; exact Stacks.SheafOfModules.homSections_zero U y
/-- The second coordinate of `inr y` is `y`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.biprodSnd_inr (U : Cᵒᵖ) (y : N.val.obj U) :
    Stacks.SheafOfModules.biprodSnd M N U (Stacks.SheafOfModules.biprodInr M N U y) = y := by
  rw [← Stacks.SheafOfModules.homSections_comp]; exact Stacks.SheafOfModules.homSections_congr biprod.inr_snd U y

/-- A section of a biproduct is the sum of the inclusions of its two coordinates. -/
theorem _root_.Stacks.SheafOfModules.biprodSections_total (U : Cᵒᵖ) (ξ : (M ⊞ N).val.obj U) :
    Stacks.SheafOfModules.biprodInl M N U (Stacks.SheafOfModules.biprodFst M N U ξ) + Stacks.SheafOfModules.biprodInr M N U (Stacks.SheafOfModules.biprodSnd M N U ξ) = ξ := by
  have h := Stacks.SheafOfModules.homSections_congr (biprod.total (X := M) (Y := N)) U ξ
  rw [Stacks.SheafOfModules.homSections_add] at h
  simpa [← Stacks.SheafOfModules.homSections_comp] using h

/-- Sections of a biproduct are determined by their two coordinates. -/
theorem _root_.Stacks.SheafOfModules.biprodSections_ext (U : Cᵒᵖ) {ξ η : (M ⊞ N).val.obj U}
    (h₁ : Stacks.SheafOfModules.biprodFst M N U ξ = Stacks.SheafOfModules.biprodFst M N U η)
    (h₂ : Stacks.SheafOfModules.biprodSnd M N U ξ = Stacks.SheafOfModules.biprodSnd M N U η) : ξ = η := by
  rw [← Stacks.SheafOfModules.biprodSections_total M N U ξ, ← Stacks.SheafOfModules.biprodSections_total M N U η, h₁, h₂]

end SheafOfModules

namespace SheafOfModules

/-- Transport a term along an equality of indices. -/
abbrev _root_.Stacks.SheafOfModules.gradedCast {ι : Type*} (X : ι → Type*) {i j : ι} (h : i = j) : X i → X j := h ▸ id

/-- Transport along an equality of indices preserves zero. -/
theorem _root_.Stacks.SheafOfModules.gradedCast_zero {ι : Type*} (T : ι → Type*) [∀ i, Zero (T i)] {i j : ι} (h : i = j) :
    Stacks.SheafOfModules.gradedCast T h (0 : T i) = 0 := by
  cases h
  rfl

/-- Transport along an equality of indices is additive. -/
theorem _root_.Stacks.SheafOfModules.gradedCast_add {ι : Type*} (T : ι → Type*) [∀ i, Add (T i)] {i j : ι} (h : i = j)
    (x y : T i) : Stacks.SheafOfModules.gradedCast T h (x + y) = Stacks.SheafOfModules.gradedCast T h x + Stacks.SheafOfModules.gradedCast T h y := by
  cases h
  rfl

/-- Transport along an equality of indices commutes with a scalar action. -/
theorem _root_.Stacks.SheafOfModules.gradedCast_smul {ι : Type*} (T : ι → Type*) {S : Type*} [∀ i, SMul S (T i)] {i j : ι}
    (h : i = j) (r : S) (x : T i) : Stacks.SheafOfModules.gradedCast T h (r • x) = r • Stacks.SheafOfModules.gradedCast T h x := by
  cases h
  rfl

/-- A transported term is heterogeneously equal to the term it came from. -/
theorem _root_.Stacks.SheafOfModules.gradedCast_heq {ι : Type*} (T : ι → Type*) {i j : ι} (h : i = j) (x : T i) :
    Stacks.SheafOfModules.gradedCast T h x ≍ x := by
  cases h
  rfl

/-- Transport along two equalities of indices is transport along their composite. -/
theorem _root_.Stacks.SheafOfModules.gradedCast_trans {ι : Type*} (T : ι → Type*) {i j k : ι} (h : i = j) (h' : j = k)
    (x : T i) : Stacks.SheafOfModules.gradedCast T h' (Stacks.SheafOfModules.gradedCast T h x) = Stacks.SheafOfModules.gradedCast T (h.trans h') x := by
  cases h
  cases h'
  rfl

/-- Transport along an equality of indices does not depend on the proof. -/
theorem _root_.Stacks.SheafOfModules.gradedCast_proof_irrel {ι : Type*} (T : ι → Type*) {i j : ι} (h h' : i = j) (x : T i) :
    Stacks.SheafOfModules.gradedCast T h x = Stacks.SheafOfModules.gradedCast T h' x := by
  cases h
  rfl

/-- A dependent function applied to heterogeneously equal arguments gives heterogeneously
equal values. -/
theorem _root_.Stacks.SheafOfModules.heq_dependent_apply {ι : Type*} {B D : ι → Type*} (f : ∀ i, B i → D i) {i j : ι}
    (h : i = j) {x : B i} {y : B j} (hx : x ≍ y) : f i x ≍ f j y := by
  subst h
  exact heq_of_eq (congrArg (f i) (eq_of_heq hx))

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- A sheaf of differential graded algebras over a sheaf of rings on a site. -/
@[stacks 0FRF "sheaves of differential graded algebras"]
structure _root_.Stacks.SheafOfModules.DifferentialGradedAlgebra (R : Sheaf J RingCat.{t}) where
  /-- The underlying cochain complex of sheaves of modules. -/
  complex : CochainComplex (SheafOfModules.{a} R) ℤ
  /-- Graded multiplication, bilinear over the sheaf of rings and natural on the site. -/
  mul : ∀ n i : ℤ, Stacks.SheafOfModules.BilinearMap (complex.X n) (complex.X i) (complex.X (n + i))
  /-- The global multiplicative identity in degree zero. -/
  one : (complex.X 0).sections
  /-- Multiplication is associative. -/
  mul_assoc : ∀ (n i j : ℤ) (U : Cᵒᵖ) (x : (complex.X n).val.obj U)
      (y : (complex.X i).val.obj U) (z : (complex.X j).val.obj U),
    HEq ((mul (n + i) j).app U ((mul n i).app U x y) z)
      ((mul n (i + j)).app U x ((mul i j).app U y z))
  /-- The global unit is a left identity. -/
  one_mul : ∀ (n : ℤ) (U : Cᵒᵖ) (x : (complex.X n).val.obj U),
    HEq ((mul 0 n).app U (one.eval U) x) x
  /-- The global unit is a right identity. -/
  mul_one : ∀ (n : ℤ) (U : Cᵒᵖ) (x : (complex.X n).val.obj U),
    HEq ((mul n 0).app U x (one.eval U)) x
  /-- The differential satisfies the signed graded Leibniz rule. -/
  leibniz : ∀ (n i : ℤ) (U : Cᵒᵖ) (x : (complex.X n).val.obj U)
      (y : (complex.X i).val.obj U),
    (complex.d (n + i) (n + i + 1)).val.app U ((mul n i).app U x y) =
      Stacks.SheafOfModules.gradedCast (fun q ↦ (complex.X q).val.obj U) (add_right_comm n 1 i)
          ((mul (n + 1) i).app U ((complex.d n (n + 1)).val.app U x) y) +
        (Int.negOnePow n : ℤ) •
          Stacks.SheafOfModules.gradedCast (fun q ↦ (complex.X q).val.obj U) (add_assoc n i 1).symm
            ((mul n (i + 1)).app U x ((complex.d i (i + 1)).val.app U y))

namespace DifferentialGradedAlgebra

variable (A : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R)

/-- The underlying sheaf of graded algebras. -/
@[implicit_reducible]
def _root_.Stacks.SheafOfModules.DifferentialGradedAlgebra.toGradedAlgebra : Stacks.SheafOfModules.GradedAlgebra.{t, a} R where
  piece := A.complex.X
  mul := A.mul
  one := A.one
  mul_assoc := A.mul_assoc
  one_mul := A.one_mul
  mul_one := A.mul_one

/-- The degree-`n` piece of the underlying graded algebra is the degree-`n` term of the complex. -/
@[simp] theorem _root_.Stacks.SheafOfModules.DifferentialGradedAlgebra.toGradedAlgebra_piece (n : ℤ) : A.toGradedAlgebra.piece n = A.complex.X n := rfl
/-- The multiplication of the underlying graded algebra is that of `A`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.DifferentialGradedAlgebra.toGradedAlgebra_mul (n i : ℤ) : A.toGradedAlgebra.mul n i = A.mul n i := rfl
/-- The unit of the underlying graded algebra is that of `A`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.DifferentialGradedAlgebra.toGradedAlgebra_one : A.toGradedAlgebra.one = A.one := rfl

/-- The unit of a sheaf of differential graded algebras is closed. -/
theorem _root_.Stacks.SheafOfModules.DifferentialGradedAlgebra.one_closed (U : Cᵒᵖ) :
    (A.complex.d 0 1).val.app U (A.one.eval U) = 0 := by
  have hunit : (A.mul 0 0).app U (A.one.eval U) (A.one.eval U) = A.one.eval U :=
    eq_of_heq (A.mul_one 0 U (A.one.eval U))
  have hc1 : ∀ x : (A.complex.X (0 + 1 + 0)).val.obj U,
      Stacks.SheafOfModules.gradedCast (fun q ↦ (A.complex.X q).val.obj U) (add_right_comm (0 : ℤ) 1 0) x = x :=
    fun _ => rfl
  have hc2 : ∀ x : (A.complex.X (0 + (0 + 1))).val.obj U,
      Stacks.SheafOfModules.gradedCast (fun q ↦ (A.complex.X q).val.obj U) (add_assoc (0 : ℤ) 0 1).symm x = x :=
    fun _ => rfl
  have e1 : (A.mul (0 + 1) 0).app U ((A.complex.d 0 (0 + 1)).val.app U (A.one.eval U))
      (A.one.eval U) = (A.complex.d 0 1).val.app U (A.one.eval U) :=
    eq_of_heq (A.mul_one 1 U ((A.complex.d 0 1).val.app U (A.one.eval U)))
  have e2 : (A.mul 0 (0 + 1)).app U (A.one.eval U)
      ((A.complex.d 0 (0 + 1)).val.app U (A.one.eval U))
      = (A.complex.d 0 1).val.app U (A.one.eval U) :=
    eq_of_heq (A.one_mul 1 U ((A.complex.d 0 1).val.app U (A.one.eval U)))
  have hl := A.leibniz 0 0 U (A.one.eval U) (A.one.eval U)
  rw [hunit, hc1, hc2, e1, e2, Int.negOnePow_zero] at hl
  rw [Units.val_one, one_zsmul] at hl
  simpa using hl.symm

end DifferentialGradedAlgebra
end SheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- A right differential graded module over a sheaf of differential graded algebras. -/
@[stacks 0FRI "right differential graded modules"]
structure _root_.Stacks.SheafOfModules.DifferentialGradedModule (A : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R) where
  /-- The underlying cochain complex of sheaves of modules. -/
  complex : CochainComplex (SheafOfModules.{m} R) ℤ
  /-- The right action of homogeneous sections of the algebra. -/
  mul : ∀ n i : ℤ, Stacks.SheafOfModules.BilinearMap (complex.X n) (A.complex.X i) (complex.X (n + i))
  /-- The right action is associative with multiplication in the algebra. -/
  mul_assoc : ∀ (n i j : ℤ) (U : Cᵒᵖ) (x : (complex.X n).val.obj U)
      (y : (A.complex.X i).val.obj U) (z : (A.complex.X j).val.obj U),
    HEq ((mul (n + i) j).app U ((mul n i).app U x y) z)
      ((mul n (i + j)).app U x ((A.mul i j).app U y z))
  /-- The unit of the algebra acts as the identity. -/
  mul_one : ∀ (n : ℤ) (U : Cᵒᵖ) (x : (complex.X n).val.obj U),
    HEq ((mul n 0).app U x (A.one.eval U)) x
  /-- The differential satisfies the signed right-module Leibniz rule. -/
  leibniz : ∀ (n i : ℤ) (U : Cᵒᵖ) (x : (complex.X n).val.obj U)
      (y : (A.complex.X i).val.obj U),
    (complex.d (n + i) (n + i + 1)).val.app U ((mul n i).app U x y) =
      Stacks.SheafOfModules.gradedCast (fun q ↦ (complex.X q).val.obj U) (add_right_comm n 1 i)
          ((mul (n + 1) i).app U ((complex.d n (n + 1)).val.app U x) y) +
        (Int.negOnePow n : ℤ) •
          Stacks.SheafOfModules.gradedCast (fun q ↦ (complex.X q).val.obj U) (add_assoc n i 1).symm
            ((mul n (i + 1)).app U x ((A.complex.d i (i + 1)).val.app U y))

namespace DifferentialGradedModule

variable {A : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R}

/-- A morphism of right differential graded modules. -/
@[stacks 0FRI "homomorphisms of differential graded modules"]
structure _root_.Stacks.SheafOfModules.DifferentialGradedModule.Hom (M N : Stacks.SheafOfModules.DifferentialGradedModule.{t, a, m} A) where
  /-- The underlying morphism of cochain complexes. -/
  toHomologicalComplex : M.complex ⟶ N.complex
  /-- The complex morphism commutes with the right action. -/
  map_mul : ∀ (n i : ℤ) (U : Cᵒᵖ) (x : (M.complex.X n).val.obj U)
      (y : (A.complex.X i).val.obj U),
    (toHomologicalComplex.f (n + i)).val.app U ((M.mul n i).app U x y) =
      (N.mul n i).app U ((toHomologicalComplex.f n).val.app U x) y

/-- Morphisms of differential graded modules agreeing in every degree are equal. -/
@[ext]
theorem _root_.Stacks.SheafOfModules.DifferentialGradedModule.Hom.ext {M N : Stacks.SheafOfModules.DifferentialGradedModule.{t, a, m} A} {f g : Stacks.SheafOfModules.DifferentialGradedModule.Hom M N}
    (h : ∀ n, f.toHomologicalComplex.f n = g.toHomologicalComplex.f n) : f = g := by
  cases f with
  | mk f hf => cases g with
    | mk g hg =>
      have hfg : f = g := HomologicalComplex.hom_ext f g h
      subst hfg; rfl

/-- The identity morphism of a differential graded module. -/
def _root_.Stacks.SheafOfModules.DifferentialGradedModule.Hom.id (M : Stacks.SheafOfModules.DifferentialGradedModule.{t, a, m} A) : Stacks.SheafOfModules.DifferentialGradedModule.Hom M M where
  toHomologicalComplex := 𝟙 M.complex
  map_mul _ _ _ _ _ := rfl

/-- Composition of morphisms of differential graded modules. -/
def _root_.Stacks.SheafOfModules.DifferentialGradedModule.Hom.comp {M N P : Stacks.SheafOfModules.DifferentialGradedModule.{t, a, m} A} (f : Stacks.SheafOfModules.DifferentialGradedModule.Hom M N) (g : Stacks.SheafOfModules.DifferentialGradedModule.Hom N P) :
    Stacks.SheafOfModules.DifferentialGradedModule.Hom M P where
  toHomologicalComplex := f.toHomologicalComplex ≫ g.toHomologicalComplex
  map_mul n i U x y := by
    change (g.toHomologicalComplex.f (n + i)).val.app U
      ((f.toHomologicalComplex.f (n + i)).val.app U ((M.mul n i).app U x y)) = _
    rw [f.map_mul, g.map_mul]; rfl

/-- The category of right differential graded modules over `A`. -/
instance _root_.Stacks.SheafOfModules.DifferentialGradedModule.instCategory : Category (Stacks.SheafOfModules.DifferentialGradedModule.{t, a, m} A) where
  Hom := Stacks.SheafOfModules.DifferentialGradedModule.Hom
  id := Stacks.SheafOfModules.DifferentialGradedModule.Hom.id
  comp := Stacks.SheafOfModules.DifferentialGradedModule.Hom.comp
  id_comp f := Stacks.SheafOfModules.DifferentialGradedModule.Hom.ext fun n => by simp [Stacks.SheafOfModules.DifferentialGradedModule.Hom.comp, Stacks.SheafOfModules.DifferentialGradedModule.Hom.id]
  comp_id f := Stacks.SheafOfModules.DifferentialGradedModule.Hom.ext fun n => by simp [Stacks.SheafOfModules.DifferentialGradedModule.Hom.comp, Stacks.SheafOfModules.DifferentialGradedModule.Hom.id]
  assoc f g h := Stacks.SheafOfModules.DifferentialGradedModule.Hom.ext fun n => by simp [Stacks.SheafOfModules.DifferentialGradedModule.Hom.comp]

/-- The identity morphism is the identity in every degree. -/
@[simp] theorem _root_.Stacks.SheafOfModules.DifferentialGradedModule.id_f (M : Stacks.SheafOfModules.DifferentialGradedModule.{t, a, m} A) (n : ℤ) :
    (𝟙 M : M ⟶ M).toHomologicalComplex.f n = 𝟙 _ := rfl

/-- A composite of morphisms is the composite in every degree. -/
@[simp] theorem _root_.Stacks.SheafOfModules.DifferentialGradedModule.comp_f {M N P : Stacks.SheafOfModules.DifferentialGradedModule.{t, a, m} A} (f : M ⟶ N) (g : N ⟶ P)
    (n : ℤ) : (f ≫ g).toHomologicalComplex.f n =
      f.toHomologicalComplex.f n ≫ g.toHomologicalComplex.f n := rfl

end DifferentialGradedModule

/-- Forget the differential of a right differential graded module. -/
def _root_.Stacks.SheafOfModules.forgetToGradedModule (A : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R) :
    Stacks.SheafOfModules.DifferentialGradedModule.{t, a, m} A ⥤ Stacks.SheafOfModules.GradedModule.{t, a, m} A.toGradedAlgebra where
  obj M :=
    { piece := M.complex.X
      smul := fun n i U => (M.mul n i).app U
      smul_smul_left := fun n i U r x y => (M.mul n i).map_smul_left U r x y
      smul_smul_right := fun n i U r x y => (M.mul n i).map_smul_right U r x y
      smul_naturality := fun n i {_ _} f x y => (M.mul n i).naturality f x y
      smul_mul := M.mul_assoc
      smul_one := M.mul_one }
  map f := { app := fun n => f.toHomologicalComplex.f n, map_smul := f.map_mul }
  map_id _ := Stacks.SheafOfModules.GradedModule.Hom.ext fun _ => rfl
  map_comp _ _ := Stacks.SheafOfModules.GradedModule.Hom.ext fun _ => rfl

/-- The degree-`n` piece of the forgotten module is the degree-`n` term of the complex. -/
@[simp] theorem _root_.Stacks.SheafOfModules.forgetToGradedModule_obj_piece (A : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R)
    (M : Stacks.SheafOfModules.DifferentialGradedModule.{t, a, m} A) (n : ℤ) :
    ((Stacks.SheafOfModules.forgetToGradedModule A).obj M).piece n = M.complex.X n := rfl

/-- The degree-`n` component of the forgotten morphism is that of the complex morphism. -/
@[simp] theorem _root_.Stacks.SheafOfModules.forgetToGradedModule_map_app (A : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R)
    {M N : Stacks.SheafOfModules.DifferentialGradedModule.{t, a, m} A} (f : M ⟶ N) (n : ℤ) :
    ((Stacks.SheafOfModules.forgetToGradedModule A).map f).app n = f.toHomologicalComplex.f n := rfl

namespace GradedModule
variable {A' : Stacks.SheafOfModules.GradedAlgebra.{t, a} R}

/-- Transporting the module argument of the action along an equality of degrees. -/
theorem _root_.Stacks.SheafOfModules.GradedModule.smul_gradedCast_left (N : Stacks.SheafOfModules.GradedModule.{t, a, m} A') {n n' i : ℤ} (h : n = n')
    (U : Cᵒᵖ) (x : (N.piece n).val.obj U) (y : (A'.piece i).val.obj U) :
    N.smul n' i U (Stacks.SheafOfModules.gradedCast (fun q ↦ (N.piece q).val.obj U) h x) y
      = Stacks.SheafOfModules.gradedCast (fun q ↦ (N.piece q).val.obj U) (by rw [h]) (N.smul n i U x y) := by
  subst h; rfl

/-- Transporting the algebra argument of the action along an equality of degrees. -/
theorem _root_.Stacks.SheafOfModules.GradedModule.smul_gradedCast_right (N : Stacks.SheafOfModules.GradedModule.{t, a, m} A') {n i i' : ℤ} (h : i = i')
    (U : Cᵒᵖ) (x : (N.piece n).val.obj U) (y : (A'.piece i).val.obj U) :
    N.smul n i' U x (Stacks.SheafOfModules.gradedCast (fun q ↦ (A'.piece q).val.obj U) h y)
      = Stacks.SheafOfModules.gradedCast (fun q ↦ (N.piece q).val.obj U) (by rw [h]) (N.smul n i U x y) := by
  subst h; rfl

end GradedModule
end SheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- Transport of sections along an equality of degrees, as an additive map. -/
def _root_.Stacks.SheafOfModules.castHom (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) (U : Cᵒᵖ) :
    (X i).val.obj U →+ (X j).val.obj U := by subst h; exact AddMonoidHom.id _

/-- `castHom` is `gradedCast` on sections. -/
theorem _root_.Stacks.SheafOfModules.castHom_apply (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) (U : Cᵒᵖ)
    (x : (X i).val.obj U) :
    Stacks.SheafOfModules.castHom X h U x = Stacks.SheafOfModules.gradedCast (fun q ↦ (X q).val.obj U) h x := by subst h; rfl

/-- Transport along an equality of degrees is linear over the sheaf of rings. -/
theorem _root_.Stacks.SheafOfModules.castHom_smul (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) (U : Cᵒᵖ)
    (r : R.obj.obj U) (x : (X i).val.obj U) :
    Stacks.SheafOfModules.castHom X h U (r • x) = r • Stacks.SheafOfModules.castHom X h U x := by subst h; rfl

/-- Transport along an equality of degrees commutes with restriction. -/
theorem _root_.Stacks.SheafOfModules.castHom_naturality (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) {U V : Cᵒᵖ}
    (g : U ⟶ V) (x : (X i).val.obj U) :
    (X j).val.map g (Stacks.SheafOfModules.castHom X h U x) = Stacks.SheafOfModules.castHom X h V ((X i).val.map g x) := by subst h; rfl

/-- Restriction of sections commutes with integer multiples. -/
theorem _root_.Stacks.SheafOfModules.map_zsmul_sections (X : SheafOfModules.{m} R) {U V : Cᵒᵖ} (g : U ⟶ V) (k : ℤ)
    (x : X.val.obj U) : X.val.map g (k • x) = k • X.val.map g x :=
  (X.val.map g).hom.toAddMonoidHom.map_zsmul k x

/-- Transport along `rfl` is the identity. -/
theorem _root_.Stacks.SheafOfModules.castHom_rfl (X : ℤ → SheafOfModules.{m} R) {i : ℤ} (U : Cᵒᵖ)
    (x : (X i).val.obj U) : Stacks.SheafOfModules.castHom X (rfl : i = i) U x = x := rfl

/-- A transported section is heterogeneously equal to the section it came from. -/
theorem _root_.Stacks.SheafOfModules.heq_castHom (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) (U : Cᵒᵖ)
    (x : (X i).val.obj U) : HEq (Stacks.SheafOfModules.castHom X h U x) x := by subst h; rfl

namespace Cofree

variable {A : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R} (N : Stacks.SheafOfModules.GradedModule.{t, a, m} A.toGradedAlgebra)

/-- The degree-`n` piece of the cofree differential graded module on a graded module. -/
noncomputable abbrev _root_.Stacks.SheafOfModules.Cofree.piece (n : ℤ) : SheafOfModules.{m} R := N.piece n ⊞ N.piece (n + 1)

/-- The `Nᵏ` coordinate of a section of the degree-`k` piece of the cofree module. -/
noncomputable abbrev _root_.Stacks.SheafOfModules.Cofree.coordFst (k : ℤ) (U : Cᵒᵖ) := Stacks.SheafOfModules.biprodFst (N.piece k) (N.piece (k + 1)) U
/-- The `Nᵏ⁺¹` coordinate of a section of the degree-`k` piece of the cofree module. -/
noncomputable abbrev _root_.Stacks.SheafOfModules.Cofree.coordSnd (k : ℤ) (U : Cᵒᵖ) := Stacks.SheafOfModules.biprodSnd (N.piece k) (N.piece (k + 1)) U
/-- The inclusion of sections of `Nᵏ` into the degree-`k` piece of the cofree module. -/
noncomputable abbrev _root_.Stacks.SheafOfModules.Cofree.coordInl (k : ℤ) (U : Cᵒᵖ) := Stacks.SheafOfModules.biprodInl (N.piece k) (N.piece (k + 1)) U
/-- The inclusion of sections of `Nᵏ⁺¹` into the degree-`k` piece of the cofree module. -/
noncomputable abbrev _root_.Stacks.SheafOfModules.Cofree.coordInr (k : ℤ) (U : Cᵒᵖ) := Stacks.SheafOfModules.biprodInr (N.piece k) (N.piece (k + 1)) U

/-- Sections of a piece of the cofree module are determined by their two coordinates. -/
theorem _root_.Stacks.SheafOfModules.Cofree.sections_ext {k : ℤ} (U : Cᵒᵖ) {ξ η : (Stacks.SheafOfModules.Cofree.piece N k).val.obj U}
    (h₁ : Stacks.SheafOfModules.Cofree.coordFst N k U ξ = Stacks.SheafOfModules.Cofree.coordFst N k U η) (h₂ : Stacks.SheafOfModules.Cofree.coordSnd N k U ξ = Stacks.SheafOfModules.Cofree.coordSnd N k U η) : ξ = η :=
  Stacks.SheafOfModules.biprodSections_ext _ _ U h₁ h₂

/-- Two sections in propositionally equal degrees agree as soon as their coordinates do. -/
theorem _root_.Stacks.SheafOfModules.Cofree.heq_of_coords {k k' : ℤ} (h : k = k') (U : Cᵒᵖ)
    (ξ : (Stacks.SheafOfModules.Cofree.piece N k).val.obj U) (ξ' : (Stacks.SheafOfModules.Cofree.piece N k').val.obj U)
    (h₁ : HEq (Stacks.SheafOfModules.Cofree.coordFst N k U ξ) (Stacks.SheafOfModules.Cofree.coordFst N k' U ξ'))
    (h₂ : HEq (Stacks.SheafOfModules.Cofree.coordSnd N k U ξ) (Stacks.SheafOfModules.Cofree.coordSnd N k' U ξ')) :
    HEq ξ ξ' := by
  subst h
  exact heq_of_eq (Stacks.SheafOfModules.Cofree.sections_ext N U (eq_of_heq h₁) (eq_of_heq h₂))

/-- The differential of the cofree module: it sends `(x, y)` in degree `n` to `(y, 0)`. -/
noncomputable def _root_.Stacks.SheafOfModules.Cofree.d (n : ℤ) : Stacks.SheafOfModules.Cofree.piece N n ⟶ Stacks.SheafOfModules.Cofree.piece N (n + 1) := biprod.snd ≫ biprod.inl

/-- The differential of the cofree module squares to zero. -/
theorem _root_.Stacks.SheafOfModules.Cofree.d_d (n : ℤ) : Stacks.SheafOfModules.Cofree.d N n ≫ Stacks.SheafOfModules.Cofree.d N (n + 1) = 0 := by
  simp only [Stacks.SheafOfModules.Cofree.d, Category.assoc, biprod.inl_snd_assoc, zero_comp, comp_zero]

/-- The first coordinate of `d (x, y)` is `y`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.Cofree.coordFst_d (n : ℤ) (U : Cᵒᵖ) (ξ : (Stacks.SheafOfModules.Cofree.piece N n).val.obj U) :
    Stacks.SheafOfModules.Cofree.coordFst N (n + 1) U (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.d N n) U ξ) = Stacks.SheafOfModules.Cofree.coordSnd N n U ξ :=
  Stacks.SheafOfModules.biprodFst_inl _ _ U _

/-- The second coordinate of `d (x, y)` is zero. -/
@[simp] theorem _root_.Stacks.SheafOfModules.Cofree.coordSnd_d (n : ℤ) (U : Cᵒᵖ) (ξ : (Stacks.SheafOfModules.Cofree.piece N n).val.obj U) :
    Stacks.SheafOfModules.Cofree.coordSnd N (n + 1) U (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.d N n) U ξ) = 0 :=
  Stacks.SheafOfModules.biprodSnd_inl _ _ U _

/-- The underlying cochain complex of the cofree differential graded module. -/
noncomputable def _root_.Stacks.SheafOfModules.Cofree.complex : CochainComplex (SheafOfModules.{m} R) ℤ :=
  CochainComplex.of (Stacks.SheafOfModules.Cofree.piece N) (Stacks.SheafOfModules.Cofree.d N) (Stacks.SheafOfModules.Cofree.d_d N)

/-- The differential of the algebra on sections, as an additive map. -/
noncomputable abbrev _root_.Stacks.SheafOfModules.Cofree.algD (i : ℤ) (U : Cᵒᵖ) := Stacks.Root.SheafOfModules.homSections (A.complex.d i (i + 1)) U

/-- The action of a homogeneous algebra section `a` of degree `i` on the cofree module, as an
additive map in the module variable: `(x, y) * a = (x a, y a + (-1)ⁿ x (d a))` in degree `n`. -/
noncomputable def _root_.Stacks.SheafOfModules.Cofree.mulHom (n i : ℤ) (U : Cᵒᵖ) (a : (A.complex.X i).val.obj U) :
    (Stacks.SheafOfModules.Cofree.piece N n).val.obj U →+ (Stacks.SheafOfModules.Cofree.piece N (n + i)).val.obj U :=
  (Stacks.SheafOfModules.Cofree.coordInl N (n + i) U).comp (((N.smul n i U).flip a).comp (Stacks.SheafOfModules.Cofree.coordFst N n U))
    + (Stacks.SheafOfModules.Cofree.coordInr N (n + i) U).comp
        ((Stacks.SheafOfModules.castHom N.piece (add_right_comm n 1 i) U).comp
            (((N.smul (n + 1) i U).flip a).comp (Stacks.SheafOfModules.Cofree.coordSnd N n U))
          + (Int.negOnePow n : ℤ) • (Stacks.SheafOfModules.castHom N.piece (add_assoc n i 1).symm U).comp
              (((N.smul n (i + 1) U).flip (Stacks.SheafOfModules.Cofree.algD i U a)).comp (Stacks.SheafOfModules.Cofree.coordFst N n U)))

/-- The action on the cofree module in coordinates. -/
theorem _root_.Stacks.SheafOfModules.Cofree.mulHom_apply (n i : ℤ) (U : Cᵒᵖ) (a : (A.complex.X i).val.obj U)
    (ξ : (Stacks.SheafOfModules.Cofree.piece N n).val.obj U) :
    Stacks.SheafOfModules.Cofree.mulHom N n i U a ξ
      = Stacks.SheafOfModules.Cofree.coordInl N (n + i) U (N.smul n i U (Stacks.SheafOfModules.Cofree.coordFst N n U ξ) a)
        + Stacks.SheafOfModules.Cofree.coordInr N (n + i) U
            (Stacks.SheafOfModules.castHom N.piece (add_right_comm n 1 i) U (N.smul (n + 1) i U (Stacks.SheafOfModules.Cofree.coordSnd N n U ξ) a)
              + (Int.negOnePow n : ℤ) • Stacks.SheafOfModules.castHom N.piece (add_assoc n i 1).symm U
                  (N.smul n (i + 1) U (Stacks.SheafOfModules.Cofree.coordFst N n U ξ) (Stacks.SheafOfModules.Cofree.algD i U a))) := rfl

/-- The first coordinate of `(x, y) * a` is `x a`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.Cofree.coordFst_mulHom (n i : ℤ) (U : Cᵒᵖ) (a : (A.complex.X i).val.obj U)
    (ξ : (Stacks.SheafOfModules.Cofree.piece N n).val.obj U) :
    Stacks.SheafOfModules.Cofree.coordFst N (n + i) U (Stacks.SheafOfModules.Cofree.mulHom N n i U a ξ) = N.smul n i U (Stacks.SheafOfModules.Cofree.coordFst N n U ξ) a := by
  rw [Stacks.SheafOfModules.Cofree.mulHom_apply, map_add, Stacks.SheafOfModules.biprodFst_inl, Stacks.SheafOfModules.biprodFst_inr, add_zero]

/-- The second coordinate of `(x, y) * a` in degree `n` is `y a + (-1)ⁿ x (d a)`. -/
@[simp] theorem _root_.Stacks.SheafOfModules.Cofree.coordSnd_mulHom (n i : ℤ) (U : Cᵒᵖ) (a : (A.complex.X i).val.obj U)
    (ξ : (Stacks.SheafOfModules.Cofree.piece N n).val.obj U) :
    Stacks.SheafOfModules.Cofree.coordSnd N (n + i) U (Stacks.SheafOfModules.Cofree.mulHom N n i U a ξ) =
      Stacks.SheafOfModules.castHom N.piece (add_right_comm n 1 i) U (N.smul (n + 1) i U (Stacks.SheafOfModules.Cofree.coordSnd N n U ξ) a)
        + (Int.negOnePow n : ℤ) • Stacks.SheafOfModules.castHom N.piece (add_assoc n i 1).symm U
            (N.smul n (i + 1) U (Stacks.SheafOfModules.Cofree.coordFst N n U ξ) (Stacks.SheafOfModules.Cofree.algD i U a)) := by
  rw [Stacks.SheafOfModules.Cofree.mulHom_apply, map_add, Stacks.SheafOfModules.biprodSnd_inl, Stacks.SheafOfModules.biprodSnd_inr, zero_add]

/-- Transport along two equalities of degrees is transport along their composite. -/
theorem _root_.Stacks.SheafOfModules.Cofree.castHom_castHom (X : ℤ → SheafOfModules.{m} R) {i j k : ℤ} (h : i = j) (h' : j = k)
    (U : Cᵒᵖ) (x : (X i).val.obj U) :
    Stacks.SheafOfModules.castHom X h' U (Stacks.SheafOfModules.castHom X h U x) = Stacks.SheafOfModules.castHom X (h.trans h') U x := by
  subst h; subst h'; rfl

/-- Heterogeneously equal sections transported into a common degree are equal. -/
theorem _root_.Stacks.SheafOfModules.Cofree.castHom_eq_castHom {X : ℤ → SheafOfModules.{m} R} {i i' k : ℤ} (h : i = k) (h' : i' = k)
    (U : Cᵒᵖ) {x : (X i).val.obj U} {y : (X i').val.obj U} (hxy : HEq x y) :
    Stacks.SheafOfModules.castHom X h U x = Stacks.SheafOfModules.castHom X h' U y :=
  eq_of_heq ((Stacks.SheafOfModules.heq_castHom X h U x).trans (hxy.trans (Stacks.SheafOfModules.heq_castHom X h' U y).symm))

/-- A section is heterogeneously equal to any section equal to its transport. -/
theorem _root_.Stacks.SheafOfModules.Cofree.heq_of_castHom_eq {X : ℤ → SheafOfModules.{m} R} {i j : ℤ} (h : i = j) (U : Cᵒᵖ)
    {x : (X i).val.obj U} {y : (X j).val.obj U} (hxy : Stacks.SheafOfModules.castHom X h U x = y) : HEq x y :=
  (Stacks.SheafOfModules.heq_castHom X h U x).symm.trans (heq_of_eq hxy)

/-- Transport along an equality of degrees preserves zero. -/
theorem _root_.Stacks.SheafOfModules.Cofree.castHom_zero (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) (U : Cᵒᵖ) :
    Stacks.SheafOfModules.castHom X h U 0 = 0 := map_zero _

/-- Transporting the module argument of the action along an equality of degrees. -/
theorem _root_.Stacks.SheafOfModules.Cofree.smul_castHom_left {A' : Stacks.SheafOfModules.GradedAlgebra.{t, a} R} (N : Stacks.SheafOfModules.GradedModule.{t, a, m} A')
    {n n' i : ℤ} (h : n = n') (U : Cᵒᵖ) (x : (N.piece n).val.obj U)
    (y : (A'.piece i).val.obj U) :
    N.smul n' i U (Stacks.SheafOfModules.castHom N.piece h U x) y
      = Stacks.SheafOfModules.castHom N.piece (by rw [h]) U (N.smul n i U x y) := by
  subst h; rfl

/-- Transporting the algebra argument of the action along an equality of degrees. -/
theorem _root_.Stacks.SheafOfModules.Cofree.smul_castHom_right {A' : Stacks.SheafOfModules.GradedAlgebra.{t, a} R} (N : Stacks.SheafOfModules.GradedModule.{t, a, m} A')
    {n i i' : ℤ} (h : i = i') (U : Cᵒᵖ) (x : (N.piece n).val.obj U)
    (y : (A'.piece i).val.obj U) :
    N.smul n i' U x (Stacks.SheafOfModules.castHom A'.piece h U y)
      = Stacks.SheafOfModules.castHom N.piece (by rw [h]) U (N.smul n i U x y) := by
  subst h; rfl

/-- The first coordinate commutes with transport along an equality of degrees. -/
theorem _root_.Stacks.SheafOfModules.Cofree.coordFst_castHom {k k' : ℤ} (h : k = k') (U : Cᵒᵖ) (ζ : (Stacks.SheafOfModules.Cofree.piece N k).val.obj U) :
    Stacks.SheafOfModules.Cofree.coordFst N k' U (Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.Cofree.piece N) h U ζ) = Stacks.SheafOfModules.castHom N.piece h U (Stacks.SheafOfModules.Cofree.coordFst N k U ζ) := by
  subst h; rfl

/-- The second coordinate commutes with transport along an equality of degrees. -/
theorem _root_.Stacks.SheafOfModules.Cofree.coordSnd_castHom {k k' : ℤ} (h : k = k') (U : Cᵒᵖ) (ζ : (Stacks.SheafOfModules.Cofree.piece N k).val.obj U) :
    Stacks.SheafOfModules.Cofree.coordSnd N k' U (Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.Cofree.piece N) h U ζ)
      = Stacks.SheafOfModules.castHom N.piece (by rw [h]) U (Stacks.SheafOfModules.Cofree.coordSnd N k U ζ) := by
  subst h; rfl

/-- The differential of the algebra is square-zero on sections. -/
theorem _root_.Stacks.SheafOfModules.Cofree.algD_algD (i : ℤ) (U : Cᵒᵖ) (x : (A.complex.X i).val.obj U) :
    Stacks.SheafOfModules.Cofree.algD (i + 1) U (Stacks.SheafOfModules.Cofree.algD i U x) = 0 := by
  have h := Stacks.SheafOfModules.homSections_congr (A.complex.d_comp_d i (i + 1) (i + 1 + 1)) U x
  rw [Stacks.SheafOfModules.homSections_comp] at h
  exact h.trans (Stacks.SheafOfModules.homSections_zero U x)

/-- Transport in the algebra argument, with the algebra's own degree family. -/
theorem _root_.Stacks.SheafOfModules.Cofree.smul_castHom_algebra {i i' : ℤ} (n : ℤ) (h : i = i') (U : Cᵒᵖ)
    (x : (N.piece n).val.obj U) (y : (A.complex.X i).val.obj U) :
    N.smul n i' U x (Stacks.SheafOfModules.castHom A.complex.X h U y)
      = Stacks.SheafOfModules.castHom N.piece (by rw [h]) U (N.smul n i U x y) := by
  subst h; rfl

/-- The unit of the algebra acts as the identity on the cofree module. -/
theorem _root_.Stacks.SheafOfModules.Cofree.mulHom_one (n : ℤ) (U : Cᵒᵖ) (ξ : (Stacks.SheafOfModules.Cofree.piece N n).val.obj U) :
    HEq (Stacks.SheafOfModules.Cofree.mulHom N n 0 U (A.one.eval U) ξ) ξ := by
  refine Stacks.SheafOfModules.Cofree.heq_of_coords N (add_zero n) U _ _ ?_ ?_
  · rw [Stacks.SheafOfModules.Cofree.coordFst_mulHom]
    exact N.smul_one n U (Stacks.SheafOfModules.Cofree.coordFst N n U ξ)
  · rw [Stacks.SheafOfModules.Cofree.coordSnd_mulHom]
    rw [show Stacks.SheafOfModules.Cofree.algD (A := A) 0 U (A.one.eval U) = 0 from A.one_closed U]
    simp only [map_zero, smul_zero, add_zero]
    exact HEq.trans (Stacks.SheafOfModules.heq_castHom _ _ _ _) (N.smul_one (n + 1) U (Stacks.SheafOfModules.Cofree.coordSnd N n U ξ))

/-- The action on the cofree module is associative. -/
theorem _root_.Stacks.SheafOfModules.Cofree.mulHom_assoc (n i j : ℤ) (U : Cᵒᵖ) (ξ : (Stacks.SheafOfModules.Cofree.piece N n).val.obj U)
    (a : (A.complex.X i).val.obj U) (b : (A.complex.X j).val.obj U) :
    HEq (Stacks.SheafOfModules.Cofree.mulHom N (n + i) j U b (Stacks.SheafOfModules.Cofree.mulHom N n i U a ξ))
        (Stacks.SheafOfModules.Cofree.mulHom N n (i + j) U ((A.mul i j).app U a b) ξ) := by
  refine Stacks.SheafOfModules.Cofree.heq_of_coords N (add_assoc n i j) U _ _ ?_ ?_
  · rw [Stacks.SheafOfModules.Cofree.coordFst_mulHom, Stacks.SheafOfModules.Cofree.coordFst_mulHom, Stacks.SheafOfModules.Cofree.coordFst_mulHom]
    exact N.smul_mul n i j U (Stacks.SheafOfModules.Cofree.coordFst N n U ξ) a b
  · rw [Stacks.SheafOfModules.Cofree.coordSnd_mulHom, Stacks.SheafOfModules.Cofree.coordSnd_mulHom, Stacks.SheafOfModules.Cofree.coordFst_mulHom, Stacks.SheafOfModules.Cofree.coordSnd_mulHom]
    simp only [Stacks.SheafOfModules.Cofree.algD, Stacks.SheafOfModules.homSections_apply]
    rw [A.leibniz i j U a b]
    simp only [← Stacks.SheafOfModules.castHom_apply, map_add, map_zsmul, AddMonoidHom.add_apply,
      AddMonoidHom.coe_smul, Pi.smul_apply, Stacks.SheafOfModules.Cofree.smul_castHom_left, Stacks.SheafOfModules.Cofree.smul_castHom_algebra,
      Stacks.SheafOfModules.Cofree.castHom_castHom]
    refine Stacks.SheafOfModules.Cofree.heq_of_castHom_eq (by omega : n + i + j + 1 = n + (i + j) + 1) U ?_
    simp only [map_add, map_zsmul, Stacks.SheafOfModules.Cofree.castHom_castHom, smul_add, smul_smul, add_assoc]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
    · exact Stacks.SheafOfModules.Cofree.castHom_eq_castHom _ _ U (N.smul_mul (n + 1) i j U _ a b)
    · exact congrArg _ (Stacks.SheafOfModules.Cofree.castHom_eq_castHom _ _ U (N.smul_mul n (i + 1) j U _ _ b))
    · rw [Int.negOnePow_add, Units.val_mul]
      exact congrArg _ (Stacks.SheafOfModules.Cofree.castHom_eq_castHom _ _ U (N.smul_mul n i (j + 1) U _ a _))

/-- The first coordinate is linear over the sheaf of rings. -/
@[simp] theorem _root_.Stacks.SheafOfModules.Cofree.coordFst_smul (k : ℤ) (U : Cᵒᵖ) (r : R.obj.obj U) (ζ : (Stacks.SheafOfModules.Cofree.piece N k).val.obj U) :
    Stacks.SheafOfModules.Cofree.coordFst N k U (r • ζ) = r • Stacks.SheafOfModules.Cofree.coordFst N k U ζ := Stacks.SheafOfModules.homSections_smul _ _ _ _

/-- The second coordinate is linear over the sheaf of rings. -/
@[simp] theorem _root_.Stacks.SheafOfModules.Cofree.coordSnd_smul (k : ℤ) (U : Cᵒᵖ) (r : R.obj.obj U) (ζ : (Stacks.SheafOfModules.Cofree.piece N k).val.obj U) :
    Stacks.SheafOfModules.Cofree.coordSnd N k U (r • ζ) = r • Stacks.SheafOfModules.Cofree.coordSnd N k U ζ := Stacks.SheafOfModules.homSections_smul _ _ _ _

/-- The first coordinate commutes with restriction. -/
theorem _root_.Stacks.SheafOfModules.Cofree.coordFst_map (k : ℤ) {U V : Cᵒᵖ} (g : U ⟶ V) (ζ : (Stacks.SheafOfModules.Cofree.piece N k).val.obj U) :
    Stacks.SheafOfModules.Cofree.coordFst N k V ((Stacks.SheafOfModules.Cofree.piece N k).val.map g ζ) = (N.piece k).val.map g (Stacks.SheafOfModules.Cofree.coordFst N k U ζ) :=
  (Stacks.SheafOfModules.homSections_naturality _ g ζ).symm

/-- The second coordinate commutes with restriction. -/
theorem _root_.Stacks.SheafOfModules.Cofree.coordSnd_map (k : ℤ) {U V : Cᵒᵖ} (g : U ⟶ V) (ζ : (Stacks.SheafOfModules.Cofree.piece N k).val.obj U) :
    Stacks.SheafOfModules.Cofree.coordSnd N k V ((Stacks.SheafOfModules.Cofree.piece N k).val.map g ζ) = (N.piece (k + 1)).val.map g (Stacks.SheafOfModules.Cofree.coordSnd N k U ζ) :=
  (Stacks.SheafOfModules.homSections_naturality _ g ζ).symm

/-- The action on the cofree module is additive in the algebra variable. -/
theorem _root_.Stacks.SheafOfModules.Cofree.mulHom_add_algebra (n i : ℤ) (U : Cᵒᵖ) (a a' : (A.complex.X i).val.obj U)
    (ξ : (Stacks.SheafOfModules.Cofree.piece N n).val.obj U) :
    Stacks.SheafOfModules.Cofree.mulHom N n i U (a + a') ξ = Stacks.SheafOfModules.Cofree.mulHom N n i U a ξ + Stacks.SheafOfModules.Cofree.mulHom N n i U a' ξ := by
  refine Stacks.SheafOfModules.Cofree.sections_ext N U ?_ ?_
  · simp only [map_add, Stacks.SheafOfModules.Cofree.coordFst_mulHom]
  · simp only [map_add, Stacks.SheafOfModules.Cofree.coordSnd_mulHom, smul_add]
    abel

/-- The action on the cofree module is linear over the sheaf of rings in the module variable. -/
theorem _root_.Stacks.SheafOfModules.Cofree.mulHom_smul_module (n i : ℤ) (U : Cᵒᵖ) (r : R.obj.obj U)
    (a : (A.complex.X i).val.obj U) (ξ : (Stacks.SheafOfModules.Cofree.piece N n).val.obj U) :
    Stacks.SheafOfModules.Cofree.mulHom N n i U a (r • ξ) = r • Stacks.SheafOfModules.Cofree.mulHom N n i U a ξ := by
  refine Stacks.SheafOfModules.Cofree.sections_ext N U ?_ ?_
  · simp only [Stacks.SheafOfModules.Cofree.coordFst_mulHom, Stacks.SheafOfModules.Cofree.coordFst_smul, N.smul_smul_left]
  · simp only [Stacks.SheafOfModules.Cofree.coordSnd_mulHom, Stacks.SheafOfModules.Cofree.coordFst_smul, Stacks.SheafOfModules.Cofree.coordSnd_smul, N.smul_smul_left, Stacks.SheafOfModules.castHom_smul,
      smul_add]
    rw [smul_comm]

/-- The action on the cofree module is linear over the sheaf of rings in the algebra variable. -/
theorem _root_.Stacks.SheafOfModules.Cofree.mulHom_smul_algebra (n i : ℤ) (U : Cᵒᵖ) (r : R.obj.obj U)
    (a : (A.complex.X i).val.obj U) (ξ : (Stacks.SheafOfModules.Cofree.piece N n).val.obj U) :
    Stacks.SheafOfModules.Cofree.mulHom N n i U (r • a) ξ = r • Stacks.SheafOfModules.Cofree.mulHom N n i U a ξ := by
  refine Stacks.SheafOfModules.Cofree.sections_ext N U ?_ ?_
  · simp only [Stacks.SheafOfModules.Cofree.coordFst_mulHom, Stacks.SheafOfModules.Cofree.coordFst_smul, N.smul_smul_right]
  · simp only [Stacks.SheafOfModules.Cofree.coordSnd_mulHom,  Stacks.SheafOfModules.homSections_smul, N.smul_smul_right, Stacks.SheafOfModules.castHom_smul,
      smul_add]
    rw [smul_comm]

/-- The action on the cofree module commutes with restriction. -/
theorem _root_.Stacks.SheafOfModules.Cofree.mulHom_naturality (n i : ℤ) {U V : Cᵒᵖ} (g : U ⟶ V)
    (a : (A.complex.X i).val.obj U) (ξ : (Stacks.SheafOfModules.Cofree.piece N n).val.obj U) :
    (Stacks.SheafOfModules.Cofree.piece N (n + i)).val.map g (Stacks.SheafOfModules.Cofree.mulHom N n i U a ξ)
      = Stacks.SheafOfModules.Cofree.mulHom N n i V ((A.complex.X i).val.map g a) ((Stacks.SheafOfModules.Cofree.piece N n).val.map g ξ) := by
  have e1 := Stacks.SheafOfModules.Cofree.coordFst_mulHom N n i V ((A.complex.X i).val.map g a) ((Stacks.SheafOfModules.Cofree.piece N n).val.map g ξ)
  have e2 := Stacks.SheafOfModules.Cofree.coordSnd_mulHom N n i V ((A.complex.X i).val.map g a) ((Stacks.SheafOfModules.Cofree.piece N n).val.map g ξ)
  refine Stacks.SheafOfModules.Cofree.sections_ext N V ?_ ?_
  · rw [e1, Stacks.SheafOfModules.Cofree.coordFst_map, Stacks.SheafOfModules.Cofree.coordFst_mulHom, Stacks.SheafOfModules.Cofree.coordFst_map, N.smul_naturality]
    simp only [Stacks.SheafOfModules.DifferentialGradedAlgebra.toGradedAlgebra_piece]
  · rw [e2, Stacks.SheafOfModules.Cofree.coordSnd_map, Stacks.SheafOfModules.Cofree.coordSnd_mulHom, map_add, Stacks.SheafOfModules.map_zsmul_sections, Stacks.SheafOfModules.castHom_naturality,
      Stacks.SheafOfModules.castHom_naturality, N.smul_naturality, N.smul_naturality, Stacks.SheafOfModules.Cofree.coordFst_map, Stacks.SheafOfModules.Cofree.coordSnd_map,
      Stacks.SheafOfModules.homSections_naturality]
    simp only [Stacks.SheafOfModules.DifferentialGradedAlgebra.toGradedAlgebra_piece]
    rw [Stacks.SheafOfModules.homSections_naturality (A.complex.d i (i + 1)) g a]
    rfl

/-- The differential of the cofree module satisfies the signed module Leibniz rule. -/
theorem _root_.Stacks.SheafOfModules.Cofree.mulHom_leibniz (n i : ℤ) (U : Cᵒᵖ) (ξ : (Stacks.SheafOfModules.Cofree.piece N n).val.obj U)
    (a : (A.complex.X i).val.obj U) :
    Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.d N (n + i)) U (Stacks.SheafOfModules.Cofree.mulHom N n i U a ξ)
      = Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.Cofree.piece N) (add_right_comm n 1 i) U
          (Stacks.SheafOfModules.Cofree.mulHom N (n + 1) i U a (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.d N n) U ξ))
        + (Int.negOnePow n : ℤ) • Stacks.SheafOfModules.castHom (Stacks.SheafOfModules.Cofree.piece N) (add_assoc n i 1).symm U
            (Stacks.SheafOfModules.Cofree.mulHom N n (i + 1) U (Stacks.SheafOfModules.Cofree.algD i U a) ξ) := by
  refine Stacks.SheafOfModules.Cofree.sections_ext N U ?_ ?_
  · simp only [map_add, AddMonoidHom.map_zsmul, Stacks.SheafOfModules.Cofree.coordFst_castHom, Stacks.SheafOfModules.Cofree.coordFst_d, Stacks.SheafOfModules.Cofree.coordFst_mulHom,
      Stacks.SheafOfModules.Cofree.coordSnd_mulHom]
  · simp only [map_add, AddMonoidHom.map_zsmul, Stacks.SheafOfModules.Cofree.coordSnd_castHom, Stacks.SheafOfModules.Cofree.coordFst_d, Stacks.SheafOfModules.Cofree.coordSnd_d,
      Stacks.SheafOfModules.Cofree.coordSnd_mulHom, Stacks.SheafOfModules.Cofree.algD_algD]
    simp only [map_zero, AddMonoidHom.zero_apply,  smul_zero, add_zero, zero_add,
      Stacks.SheafOfModules.Cofree.castHom_castHom]
    rw [Int.negOnePow_succ, Units.val_neg, neg_smul]
    exact (neg_add_cancel _).symm

/-- The first coordinate of `biprod.lift α β` on sections is `α`. -/
theorem _root_.Stacks.SheafOfModules.Cofree.coordFst_lift {Z : SheafOfModules.{m} R} (k : ℤ) (α : Z ⟶ N.piece k)
    (β : Z ⟶ N.piece (k + 1)) (U : Cᵒᵖ) (z : Z.val.obj U) :
    Stacks.SheafOfModules.Cofree.coordFst N k U (Stacks.Root.SheafOfModules.homSections (biprod.lift α β) U z) = Stacks.Root.SheafOfModules.homSections α U z := by
  rw [← Stacks.SheafOfModules.homSections_comp]; exact Stacks.SheafOfModules.homSections_congr (biprod.lift_fst α β) U z

/-- The second coordinate of `biprod.lift α β` on sections is `β`. -/
theorem _root_.Stacks.SheafOfModules.Cofree.coordSnd_lift {Z : SheafOfModules.{m} R} (k : ℤ) (α : Z ⟶ N.piece k)
    (β : Z ⟶ N.piece (k + 1)) (U : Cᵒᵖ) (z : Z.val.obj U) :
    Stacks.SheafOfModules.Cofree.coordSnd N k U (Stacks.Root.SheafOfModules.homSections (biprod.lift α β) U z) = Stacks.Root.SheafOfModules.homSections β U z := by
  rw [← Stacks.SheafOfModules.homSections_comp]; exact Stacks.SheafOfModules.homSections_congr (biprod.lift_snd α β) U z

/-- The cofree differential graded module on a graded module: degreewise `Nⁿ ⊕ Nⁿ⁺¹`, with
differential `(x, y) ↦ (y, 0)` and action `(x, y) * a = (x a, y a + (-1)ⁿ x (d a))`. -/
noncomputable def _root_.Stacks.SheafOfModules.Cofree.cofree : Stacks.SheafOfModules.DifferentialGradedModule.{t, a, m} A where
  complex := Stacks.SheafOfModules.Cofree.complex N
  mul n i :=
    { app := fun U =>
        AddMonoidHom.mk'
          (fun ξ => AddMonoidHom.mk' (fun x => Stacks.SheafOfModules.Cofree.mulHom N n i U x ξ)
            (fun x y => Stacks.SheafOfModules.Cofree.mulHom_add_algebra N n i U x y ξ))
          (fun ξ η => AddMonoidHom.ext fun x => map_add (Stacks.SheafOfModules.Cofree.mulHom N n i U x) ξ η)
      map_smul_left := fun U r ξ x => Stacks.SheafOfModules.Cofree.mulHom_smul_module N n i U r x ξ
      map_smul_right := fun U r ξ x => Stacks.SheafOfModules.Cofree.mulHom_smul_algebra N n i U r x ξ
      naturality := fun {_ _} f ξ x => Stacks.SheafOfModules.Cofree.mulHom_naturality N n i f x ξ }
  mul_assoc n i j U x y z := Stacks.SheafOfModules.Cofree.mulHom_assoc N n i j U x y z
  mul_one n U x := Stacks.SheafOfModules.Cofree.mulHom_one N n U x
  leibniz n i U x y := by
    rw [show (Stacks.SheafOfModules.Cofree.complex N).d (n + i) (n + i + 1) = Stacks.SheafOfModules.Cofree.d N (n + i) from
        CochainComplex.of_d _ _ (n + i),
      show (Stacks.SheafOfModules.Cofree.complex N).d n (n + 1) = Stacks.SheafOfModules.Cofree.d N n from CochainComplex.of_d _ _ n,
      ← Stacks.SheafOfModules.castHom_apply, ← Stacks.SheafOfModules.castHom_apply]
    exact Stacks.SheafOfModules.Cofree.mulHom_leibniz N n i U x y

variable {M : Stacks.SheafOfModules.DifferentialGradedModule.{t, a, m} A}

/-- The degree-`n` component of the differential graded morphism `M ⟶ cofree N` attached to a
graded morphism out of `M` with its differential forgotten. -/
noncomputable def _root_.Stacks.SheafOfModules.Cofree.liftHom (φ : (Stacks.SheafOfModules.forgetToGradedModule A).obj M ⟶ N) (n : ℤ) :
    M.complex.X n ⟶ Stacks.SheafOfModules.Cofree.piece N n :=
  biprod.lift (φ.app n) (M.complex.d n (n + 1) ≫ φ.app (n + 1))

/-- The underlying complex morphism of the lift. -/
noncomputable def _root_.Stacks.SheafOfModules.Cofree.liftComplexHom (φ : (Stacks.SheafOfModules.forgetToGradedModule A).obj M ⟶ N) :
    M.complex ⟶ (Stacks.SheafOfModules.Cofree.cofree N).complex where
  f := Stacks.SheafOfModules.Cofree.liftHom N φ
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [show (Stacks.SheafOfModules.Cofree.cofree N).complex.d i (i + 1) = Stacks.SheafOfModules.Cofree.d N i from CochainComplex.of_d _ _ i]
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    ext z
    change Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N φ i ≫ Stacks.SheafOfModules.Cofree.d N i) U z
      = Stacks.Root.SheafOfModules.homSections (M.complex.d i (i + 1) ≫ Stacks.SheafOfModules.Cofree.liftHom N φ (i + 1)) U z
    rw [Stacks.SheafOfModules.homSections_comp, Stacks.SheafOfModules.homSections_comp]
    have a1 := Stacks.SheafOfModules.Cofree.coordSnd_lift N i (φ.app i) (M.complex.d i (i + 1) ≫ φ.app (i + 1)) U z
    have b1 := Stacks.SheafOfModules.Cofree.coordFst_lift N (i + 1) (φ.app (i + 1))
      (M.complex.d (i + 1) (i + 1 + 1) ≫ φ.app (i + 1 + 1)) U
      (Stacks.Root.SheafOfModules.homSections (M.complex.d i (i + 1)) U z)
    have b2 := Stacks.SheafOfModules.Cofree.coordSnd_lift N (i + 1) (φ.app (i + 1))
      (M.complex.d (i + 1) (i + 1 + 1) ≫ φ.app (i + 1 + 1)) U
      (Stacks.Root.SheafOfModules.homSections (M.complex.d i (i + 1)) U z)
    have hz : Stacks.Root.SheafOfModules.homSections (M.complex.d (i + 1) (i + 1 + 1)) U
        (Stacks.Root.SheafOfModules.homSections (M.complex.d i (i + 1)) U z) = 0 :=
      (Stacks.SheafOfModules.homSections_comp _ _ U z).symm.trans
        ((Stacks.SheafOfModules.homSections_congr (M.complex.d_comp_d i (i + 1) (i + 1 + 1)) U z).trans
          (Stacks.SheafOfModules.homSections_zero U z))
    refine Stacks.SheafOfModules.Cofree.sections_ext N U ?_ ?_
    · calc Stacks.SheafOfModules.Cofree.coordFst N (i + 1) U (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.d N i) U (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N φ i) U z))
          = Stacks.SheafOfModules.Cofree.coordSnd N i U (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N φ i) U z) := Stacks.SheafOfModules.Cofree.coordFst_d N i U _
        _ = Stacks.Root.SheafOfModules.homSections (M.complex.d i (i + 1) ≫ φ.app (i + 1)) U z := a1
        _ = Stacks.Root.SheafOfModules.homSections (φ.app (i + 1)) U (Stacks.Root.SheafOfModules.homSections (M.complex.d i (i + 1)) U z) :=
              Stacks.SheafOfModules.homSections_comp _ _ U z
        _ = Stacks.SheafOfModules.Cofree.coordFst N (i + 1) U
              (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N φ (i + 1)) U
                (Stacks.Root.SheafOfModules.homSections (M.complex.d i (i + 1)) U z)) := b1.symm
    · calc Stacks.SheafOfModules.Cofree.coordSnd N (i + 1) U (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.d N i) U (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N φ i) U z))
          = 0 := Stacks.SheafOfModules.Cofree.coordSnd_d N i U _
        _ = Stacks.Root.SheafOfModules.homSections (φ.app (i + 1 + 1)) U 0 := (map_zero _).symm
        _ = Stacks.Root.SheafOfModules.homSections (φ.app (i + 1 + 1)) U
              (Stacks.Root.SheafOfModules.homSections (M.complex.d (i + 1) (i + 1 + 1)) U
                (Stacks.Root.SheafOfModules.homSections (M.complex.d i (i + 1)) U z)) :=
              congrArg (Stacks.Root.SheafOfModules.homSections (φ.app (i + 1 + 1)) U) hz.symm
        _ = Stacks.Root.SheafOfModules.homSections (M.complex.d (i + 1) (i + 1 + 1) ≫ φ.app (i + 1 + 1)) U
              (Stacks.Root.SheafOfModules.homSections (M.complex.d i (i + 1)) U z) := (Stacks.SheafOfModules.homSections_comp _ _ U _).symm
        _ = Stacks.SheafOfModules.Cofree.coordSnd N (i + 1) U
              (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N φ (i + 1)) U
                (Stacks.Root.SheafOfModules.homSections (M.complex.d i (i + 1)) U z)) := b2.symm

/-- A graded morphism commutes with transport along an equality of degrees. -/
theorem _root_.Stacks.SheafOfModules.Cofree.hom_castHom (φ : (Stacks.SheafOfModules.forgetToGradedModule A).obj M ⟶ N) {k k' : ℤ} (h : k = k')
    (U : Cᵒᵖ) (w : (M.complex.X k).val.obj U) :
    Stacks.Root.SheafOfModules.homSections (φ.app k') U (Stacks.SheafOfModules.castHom M.complex.X h U w)
      = Stacks.SheafOfModules.castHom N.piece h U (Stacks.Root.SheafOfModules.homSections (φ.app k) U w) := by
  subst h; rfl

/-- The morphism of differential graded modules attached to a graded morphism. -/
noncomputable def _root_.Stacks.SheafOfModules.Cofree.liftDgHom (φ : (Stacks.SheafOfModules.forgetToGradedModule A).obj M ⟶ N) : M ⟶ Stacks.SheafOfModules.Cofree.cofree N where
  toHomologicalComplex := Stacks.SheafOfModules.Cofree.liftComplexHom N φ
  map_mul n i U x y := by
    have hx1 := Stacks.SheafOfModules.Cofree.coordFst_lift N n (φ.app n) (M.complex.d n (n + 1) ≫ φ.app (n + 1)) U x
    have hx2 := Stacks.SheafOfModules.Cofree.coordSnd_lift N n (φ.app n) (M.complex.d n (n + 1) ≫ φ.app (n + 1)) U x
    have hL1 := Stacks.SheafOfModules.Cofree.coordFst_lift N (n + i) (φ.app (n + i))
      (M.complex.d (n + i) (n + i + 1) ≫ φ.app (n + i + 1)) U ((M.mul n i).app U x y)
    have hL2 := Stacks.SheafOfModules.Cofree.coordSnd_lift N (n + i) (φ.app (n + i))
      (M.complex.d (n + i) (n + i + 1) ≫ φ.app (n + i + 1)) U ((M.mul n i).app U x y)
    have hleib : Stacks.Root.SheafOfModules.homSections (M.complex.d (n + i) (n + i + 1)) U ((M.mul n i).app U x y)
        = Stacks.SheafOfModules.castHom M.complex.X (add_right_comm n 1 i) U
            ((M.mul (n + 1) i).app U (Stacks.Root.SheafOfModules.homSections (M.complex.d n (n + 1)) U x) y)
          + (Int.negOnePow n : ℤ) • Stacks.SheafOfModules.castHom M.complex.X (add_assoc n i 1).symm U
              ((M.mul n (i + 1)).app U x (Stacks.Root.SheafOfModules.homSections (A.complex.d i (i + 1)) U y)) := by
      rw [Stacks.SheafOfModules.castHom_apply, Stacks.SheafOfModules.castHom_apply]; exact M.leibniz n i U x y
    refine Stacks.SheafOfModules.Cofree.sections_ext N U ?_ ?_
    · calc Stacks.SheafOfModules.Cofree.coordFst N (n + i) U (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N φ (n + i)) U ((M.mul n i).app U x y))
          = Stacks.Root.SheafOfModules.homSections (φ.app (n + i)) U ((M.mul n i).app U x y) := hL1
        _ = N.smul n i U (Stacks.Root.SheafOfModules.homSections (φ.app n) U x) y := φ.map_smul n i U x y
        _ = N.smul n i U (Stacks.SheafOfModules.Cofree.coordFst N n U (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N φ n) U x)) y :=
              congrArg (fun t => N.smul n i U t y) hx1.symm
        _ = Stacks.SheafOfModules.Cofree.coordFst N (n + i) U (Stacks.SheafOfModules.Cofree.mulHom N n i U y (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N φ n) U x)) :=
              (Stacks.SheafOfModules.Cofree.coordFst_mulHom N n i U y _).symm
    · calc Stacks.SheafOfModules.Cofree.coordSnd N (n + i) U (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N φ (n + i)) U ((M.mul n i).app U x y))
          = Stacks.Root.SheafOfModules.homSections (M.complex.d (n + i) (n + i + 1) ≫ φ.app (n + i + 1)) U
              ((M.mul n i).app U x y) := hL2
        _ = Stacks.Root.SheafOfModules.homSections (φ.app (n + i + 1)) U
              (Stacks.Root.SheafOfModules.homSections (M.complex.d (n + i) (n + i + 1)) U ((M.mul n i).app U x y)) :=
              Stacks.SheafOfModules.homSections_comp _ _ U _
        _ = Stacks.SheafOfModules.castHom N.piece (add_right_comm n 1 i) U
                (N.smul (n + 1) i U (Stacks.Root.SheafOfModules.homSections (φ.app (n + 1)) U
                  (Stacks.Root.SheafOfModules.homSections (M.complex.d n (n + 1)) U x)) y)
              + (Int.negOnePow n : ℤ) • Stacks.SheafOfModules.castHom N.piece (add_assoc n i 1).symm U
                  (N.smul n (i + 1) U (Stacks.Root.SheafOfModules.homSections (φ.app n) U x)
                    (Stacks.Root.SheafOfModules.homSections (A.complex.d i (i + 1)) U y)) :=
              (congrArg (Stacks.Root.SheafOfModules.homSections (φ.app (n + i + 1)) U) hleib).trans
                (((Stacks.Root.SheafOfModules.homSections (φ.app (n + i + 1)) U).map_add _ _).trans
                  (congrArg₂ (· + ·)
                    ((Stacks.SheafOfModules.Cofree.hom_castHom N φ (add_right_comm n 1 i) U _).trans
                      (congrArg (Stacks.SheafOfModules.castHom N.piece (add_right_comm n 1 i) U)
                        (φ.map_smul (n + 1) i U _ y)))
                    (((Stacks.Root.SheafOfModules.homSections (φ.app (n + i + 1)) U).map_zsmul _ _).trans
                      (congrArg (fun t => (Int.negOnePow n : ℤ) • t)
                        ((Stacks.SheafOfModules.Cofree.hom_castHom N φ (add_assoc n i 1).symm U _).trans
                          (congrArg (Stacks.SheafOfModules.castHom N.piece (add_assoc n i 1).symm U)
                            (φ.map_smul n (i + 1) U x _)))))))
        _ = Stacks.SheafOfModules.Cofree.coordSnd N (n + i) U (Stacks.SheafOfModules.Cofree.mulHom N n i U y (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N φ n) U x)) :=
              (congrArg₂ (· + ·)
                (congrArg
                  (fun t => Stacks.SheafOfModules.castHom N.piece (add_right_comm n 1 i) U (N.smul (n + 1) i U t y))
                  (hx2.trans (Stacks.SheafOfModules.homSections_comp _ _ U x)).symm)
                (congrArg
                  (fun t => (Int.negOnePow n : ℤ) • Stacks.SheafOfModules.castHom N.piece (add_assoc n i 1).symm U
                    (N.smul n (i + 1) U t (Stacks.Root.SheafOfModules.homSections (A.complex.d i (i + 1)) U y)))
                  hx1.symm)).trans
                (Stacks.SheafOfModules.Cofree.coordSnd_mulHom N n i U y _).symm

/-- The graded morphism attached to a morphism of differential graded modules, by taking the
first coordinate. -/
noncomputable def _root_.Stacks.SheafOfModules.Cofree.lowerHom (ψ : M ⟶ Stacks.SheafOfModules.Cofree.cofree N) : (Stacks.SheafOfModules.forgetToGradedModule A).obj M ⟶ N where
  app n := ψ.toHomologicalComplex.f n ≫ biprod.fst
  map_smul n i U x y :=
    (Stacks.SheafOfModules.homSections_comp _ _ U _).trans
      ((congrArg (Stacks.SheafOfModules.Cofree.coordFst N (n + i) U) (ψ.map_mul n i U x y)).trans
        ((Stacks.SheafOfModules.Cofree.coordFst_mulHom N n i U y _).trans
          (congrArg (fun t => N.smul n i U t y) (Stacks.SheafOfModules.homSections_comp _ _ U x).symm)))

/-- Taking the first coordinate is inverse to the lift. -/
theorem _root_.Stacks.SheafOfModules.Cofree.lowerHom_liftDgHom (φ : (Stacks.SheafOfModules.forgetToGradedModule A).obj M ⟶ N) :
    Stacks.SheafOfModules.Cofree.lowerHom N (Stacks.SheafOfModules.Cofree.liftDgHom N φ) = φ :=
  Stacks.SheafOfModules.GradedModule.Hom.ext fun _ => biprod.lift_fst _ _

/-- The lift is inverse to taking the first coordinate. -/
theorem _root_.Stacks.SheafOfModules.Cofree.liftDgHom_lowerHom (ψ : M ⟶ Stacks.SheafOfModules.Cofree.cofree N) : Stacks.SheafOfModules.Cofree.liftDgHom N (Stacks.SheafOfModules.Cofree.lowerHom N ψ) = ψ := by
  refine Stacks.SheafOfModules.DifferentialGradedModule.Hom.ext fun n => ?_
  refine Stacks.SheafOfModules.homSections_ext fun U z => ?_
  change Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N (Stacks.SheafOfModules.Cofree.lowerHom N ψ) n) U z = Stacks.Root.SheafOfModules.homSections (ψ.toHomologicalComplex.f n) U z
  have hcomm : Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.d N n) U (Stacks.Root.SheafOfModules.homSections (ψ.toHomologicalComplex.f n) U z)
      = Stacks.Root.SheafOfModules.homSections (ψ.toHomologicalComplex.f (n + 1)) U
          (Stacks.Root.SheafOfModules.homSections (M.complex.d n (n + 1)) U z) := by
    have h := ψ.toHomologicalComplex.comm n (n + 1)
    rw [show (Stacks.SheafOfModules.Cofree.cofree N).complex.d n (n + 1) = Stacks.SheafOfModules.Cofree.d N n from CochainComplex.of_d _ _ n] at h
    exact Stacks.SheafOfModules.homSections_comp_congr h U z
  refine Stacks.SheafOfModules.Cofree.sections_ext N U ?_ ?_
  · exact (Stacks.SheafOfModules.Cofree.coordFst_lift N n _ _ U z).trans (Stacks.SheafOfModules.homSections_comp _ _ U z)
  · exact (Stacks.SheafOfModules.Cofree.coordSnd_lift N n _ _ U z).trans
      ((Stacks.SheafOfModules.homSections_comp _ _ U z).trans
        ((Stacks.SheafOfModules.homSections_comp _ _ U _).trans
          ((congrArg (Stacks.SheafOfModules.Cofree.coordFst N (n + 1) U) hcomm).symm.trans (Stacks.SheafOfModules.Cofree.coordFst_d N n U _))))

/-- The hom-bijection exhibiting the cofree module as right adjoint to forgetting the
differential. -/
noncomputable def _root_.Stacks.SheafOfModules.Cofree.homEquiv (M : Stacks.SheafOfModules.DifferentialGradedModule.{t, a, m} A)
    (N : Stacks.SheafOfModules.GradedModule.{t, a, m} A.toGradedAlgebra) :
    ((Stacks.SheafOfModules.forgetToGradedModule A).obj M ⟶ N) ≃ (M ⟶ Stacks.SheafOfModules.Cofree.cofree N) where
  toFun := Stacks.SheafOfModules.Cofree.liftDgHom N
  invFun := Stacks.SheafOfModules.Cofree.lowerHom N
  left_inv := Stacks.SheafOfModules.Cofree.lowerHom_liftDgHom N
  right_inv := Stacks.SheafOfModules.Cofree.liftDgHom_lowerHom N

end Cofree

namespace Cofree

variable {A : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R}

/-- The hom-bijection is natural in the differential graded module. -/
theorem _root_.Stacks.SheafOfModules.Cofree.homEquiv_naturality (M' M : Stacks.SheafOfModules.DifferentialGradedModule.{t, a, m} A)
    (N : Stacks.SheafOfModules.GradedModule.{t, a, m} A.toGradedAlgebra) (f : M' ⟶ M)
    (g : (Stacks.SheafOfModules.forgetToGradedModule A).obj M ⟶ N) :
    Stacks.SheafOfModules.Cofree.homEquiv M' N ((Stacks.SheafOfModules.forgetToGradedModule A).map f ≫ g) = f ≫ Stacks.SheafOfModules.Cofree.homEquiv M N g := by
  refine Stacks.SheafOfModules.DifferentialGradedModule.Hom.ext fun n => ?_
  refine Stacks.SheafOfModules.homSections_ext fun U z => ?_
  change Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N ((Stacks.SheafOfModules.forgetToGradedModule A).map f ≫ g) n) U z
    = Stacks.Root.SheafOfModules.homSections (f.toHomologicalComplex.f n ≫ Stacks.SheafOfModules.Cofree.liftHom N g n) U z
  have hcomm : Stacks.Root.SheafOfModules.homSections (M.complex.d n (n + 1)) U
        (Stacks.Root.SheafOfModules.homSections (f.toHomologicalComplex.f n) U z)
      = Stacks.Root.SheafOfModules.homSections (f.toHomologicalComplex.f (n + 1)) U
          (Stacks.Root.SheafOfModules.homSections (M'.complex.d n (n + 1)) U z) :=
    Stacks.SheafOfModules.homSections_comp_congr (f.toHomologicalComplex.comm n (n + 1)) U z
  refine Stacks.SheafOfModules.Cofree.sections_ext N U ?_ ?_
  · calc Stacks.SheafOfModules.Cofree.coordFst N n U (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N ((Stacks.SheafOfModules.forgetToGradedModule A).map f ≫ g) n) U z)
        = Stacks.Root.SheafOfModules.homSections (((Stacks.SheafOfModules.forgetToGradedModule A).map f ≫ g).app n) U z := Stacks.SheafOfModules.Cofree.coordFst_lift N n _ _ U z
      _ = Stacks.Root.SheafOfModules.homSections (g.app n) U (Stacks.Root.SheafOfModules.homSections (f.toHomologicalComplex.f n) U z) :=
            Stacks.SheafOfModules.homSections_comp _ _ U z
      _ = Stacks.SheafOfModules.Cofree.coordFst N n U (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N g n) U
            (Stacks.Root.SheafOfModules.homSections (f.toHomologicalComplex.f n) U z)) :=
            (Stacks.SheafOfModules.Cofree.coordFst_lift N n _ _ U _).symm
      _ = Stacks.SheafOfModules.Cofree.coordFst N n U (Stacks.Root.SheafOfModules.homSections (f.toHomologicalComplex.f n ≫ Stacks.SheafOfModules.Cofree.liftHom N g n) U z) :=
            congrArg (Stacks.SheafOfModules.Cofree.coordFst N n U) (Stacks.SheafOfModules.homSections_comp _ _ U z).symm
  · calc Stacks.SheafOfModules.Cofree.coordSnd N n U (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N ((Stacks.SheafOfModules.forgetToGradedModule A).map f ≫ g) n) U z)
        = Stacks.Root.SheafOfModules.homSections (M'.complex.d n (n + 1) ≫
            ((Stacks.SheafOfModules.forgetToGradedModule A).map f ≫ g).app (n + 1)) U z := Stacks.SheafOfModules.Cofree.coordSnd_lift N n _ _ U z
      _ = Stacks.Root.SheafOfModules.homSections (((Stacks.SheafOfModules.forgetToGradedModule A).map f ≫ g).app (n + 1)) U
            (Stacks.Root.SheafOfModules.homSections (M'.complex.d n (n + 1)) U z) := Stacks.SheafOfModules.homSections_comp _ _ U z
      _ = Stacks.Root.SheafOfModules.homSections (g.app (n + 1)) U (Stacks.Root.SheafOfModules.homSections (f.toHomologicalComplex.f (n + 1)) U
            (Stacks.Root.SheafOfModules.homSections (M'.complex.d n (n + 1)) U z)) := Stacks.SheafOfModules.homSections_comp _ _ U _
      _ = Stacks.Root.SheafOfModules.homSections (g.app (n + 1)) U (Stacks.Root.SheafOfModules.homSections (M.complex.d n (n + 1)) U
            (Stacks.Root.SheafOfModules.homSections (f.toHomologicalComplex.f n) U z)) :=
            congrArg (Stacks.Root.SheafOfModules.homSections (g.app (n + 1)) U) hcomm.symm
      _ = Stacks.Root.SheafOfModules.homSections (M.complex.d n (n + 1) ≫ g.app (n + 1)) U
            (Stacks.Root.SheafOfModules.homSections (f.toHomologicalComplex.f n) U z) := (Stacks.SheafOfModules.homSections_comp _ _ U _).symm
      _ = Stacks.SheafOfModules.Cofree.coordSnd N n U (Stacks.Root.SheafOfModules.homSections (Stacks.SheafOfModules.Cofree.liftHom N g n) U
            (Stacks.Root.SheafOfModules.homSections (f.toHomologicalComplex.f n) U z)) :=
            (Stacks.SheafOfModules.Cofree.coordSnd_lift N n _ _ U _).symm
      _ = Stacks.SheafOfModules.Cofree.coordSnd N n U (Stacks.Root.SheafOfModules.homSections (f.toHomologicalComplex.f n ≫ Stacks.SheafOfModules.Cofree.liftHom N g n) U z) :=
            congrArg (Stacks.SheafOfModules.Cofree.coordSnd N n U) (Stacks.SheafOfModules.homSections_comp _ _ U z).symm

end Cofree

variable {A : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R}

/-- The cofree construction is right adjoint to forgetting the differential of a right
differential graded module. -/
noncomputable def _root_.Stacks.SheafOfModules.forgetAdjunction (A : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R) :
    Stacks.SheafOfModules.forgetToGradedModule.{t, a, m} A ⊣
      Adjunction.rightAdjointOfEquiv
        (F := Stacks.SheafOfModules.forgetToGradedModule.{t, a, m} A) (G_obj := Stacks.SheafOfModules.Cofree.cofree)
        Stacks.SheafOfModules.Cofree.homEquiv Stacks.SheafOfModules.Cofree.homEquiv_naturality :=
  Adjunction.adjunctionOfEquivRight Stacks.SheafOfModules.Cofree.homEquiv Stacks.SheafOfModules.Cofree.homEquiv_naturality

/-- Forgetting the differential commutes with colimits of every size. -/
instance _root_.Stacks.SheafOfModules.forgetToGradedModule_preservesColimitsOfSize
    (A : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R) :
    PreservesColimitsOfSize.{s₁, s₂} (Stacks.SheafOfModules.forgetToGradedModule.{t, a, m} A) :=
  (Stacks.SheafOfModules.forgetAdjunction A).leftAdjoint_preservesColimits

/-- For a sheaf of differential graded algebras, the functor from right differential graded
modules to right graded modules that forgets the differential commutes with all colimits. -/
instance _root_.Stacks.SheafOfModules.forgetToGradedModule_preservesColimits
    (A : Stacks.SheafOfModules.DifferentialGradedAlgebra.{t, a} R) :
    PreservesColimits (Stacks.SheafOfModules.forgetToGradedModule.{t, a, m} A) :=
  Stacks.SheafOfModules.forgetToGradedModule_preservesColimitsOfSize A

end SheafOfModules
