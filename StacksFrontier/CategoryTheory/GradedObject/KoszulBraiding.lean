module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The Koszul sign rule on `ℤ`-graded objects

Let `C` be a braided monoidal preadditive category. Mathlib's braiding on `GradedObject ℤ C`
(`CategoryTheory.GradedObject.Monoidal.braiding`) is built summand by summand from the braiding
of `C` and carries no sign. This file constructs the *signed* commutativity constraint, which on
the summand `X^p ⊗ Y^q` of `(X ⊗ Y)^{p+q}` is `(-1)^{pq}` times the braiding of `C` followed by
the inclusion of `Y^q ⊗ X^p` into `(Y ⊗ X)^{p+q}`. For graded `F`-vector spaces this is the
constraint `v ⊗ w ↦ (-1)^{pq} w ⊗ v` of Stacks, Homology, Example 0FFX.

## Main definitions

* `CategoryTheory.GradedObject.Monoidal.koszulBraiding`: the signed commutativity isomorphism
  `X ⊗ Y ≅ Y ⊗ X`.
* `CategoryTheory.GradedObject.koszulBraidedCategory`: the braided structure on
  `GradedObject ℤ C` with the signed constraint.
* `CategoryTheory.GradedObject.koszulSymmetricCategory`: it is symmetric when `C` is.

## Main results

* `CategoryTheory.GradedObject.Monoidal.ι_koszulBraiding_hom`: the signed constraint on the
  summand `X^p ⊗ Y^q` is `(-1)^{pq}` times the braiding of `C`.
* `CategoryTheory.GradedObject.Monoidal.ι_koszulBraiding_hom_eq_smul`: it is `(-1)^{pq}` times the
  sign-free constraint of Mathlib on that summand.
* `CategoryTheory.GradedObject.Monoidal.koszulHexagon_forward` and
  `CategoryTheory.GradedObject.Monoidal.koszulHexagon_reverse`: the two hexagon identities.

## References

* [Stacks Project, Tag 0FFX](https://stacks.math.columbia.edu/tag/0FFX)
-/

@[expose] public section

namespace Stacks
namespace CategoryTheory
open scoped _root_.CategoryTheory

open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalPreadditive C]

namespace GradedObject
open scoped _root_.CategoryTheory.GradedObject

namespace Monoidal
open scoped _root_.CategoryTheory.GradedObject.Monoidal

private lemma units_smul_whiskerRight {A B : C} (u : ℤˣ) (f : A ⟶ B) (W : C) :
    (u • f) ▷ W = u • (f ▷ W) := by
  rw [Units.smul_def, Units.smul_def]
  exact (tensorRight W).map_zsmul (f := f) (r := (u : ℤ))

private lemma whiskerLeft_units_smul (W : C) {A B : C} (u : ℤˣ) (f : A ⟶ B) :
    W ◁ (u • f) = u • (W ◁ f) := by
  rw [Units.smul_def, Units.smul_def]
  exact (tensorLeft W).map_zsmul (f := f) (r := (u : ℤ))

variable (X Y Z : CategoryTheory.GradedObject ℤ C)

section Braided

variable [CategoryTheory.BraidedCategory C]

/-- The Koszul-signed commutativity isomorphism `X ⊗ Y ≅ Y ⊗ X` of `ℤ`-graded objects: on the
summand `X^p ⊗ Y^q` it is `(-1)^{pq}` times the braiding of `C`. -/
noncomputable def koszulBraiding [CategoryTheory.GradedObject.HasTensor X Y] [CategoryTheory.GradedObject.HasTensor Y X] :
    CategoryTheory.GradedObject.Monoidal.tensorObj X Y ≅ CategoryTheory.GradedObject.Monoidal.tensorObj Y X where
  hom k := CategoryTheory.GradedObject.Monoidal.tensorObjDesc (fun i j hij ↦ (i * j).negOnePow • ((β_ _ _).hom ≫
    CategoryTheory.GradedObject.Monoidal.ιTensorObj Y X j i k (by rw [add_comm j i]; exact hij)))
  inv k := CategoryTheory.GradedObject.Monoidal.tensorObjDesc (fun j i hij ↦ (i * j).negOnePow • ((β_ _ _).inv ≫
    CategoryTheory.GradedObject.Monoidal.ιTensorObj X Y i j k (by rw [add_comm i j]; exact hij)))
  hom_inv_id := by
    ext k i j h
    simp [CategoryTheory.Linear.units_smul_comp, CategoryTheory.Linear.comp_units_smul, smul_smul]
  inv_hom_id := by
    ext k j i h
    simp [CategoryTheory.Linear.units_smul_comp, CategoryTheory.Linear.comp_units_smul, smul_smul]

omit [CategoryTheory.MonoidalPreadditive C] in
/-- On the summand `X^p ⊗ Y^q` the Koszul braiding is `(-1)^{pq}` times the braiding
`X^p ⊗ Y^q ≅ Y^q ⊗ X^p` of `C`, followed by the inclusion of `Y^q ⊗ X^p`. -/
@[reassoc (attr := simp)]
lemma ι_koszulBraiding_hom [CategoryTheory.GradedObject.HasTensor X Y] [CategoryTheory.GradedObject.HasTensor Y X] (i j k : ℤ) (h : i + j = k) :
    CategoryTheory.GradedObject.Monoidal.ιTensorObj X Y i j k h ≫ (koszulBraiding X Y).hom k =
      (i * j).negOnePow • ((β_ _ _).hom ≫
        CategoryTheory.GradedObject.Monoidal.ιTensorObj Y X j i k (by rw [add_comm j i]; exact h)) := by
  simp [koszulBraiding]

omit [CategoryTheory.MonoidalPreadditive C] in
/-- On the summand `Y^q ⊗ X^p` the inverse of the Koszul braiding is `(-1)^{pq}` times the inverse
braiding `Y^q ⊗ X^p ≅ X^p ⊗ Y^q` of `C`, followed by the inclusion of `X^p ⊗ Y^q`. -/
@[reassoc (attr := simp)]
lemma ι_koszulBraiding_inv [CategoryTheory.GradedObject.HasTensor X Y] [CategoryTheory.GradedObject.HasTensor Y X] (j i k : ℤ) (h : j + i = k) :
    CategoryTheory.GradedObject.Monoidal.ιTensorObj Y X j i k h ≫ (koszulBraiding X Y).inv k =
      (i * j).negOnePow • ((β_ _ _).inv ≫
        CategoryTheory.GradedObject.Monoidal.ιTensorObj X Y i j k (by rw [add_comm i j]; exact h)) := by
  simp [koszulBraiding]

omit [CategoryTheory.MonoidalPreadditive C] in
/-- On the summand `X^p ⊗ Y^q`, the Koszul braiding is `(-1)^{pq}` times Mathlib's sign-free
braiding. -/
@[reassoc]
lemma ι_koszulBraiding_hom_eq_smul [CategoryTheory.GradedObject.HasTensor X Y] [CategoryTheory.GradedObject.HasTensor Y X] (i j k : ℤ)
    (h : i + j = k) :
    CategoryTheory.GradedObject.Monoidal.ιTensorObj X Y i j k h ≫ (koszulBraiding X Y).hom k =
      (i * j).negOnePow • (CategoryTheory.GradedObject.Monoidal.ιTensorObj X Y i j k h ≫ (CategoryTheory.GradedObject.Monoidal.braiding X Y).hom k) := by
  simp [CategoryTheory.GradedObject.Monoidal.braiding]

omit [CategoryTheory.MonoidalPreadditive C] in
variable {Y Z} in
/-- The Koszul braiding is natural in its second argument. -/
lemma koszulBraiding_naturality_right [CategoryTheory.GradedObject.HasTensor X Y] [CategoryTheory.GradedObject.HasTensor Y X] [CategoryTheory.GradedObject.HasTensor X Z]
    [CategoryTheory.GradedObject.HasTensor Z X] (f : Y ⟶ Z) :
    CategoryTheory.GradedObject.Monoidal.whiskerLeft X f ≫ (koszulBraiding X Z).hom = (koszulBraiding X Y).hom ≫ CategoryTheory.GradedObject.Monoidal.whiskerRight f X := by
  ext k i j h
  simp [CategoryTheory.Linear.units_smul_comp, CategoryTheory.Linear.comp_units_smul]

omit [CategoryTheory.MonoidalPreadditive C] in
variable {X Y} in
/-- The Koszul braiding is natural in its first argument. -/
lemma koszulBraiding_naturality_left [CategoryTheory.GradedObject.HasTensor Y Z] [CategoryTheory.GradedObject.HasTensor Z Y] [CategoryTheory.GradedObject.HasTensor X Z]
    [CategoryTheory.GradedObject.HasTensor Z X] (f : X ⟶ Y) :
    CategoryTheory.GradedObject.Monoidal.whiskerRight f Z ≫ (koszulBraiding Y Z).hom = (koszulBraiding X Z).hom ≫ CategoryTheory.GradedObject.Monoidal.whiskerLeft Z f := by
  ext k i j h
  simp [CategoryTheory.Linear.units_smul_comp, CategoryTheory.Linear.comp_units_smul]

omit [CategoryTheory.MonoidalPreadditive C] in
/-- On a summand `A^a ⊗ (B ⊗ W)^{b + c}`, read through `A^a ⊗ B^b ⊗ W^c`, the Koszul braiding of
`A` with `B ⊗ W` is `(-1)^{a(b+c)}` times the sign-free one. -/
@[reassoc]
lemma ιTensorObj₃_koszulBraiding_hom (A B W : CategoryTheory.GradedObject ℤ C) [CategoryTheory.GradedObject.HasTensor B W]
    [CategoryTheory.GradedObject.HasTensor A (CategoryTheory.GradedObject.Monoidal.tensorObj B W)] [CategoryTheory.GradedObject.HasTensor (CategoryTheory.GradedObject.Monoidal.tensorObj B W) A] (a b c k : ℤ)
    (h : a + b + c = k) :
    CategoryTheory.GradedObject.Monoidal.ιTensorObj₃ A B W a b c k h ≫ (koszulBraiding A (CategoryTheory.GradedObject.Monoidal.tensorObj B W)).hom k =
      (a * (b + c)).negOnePow •
        (CategoryTheory.GradedObject.Monoidal.ιTensorObj₃ A B W a b c k h ≫ (CategoryTheory.GradedObject.Monoidal.braiding A (CategoryTheory.GradedObject.Monoidal.tensorObj B W)).hom k) := by
  rw [CategoryTheory.GradedObject.Monoidal.ιTensorObj₃_eq A B W a b c k h _ rfl, assoc, assoc, ι_koszulBraiding_hom_eq_smul,
    CategoryTheory.Linear.comp_units_smul]

omit [CategoryTheory.MonoidalPreadditive C] in
/-- On a summand `(A ⊗ B)^{a + b} ⊗ W^c`, read through `(A^a ⊗ B^b) ⊗ W^c`, the Koszul braiding of
`A ⊗ B` with `W` is `(-1)^{(a+b)c}` times the sign-free one. -/
@[reassoc]
lemma ιTensorObj₃'_koszulBraiding_hom (A B W : CategoryTheory.GradedObject ℤ C) [CategoryTheory.GradedObject.HasTensor A B]
    [CategoryTheory.GradedObject.HasTensor (CategoryTheory.GradedObject.Monoidal.tensorObj A B) W] [CategoryTheory.GradedObject.HasTensor W (CategoryTheory.GradedObject.Monoidal.tensorObj A B)] (a b c k : ℤ)
    (h : a + b + c = k) :
    CategoryTheory.GradedObject.Monoidal.ιTensorObj₃' A B W a b c k h ≫ (koszulBraiding (CategoryTheory.GradedObject.Monoidal.tensorObj A B) W).hom k =
      ((a + b) * c).negOnePow •
        (CategoryTheory.GradedObject.Monoidal.ιTensorObj₃' A B W a b c k h ≫ (CategoryTheory.GradedObject.Monoidal.braiding (CategoryTheory.GradedObject.Monoidal.tensorObj A B) W).hom k) := by
  rw [CategoryTheory.GradedObject.Monoidal.ιTensorObj₃'_eq A B W a b c k h _ rfl, assoc, assoc, ι_koszulBraiding_hom_eq_smul,
    CategoryTheory.Linear.comp_units_smul]

/-- On a summand `(A^a ⊗ B^b) ⊗ W^c`, whiskering the Koszul braiding of `A` and `B` by `W` is
`(-1)^{ab}` times whiskering the sign-free one. -/
@[reassoc]
lemma ιTensorObj₃'_whiskerRight_koszulBraiding_hom (A B W : CategoryTheory.GradedObject ℤ C) [CategoryTheory.GradedObject.HasTensor A B]
    [CategoryTheory.GradedObject.HasTensor B A] [CategoryTheory.GradedObject.HasTensor (CategoryTheory.GradedObject.Monoidal.tensorObj A B) W] [CategoryTheory.GradedObject.HasTensor (CategoryTheory.GradedObject.Monoidal.tensorObj B A) W] (a b c k : ℤ)
    (h : a + b + c = k) :
    CategoryTheory.GradedObject.Monoidal.ιTensorObj₃' A B W a b c k h ≫ CategoryTheory.GradedObject.Monoidal.whiskerRight (koszulBraiding A B).hom W k =
      (a * b).negOnePow •
        (CategoryTheory.GradedObject.Monoidal.ιTensorObj₃' A B W a b c k h ≫ CategoryTheory.GradedObject.Monoidal.whiskerRight (CategoryTheory.GradedObject.Monoidal.braiding A B).hom W k) := by
  simp only [CategoryTheory.GradedObject.Monoidal.ιTensorObj₃'_eq A B W a b c k h _ rfl, assoc, CategoryTheory.GradedObject.Monoidal.ι_tensorHom,
    CategoryTheory.GradedObject.categoryOfGradedObjects_id, tensorHom_id, ← comp_whiskerRight_assoc,
    ι_koszulBraiding_hom_eq_smul, units_smul_whiskerRight, CategoryTheory.Linear.units_smul_comp]

/-- On a summand `A^a ⊗ B^b ⊗ W^c`, whiskering the Koszul braiding of `B` and `W` by `A` is
`(-1)^{bc}` times whiskering the sign-free one. -/
@[reassoc]
lemma ιTensorObj₃_whiskerLeft_koszulBraiding_hom (A B W : CategoryTheory.GradedObject ℤ C) [CategoryTheory.GradedObject.HasTensor B W]
    [CategoryTheory.GradedObject.HasTensor W B] [CategoryTheory.GradedObject.HasTensor A (CategoryTheory.GradedObject.Monoidal.tensorObj B W)] [CategoryTheory.GradedObject.HasTensor A (CategoryTheory.GradedObject.Monoidal.tensorObj W B)] (a b c k : ℤ)
    (h : a + b + c = k) :
    CategoryTheory.GradedObject.Monoidal.ιTensorObj₃ A B W a b c k h ≫ CategoryTheory.GradedObject.Monoidal.whiskerLeft A (koszulBraiding B W).hom k =
      (b * c).negOnePow •
        (CategoryTheory.GradedObject.Monoidal.ιTensorObj₃ A B W a b c k h ≫ CategoryTheory.GradedObject.Monoidal.whiskerLeft A (CategoryTheory.GradedObject.Monoidal.braiding B W).hom k) := by
  simp only [CategoryTheory.GradedObject.Monoidal.ιTensorObj₃_eq A B W a b c k h _ rfl, assoc, CategoryTheory.GradedObject.Monoidal.ι_tensorHom,
    CategoryTheory.GradedObject.categoryOfGradedObjects_id, id_tensorHom, ← whiskerLeft_comp_assoc,
    ι_koszulBraiding_hom_eq_smul, whiskerLeft_units_smul, CategoryTheory.Linear.units_smul_comp]

omit [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalPreadditive C] in
/-- On a summand, whiskering Mathlib's sign-free braiding of `A` and `B` by `W` is the braiding of
`C` on the corresponding factors. -/
@[reassoc]
lemma ιTensorObj₃'_whiskerRight_braiding_hom (A B W : CategoryTheory.GradedObject ℤ C) [CategoryTheory.GradedObject.HasTensor A B]
    [CategoryTheory.GradedObject.HasTensor B A] [CategoryTheory.GradedObject.HasTensor (CategoryTheory.GradedObject.Monoidal.tensorObj A B) W] [CategoryTheory.GradedObject.HasTensor (CategoryTheory.GradedObject.Monoidal.tensorObj B A) W] (a b c k : ℤ)
    (h : a + b + c = k) :
    CategoryTheory.GradedObject.Monoidal.ιTensorObj₃' A B W a b c k h ≫ CategoryTheory.GradedObject.Monoidal.whiskerRight (CategoryTheory.GradedObject.Monoidal.braiding A B).hom W k =
      ((β_ (A a) (B b)).hom ▷ W c) ≫
        CategoryTheory.GradedObject.Monoidal.ιTensorObj₃' B A W b a c k (by rw [add_comm b a]; exact h) := by
  simp only [CategoryTheory.GradedObject.Monoidal.ιTensorObj₃'_eq A B W a b c k h _ rfl,
    CategoryTheory.GradedObject.Monoidal.ιTensorObj₃'_eq B A W b a c k (by rwa [add_comm b a]) (a + b) (add_comm b a),
    assoc, CategoryTheory.GradedObject.Monoidal.ι_tensorHom, CategoryTheory.GradedObject.categoryOfGradedObjects_id, tensorHom_id, ← comp_whiskerRight_assoc]
  simp [CategoryTheory.GradedObject.Monoidal.braiding]

omit [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalPreadditive C] in
/-- On a summand, whiskering Mathlib's sign-free braiding of `B` and `W` by `A` is the braiding of
`C` on the corresponding factors. -/
@[reassoc]
lemma ιTensorObj₃_whiskerLeft_braiding_hom (A B W : CategoryTheory.GradedObject ℤ C) [CategoryTheory.GradedObject.HasTensor B W]
    [CategoryTheory.GradedObject.HasTensor W B] [CategoryTheory.GradedObject.HasTensor A (CategoryTheory.GradedObject.Monoidal.tensorObj B W)] [CategoryTheory.GradedObject.HasTensor A (CategoryTheory.GradedObject.Monoidal.tensorObj W B)] (a b c k : ℤ)
    (h : a + b + c = k) :
    CategoryTheory.GradedObject.Monoidal.ιTensorObj₃ A B W a b c k h ≫ CategoryTheory.GradedObject.Monoidal.whiskerLeft A (CategoryTheory.GradedObject.Monoidal.braiding B W).hom k =
      (A a ◁ (β_ (B b) (W c)).hom) ≫
        CategoryTheory.GradedObject.Monoidal.ιTensorObj₃ A W B a c b k (by rw [add_assoc, add_comm c b, ← add_assoc]; exact h) := by
  simp only [CategoryTheory.GradedObject.Monoidal.ιTensorObj₃_eq A B W a b c k h _ rfl,
    CategoryTheory.GradedObject.Monoidal.ιTensorObj₃_eq A W B a c b k (by rwa [add_assoc, add_comm c b, ← add_assoc]) (b + c)
      (add_comm c b),
    assoc, CategoryTheory.GradedObject.Monoidal.ι_tensorHom, CategoryTheory.GradedObject.categoryOfGradedObjects_id, id_tensorHom, ← whiskerLeft_comp_assoc]
  simp [CategoryTheory.GradedObject.Monoidal.braiding]

/-- The first hexagon identity for the Koszul braiding. -/
lemma koszulHexagon_forward [CategoryTheory.GradedObject.HasTensor X Y] [CategoryTheory.GradedObject.HasTensor Y X] [CategoryTheory.GradedObject.HasTensor Y Z]
    [CategoryTheory.GradedObject.HasTensor Z X] [CategoryTheory.GradedObject.HasTensor X Z]
    [CategoryTheory.GradedObject.HasTensor (CategoryTheory.GradedObject.Monoidal.tensorObj X Y) Z] [CategoryTheory.GradedObject.HasTensor X (CategoryTheory.GradedObject.Monoidal.tensorObj Y Z)]
    [CategoryTheory.GradedObject.HasTensor (CategoryTheory.GradedObject.Monoidal.tensorObj Y Z) X] [CategoryTheory.GradedObject.HasTensor Y (CategoryTheory.GradedObject.Monoidal.tensorObj Z X)]
    [CategoryTheory.GradedObject.HasTensor (CategoryTheory.GradedObject.Monoidal.tensorObj Y X) Z] [CategoryTheory.GradedObject.HasTensor Y (CategoryTheory.GradedObject.Monoidal.tensorObj X Z)]
    [CategoryTheory.GradedObject.HasGoodTensor₁₂Tensor X Y Z] [CategoryTheory.GradedObject.HasGoodTensorTensor₂₃ X Y Z]
    [CategoryTheory.GradedObject.HasGoodTensor₁₂Tensor Y Z X] [CategoryTheory.GradedObject.HasGoodTensorTensor₂₃ Y Z X]
    [CategoryTheory.GradedObject.HasGoodTensor₁₂Tensor Y X Z] [CategoryTheory.GradedObject.HasGoodTensorTensor₂₃ Y X Z] :
    (CategoryTheory.GradedObject.Monoidal.associator X Y Z).hom ≫ (koszulBraiding X (CategoryTheory.GradedObject.Monoidal.tensorObj Y Z)).hom ≫ (CategoryTheory.GradedObject.Monoidal.associator Y Z X).hom =
      CategoryTheory.GradedObject.Monoidal.whiskerRight (koszulBraiding X Y).hom Z ≫ (CategoryTheory.GradedObject.Monoidal.associator Y X Z).hom ≫
        CategoryTheory.GradedObject.Monoidal.whiskerLeft Y (koszulBraiding X Z).hom := by
  ext k i₁ i₂ i₃ h
  have H := congrArg (fun φ ↦ CategoryTheory.GradedObject.Monoidal.ιTensorObj₃' X Y Z i₁ i₂ i₃ k h ≫ φ k)
    (CategoryTheory.GradedObject.Monoidal.hexagon_forward X Y Z)
  simp only [CategoryTheory.GradedObject.categoryOfGradedObjects_comp] at H ⊢
  conv_lhs => rw [CategoryTheory.GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_koszulBraiding_hom_assoc,
    CategoryTheory.Linear.units_smul_comp, assoc, CategoryTheory.Linear.comp_units_smul,
    ← CategoryTheory.GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc X Y Z i₁ i₂ i₃ k h]
  conv_rhs => rw [ιTensorObj₃'_whiskerRight_koszulBraiding_hom_assoc, CategoryTheory.Linear.units_smul_comp,
    assoc, ιTensorObj₃'_whiskerRight_braiding_hom_assoc, CategoryTheory.GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc,
    ιTensorObj₃_whiskerLeft_koszulBraiding_hom, CategoryTheory.Linear.comp_units_smul, CategoryTheory.Linear.comp_units_smul,
    ← CategoryTheory.GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc Y X Z i₂ i₁ i₃ k (by omega),
    ← ιTensorObj₃'_whiskerRight_braiding_hom_assoc X Y Z i₁ i₂ i₃ k h, smul_smul]
  rw [mul_add, Int.negOnePow_add, H]

/-- The second hexagon identity for the Koszul braiding. -/
lemma koszulHexagon_reverse [CategoryTheory.GradedObject.HasTensor X Y] [CategoryTheory.GradedObject.HasTensor Y Z] [CategoryTheory.GradedObject.HasTensor Z X]
    [CategoryTheory.GradedObject.HasTensor Z Y] [CategoryTheory.GradedObject.HasTensor X Z]
    [CategoryTheory.GradedObject.HasTensor (CategoryTheory.GradedObject.Monoidal.tensorObj X Y) Z] [CategoryTheory.GradedObject.HasTensor X (CategoryTheory.GradedObject.Monoidal.tensorObj Y Z)]
    [CategoryTheory.GradedObject.HasTensor Z (CategoryTheory.GradedObject.Monoidal.tensorObj X Y)] [CategoryTheory.GradedObject.HasTensor (CategoryTheory.GradedObject.Monoidal.tensorObj Z X) Y]
    [CategoryTheory.GradedObject.HasTensor X (CategoryTheory.GradedObject.Monoidal.tensorObj Z Y)] [CategoryTheory.GradedObject.HasTensor (CategoryTheory.GradedObject.Monoidal.tensorObj X Z) Y]
    [CategoryTheory.GradedObject.HasGoodTensor₁₂Tensor X Y Z] [CategoryTheory.GradedObject.HasGoodTensorTensor₂₃ X Y Z]
    [CategoryTheory.GradedObject.HasGoodTensor₁₂Tensor Z X Y] [CategoryTheory.GradedObject.HasGoodTensorTensor₂₃ Z X Y]
    [CategoryTheory.GradedObject.HasGoodTensor₁₂Tensor X Z Y] [CategoryTheory.GradedObject.HasGoodTensorTensor₂₃ X Z Y] :
    (CategoryTheory.GradedObject.Monoidal.associator X Y Z).inv ≫ (koszulBraiding (CategoryTheory.GradedObject.Monoidal.tensorObj X Y) Z).hom ≫ (CategoryTheory.GradedObject.Monoidal.associator Z X Y).inv =
      CategoryTheory.GradedObject.Monoidal.whiskerLeft X (koszulBraiding Y Z).hom ≫ (CategoryTheory.GradedObject.Monoidal.associator X Z Y).inv ≫
        CategoryTheory.GradedObject.Monoidal.whiskerRight (koszulBraiding X Z).hom Y := by
  ext k i₁ i₂ i₃ h
  have H := congrArg (fun φ ↦ CategoryTheory.GradedObject.Monoidal.ιTensorObj₃ X Y Z i₁ i₂ i₃ k h ≫ φ k)
    (CategoryTheory.GradedObject.Monoidal.hexagon_reverse X Y Z)
  simp only [CategoryTheory.GradedObject.categoryOfGradedObjects_comp] at H ⊢
  conv_lhs => rw [CategoryTheory.GradedObject.Monoidal.ιTensorObj₃_associator_inv_assoc, ιTensorObj₃'_koszulBraiding_hom_assoc,
    CategoryTheory.Linear.units_smul_comp, assoc, CategoryTheory.Linear.comp_units_smul,
    ← CategoryTheory.GradedObject.Monoidal.ιTensorObj₃_associator_inv_assoc X Y Z i₁ i₂ i₃ k h]
  conv_rhs => rw [ιTensorObj₃_whiskerLeft_koszulBraiding_hom_assoc, CategoryTheory.Linear.units_smul_comp,
    assoc, ιTensorObj₃_whiskerLeft_braiding_hom_assoc, CategoryTheory.GradedObject.Monoidal.ιTensorObj₃_associator_inv_assoc,
    ιTensorObj₃'_whiskerRight_koszulBraiding_hom, CategoryTheory.Linear.comp_units_smul, CategoryTheory.Linear.comp_units_smul,
    ← CategoryTheory.GradedObject.Monoidal.ιTensorObj₃_associator_inv_assoc X Z Y i₁ i₃ i₂ k (by omega),
    ← ιTensorObj₃_whiskerLeft_braiding_hom_assoc X Y Z i₁ i₂ i₃ k h, smul_smul]
  rw [add_mul, Int.negOnePow_add, mul_comm, H]

end Braided

omit [CategoryTheory.MonoidalPreadditive C] in
/-- The Koszul braiding is symmetric when the braiding of `C` is. -/
@[reassoc (attr := simp)]
lemma koszulBraiding_symmetry [CategoryTheory.SymmetricCategory C] [CategoryTheory.GradedObject.HasTensor X Y] [CategoryTheory.GradedObject.HasTensor Y X] :
    (koszulBraiding X Y).hom ≫ (koszulBraiding Y X).hom = 𝟙 _ := by
  ext k i j h
  simp [CategoryTheory.Linear.units_smul_comp, CategoryTheory.Linear.comp_units_smul, smul_smul, mul_comm j i]

end Monoidal

section Instances

variable
  [∀ (X₁ X₂ : CategoryTheory.GradedObject ℤ C), CategoryTheory.GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : CategoryTheory.GradedObject ℤ C), CategoryTheory.GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : CategoryTheory.GradedObject ℤ C), CategoryTheory.GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasInitial C]
  [∀ X₁, PreservesColimit (CategoryTheory.Functor.empty.{0} C)
    ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (CategoryTheory.Functor.empty.{0} C)
    ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : CategoryTheory.GradedObject ℤ C), CategoryTheory.GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- The braided structure on `ℤ`-graded objects given by the Koszul sign rule. -/
@[instance_reducible]
noncomputable def koszulBraidedCategory [CategoryTheory.BraidedCategory C] :
    CategoryTheory.BraidedCategory (CategoryTheory.GradedObject ℤ C) where
  braiding X Y := Monoidal.koszulBraiding X Y
  braiding_naturality_left _ _ := Monoidal.koszulBraiding_naturality_left _ _
  braiding_naturality_right _ _ _ _ := Monoidal.koszulBraiding_naturality_right _ _
  hexagon_forward _ _ _ := Monoidal.koszulHexagon_forward _ _ _
  hexagon_reverse _ _ _ := Monoidal.koszulHexagon_reverse _ _ _

/-- The symmetric monoidal structure on `ℤ`-graded objects given by the Koszul sign rule: for
graded `F`-vector spaces, `v ⊗ w ↦ (-1)^{pq} w ⊗ v` on `V^p ⊗ W^q`. -/
@[instance_reducible]
noncomputable def koszulSymmetricCategory [CategoryTheory.SymmetricCategory C] :
    CategoryTheory.SymmetricCategory (CategoryTheory.GradedObject ℤ C) where
  __ := koszulBraidedCategory
  symmetry X Y := Monoidal.koszulBraiding_symmetry X Y

/-- The commutativity constraint of `koszulBraidedCategory` is the Koszul braiding. -/
lemma koszulBraidedCategory_braiding [CategoryTheory.BraidedCategory C] (X Y : CategoryTheory.GradedObject ℤ C) :
    @CategoryTheory.BraidedCategory.braiding _ _ _ koszulBraidedCategory X Y = Monoidal.koszulBraiding X Y :=
  rfl

end Instances

end GradedObject

end CategoryTheory
end Stacks
