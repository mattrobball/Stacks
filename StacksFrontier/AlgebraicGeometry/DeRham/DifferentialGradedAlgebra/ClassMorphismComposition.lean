module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DifferentialGradedDerivedForgetCommShift
public import StacksFrontier.AlgebraicGeometry.DeRham.LerayHirsch.GlobalCohomology
public import StacksFrontier.AlgebraicGeometry.DeRham.CupProduct.CupProductOnCohomology
public import StacksFrontier.CategoryTheory.Shift.ShiftedHomIterate
import StacksFrontier.CategoryTheory.Shift.ShiftedHomConj
import StacksCore.Tactic.StacksAttribute

/-!
# Composing the morphisms `ξ' : Ω^• ⟶ Ω^•[n]` of Remark 0FU7

Let `φ : A ⟶ 𝒪_X` be a morphism of sheaves of commutative rings on a ringed space `X` and let
`Ω^•` be the relative de Rham complex. Remark 0FU7 attaches to `ξ ∈ H^n_{dR}` a morphism
`ξ' : Ω^• ⟶ Ω^•[n]` of `D(A)`, characterized by lifting to the derived category of right
differential graded `Ω^•`-modules and by `ξ'(1) = ξ`. This file shows that the construction is
multiplicative:

* `1' = id` for the unit `1 ∈ H^0_{dR}`;
* `η'[n] ∘ ξ' = (η ∪ ξ)'` for `ξ ∈ H^n_{dR}` and `η ∈ H^m_{dR}`, the composite read as a morphism
  `Ω^• ⟶ Ω^•[m][n] = Ω^•[n + m]` (`CategoryTheory.ShiftedHom.comp`);

so that, for `ξ ∈ H^d_{dR}`, the `t`-fold composite `ξ'[d(t - 1)] ∘ ⋯ ∘ ξ'[d] ∘ ξ'` is the
morphism attached to the cup power `ξ^t`. This is the first assertion of Remark 0FUN beyond
Proposition 0FMR, for `ξ = c₁^{dR}(𝒪_P(1))` and `d = 2`.

Both properties of `ξ'` are checked on the characterization: forgetting the differential graded
structure commutes with the translations
(`SheafOfModules.DifferentialGradedModule.derivedForget_commShift`), so a composite of lifts is a
lift of the composite; and the value at `1` of a composite is computed by property (3) of
Remark 0FU7 (`AlgebraicGeometry.SheafOfModules.deRhamCohomologyCup_eq_deRhamClassMorphism`).

## Main definitions

* `AlgebraicGeometry.SheafOfModules.deRhamCohomologyPow`: the cup power `ξ^t ∈ H^{dt}_{dR}` of
  `ξ ∈ H^d_{dR}`, `ξ^0 = 1` and `ξ^{t + 1} = ξ ∪ ξ^t`.

## Main results

* `AlgebraicGeometry.SheafOfModules.deRhamClassMorphism_one`: `1' = id`.
* `AlgebraicGeometry.SheafOfModules.deRhamClassMorphism_comp`: `η'[n] ∘ ξ' = (η ∪ ξ)'`.
* `AlgebraicGeometry.SheafOfModules.iterate_deRhamClassMorphism`:
  `ξ'[d(t - 1)] ∘ ⋯ ∘ ξ'[d] ∘ ξ' = (ξ^t)'`.

## References

* [Stacks Project, Tag 0FU7](https://stacks.math.columbia.edu/tag/0FU7)
* [Stacks Project, Tag 0FUN](https://stacks.math.columbia.edu/tag/0FUN)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Stacks.Cohomology.RealizationShift (shiftHomologyIsoU)
open scoped Stacks.StandardDerivedModel

universe u

/-! ### Shifted morphisms on cohomology -/

namespace Stacks.Cohomology.RealizationShift

variable {C : Type*} [Category* C] [HasShift C ℤ] {B : Type*} [Category* B] [Abelian B]
  [HasDerivedCategory B] (F : C ⥤ DerivedCategory B) [hF : F.CommShift ℤ]

/-- **A composite of shifted morphisms on cohomology.** For `f₁ : X ⟶ X[n]` and
`f₂ : X ⟶ X[m]` with `m + n = k`, the map induced on `H⁰(F(-))` by `f₂[n] ∘ f₁ : X ⟶ X[k]`, read
through `H⁰(F(X[k])) = Hᵏ(F X)`, is the map induced by `f₁`, read through
`H⁰(F(X[n])) = Hⁿ(F X)`, followed by the map induced by `f₂` on `Hⁿ(F(-))` and
`Hⁿ(F(X[m])) = Hᵏ(F X)`. -/
theorem homologyMap_comp_shiftHomologyIsoU {X : C} {n m k : ℤ} (f₁ : X ⟶ X⟦n⟧)
    (f₂ : X ⟶ X⟦m⟧) (h : m + n = k) :
    (DerivedCategory.homologyFunctor B 0).map (F.map (ShiftedHom.comp f₁ f₂ h)) ≫
        (shiftHomologyIsoU F X k 0 k (add_zero k)).hom =
      (DerivedCategory.homologyFunctor B 0).map (F.map f₁) ≫
        (shiftHomologyIsoU F X n 0 n (add_zero n)).hom ≫
        (DerivedCategory.homologyFunctor B n).map (F.map f₂) ≫
        (shiftHomologyIsoU F X m n k h).hom := by
  have hnat := Stacks.DeRham.GysinCupHodge.shiftHomologyIsoU_naturality F f₂ n 0 n (add_zero n)
  have hadd := shiftHomologyIsoU_add F X n m k h 0 n k (add_zero n) (by rw [← h, add_comm])
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [← hadd, reassoc_of% hnat]

/-- **The identity in degree zero on cohomology**: the map induced on `H⁰(F(-))` by the
identity `X ⟶ X[0]`, read through `H⁰(F(X[0])) = H⁰(F X)`, is the identity. -/
theorem homologyMap_mk₀_id_shiftHomologyIsoU (X : C) :
    (DerivedCategory.homologyFunctor B 0).map (F.map (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 X))) ≫
        (shiftHomologyIsoU F X 0 0 0 (add_zero 0)).hom = 𝟙 _ := by
  rw [shiftHomologyIsoU_zero_hom, ← Functor.map_comp, ← Functor.map_comp]
  simp [ShiftedHom.mk₀, shiftFunctorZero']

end Stacks.Cohomology.RealizationShift

/-! ### Forgetting the action commutes with composition of shifted morphisms -/

namespace SheafOfModules.DifferentialGradedModule

/-- If `c = F(t) ≫ r₁ ≫ r₂ ≫ r₃ ≫ S(a)` and `a ≫ b = 𝟙`, then `a ≫ F(g ≫ t) ≫ r₁ ≫ r₂ ≫ r₃` is
`a ≫ (F(g) ≫ c) ≫ S(b)`. -/
private theorem _root_.Stacks.SheafOfModules.DifferentialGradedModule.comp_map_comp_eq {D E : Type*} [Category* D] [Category* E] (F : D ⥤ E)
    (S : E ⥤ E) {P Q R : D} {U V W : E} (a : U ⟶ F.obj P) (b : F.obj P ⟶ U) (g : P ⟶ Q)
    (t : Q ⟶ R) (r₁ : F.obj R ⟶ V) (r₂ : V ⟶ W) (r₃ : W ⟶ S.obj U)
    (c : F.obj Q ⟶ S.obj (F.obj P)) (hc : c = F.map t ≫ r₁ ≫ r₂ ≫ r₃ ≫ S.map a)
    (hab : a ≫ b = 𝟙 U) :
    a ≫ F.map (g ≫ t) ≫ r₁ ≫ r₂ ≫ r₃ = a ≫ (F.map g ≫ c) ≫ S.map b := by
  rw [hc, Functor.map_comp]
  simp only [Category.assoc, ← S.map_comp, hab, S.map_id, Category.comp_id]

/-- If `f' = e⁻¹ ≫ f ≫ S(e)`, then `f = e ≫ f' ≫ S(e⁻¹)`. -/
private theorem _root_.Stacks.SheafOfModules.DifferentialGradedModule.eq_hom_comp_comp_map_inv {C : Type*} [Category* C] (S : C ⥤ C) {P Q : C}
    (e : P ≅ Q) (f : P ⟶ S.obj P) (f' : Q ⟶ S.obj Q) (hf : f' = e.inv ≫ f ≫ S.map e.hom) :
    f = e.hom ≫ f' ≫ S.map e.inv := by
  simp [hf]

/-- Conjugating the identity in degree zero by an isomorphism gives the identity. -/
private theorem _root_.Stacks.SheafOfModules.DifferentialGradedModule.inv_comp_mk₀_comp_map_hom {C : Type*} [Category* C] [HasShift C ℤ] {P Q : C}
    (e : P ≅ Q) (m₀ : ℤ) (hm₀ : m₀ = 0) {f : P ⟶ P} (hf : f = 𝟙 P) :
    e.inv ≫ ShiftedHom.mk₀ m₀ hm₀ f ≫ e.hom⟦m₀⟧' = ShiftedHom.mk₀ m₀ hm₀ (𝟙 Q) := by
  simp [hf, ShiftedHom.mk₀, ← NatTrans.naturality]

variable {X : Stacks.AlgebraicGeometry.RingedSite.{u, u, u}}
  (A : Stacks.SheafOfModules.DifferentialGradedAlgebra.{u, u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))
  (M : Stacks.SheafOfModules.DifferentialGradedModule.{u, u, u} A)

/-- **Forgetting the action on a morphism `M ⟶ M[n]` of `D(A, d)` is applying the forgetful
functor and its commutation with the translation** (`CategoryTheory.ShiftedHom.map`), read through
the identification `Localization.Lifting.iso` of `toDerivedCategory A ⋙ derivedForget A` with
`homotopyForget A` at both ends. -/
theorem _root_.Stacks.SheafOfModules.DifferentialGradedModule.derivedForgetShiftedHom_eq (n : ℤ)
    (g : (Stacks.SheafOfModules.DifferentialGradedModule.toDerivedCategory.{u, u, u} A).obj ((Stacks.SheafOfModules.DifferentialGradedModule.HomotopyCategory.quotient A).obj M) ⟶
        ((Stacks.SheafOfModules.DifferentialGradedModule.toDerivedCategory.{u, u, u} A).obj ((Stacks.SheafOfModules.DifferentialGradedModule.HomotopyCategory.quotient A).obj M))⟦n⟧) :
    Stacks.SheafOfModules.DifferentialGradedModule.derivedForgetShiftedHom A M n g =
      (Localization.Lifting.iso (Stacks.SheafOfModules.DifferentialGradedModule.toDerivedCategory.{u, u, u} A) (Stacks.SheafOfModules.DifferentialGradedModule.quasiIsomorphisms.{u, u, u} A)
          (Stacks.SheafOfModules.DifferentialGradedModule.homotopyForget.{u + 1, u, u, u} A) (Stacks.SheafOfModules.DifferentialGradedModule.derivedForget.{u + 1, u, u, u} A)).inv.app
          ((Stacks.SheafOfModules.DifferentialGradedModule.HomotopyCategory.quotient A).obj M) ≫
        ShiftedHom.map g (Stacks.SheafOfModules.DifferentialGradedModule.derivedForget.{u + 1, u, u, u} A) ≫
        ((Localization.Lifting.iso (Stacks.SheafOfModules.DifferentialGradedModule.toDerivedCategory.{u, u, u} A)
          (Stacks.SheafOfModules.DifferentialGradedModule.quasiIsomorphisms.{u, u, u} A) (Stacks.SheafOfModules.DifferentialGradedModule.homotopyForget.{u + 1, u, u, u} A)
          (Stacks.SheafOfModules.DifferentialGradedModule.derivedForget.{u + 1, u, u, u} A)).hom.app ((Stacks.SheafOfModules.DifferentialGradedModule.HomotopyCategory.quotient A).obj M))⟦n⟧' :=
  Stacks.SheafOfModules.DifferentialGradedModule.comp_map_comp_eq (Stacks.SheafOfModules.DifferentialGradedModule.derivedForget.{u + 1, u, u, u} A) (shiftFunctor _ n) _ _ g _ _ _ _ _
    (Stacks.SheafOfModules.DifferentialGradedModule.derivedForget_commShiftIso_hom_app_quotient A n M) (Iso.inv_hom_id_app _ _)

/-- **Forgetting the action is compatible with the composition of shifted morphisms.** -/
theorem _root_.Stacks.SheafOfModules.DifferentialGradedModule.derivedForgetShiftedHom_comp {n m k : ℤ}
    (g₁ : (Stacks.SheafOfModules.DifferentialGradedModule.toDerivedCategory.{u, u, u} A).obj ((Stacks.SheafOfModules.DifferentialGradedModule.HomotopyCategory.quotient A).obj M) ⟶
        ((Stacks.SheafOfModules.DifferentialGradedModule.toDerivedCategory.{u, u, u} A).obj ((Stacks.SheafOfModules.DifferentialGradedModule.HomotopyCategory.quotient A).obj M))⟦n⟧)
    (g₂ : (Stacks.SheafOfModules.DifferentialGradedModule.toDerivedCategory.{u, u, u} A).obj ((Stacks.SheafOfModules.DifferentialGradedModule.HomotopyCategory.quotient A).obj M) ⟶
        ((Stacks.SheafOfModules.DifferentialGradedModule.toDerivedCategory.{u, u, u} A).obj ((Stacks.SheafOfModules.DifferentialGradedModule.HomotopyCategory.quotient A).obj M))⟦m⟧)
    (h : m + n = k) :
    Stacks.SheafOfModules.DifferentialGradedModule.derivedForgetShiftedHom A M k (ShiftedHom.comp g₁ g₂ h) =
      ShiftedHom.comp (Stacks.SheafOfModules.DifferentialGradedModule.derivedForgetShiftedHom A M n g₁) (Stacks.SheafOfModules.DifferentialGradedModule.derivedForgetShiftedHom A M m g₂) h := by
  rw [Stacks.SheafOfModules.DifferentialGradedModule.derivedForgetShiftedHom_eq, Stacks.SheafOfModules.DifferentialGradedModule.derivedForgetShiftedHom_eq A M n g₁]
  refine Stacks.CategoryTheory.ShiftedHom.conj_map_comp (Stacks.SheafOfModules.DifferentialGradedModule.derivedForget.{u + 1, u, u, u} A)
    ((Localization.Lifting.iso _ (Stacks.SheafOfModules.DifferentialGradedModule.quasiIsomorphisms.{u, u, u} A) _ _).app _)
    ((Localization.Lifting.iso _ (Stacks.SheafOfModules.DifferentialGradedModule.quasiIsomorphisms.{u, u, u} A) _ _).app _)
    ((Localization.Lifting.iso _ (Stacks.SheafOfModules.DifferentialGradedModule.quasiIsomorphisms.{u, u, u} A) _ _).app _) g₁ g₂ _
    (Stacks.SheafOfModules.DifferentialGradedModule.eq_hom_comp_comp_map_inv _ _ _ _ ?_) h
  exact Stacks.SheafOfModules.DifferentialGradedModule.derivedForgetShiftedHom_eq A M m g₂

/-- **Forgetting the action of the identity in degree zero gives the identity.** -/
theorem _root_.Stacks.SheafOfModules.DifferentialGradedModule.derivedForgetShiftedHom_mk₀_id (m₀ : ℤ) (hm₀ : m₀ = 0) :
    Stacks.SheafOfModules.DifferentialGradedModule.derivedForgetShiftedHom A M m₀ (ShiftedHom.mk₀ m₀ hm₀ (𝟙 _)) =
      ShiftedHom.mk₀ m₀ hm₀ (𝟙 _) := by
  rw [Stacks.SheafOfModules.DifferentialGradedModule.derivedForgetShiftedHom_eq, ShiftedHom.map_mk₀]
  exact Stacks.SheafOfModules.DifferentialGradedModule.inv_comp_mk₀_comp_map_hom
    ((Localization.Lifting.iso _ (Stacks.SheafOfModules.DifferentialGradedModule.quasiIsomorphisms.{u, u, u} A) _ _).app _) m₀ hm₀
    ((Stacks.SheafOfModules.DifferentialGradedModule.derivedForget.{u + 1, u, u, u} A).map_id _)

end SheafOfModules.DifferentialGradedModule

/-! ### Composing the morphisms attached to classes -/

namespace AlgebraicGeometry.SheafOfModules

variable {X : RingedSpace.{u, u}} {A : TopCat.Sheaf CommRingCat.{u} X.carrier}

section Algebra

variable (𝒜 : Stacks.SheafOfModules.DifferentialGradedAlgebra.{u, u} (Stacks.AlgebraicGeometry.SheafOfModules.underlyingRingSheaf A))

/-- **Forgetting the action is compatible with composition**, for the regular module. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.dgaForgetHom_comp {n m k : ℤ} (g₁ : Stacks.AlgebraicGeometry.SheafOfModules.dgaDerivedRegular 𝒜 ⟶ (Stacks.AlgebraicGeometry.SheafOfModules.dgaDerivedRegular 𝒜)⟦n⟧)
    (g₂ : Stacks.AlgebraicGeometry.SheafOfModules.dgaDerivedRegular 𝒜 ⟶ (Stacks.AlgebraicGeometry.SheafOfModules.dgaDerivedRegular 𝒜)⟦m⟧) (h : m + n = k) :
    Stacks.AlgebraicGeometry.SheafOfModules.dgaForgetHom 𝒜 k (ShiftedHom.comp g₁ g₂ h) =
      ShiftedHom.comp (Stacks.AlgebraicGeometry.SheafOfModules.dgaForgetHom 𝒜 n g₁) (Stacks.AlgebraicGeometry.SheafOfModules.dgaForgetHom 𝒜 m g₂) h :=
  Stacks.SheafOfModules.DifferentialGradedModule.derivedForgetShiftedHom_comp (X := Stacks.AlgebraicGeometry.SheafOfModules.baseSite A)
    𝒜 (Stacks.SheafOfModules.DifferentialGradedModule.regularModule 𝒜) g₁ g₂ h

/-- Forgetting the action of the identity of the regular module gives the identity. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.dgaForgetHom_mk₀_id (m₀ : ℤ) (hm₀ : m₀ = 0) :
    Stacks.AlgebraicGeometry.SheafOfModules.dgaForgetHom 𝒜 m₀ (ShiftedHom.mk₀ m₀ hm₀ (𝟙 _)) = ShiftedHom.mk₀ m₀ hm₀ (𝟙 _) :=
  Stacks.SheafOfModules.DifferentialGradedModule.derivedForgetShiftedHom_mk₀_id (X := Stacks.AlgebraicGeometry.SheafOfModules.baseSite A)
    𝒜 (Stacks.SheafOfModules.DifferentialGradedModule.regularModule 𝒜) m₀ hm₀

/-- **The value at the unit of a composite** `f₂[n] ∘ f₁ : 𝒜 ⟶ 𝒜[m][n] = 𝒜[k]`, for
`f₁ : 𝒜 ⟶ 𝒜[n]` and `f₂ : 𝒜 ⟶ 𝒜[m]` with `m + n = k`: the map `f₂` induces on `H^n(X, -)`,
applied to `f₁(1) ∈ H^n(X, 𝒜)` and read in `H^n(X, 𝒜[m]) = H^k(X, 𝒜)`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.dgaEvalOne_comp {n m k : ℤ} (f₁ : Stacks.AlgebraicGeometry.SheafOfModules.dgaDerivedObject 𝒜 ⟶ (Stacks.AlgebraicGeometry.SheafOfModules.dgaDerivedObject 𝒜)⟦n⟧)
    (f₂ : Stacks.AlgebraicGeometry.SheafOfModules.dgaDerivedObject 𝒜 ⟶ (Stacks.AlgebraicGeometry.SheafOfModules.dgaDerivedObject 𝒜)⟦m⟧) (h : m + n = k) :
    Stacks.AlgebraicGeometry.SheafOfModules.dgaEvalOne 𝒜 k (ShiftedHom.comp f₁ f₂ h) =
      (Stacks.AlgebraicGeometry.SheafOfModules.dgaShiftHomologyIso 𝒜 m n k h).hom
        ((DerivedCategory.homologyFunctor _ n).map ((Stacks.AlgebraicGeometry.SheafOfModules.derivedSectionsBase A).map f₂)
          (Stacks.AlgebraicGeometry.SheafOfModules.dgaEvalOne 𝒜 n f₁)) := by
  have key := Stacks.Cohomology.RealizationShift.homologyMap_comp_shiftHomologyIsoU
    (hF := (inferInstance : (Stacks.Cohomology.DerivedSectionsLeray.derivedSectionsOverOpen
      (Stacks.AlgebraicGeometry.SheafOfModules.baseRingedSpace A) ⊤).CommShift ℤ))
    (Stacks.Cohomology.DerivedSectionsLeray.derivedSectionsOverOpen (Stacks.AlgebraicGeometry.SheafOfModules.baseRingedSpace A) ⊤) f₁ f₂ h
  exact ConcreteCategory.congr_hom key (Stacks.AlgebraicGeometry.SheafOfModules.dgaOneClass 𝒜)

/-- **The value at the unit of the identity is the unit** `1 ∈ H^0(X, 𝒜)`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.dgaEvalOne_mk₀_id : Stacks.AlgebraicGeometry.SheafOfModules.dgaEvalOne 𝒜 0 (ShiftedHom.mk₀ 0 rfl (𝟙 _)) = Stacks.AlgebraicGeometry.SheafOfModules.dgaOneClass 𝒜 := by
  have key := Stacks.Cohomology.RealizationShift.homologyMap_mk₀_id_shiftHomologyIsoU
    (Stacks.Cohomology.DerivedSectionsLeray.derivedSectionsOverOpen (Stacks.AlgebraicGeometry.SheafOfModules.baseRingedSpace A) ⊤)
    (Stacks.AlgebraicGeometry.SheafOfModules.dgaDerivedObject 𝒜)
  exact ConcreteCategory.congr_hom key (Stacks.AlgebraicGeometry.SheafOfModules.dgaOneClass 𝒜)

end Algebra

section DeRham

variable {φ : A ⟶ X.sheaf}
  (B : Stacks.SheafOfModules.TensorExteriorSymmetricAlgebras
    (Opens.grothendieckTopology X.carrier) (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials.{u, u, u} φ))
  (D : Stacks.AlgebraicGeometry.SheafOfModules.DeRhamDifferential B)

/-- **Stacks Project, Tag 0FU7: the morphism attached to the unit `1 ∈ H^0_{dR}` is the
identity** of `Ω^•`, read as a morphism `Ω^• ⟶ Ω^•[0]`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.deRhamClassMorphism_one :
    Stacks.AlgebraicGeometry.SheafOfModules.deRhamClassMorphism B D 0 (Stacks.AlgebraicGeometry.SheafOfModules.deRhamOneClass B D) = ShiftedHom.mk₀ 0 rfl (𝟙 _) := by
  refine (Stacks.AlgebraicGeometry.SheafOfModules.eq_deRhamClassMorphism B D 0 (Stacks.AlgebraicGeometry.SheafOfModules.deRhamOneClass B D)
    ⟨ShiftedHom.mk₀ 0 rfl (𝟙 _), Stacks.AlgebraicGeometry.SheafOfModules.dgaForgetHom_mk₀_id _ 0 rfl⟩ ?_).symm
  exact Stacks.AlgebraicGeometry.SheafOfModules.dgaEvalOne_mk₀_id _

/-- **Stacks Project, Tag 0FU7: the construction is multiplicative.** For `ξ ∈ H^n_{dR}` and
`η ∈ H^m_{dR}`, the composite `η'[n] ∘ ξ' : Ω^• ⟶ Ω^•[m][n] = Ω^•[k]`, `m + n = k`, is the morphism
attached to `η ∪ ξ ∈ H^k_{dR}`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.deRhamClassMorphism_comp {n m k : ℤ} (ξ : Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomology B D n)
    (η : Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomology B D m) (h : m + n = k) :
    ShiftedHom.comp (Stacks.AlgebraicGeometry.SheafOfModules.deRhamClassMorphism B D n ξ) (Stacks.AlgebraicGeometry.SheafOfModules.deRhamClassMorphism B D m η) h =
      Stacks.AlgebraicGeometry.SheafOfModules.deRhamClassMorphism B D k
        (Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology B D h (Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyCup B D m n η ξ)) := by
  obtain ⟨g₁, hg₁⟩ := Stacks.AlgebraicGeometry.SheafOfModules.exists_lift_deRhamClassMorphism B D n ξ
  obtain ⟨g₂, hg₂⟩ := Stacks.AlgebraicGeometry.SheafOfModules.exists_lift_deRhamClassMorphism B D m η
  refine Stacks.AlgebraicGeometry.SheafOfModules.eq_deRhamClassMorphism B D k _ ⟨ShiftedHom.comp g₁ g₂ h, ?_⟩ ?_
  · rw [Stacks.AlgebraicGeometry.SheafOfModules.deRhamForgetHom, Stacks.AlgebraicGeometry.SheafOfModules.dgaForgetHom_comp, ← Stacks.AlgebraicGeometry.SheafOfModules.deRhamForgetHom, ← Stacks.AlgebraicGeometry.SheafOfModules.deRhamForgetHom, hg₁, hg₂]
    rfl
  · subst h
    refine (Stacks.AlgebraicGeometry.SheafOfModules.dgaEvalOne_comp _ _ _ rfl).trans ?_
    have hξ : Stacks.AlgebraicGeometry.SheafOfModules.dgaEvalOne (Stacks.AlgebraicGeometry.SheafOfModules.deRhamDifferentialGradedAlgebra B D) n (Stacks.AlgebraicGeometry.SheafOfModules.deRhamClassMorphism B D n ξ) =
        ξ := Stacks.AlgebraicGeometry.SheafOfModules.deRhamEvalOne_deRhamClassMorphism B D n ξ
    rw [hξ]
    exact (Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyCup_eq_deRhamClassMorphism B D m n η ξ).symm

/-- **The cup power** `ξ^t ∈ H^{dt}_{dR}` of `ξ ∈ H^d_{dR}`: `ξ^0 = 1`, `ξ^{t + 1} = ξ ∪ ξ^t`. -/
def _root_.Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyPow (d : ℕ) (ξ : Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomology B D (d : ℤ)) :
    (t : ℕ) → Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomology B D ((d * t : ℕ) : ℤ)
  | 0 => Stacks.AlgebraicGeometry.SheafOfModules.deRhamOneClass B D
  | t + 1 => Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology B D (by push_cast; ring)
      (Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyCup B D d (d * t : ℕ) ξ (Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyPow d ξ t))

/-- The zeroth cup power of a de Rham class is the unit class: `ξ^0 = 1`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyPow_zero (d : ℕ) (ξ : Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomology B D (d : ℤ)) :
    Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyPow B D d ξ 0 = Stacks.AlgebraicGeometry.SheafOfModules.deRhamOneClass B D :=
  rfl

/-- The `(t + 1)`-st cup power of a de Rham class is `ξ^{t + 1} = ξ ∪ ξ^t`, reindexed to degree
`d(t + 1)`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyPow_succ (d : ℕ) (ξ : Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomology B D (d : ℤ)) (t : ℕ) :
    Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyPow B D d ξ (t + 1) = Stacks.AlgebraicGeometry.SheafOfModules.reindexDeRhamCohomology B D (by push_cast; ring)
      (Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyCup B D d (d * t : ℕ) ξ (Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyPow B D d ξ t)) :=
  rfl

/-- **Stacks Project, Tag 0FUN: the composite `ξ'[d(t - 1)] ∘ ⋯ ∘ ξ'[d] ∘ ξ' : Ω^• ⟶ Ω^•[dt]` is
the morphism of Remark 0FU7 attached to `ξ^t`**, for `ξ ∈ H^d_{dR}`; Remark 0FUN states it for
`ξ = c₁^{dR}(𝒪_P(1))` and `d = 2`. -/
@[stacks 0FUN "xi'[2(t-1)] o ... o xi'[2] o xi' is the morphism of Remark 0FU7 attached to xi^t; \
stated for every class xi of every degree d, the remark's case being xi = c_1^dR(O_P(1)), d = 2"]
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.iterate_deRhamClassMorphism (d : ℕ) (ξ : Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomology B D (d : ℤ)) (t : ℕ) :
    Stacks.CategoryTheory.ShiftedHom.iterate d (Stacks.AlgebraicGeometry.SheafOfModules.deRhamClassMorphism B D d ξ) t =
      Stacks.AlgebraicGeometry.SheafOfModules.deRhamClassMorphism B D ((d * t : ℕ) : ℤ) (Stacks.AlgebraicGeometry.SheafOfModules.deRhamCohomologyPow B D d ξ t) := by
  induction t with
  | zero => exact (Stacks.AlgebraicGeometry.SheafOfModules.deRhamClassMorphism_one B D).symm
  | succ t ih =>
    rw [Stacks.CategoryTheory.ShiftedHom.iterate_succ, ih, Stacks.AlgebraicGeometry.SheafOfModules.deRhamClassMorphism_comp]
    rfl

end DeRham

end AlgebraicGeometry.SheafOfModules

end
