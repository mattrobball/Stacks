module

public import StacksFrontier.AlgebraicGeometry.TateMap.Rule
public import StacksFrontier.AlgebraicGeometry.TateMap.Construction
public import StacksFrontier.AlgebraicGeometry.TateMap.Basic
public import StacksFrontier.RingTheory.TateMap.ClaimEngine
public import StacksFrontier.RingTheory.TateMap.UniversalNice
public import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.ChartFactorization

/-!
# Uniqueness of the Tate rule

Let `c` be a rule assigning to every locally quasi-finite syntomic morphism `f : Y ⟶ X` of
locally Noetherian schemes an isomorphism `det(NL_{Y/X}) ≅ ω_{Y/X}`, and suppose `c` has the two
properties of Stacks 0FKD. Then on every affine chart `(U, V)` of `f` which is a chart base change
of a quasi-finite basic universal chart `univBase n d → univChart n d k` (Example 0FK8), the value
of `c` is the pullback of the Tate map `cUniv` of the universal chart (the proof of 0FKD). Since
the classified charts form a basis of the topology of `Y`, two such rules agree: this is the
uniqueness half of Stacks 0FKD.

## Main definitions

* `AlgebraicGeometry.TateMap.ringValue`: the value of a rule on `Spec B → Spec A` over the whole
  spectra, read on `A → B`.
* `AlgebraicGeometry.TateMap.affineChartCBC`, `specCBCInv`, `specCBCFwd`, `specSquareCBC`: the
  chart base changes identifying coordinate rings with the sections of their spectra, and the
  chart base change of the spectrum of a chart base change.

## Main results

* `Stacks.TateMap.eq_pullbackTate_of_inverse`: pulling back along a bijective square and back.
* `AlgebraicGeometry.TateMap.chartValue_eq_ringValue`: the value on an affine chart is the value on
  its coordinate rings (property (2) for the square of the chart).
* `AlgebraicGeometry.TateMap.ringValue_pullback`: the values on the two sides of a chart base
  change are related by pullback (property (2) for the spectrum of the chart base change).
* `AlgebraicGeometry.TateMap.ringValue_univ`: on a quasi-finite basic universal chart the value is
  `cUniv` (property (1), and niceness of the chart).
* `AlgebraicGeometry.TateMap.chartValue_eq_tateOf_of_isTateRule`: the three combined.
* `AlgebraicGeometry.TateMap.eq_of_isTateRule`: **two rules with the two properties agree**, the
  classified charts forming a basis of the source (`exists_classifiedChart`).

## References

* [Stacks Project, Tag 0FKD](https://stacks.math.columbia.edu/tag/0FKD)
* [Stacks Project, Example 0FK8](https://stacks.math.columbia.edu/tag/0FK8)
-/

@[expose] public noncomputable section

open CategoryTheory Stacks.Discriminant
open scoped TensorProduct

universe u

namespace Stacks.TateMap

/-! ### Pulling back along a bijective square and back -/

section Inverse

variable {A B A' B' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
  [Algebra A B] [Algebra A A'] [Algebra A' B'] [Algebra B B']
  [Algebra.Syntomic A B] [Algebra.Syntomic A' B'] [IsNoetherianRing A] [IsNoetherianRing A']

/-- **Undoing a pullback along a bijective square.** If `e'` is the pullback of `e` along a chart
base change whose two maps are bijective, then `e` is the pullback of `e'` along the inverse
square, for any algebra structures `A' → A`, `B' → B` inverse to the given ones. -/
theorem eq_pullbackTate_of_inverse [Algebra A' A] [Algebra B' B]
    [IsScalarTower A A' A] [IsScalarTower B B' B]
    (D : ChartBaseChange A B A' B') (Dinv : ChartBaseChange A' B' A B)
    {F : FiniteOpenFactorization.{u, u, u} A B} (e : detNL A B ≃ₗ[B] dualizingModule F)
    (G : FiniteOpenFactorization.{u, u, u} A' B') :
    pullbackTate Dinv (pullbackTate D e G) F = e := by
  rw [← pullbackTate_comp D Dinv (ChartBaseChange.refl A B) e G F, pullbackTate_refl,
    dualizingModuleEquiv_refl]
  rfl

end Inverse

end Stacks.TateMap

/-! ### Sections of spectra -/

namespace AlgebraicGeometry.TateMap

open Stacks.TateMap

/-- The whole spectrum, as an affine open. -/
abbrev _root_.Stacks.AlgebraicGeometry.TateMap.topAffine (R : CommRingCat.{u}) : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top _⟩

/-- Equal morphisms of schemes induce equal maps `appLE` on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.appLE_eq_of_eq {S T : Scheme.{u}} {φ ψ : S ⟶ T} (h : φ = ψ) {O : T.Opens} {O' : S.Opens}
    (e : O' ≤ φ ⁻¹ᵁ O) (e' : O' ≤ ψ ⁻¹ᵁ O) : φ.appLE O O' e = ψ.appLE O O' e' := by
  subst h
  rfl

/-- The maps on sections of a morphism of the category of Section 0FKB form a commutative
square on any compatible quadruple of opens. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.appLE_comm {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {f' : Y' ⟶ X'}
    (sq : Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare f f') (U : X.Opens) (V : Y.Opens) (U' : X'.Opens) (V' : Y'.Opens)
    (hVU : V ≤ f ⁻¹ᵁ U) (hU'U : U' ≤ sq.base ⁻¹ᵁ U) (hV'U' : V' ≤ f' ⁻¹ᵁ U')
    (hV'V : V' ≤ sq.cover ⁻¹ᵁ V) :
    f.appLE U V hVU ≫ sq.cover.appLE V V' hV'V =
      sq.base.appLE U U' hU'U ≫ f'.appLE U' V' hV'U' := by
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact Stacks.AlgebraicGeometry.TateMap.appLE_eq_of_eq sq.w _ _

/-- On an affine open `U`, the canonical open immersion `Spec Γ(X, U) → X` induces the inverse of
`Γ(Spec Γ(X, U), ⊤) ≅ Γ(X, U)` on sections over `U`. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.fromSpec_appLE_top {X : Scheme.{u}} (U : X.affineOpens)
    (h : (⊤ : (Spec Γ(X, U.val)).Opens) ≤ U.property.fromSpec ⁻¹ᵁ U.val) :
    U.property.fromSpec.appLE U.val ⊤ h = (Scheme.ΓSpecIso Γ(X, U.val)).inv := by
  rw [Scheme.Hom.appLE, U.property.fromSpec_app_self, Category.assoc, ← Functor.map_comp,
    show ((eqToHom U.property.fromSpec_preimage_self).op ≫ (homOfLE h).op :
      Opposite.op (⊤ : (Spec Γ(X, U.val)).Opens) ⟶ Opposite.op ⊤) = 𝟙 _ from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- On an affine open `U`, the map `Γ(X, U) → Γ(Spec Γ(X, U), ⊤)` induced by
`Spec Γ(X, U) → X` is bijective. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.bijective_fromSpec_appLE_top {X : Scheme.{u}} (U : X.affineOpens)
    (h : (⊤ : (Spec Γ(X, U.val)).Opens) ≤ U.property.fromSpec ⁻¹ᵁ U.val) :
    Function.Bijective (U.property.fromSpec.appLE U.val ⊤ h).hom := by
  rw [Stacks.AlgebraicGeometry.TateMap.fromSpec_appLE_top U h]
  exact ConcreteCategory.bijective_of_isIso _

/-- On the whole spectra, the map on sections of `Spec.map g` is `g`. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.specMap_appLE_top {R S : CommRingCat.{u}} (g : R ⟶ S)
    (h : (⊤ : (Spec S).Opens) ≤ Spec.map g ⁻¹ᵁ ⊤) :
    (Spec.map g).appLE ⊤ ⊤ h = (Scheme.ΓSpecIso R).hom ≫ g ≫ (Scheme.ΓSpecIso S).inv := by
  have h1 : (Spec.map g).appLE ⊤ ⊤ h = (Spec.map g).appTop := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact (Scheme.Hom.appLE_map' _ _ (Scheme.Hom.preimage_top _).symm).symm
  rw [h1, ← Scheme.ΓSpecIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- On an affine open `U`, `Γ(Spec Γ(X, U), ⊤) ≅ Γ(X, U)` undoes the map induced by
`Spec Γ(X, U) → X`. -/
private theorem _root_.Stacks.AlgebraicGeometry.TateMap.ΓSpecIso_hom_fromSpec_appLE_top {X : Scheme.{u}} (U : X.affineOpens)
    (h : (⊤ : (Spec Γ(X, U.val)).Opens) ≤ U.property.fromSpec ⁻¹ᵁ U.val) (a : Γ(X, U.val)) :
    (Scheme.ΓSpecIso Γ(X, U.val)).hom.hom ((U.property.fromSpec.appLE U.val ⊤ h).hom a) = a := by
  rw [Stacks.AlgebraicGeometry.TateMap.fromSpec_appLE_top U h]
  exact (Scheme.ΓSpecIso Γ(X, U.val)).inv_hom_id_apply a

/-- Under the identifications `Γ(Spec R, ⊤) ≅ R`, the map on sections of `Spec.map g` is `g`. -/
private theorem _root_.Stacks.AlgebraicGeometry.TateMap.ΓSpecIso_hom_specMap_appLE_top {R S : CommRingCat.{u}} (g : R ⟶ S)
    (h : (⊤ : (Spec S).Opens) ≤ Spec.map g ⁻¹ᵁ ⊤) (r : Γ(Spec R, ⊤)) :
    (Scheme.ΓSpecIso S).hom.hom (((Spec.map g).appLE ⊤ ⊤ h).hom r) =
      g.hom ((Scheme.ΓSpecIso R).hom.hom r) := by
  rw [Stacks.AlgebraicGeometry.TateMap.specMap_appLE_top]
  exact (Scheme.ΓSpecIso S).inv_hom_id_apply _

/-! ### The square of an affine chart -/

section AffineChart

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (U : X.affineOpens) (V : Y.affineOpens)
  (hVU : V.val ≤ f ⁻¹ᵁ U.val)

/-- The whole spectrum `Spec Γ(X, U)` lies over `U` under the base of the square of an affine
chart. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.affineChart_hU'U : (Stacks.AlgebraicGeometry.TateMap.topAffine Γ(X, U.val)).val ≤
    (Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofAffineChart f U V hVU).base ⁻¹ᵁ U.val :=
  U.property.fromSpec_preimage_self.ge

/-- The whole spectrum `Spec Γ(Y, V)` lies over `V` under the cover of the square of an affine
chart. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.affineChart_hV'V : (Stacks.AlgebraicGeometry.TateMap.topAffine Γ(Y, V.val)).val ≤
    (Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofAffineChart f U V hVU).cover ⁻¹ᵁ V.val :=
  V.property.fromSpec_preimage_self.ge

/-- The whole spectrum `Spec Γ(Y, V)` lies over the whole spectrum `Spec Γ(X, U)`. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.affineChart_hV'U' : (Stacks.AlgebraicGeometry.TateMap.topAffine Γ(Y, V.val)).val ≤
    Spec.map (f.appLE U.val V.val hVU) ⁻¹ᵁ (Stacks.AlgebraicGeometry.TateMap.topAffine Γ(X, U.val)).val :=
  (Scheme.Hom.preimage_top _).ge

/-- The chart base change of the square of an affine chart, on the whole spectra: both maps are
bijective. -/
def _root_.Stacks.AlgebraicGeometry.TateMap.affineChartCBC :
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    letI : Algebra Γ(X, U.val) Γ(Spec Γ(X, U.val), ⊤) :=
      ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofAffineChart f U V hVU).base.appLE U.val ⊤
        (Stacks.AlgebraicGeometry.TateMap.affineChart_hU'U f U V hVU)).hom.toAlgebra
    letI : Algebra Γ(Spec Γ(X, U.val), ⊤) Γ(Spec Γ(Y, V.val), ⊤) :=
      ((Spec.map (f.appLE U.val V.val hVU)).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'U' f U V hVU)).hom.toAlgebra
    letI : Algebra Γ(Y, V.val) Γ(Spec Γ(Y, V.val), ⊤) :=
      ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofAffineChart f U V hVU).cover.appLE V.val ⊤
        (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'V f U V hVU)).hom.toAlgebra
    ChartBaseChange Γ(X, U.val) Γ(Y, V.val) Γ(Spec Γ(X, U.val), ⊤) Γ(Spec Γ(Y, V.val), ⊤) :=
  letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
  letI : Algebra Γ(X, U.val) Γ(Spec Γ(X, U.val), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofAffineChart f U V hVU).base.appLE U.val ⊤
      (Stacks.AlgebraicGeometry.TateMap.affineChart_hU'U f U V hVU)).hom.toAlgebra
  letI : Algebra Γ(Spec Γ(X, U.val), ⊤) Γ(Spec Γ(Y, V.val), ⊤) :=
    ((Spec.map (f.appLE U.val V.val hVU)).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'U' f U V hVU)).hom.toAlgebra
  letI : Algebra Γ(Y, V.val) Γ(Spec Γ(Y, V.val), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofAffineChart f U V hVU).cover.appLE V.val ⊤
      (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'V f U V hVU)).hom.toAlgebra
  ChartBaseChange.ofBijective
    (Stacks.AlgebraicGeometry.TateMap.bijective_fromSpec_appLE_top U (Stacks.AlgebraicGeometry.TateMap.affineChart_hU'U f U V hVU))
    (Stacks.AlgebraicGeometry.TateMap.bijective_fromSpec_appLE_top V (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'V f U V hVU))
    (fun a ↦ ConcreteCategory.congr_hom ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofAffineChart f U V hVU).appLE_comm
      U.val V.val ⊤ ⊤ hVU (Stacks.AlgebraicGeometry.TateMap.affineChart_hU'U f U V hVU) (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'U' f U V hVU)
      (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'V f U V hVU)) a)

/-- Under the identifications `Γ(Spec R, ⊤) ≅ R`, the map on sections of
`Spec Γ(Y, V) → Spec Γ(X, U)` is `Γ(X, U) → Γ(Y, V)`. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.affineChartCBCInv_comm (r : Γ(Spec Γ(X, U.val), ⊤)) :
    (Scheme.ΓSpecIso Γ(Y, V.val)).hom.hom
        (((Spec.map (f.appLE U.val V.val hVU)).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'U' f U V hVU)).hom r) =
      (f.appLE U.val V.val hVU).hom ((Scheme.ΓSpecIso Γ(X, U.val)).hom.hom r) := by
  exact Stacks.AlgebraicGeometry.TateMap.ΓSpecIso_hom_specMap_appLE_top _ _ r

/-- The inverse of `affineChartCBC`. -/
def _root_.Stacks.AlgebraicGeometry.TateMap.affineChartCBCInv :
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    letI : Algebra Γ(Spec Γ(X, U.val), ⊤) Γ(X, U.val) :=
      (Scheme.ΓSpecIso Γ(X, U.val)).hom.hom.toAlgebra
    letI : Algebra Γ(Spec Γ(X, U.val), ⊤) Γ(Spec Γ(Y, V.val), ⊤) :=
      ((Spec.map (f.appLE U.val V.val hVU)).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'U' f U V hVU)).hom.toAlgebra
    letI : Algebra Γ(Spec Γ(Y, V.val), ⊤) Γ(Y, V.val) :=
      (Scheme.ΓSpecIso Γ(Y, V.val)).hom.hom.toAlgebra
    ChartBaseChange Γ(Spec Γ(X, U.val), ⊤) Γ(Spec Γ(Y, V.val), ⊤) Γ(X, U.val) Γ(Y, V.val) :=
  letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
  letI : Algebra Γ(Spec Γ(X, U.val), ⊤) Γ(X, U.val) :=
    (Scheme.ΓSpecIso Γ(X, U.val)).hom.hom.toAlgebra
  letI : Algebra Γ(Spec Γ(X, U.val), ⊤) Γ(Spec Γ(Y, V.val), ⊤) :=
    ((Spec.map (f.appLE U.val V.val hVU)).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'U' f U V hVU)).hom.toAlgebra
  letI : Algebra Γ(Spec Γ(Y, V.val), ⊤) Γ(Y, V.val) :=
    (Scheme.ΓSpecIso Γ(Y, V.val)).hom.hom.toAlgebra
  ChartBaseChange.ofBijective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso Γ(X, U.val)).hom)
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(Y, V.val)).hom)
    (Stacks.AlgebraicGeometry.TateMap.affineChartCBCInv_comm f U V hVU)

/-- The square of an affine chart is an object of the category of Section 0FKB. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_affineChart (hf : Stacks.AlgebraicGeometry.TateMap.IsQuasiFiniteSyntomic f) :
    Stacks.AlgebraicGeometry.TateMap.IsQuasiFiniteSyntomic (Spec.map (f.appLE U.val V.val hVU)) := by
  let : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
  have := Stacks.AlgebraicGeometry.quasiFinite_appLE hf.1 U V hVU
  exact Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specMap Γ(X, U.val) Γ(Y, V.val)

/-- **Step (i): an affine chart.** The value of a Tate rule on an affine chart `(U, V)` of `f` is
the pullback, along the identification of the coordinate rings with the sections of their
spectra, of its value on the whole spectra for `Spec Γ(Y, V) → Spec Γ(X, U)`. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.chartValue_eq_pullbackTate_affineChart (c : Stacks.AlgebraicGeometry.TateMap.TateRule.{u}) (hc : Stacks.AlgebraicGeometry.TateMap.IsTateRuleOnCharts c)
    [IsLocallyNoetherian X] (hf : Stacks.AlgebraicGeometry.TateMap.IsQuasiFiniteSyntomic f) :
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    haveI : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
    haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
    letI : Algebra Γ(Spec Γ(X, U.val), ⊤) Γ(Spec Γ(Y, V.val), ⊤) :=
      ((Spec.map (f.appLE U.val V.val hVU)).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'U' f U V hVU)).hom.toAlgebra
    haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_affineChart f U V hVU hf).2
      (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'U' f U V hVU)
    haveI : IsNoetherianRing Γ(Spec Γ(X, U.val), ⊤) :=
      IsLocallyNoetherian.component_noetherian (Stacks.AlgebraicGeometry.TateMap.topAffine _)
    letI : Algebra Γ(Spec Γ(X, U.val), ⊤) Γ(X, U.val) :=
      (Scheme.ΓSpecIso Γ(X, U.val)).hom.hom.toAlgebra
    letI : Algebra Γ(Spec Γ(Y, V.val), ⊤) Γ(Y, V.val) :=
      (Scheme.ΓSpecIso Γ(Y, V.val)).hom.hom.toAlgebra
    ∀ (F : FiniteOpenFactorization.{u, u, u} Γ(X, U.val) Γ(Y, V.val))
      (G : FiniteOpenFactorization.{u, u, u} Γ(Spec Γ(X, U.val), ⊤) Γ(Spec Γ(Y, V.val), ⊤)),
      Stacks.AlgebraicGeometry.TateMap.chartValue (c X Y f hf) U V hVU F =
        pullbackTate (Stacks.AlgebraicGeometry.TateMap.affineChartCBCInv f U V hVU)
          (Stacks.AlgebraicGeometry.TateMap.chartValue (c _ _ (Spec.map (f.appLE U.val V.val hVU))
            (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_affineChart f U V hVU hf)) (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.topAffine _)
            (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'U' f U V hVU) G) F := by
  intro F G
  let : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
  have : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
  let : Algebra Γ(Spec Γ(X, U.val), ⊤) Γ(Spec Γ(Y, V.val), ⊤) :=
    ((Spec.map (f.appLE U.val V.val hVU)).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'U' f U V hVU)).hom.toAlgebra
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_affineChart f U V hVU hf).2
    (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'U' f U V hVU)
  have : IsNoetherianRing Γ(Spec Γ(X, U.val), ⊤) :=
    IsLocallyNoetherian.component_noetherian (Stacks.AlgebraicGeometry.TateMap.topAffine _)
  let : Algebra Γ(Spec Γ(X, U.val), ⊤) Γ(X, U.val) :=
    (Scheme.ΓSpecIso Γ(X, U.val)).hom.hom.toAlgebra
  let : Algebra Γ(Spec Γ(Y, V.val), ⊤) Γ(Y, V.val) :=
    (Scheme.ΓSpecIso Γ(Y, V.val)).hom.hom.toAlgebra
  let : Algebra Γ(X, U.val) Γ(Spec Γ(X, U.val), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofAffineChart f U V hVU).base.appLE U.val ⊤
      (Stacks.AlgebraicGeometry.TateMap.affineChart_hU'U f U V hVU)).hom.toAlgebra
  let : Algebra Γ(Y, V.val) Γ(Spec Γ(Y, V.val), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofAffineChart f U V hVU).cover.appLE V.val ⊤
      (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'V f U V hVU)).hom.toAlgebra
  have h2 := hc.2 X Y (Spec Γ(X, U.val)) (Spec Γ(Y, V.val)) f (Spec.map
      (f.appLE U.val V.val hVU)) hf
    (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_affineChart f U V hVU hf) (Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofAffineChart f U V hVU)
    U V (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.topAffine _) hVU (Stacks.AlgebraicGeometry.TateMap.affineChart_hU'U f U V hVU)
    (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'U' f U V hVU) (Stacks.AlgebraicGeometry.TateMap.affineChart_hV'V f U V hVU) (Stacks.AlgebraicGeometry.TateMap.affineChartCBC f U V hVU) F G
  rw [← h2]
  have : IsScalarTower Γ(X, U.val) Γ(Spec Γ(X, U.val), ⊤) Γ(X, U.val) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (Stacks.AlgebraicGeometry.TateMap.ΓSpecIso_hom_fromSpec_appLE_top U _ a).symm
  have : IsScalarTower Γ(Y, V.val) Γ(Spec Γ(Y, V.val), ⊤) Γ(Y, V.val) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (Stacks.AlgebraicGeometry.TateMap.ΓSpecIso_hom_fromSpec_appLE_top V _ a).symm
  exact (eq_pullbackTate_of_inverse (Stacks.AlgebraicGeometry.TateMap.affineChartCBC f U V hVU) (Stacks.AlgebraicGeometry.TateMap.affineChartCBCInv f U V hVU)
    _ G).symm

end AffineChart

/-! ### Property (1) on an affine chart -/

section ChartDelta

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] {f : Y ⟶ X} {hf : Stacks.AlgebraicGeometry.TateMap.IsQuasiFiniteSyntomic f}

/-- If `c` carries `δ(NL_{Y/X})` to `τ_{Y/X}`, then its value on every affine chart carries
`δ(NL_{B/A})` to `τ_{B/A}`. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.chartValue_deltaNL (c : Stacks.AlgebraicGeometry.TateMap.detNL f hf ≅ Stacks.AlgebraicGeometry.TateMap.omega f hf)
    (hc : c.hom.app ⊤ (Stacks.AlgebraicGeometry.TateMap.deltaNL f hf) = Stacks.AlgebraicGeometry.TateMap.tau f hf) (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V.val ≤ f ⁻¹ᵁ U.val) :
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
    haveI := Stacks.AlgebraicGeometry.quasiFinite_appLE hf.1 U V hVU
    letI := Stacks.AlgebraicGeometry.TateMap.isLocallyNoetherian_source f hf
    haveI : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
    haveI : IsNoetherianRing Γ(Y, V.val) := IsLocallyNoetherian.component_noetherian V
    ∀ F : FiniteOpenFactorization.{u, u, u} Γ(X, U.val) Γ(Y, V.val),
      Stacks.AlgebraicGeometry.TateMap.chartValue c U V hVU F (Stacks.TateMap.deltaNL Γ(X, U.val) Γ(Y, V.val)) =
        dualizingModule.traceElement F := by
  intro F
  let : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
  have := Stacks.AlgebraicGeometry.quasiFinite_appLE hf.1 U V hVU
  let := Stacks.AlgebraicGeometry.TateMap.isLocallyNoetherian_source f hf
  let := hf.1
  have : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
  have : IsNoetherianRing Γ(Y, V.val) := IsLocallyNoetherian.component_noetherian V
  have : Flat f := Stacks.AlgebraicGeometry.flat hf.2
  have hnat : c.hom.app V.val ((Stacks.AlgebraicGeometry.TateMap.detNL f hf).presheaf.map (homOfLE (le_top : V.val ≤ ⊤)).op
      (Stacks.AlgebraicGeometry.TateMap.deltaNL f hf)) = (Stacks.AlgebraicGeometry.TateMap.omega f hf).presheaf.map (homOfLE (le_top : V.val ≤ ⊤)).op
        (c.hom.app ⊤ (Stacks.AlgebraicGeometry.TateMap.deltaNL f hf)) :=
    congr($(c.hom.mapPresheaf.naturality (homOfLE (le_top : V.val ≤ ⊤)).op) (Stacks.AlgebraicGeometry.TateMap.deltaNL f hf))
  rw [← Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv_deltaNL f hf U V hVU]
  change (Stacks.AlgebraicGeometry.TateMap.omegaData f hf).localEquiv U V hVU F
    (c.hom.app V.val ((Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f hf U V hVU).symm (Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f hf U V hVU
      ((Stacks.AlgebraicGeometry.TateMap.detNL f hf).presheaf.map (homOfLE (le_top : V.val ≤ ⊤)).op (Stacks.AlgebraicGeometry.TateMap.deltaNL f hf))))) = _
  rw [LinearEquiv.symm_apply_apply, hnat, hc]
  exact localEquiv_relativeTraceSection (Stacks.AlgebraicGeometry.TateMap.omegaData f hf) U V hVU F

end ChartDelta

/-! ### The value of a rule on a ring -/

section RingValue

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The spectrum of `A → B`. -/
abbrev _root_.Stacks.AlgebraicGeometry.TateMap.specHom : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

/-- The whole spectrum of `B` lies over the whole spectrum of `A`. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.specHom_top :
    (Stacks.AlgebraicGeometry.TateMap.topAffine (CommRingCat.of B)).val ≤ Stacks.AlgebraicGeometry.TateMap.specHom A B ⁻¹ᵁ (Stacks.AlgebraicGeometry.TateMap.topAffine (CommRingCat.of A)).val :=
  (Scheme.Hom.preimage_top _).ge

/-- Under the identifications `Γ(Spec R, ⊤) ≅ R`, the map on sections of `Spec B → Spec A` is
`algebraMap A B`. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.specCBCInv_comm (r : Γ(Spec (CommRingCat.of A), ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom (((Stacks.AlgebraicGeometry.TateMap.specHom A B).appLE ⊤ ⊤
        (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)).hom r) =
      algebraMap A B ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom r) := by
  exact Stacks.AlgebraicGeometry.TateMap.ΓSpecIso_hom_specMap_appLE_top _ _ r

/-- The identification of the sections of the spectra of `A → B` with `A → B`, as a chart base
change. -/
def _root_.Stacks.AlgebraicGeometry.TateMap.specCBCInv :
    letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of B), ⊤) :=
      ((Stacks.AlgebraicGeometry.TateMap.specHom A B).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)).hom.toAlgebra
    letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) A :=
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.toAlgebra
    letI : Algebra Γ(Spec (CommRingCat.of B), ⊤) B :=
      (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.toAlgebra
    ChartBaseChange Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of B), ⊤) A B :=
  letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of B), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.specHom A B).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)).hom.toAlgebra
  letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) A :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.toAlgebra
  letI : Algebra Γ(Spec (CommRingCat.of B), ⊤) B :=
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.toAlgebra
  ChartBaseChange.ofBijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).hom)
    (Stacks.AlgebraicGeometry.TateMap.specCBCInv_comm A B)

variable [IsNoetherianRing A] [Algebra.QuasiFinite A B] [Stacks.Algebra.Syntomic A B]

omit [IsNoetherianRing A] in
/-- `Spec B → Spec A` is quasi-finite and syntomic. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom : Stacks.AlgebraicGeometry.TateMap.IsQuasiFiniteSyntomic (Stacks.AlgebraicGeometry.TateMap.specHom A B) :=
  Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specMap A B

/-- **The value of a rule on a ring.** For a rule `c` and a quasi-finite syntomic algebra `B`
over a Noetherian ring `A`, the value of `c` on `Spec B → Spec A` over the whole spectra, read on
`A → B` itself. -/
def _root_.Stacks.AlgebraicGeometry.TateMap.ringValue (c : Stacks.AlgebraicGeometry.TateMap.TateRule.{u}) (G : FiniteOpenFactorization.{u, u, u} A B) :
    Stacks.TateMap.detNL A B ≃ₗ[B] dualizingModule G :=
  letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of B), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.specHom A B).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)).hom.toAlgebra
  letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) A :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.toAlgebra
  letI : Algebra Γ(Spec (CommRingCat.of B), ⊤) B :=
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.toAlgebra
  haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom A B).2 (Stacks.AlgebraicGeometry.TateMap.topAffine _)
    (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)
  haveI := Stacks.AlgebraicGeometry.quasiFinite_appLE (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom A B).1
    (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)
  haveI : IsNoetherianRing Γ(Spec (CommRingCat.of A), ⊤) :=
    IsLocallyNoetherian.component_noetherian (Stacks.AlgebraicGeometry.TateMap.topAffine _)
  pullbackTate (Stacks.AlgebraicGeometry.TateMap.specCBCInv A B)
    (Stacks.AlgebraicGeometry.TateMap.chartValue (c _ _ (Stacks.AlgebraicGeometry.TateMap.specHom A B) (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom A B)) (Stacks.AlgebraicGeometry.TateMap.topAffine _)
      (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)
      (nonempty_finiteOpenFactorization (A := Γ(Spec (CommRingCat.of A), ⊤))
        (B := Γ(Spec (CommRingCat.of B), ⊤))).some) G

/-- A rule with property (1) has values on rings carrying `δ(NL_{B/A})` to `τ_{B/A}`. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.ringValue_deltaNL [IsNoetherianRing B] (c : Stacks.AlgebraicGeometry.TateMap.TateRule.{u}) (hc : Stacks.AlgebraicGeometry.TateMap.IsTateRuleOnCharts c)
    (G : FiniteOpenFactorization.{u, u, u} A B) :
    Stacks.AlgebraicGeometry.TateMap.ringValue A B c G (Stacks.TateMap.deltaNL A B) = dualizingModule.traceElement G := by
  let : Algebra Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of B), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.specHom A B).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)).hom.toAlgebra
  let : Algebra Γ(Spec (CommRingCat.of A), ⊤) A :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.toAlgebra
  let : Algebra Γ(Spec (CommRingCat.of B), ⊤) B :=
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.toAlgebra
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom A B).2 (Stacks.AlgebraicGeometry.TateMap.topAffine _)
    (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)
  have := Stacks.AlgebraicGeometry.quasiFinite_appLE (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom A B).1
    (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)
  have : IsNoetherianRing Γ(Spec (CommRingCat.of A), ⊤) :=
    IsLocallyNoetherian.component_noetherian (Stacks.AlgebraicGeometry.TateMap.topAffine _)
  have : IsNoetherianRing Γ(Spec (CommRingCat.of B), ⊤) :=
    IsLocallyNoetherian.component_noetherian (Stacks.AlgebraicGeometry.TateMap.topAffine _)
  exact pullbackTate_deltaNL (Stacks.AlgebraicGeometry.TateMap.specCBCInv A B) _ G
    (Stacks.AlgebraicGeometry.TateMap.chartValue_deltaNL _ (hc.1 _ _ (Stacks.AlgebraicGeometry.TateMap.specHom A B) (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom A B))
      (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.specHom_top A B) _)

end RingValue

section Classification

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Under the identifications `R ≅ Γ(Spec R, ⊤)`, the map on sections of `Spec B → Spec A` is
`algebraMap A B`. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.specCBCFwd_comm (a : A) :
    ((Stacks.AlgebraicGeometry.TateMap.specHom A B).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (algebraMap A B a) := by
  rw [Stacks.AlgebraicGeometry.TateMap.specMap_appLE_top]
  change (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (algebraMap A B
    ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a))) = _
  rw [(Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id_apply]

/-- The identification of `A → B` with the sections of its spectra, as a chart base change. -/
def _root_.Stacks.AlgebraicGeometry.TateMap.specCBCFwd :
    letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of B), ⊤) :=
      ((Stacks.AlgebraicGeometry.TateMap.specHom A B).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)).hom.toAlgebra
    letI : Algebra A Γ(Spec (CommRingCat.of A), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.toAlgebra
    letI : Algebra B Γ(Spec (CommRingCat.of B), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.toAlgebra
    ChartBaseChange A B Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of B), ⊤) :=
  letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of B), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.specHom A B).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)).hom.toAlgebra
  letI : Algebra A Γ(Spec (CommRingCat.of A), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.toAlgebra
  letI : Algebra B Γ(Spec (CommRingCat.of B), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.toAlgebra
  ChartBaseChange.ofBijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv)
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv)
    (fun a ↦ (Stacks.AlgebraicGeometry.TateMap.specCBCFwd_comm A B a).symm)

end Classification

section ClassificationSquare

variable {A B A' B' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
  [Algebra A B] [Algebra A A'] [Algebra A' B'] [Algebra B B'] (D : ChartBaseChange A B A' B')

/-- The whole spectrum of `A'` lies over the whole spectrum of `A` under the base of the
spectrum of a chart base change. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.ofSpec_hU'U : (Stacks.AlgebraicGeometry.TateMap.topAffine (CommRingCat.of A')).val ≤
    (Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofSpec D).base ⁻¹ᵁ (Stacks.AlgebraicGeometry.TateMap.topAffine (CommRingCat.of A)).val :=
  (Scheme.Hom.preimage_top _).ge

/-- The whole spectrum of `B'` lies over the whole spectrum of `B` under the cover of the
spectrum of a chart base change. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.ofSpec_hV'V : (Stacks.AlgebraicGeometry.TateMap.topAffine (CommRingCat.of B')).val ≤
    (Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofSpec D).cover ⁻¹ᵁ (Stacks.AlgebraicGeometry.TateMap.topAffine (CommRingCat.of B)).val :=
  (Scheme.Hom.preimage_top _).ge

/-- On sections over the whole spectra, the base of the spectrum of a chart base change is the
map `A → A'`. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.ofSpec_base_appLE (x : Γ(Spec (CommRingCat.of A), ⊤)) :
    ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofSpec D).base.appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.ofSpec_hU'U D)).hom x =
      (Scheme.ΓSpecIso (CommRingCat.of A')).inv.hom
        (algebraMap A A' ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom x)) :=
  congrArg (fun φ : Γ(Spec (CommRingCat.of A), ⊤) ⟶ Γ(Spec (CommRingCat.of A'), ⊤) ↦
    φ.hom x) (Stacks.AlgebraicGeometry.TateMap.specMap_appLE_top (CommRingCat.ofHom (algebraMap A A')) (Stacks.AlgebraicGeometry.TateMap.ofSpec_hU'U D))

/-- On sections over the whole spectra, the cover of the spectrum of a chart base change is the
map `B → B'`. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.ofSpec_cover_appLE (x : Γ(Spec (CommRingCat.of B), ⊤)) :
    ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofSpec D).cover.appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.ofSpec_hV'V D)).hom x =
      (Scheme.ΓSpecIso (CommRingCat.of B')).inv.hom
        (algebraMap B B' ((Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom x)) :=
  congrArg (fun φ : Γ(Spec (CommRingCat.of B), ⊤) ⟶ Γ(Spec (CommRingCat.of B'), ⊤) ↦
    φ.hom x) (Stacks.AlgebraicGeometry.TateMap.specMap_appLE_top (CommRingCat.ofHom (algebraMap B B')) (Stacks.AlgebraicGeometry.TateMap.ofSpec_hV'V D))

/-- The chart base change of the spectrum of a chart base change, on the whole spectra. -/
def _root_.Stacks.AlgebraicGeometry.TateMap.specSquareCBC :
    letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of B), ⊤) :=
      ((Stacks.AlgebraicGeometry.TateMap.specHom A B).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)).hom.toAlgebra
    letI : Algebra Γ(Spec (CommRingCat.of A'), ⊤) Γ(Spec (CommRingCat.of B'), ⊤) :=
      ((Stacks.AlgebraicGeometry.TateMap.specHom A' B').appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.specHom_top A' B')).hom.toAlgebra
    letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of A'), ⊤) :=
      ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofSpec D).base.appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.ofSpec_hU'U D)).hom.toAlgebra
    letI : Algebra Γ(Spec (CommRingCat.of B), ⊤) Γ(Spec (CommRingCat.of B'), ⊤) :=
      ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofSpec D).cover.appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.ofSpec_hV'V D)).hom.toAlgebra
    ChartBaseChange Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of B), ⊤)
      Γ(Spec (CommRingCat.of A'), ⊤) Γ(Spec (CommRingCat.of B'), ⊤) :=
  letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of B), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.specHom A B).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)).hom.toAlgebra
  letI : Algebra Γ(Spec (CommRingCat.of A'), ⊤) Γ(Spec (CommRingCat.of B'), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.specHom A' B').appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.specHom_top A' B')).hom.toAlgebra
  letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of A'), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofSpec D).base.appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.ofSpec_hU'U D)).hom.toAlgebra
  letI : Algebra Γ(Spec (CommRingCat.of B), ⊤) Γ(Spec (CommRingCat.of B'), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofSpec D).cover.appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.ofSpec_hV'V D)).hom.toAlgebra
  letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) A :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.toAlgebra
  letI : Algebra Γ(Spec (CommRingCat.of B), ⊤) B :=
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.toAlgebra
  letI : Algebra A' Γ(Spec (CommRingCat.of A'), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of A')).inv.hom.toAlgebra
  letI : Algebra B' Γ(Spec (CommRingCat.of B'), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of B')).inv.hom.toAlgebra
  letI : Algebra Γ(Spec (CommRingCat.of A), ⊤) A' :=
    ((algebraMap A A').comp (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom).toAlgebra
  haveI : IsScalarTower Γ(Spec (CommRingCat.of A), ⊤) A A' :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : Algebra Γ(Spec (CommRingCat.of B), ⊤) B' :=
    ((algebraMap B B').comp (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom).toAlgebra
  haveI : IsScalarTower Γ(Spec (CommRingCat.of B), ⊤) B B' :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower Γ(Spec (CommRingCat.of A), ⊤) A' Γ(Spec (CommRingCat.of A'), ⊤) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ Stacks.AlgebraicGeometry.TateMap.ofSpec_base_appLE D x
  haveI : IsScalarTower Γ(Spec (CommRingCat.of B), ⊤) B' Γ(Spec (CommRingCat.of B'), ⊤) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ Stacks.AlgebraicGeometry.TateMap.ofSpec_cover_appLE D x
  (Stacks.AlgebraicGeometry.TateMap.specCBCFwd A' B').comp (D.comp (Stacks.AlgebraicGeometry.TateMap.specCBCInv A B))

end ClassificationSquare

section Steps

/-- **Step (i).** The value of a rule on an affine chart is its value on the coordinate rings. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.chartValue_eq_ringValue (c : Stacks.AlgebraicGeometry.TateMap.TateRule.{u}) (hc : Stacks.AlgebraicGeometry.TateMap.IsTateRuleOnCharts c) {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] (f : Y ⟶ X) (hf : Stacks.AlgebraicGeometry.TateMap.IsQuasiFiniteSyntomic f) (U : X.affineOpens)
    (V : Y.affineOpens) (hVU : V.val ≤ f ⁻¹ᵁ U.val) :
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    haveI : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
    haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
    haveI := Stacks.AlgebraicGeometry.quasiFinite_appLE hf.1 U V hVU
    ∀ F : FiniteOpenFactorization.{u, u, u} Γ(X, U.val) Γ(Y, V.val),
      Stacks.AlgebraicGeometry.TateMap.chartValue (c X Y f hf) U V hVU F = Stacks.AlgebraicGeometry.TateMap.ringValue Γ(X, U.val) Γ(Y, V.val) c F := by
  intro F
  exact Stacks.AlgebraicGeometry.TateMap.chartValue_eq_pullbackTate_affineChart f U V hVU c hc hf F _

/-- **Step (iii).** On a quasi-finite basic universal chart with a positive degree bound, the
value of a rule with property (1) is the Tate map of the universal chart. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.ringValue_univ (c : Stacks.AlgebraicGeometry.TateMap.TateRule.{u}) (hc : Stacks.AlgebraicGeometry.TateMap.IsTateRuleOnCharts c) (n d : ℕ) [NeZero d]
    (k : MvPolynomial (Fin n) (univBase.{u} n d))
    [Algebra.QuasiFinite (univBase.{u} n d) (univChart n d k)]
    (F : FiniteOpenFactorization.{u, u, u} (univBase.{u} n d) (univChart n d k)) :
    Stacks.AlgebraicGeometry.TateMap.ringValue (univBase.{u} n d) (univChart n d k) c F = cUniv n d k F :=
  eq_cUniv n d k F _ (Stacks.AlgebraicGeometry.TateMap.ringValue_deltaNL _ _ c hc F)

/-- **Step (ii): a classification.** The value of a rule with property (2) on a chart base
change `A' → B'` of `A → B` is the pullback of its value on `A → B`. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.ringValue_pullback (c : Stacks.AlgebraicGeometry.TateMap.TateRule.{u}) (hc : Stacks.AlgebraicGeometry.TateMap.IsTateRuleOnCharts c) {A B A' B' : Type u}
    [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] [Algebra A B] [Algebra A A']
    [Algebra A' B'] [Algebra B B'] [IsNoetherianRing A] [IsNoetherianRing A']
    [Algebra.QuasiFinite A B] [Algebra.QuasiFinite A' B'] [Stacks.Algebra.Syntomic A B]
    [Stacks.Algebra.Syntomic A' B'] (D : ChartBaseChange A B A' B')
    (G : FiniteOpenFactorization.{u, u, u} A B) (G' : FiniteOpenFactorization.{u, u, u} A' B') :
    Stacks.AlgebraicGeometry.TateMap.ringValue A' B' c G' = pullbackTate D (Stacks.AlgebraicGeometry.TateMap.ringValue A B c G) G' := by
  let : Algebra Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of B), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.specHom A B).appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)).hom.toAlgebra
  let : Algebra Γ(Spec (CommRingCat.of A'), ⊤) Γ(Spec (CommRingCat.of B'), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.specHom A' B').appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.specHom_top A' B')).hom.toAlgebra
  let : Algebra Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of A'), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofSpec D).base.appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.ofSpec_hU'U D)).hom.toAlgebra
  let : Algebra Γ(Spec (CommRingCat.of B), ⊤) Γ(Spec (CommRingCat.of B'), ⊤) :=
    ((Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofSpec D).cover.appLE ⊤ ⊤ (Stacks.AlgebraicGeometry.TateMap.ofSpec_hV'V D)).hom.toAlgebra
  let : Algebra Γ(Spec (CommRingCat.of A), ⊤) A :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom.toAlgebra
  let : Algebra Γ(Spec (CommRingCat.of B), ⊤) B :=
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.toAlgebra
  let : Algebra Γ(Spec (CommRingCat.of A'), ⊤) A' :=
    (Scheme.ΓSpecIso (CommRingCat.of A')).hom.hom.toAlgebra
  let : Algebra Γ(Spec (CommRingCat.of B'), ⊤) B' :=
    (Scheme.ΓSpecIso (CommRingCat.of B')).hom.hom.toAlgebra
  let : Algebra Γ(Spec (CommRingCat.of A), ⊤) A' :=
    ((algebraMap A A').comp (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom).toAlgebra
  have : IsScalarTower Γ(Spec (CommRingCat.of A), ⊤) A A' :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra Γ(Spec (CommRingCat.of B), ⊤) B' :=
    ((algebraMap B B').comp (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom).toAlgebra
  have : IsScalarTower Γ(Spec (CommRingCat.of B), ⊤) B B' :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(Spec (CommRingCat.of A), ⊤) Γ(Spec (CommRingCat.of A'), ⊤) A' :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      (Stacks.AlgebraicGeometry.TateMap.ΓSpecIso_hom_specMap_appLE_top (CommRingCat.ofHom (algebraMap A A')) _ x).symm
  have : IsScalarTower Γ(Spec (CommRingCat.of B), ⊤) Γ(Spec (CommRingCat.of B'), ⊤) B' :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      (Stacks.AlgebraicGeometry.TateMap.ΓSpecIso_hom_specMap_appLE_top (CommRingCat.ofHom (algebraMap B B')) _ x).symm
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom A B).2 (Stacks.AlgebraicGeometry.TateMap.topAffine _)
    (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)
  have := Stacks.AlgebraicGeometry.quasiFinite_appLE (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom A B).1
    (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.specHom_top A B)
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom A' B').2 (Stacks.AlgebraicGeometry.TateMap.topAffine _)
    (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.specHom_top A' B')
  have := Stacks.AlgebraicGeometry.quasiFinite_appLE (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom A' B').1
    (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.specHom_top A' B')
  have : IsNoetherianRing Γ(Spec (CommRingCat.of A), ⊤) :=
    IsLocallyNoetherian.component_noetherian (Stacks.AlgebraicGeometry.TateMap.topAffine _)
  have : IsNoetherianRing Γ(Spec (CommRingCat.of A'), ⊤) :=
    IsLocallyNoetherian.component_noetherian (Stacks.AlgebraicGeometry.TateMap.topAffine _)
  let G₀ := (nonempty_finiteOpenFactorization (A := Γ(Spec (CommRingCat.of A), ⊤))
    (B := Γ(Spec (CommRingCat.of B), ⊤))).some
  let G₀' := (nonempty_finiteOpenFactorization (A := Γ(Spec (CommRingCat.of A'), ⊤))
    (B := Γ(Spec (CommRingCat.of B'), ⊤))).some
  let cv := Stacks.AlgebraicGeometry.TateMap.chartValue (c _ _ (Stacks.AlgebraicGeometry.TateMap.specHom A B) (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom A B)) (Stacks.AlgebraicGeometry.TateMap.topAffine _)
    (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.specHom_top A B) G₀
  have h2 := hc.2 _ _ _ _ (Stacks.AlgebraicGeometry.TateMap.specHom A B) (Stacks.AlgebraicGeometry.TateMap.specHom A' B') (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom A B)
    (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom A' B') (Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.ofSpec D) (Stacks.AlgebraicGeometry.TateMap.topAffine _)
    (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.specHom_top A B) (Stacks.AlgebraicGeometry.TateMap.ofSpec_hU'U D)
    (Stacks.AlgebraicGeometry.TateMap.specHom_top A' B') (Stacks.AlgebraicGeometry.TateMap.ofSpec_hV'V D) (Stacks.AlgebraicGeometry.TateMap.specSquareCBC D) G₀ G₀'
  have e1 := pullbackTate_comp (Stacks.AlgebraicGeometry.TateMap.specCBCInv A B) D (D.comp (Stacks.AlgebraicGeometry.TateMap.specCBCInv A B)) cv G G'
  have e2 := pullbackTate_comp (Stacks.AlgebraicGeometry.TateMap.specSquareCBC D) (Stacks.AlgebraicGeometry.TateMap.specCBCInv A' B') (D.comp (Stacks.AlgebraicGeometry.TateMap.specCBCInv A B))
    cv G₀' G'
  change pullbackTate (Stacks.AlgebraicGeometry.TateMap.specCBCInv A' B') (Stacks.AlgebraicGeometry.TateMap.chartValue (c _ _ (Stacks.AlgebraicGeometry.TateMap.specHom A' B')
      (Stacks.AlgebraicGeometry.TateMap.isQuasiFiniteSyntomic_specHom A' B')) (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.topAffine _) (Stacks.AlgebraicGeometry.TateMap.specHom_top A' B') G₀')
      G' = pullbackTate D (pullbackTate (Stacks.AlgebraicGeometry.TateMap.specCBCInv A B) cv G) G'
  rw [← h2, ← e2, e1]

/-- **A rule with the two properties is the classified Tate map on every classified chart.** If
`c` satisfies both properties of Stacks 0FKD, then on an affine chart `(U, V)` of `f` which is a
chart base change of a quasi-finite basic universal chart, the value of `c` is the pullback of
the Tate map of the universal chart. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.chartValue_eq_tateOf_of_isTateRule (c : Stacks.AlgebraicGeometry.TateMap.TateRule.{u}) (hc : Stacks.AlgebraicGeometry.TateMap.IsTateRuleOnCharts c)
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] (f : Y ⟶ X) (hf : Stacks.AlgebraicGeometry.TateMap.IsQuasiFiniteSyntomic f)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V.val ≤ f ⁻¹ᵁ U.val) {n d : ℕ} [NeZero d]
    (k : MvPolynomial (Fin n) (univBase.{u} n d))
    [Algebra.QuasiFinite (univBase.{u} n d) (univChart n d k)] :
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    haveI : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
    haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
    ∀ (instR : Algebra (univBase.{u} n d) Γ(X, U.val)) (instC : Algebra (univChart n d k)
        Γ(Y, V.val))
      (D : ChartBaseChange (univBase.{u} n d) (univChart n d k) Γ(X, U.val) Γ(Y, V.val))
      (F : FiniteOpenFactorization.{u, u, u} Γ(X, U.val) Γ(Y, V.val)),
      Stacks.AlgebraicGeometry.TateMap.chartValue (c X Y f hf) U V hVU F = tateOf k instR instC D F := by
  intro instR instC D F
  let : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
  have : IsNoetherianRing Γ(X, U.val) := IsLocallyNoetherian.component_noetherian U
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
  have := Stacks.AlgebraicGeometry.quasiFinite_appLE hf.1 U V hVU
  rw [Stacks.AlgebraicGeometry.TateMap.chartValue_eq_ringValue c hc f hf U V hVU F,
    Stacks.AlgebraicGeometry.TateMap.ringValue_pullback c hc D (nonempty_finiteOpenFactorization (A := univBase.{u} n d)
      (B := univChart n d k)).some F, Stacks.AlgebraicGeometry.TateMap.ringValue_univ c hc n d k]
  rfl

end Steps

/-! ### Uniqueness -/

/-- An isomorphism `det(NL_{Y/X}) ≅ ω_{Y/X}` is determined, on the sections over an affine
chart, by its chart value. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.app_eq_of_chartValue_eq {X Y : Scheme.{u}} [IsLocallyNoetherian X] {f : Y ⟶ X}
    {hf : Stacks.AlgebraicGeometry.TateMap.IsQuasiFiniteSyntomic f} (c c' : Stacks.AlgebraicGeometry.TateMap.detNL f hf ≅ Stacks.AlgebraicGeometry.TateMap.omega f hf) (U : X.affineOpens)
    (V : Y.affineOpens) (hVU : V.val ≤ f ⁻¹ᵁ U.val)
    (F : letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
      FiniteOpenFactorization.{u, u, u} Γ(X, U.val) Γ(Y, V.val))
    (h : Stacks.AlgebraicGeometry.TateMap.chartValue c U V hVU F = Stacks.AlgebraicGeometry.TateMap.chartValue c' U V hVU F) (s : Γ(Stacks.AlgebraicGeometry.TateMap.detNL f hf, V.val)) :
    c.hom.app V.val s = c'.hom.app V.val s := by
  let : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
  let := Stacks.AlgebraicGeometry.TateMap.isLocallyNoetherian_source f hf
  let := hf.1
  have h1 := LinearEquiv.congr_fun h (Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f hf U V hVU s)
  simp only [Stacks.AlgebraicGeometry.TateMap.chartValue, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    Stacks.AlgebraicGeometry.sectionsLinearEquiv_of_iso_apply] at h1
  exact ((Stacks.AlgebraicGeometry.TateMap.omegaData f hf).localEquiv U V hVU F).injective h1

/-- **Uniqueness of the Tate rule.** Two rules with the two properties of Stacks 0FKD agree. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.eq_of_isTateRule (c c' : Stacks.AlgebraicGeometry.TateMap.TateRule.{u}) (hc : Stacks.AlgebraicGeometry.TateMap.IsTateRuleOnCharts c)
    (hc' : Stacks.AlgebraicGeometry.TateMap.IsTateRuleOnCharts c') : c = c' := by
  funext X Y _ f hf
  refine Iso.ext (Stacks.AlgebraicGeometry.TateMap.hom_ext_of_basis (fun κ : Stacks.AlgebraicGeometry.TateMap.ClassifiedChart f ↦ κ.source.val)
    (fun W x hx ↦ Stacks.AlgebraicGeometry.TateMap.exists_classifiedChart f hf W x hx) _ _ fun κ s ↦ ?_)
  let : Algebra Γ(X, κ.base.val) Γ(Y, κ.source.val) :=
    (f.appLE κ.base κ.source κ.source_le).hom.toAlgebra
  have := κ.neZero
  have := κ.quasiFinite
  refine Stacks.AlgebraicGeometry.TateMap.app_eq_of_chartValue_eq _ _ κ.base κ.source κ.source_le (Stacks.AlgebraicGeometry.TateMap.classifiedFact f hf κ) ?_ s
  exact (Stacks.AlgebraicGeometry.TateMap.chartValue_eq_tateOf_of_isTateRule c hc f hf κ.base κ.source κ.source_le κ.k κ.instR
    κ.instC κ.data (Stacks.AlgebraicGeometry.TateMap.classifiedFact f hf κ)).trans
      (Stacks.AlgebraicGeometry.TateMap.chartValue_eq_tateOf_of_isTateRule c' hc' f hf κ.base κ.source κ.source_le κ.k κ.instR
        κ.instC κ.data (Stacks.AlgebraicGeometry.TateMap.classifiedFact f hf κ)).symm

end AlgebraicGeometry.TateMap
