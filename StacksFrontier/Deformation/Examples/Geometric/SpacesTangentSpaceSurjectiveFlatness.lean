module

public import StacksFrontier.AlgebraicGeometry.Spaces.FlatCartesianOfChartSquare
public import StacksFrontier.Deformation.Examples.Geometric.SpacesTangentSpaceSurjectiveChartThickeningFlat
public import StacksFrontier.Deformation.Examples.Geometric.SpacesTangentSpaceSurjectiveClassComparison

/-!
# The thickening realizing an extension is flat over `k[ε]`, with closed fibre `X`

Let `X ⊂ X'` be the thickening realizing an extension `P` of `f⁻¹𝒪_{Spec k}`-algebras of `𝒪_X` by
`𝒪_X ⊗_k k` (`Deformation.Examples.spaceSurjAmbient`), with its morphism `g : X' ⟶ Spec k[ε]`
(`Deformation.Examples.spaceSurjToDual`). On the presenting chart `U` of `X`, the chart thickening
`U'` is an extension of `𝒪_U` by `𝒪_U · e`, `e = 1 ⊗ 1`, and `ε` pulls back to `e`; so
`U' ⟶ Spec k[ε]` is flat with `U = Spec k ×_{Spec k[ε]} U'`
(`AlgebraicGeometry.Space.SquareZeroExtension.flat_and_isPullback_of_generator`). Since `U' ⟶ X'`
is a surjective étale chart, `g` is flat and `X = Spec k ×_{Spec k[ε]} X'`
(`AlgebraicGeometry.Space.isFlat_and_isPullback_of_chartSquare`). So `(X' ⟶ Spec k[ε], X ⟶ X')` is
a deformation of `X` over the dual numbers.

## Main results

* `Deformation.Examples.isFlat_and_isPullback_spaceSurjToDual`.

## References

* [Stacks Project, Tag 0E41](https://stacks.math.columbia.edu/tag/0E41)
* [Stacks Project, Tag 06BH](https://stacks.math.columbia.edu/tag/06BH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open _root_.Stacks.AlgebraicGeometry.Space _root_.Stacks.AlgebraicGeometry.Space.SquareZeroExtension
open _root_.Stacks.Deformation.AlgebraExtension CategoryTheory.Sheaf _root_.Stacks.Deformation.Artin

attribute [local instance] Stacks.MorphismOfTopoi.preservesFiniteLimits

universe u

namespace Deformation.Examples

variable {Λ : Type u} {k : Type u} [CommRing Λ] [Field k] [Algebra Λ k]
variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hΛ : B.Contains (Spec (.of Λ)))
variable (hSpec : ∀ A : Stacks.Deformation.ArtinianLocalAlgCat.{u, u, u} Λ k, B.Contains (Spec (.of A)))
variable (X : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (.of Λ)) hΛ)ᵒᵖ ⥤ Type u)
  (hX : Stacks.AlgebraicGeometry.IsAlgebraicSpace B (Spec (.of Λ)) hΛ X)
  (toK : X ⟶ yoneda.obj (Stacks.Deformation.Examples.spaceBaseOver B hΛ hSpec (Stacks.Deformation.Examples.residueFieldBase Λ k)))

variable (Λ k) in
/-- `k[ε] = TrivSqZeroExt k k` is the dual numbers object of `𝒞_Λ`. -/
def _root_.Stacks.Deformation.Examples.dualNumbersRingEquiv :
    TrivSqZeroExt k k ≃+* Stacks.Deformation.Examples.spaceDualNumbers (Λ := Λ) (k := k) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    refine TrivSqZeroExt.ext rfl ?_
    change x.fst * y.snd + x.snd * y.fst = x.fst * y.snd + y.fst * x.snd
    rw [mul_comm x.snd y.fst]

/-- `k[ε] ≅ Γ(Spec k[ε], 𝒪)`. -/
abbrev _root_.Stacks.Deformation.Examples.spaceDualEquiv :
    TrivSqZeroExt k k ≃+* baseRing B (Spec (.of Λ)) hΛ
      (Stacks.Deformation.Examples.spaceBaseOver B hΛ hSpec (Stacks.Deformation.Examples.spaceDualNumbers (Λ := Λ) (k := k))) :=
  (Stacks.Deformation.Examples.dualNumbersRingEquiv Λ k).trans (Stacks.Deformation.Examples.spaceDefoAlgebraEquiv (B := B) (hΛ := hΛ) (hSpec := hSpec) _)

/-- `Spec k ⊆ Spec k[ε]` is cut out by `ε`. -/
theorem _root_.Stacks.Deformation.Examples.spaceDualImmersion_appTop_eq_zero_iff (a : TrivSqZeroExt k k) :
    (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec)).appTop).hom
        (Stacks.Deformation.Examples.spaceDualEquiv B hΛ hSpec a) = 0 ↔ a.fst = 0 := by
  have h := Stacks.Deformation.Examples.Γ_map_spaceBaseOverMap_spaceDefoAlgebraEquiv B hΛ hSpec (Stacks.Deformation.Examples.spaceDualResidue Λ k)
    (Stacks.Deformation.Examples.dualNumbersRingEquiv Λ k a)
  refine (iff_of_eq (congrArg (· = 0) h)).trans ?_
  rw [map_eq_zero_iff _ (Stacks.Deformation.Examples.spaceDefoAlgebraEquiv (B := B) (hΛ := hΛ) (hSpec := hSpec) _).injective]
  have hr : (Stacks.Deformation.Examples.spaceDualResidue Λ k).hom.toRingHom = residueMap _ :=
    Stacks.Deformation.Examples.hom_residueFieldBase_eq_residueMap _
  have h2 : (Stacks.Deformation.Examples.spaceDualResidue Λ k).hom (Stacks.Deformation.Examples.dualNumbersRingEquiv Λ k a) = a.fst :=
    (congrArg (fun φ : Stacks.Deformation.Examples.spaceDualNumbers (Λ := Λ) (k := k) →+* k => φ (Stacks.Deformation.Examples.dualNumbersRingEquiv Λ k a))
      hr).trans rfl
  rw [h2]

/-- `Spec k[ε]` has a single point. -/
instance _root_.Stacks.Deformation.Examples.subsingleton_spaceDualNumbers :
    Subsingleton ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).obj
      (Stacks.Deformation.Examples.spaceBaseOver B hΛ hSpec (Stacks.Deformation.Examples.spaceDualNumbers (Λ := Λ) (k := k)))) := by
  change Subsingleton (PrimeSpectrum (Stacks.Deformation.Examples.spaceDualNumbers (Λ := Λ) (k := k)))
  refine ⟨fun p q => PrimeSpectrum.ext ?_⟩
  have hp : p.asIdeal.IsMaximal := inferInstance
  have hq : q.asIdeal.IsMaximal := inferInstance
  exact (IsLocalRing.eq_maximalIdeal hp).trans (IsLocalRing.eq_maximalIdeal hq).symm

variable (k) in
/-- Ring maps out of the dual numbers agree when they agree on `k` and on `ε`. -/
theorem _root_.Stacks.Deformation.Examples.dualNumbers_ringHom_ext {R : Type*} [Semiring R] {φ ψ : TrivSqZeroExt k k →+* R}
    (h1 : ∀ a, φ (TrivSqZeroExt.inl a) = ψ (TrivSqZeroExt.inl a))
    (h2 : φ (TrivSqZeroExt.inr 1) = ψ (TrivSqZeroExt.inr 1)) : φ = ψ := by
  ext x
  have hx : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inl x.snd * TrivSqZeroExt.inr 1 := by
    rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
    exact (TrivSqZeroExt.inl_fst_add_inr_snd_eq x).symm
  rw [hx, map_add, map_add, map_mul, map_mul, h1, h1, h2]

variable (P : Stacks.Deformation.AlgebraExtension (J := SmallEtale.topology B (Spec (.of Λ)) hΛ X)
  (inverseImageBaseMap B (Spec (.of Λ)) hΛ (Stacks.Deformation.Examples.spaceStructureMap B hΛ hSpec X hX toK))
  (Stacks.Deformation.Examples.spaceRankOneCoefficient B hΛ hSpec X hX toK))

/-- Abbreviation for the square-zero extension `spaceSurjExtension`. -/
local notation "E" => Stacks.Deformation.Examples.spaceSurjExtension B hΛ hSpec X hX toK P
/-- Abbreviation for the presentation. -/
local notation "Pp" => Stacks.Deformation.Examples.spaceSurjPresentation B hΛ hSpec X hX toK
/-- Abbreviation for the containment of the chart thickening. -/
local notation "hU" => Stacks.Deformation.Examples.contains_spaceSurj_chartRealizedScheme B hΛ hSpec X hX toK P _
/-- Abbreviation for the presenting chart. -/
local notation "Wc" =>
  presentationChart (X := Stacks.Deformation.Examples.spaceOf B hΛ X hX) (Stacks.Deformation.Examples.spaceSurjPresentation B hΛ hSpec X hX toK)

/-- **The chart `U' ⟶ Spec k[ε]`** of `X' ⟶ Spec k[ε]` on the chart thickening `U'` of the
presenting chart. -/
def _root_.Stacks.Deformation.Examples.spaceSurjChartToDual :
    (E).chartRealizedSchemeOver hΛ Wc hU ⟶
      Stacks.Deformation.Examples.spaceBaseOver B hΛ hSpec (Stacks.Deformation.Examples.spaceDualNumbers (Λ := Λ) (k := k)) :=
  yoneda.preimage ((E).thickeningQuotientMap Pp hU hU ≫ (Stacks.Deformation.Examples.spaceSurjToDual B hΛ hSpec X hX toK P).hom)

/-- The image under Yoneda of `U' ⟶ Spec k[ε]` is `U' ⟶ X' ⟶ Spec k[ε]`. -/
theorem _root_.Stacks.Deformation.Examples.yoneda_map_spaceSurjChartToDual :
    yoneda.map (Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P) =
      (E).thickeningQuotientMap Pp hU hU ≫ (Stacks.Deformation.Examples.spaceSurjToDual B hΛ hSpec X hX toK P).hom :=
  yoneda.map_preimage _

/-- The presenting chart, as a chart over itself. -/
abbrev _root_.Stacks.Deformation.Examples.spaceSurjOverChart : OverPresentation (X := Stacks.Deformation.Examples.spaceOf B hΛ X hX) Pp := ⟨Wc, ⟨𝟙 _⟩⟩

/-- The thickened chart of the presenting chart is `U' ⟶ X'`. -/
theorem _root_.Stacks.Deformation.Examples.spaceSurjThickenedChart_hom :
    (((E).thickenedChartFunctor Pp hU hU).obj (Stacks.Deformation.Examples.spaceSurjOverChart B hΛ hSpec X hX toK)).obj.hom =
      (E).thickeningQuotientMap Pp hU hU := by
  refine ((E).thickenedChartHom_eq Pp hU hU _ (𝟙 _)).trans ?_
  refine (congrArg (· ≫ (E).thickeningQuotientMap Pp hU hU)
    ((congrArg yoneda.map ((E).chartRealizedSchemeOverMap_id _ hU)).trans
      (yoneda.map_id _))).trans ?_
  exact Category.id_comp _

/-- **`ε` pulls back to `e = 1 ⊗ 1` on the chart thickening `U'`.** -/
theorem _root_.Stacks.Deformation.Examples.spaceSurjChartToDual_appTop :
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
        (Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P)).appTop.hom
        (Stacks.Deformation.Examples.spaceDualEquiv B hΛ hSpec (TrivSqZeroExt.inr 1)) =
      ((E).chartRealizedSchemeΓIso Wc).hom
        ((E).ι (op Wc)
          ((Stacks.Deformation.Examples.spaceRankOneSection B hΛ hSpec X hX toK).val.app (op Wc)
            (1 : (structureRingSheaf B (Spec (.of Λ)) hΛ (Stacks.Deformation.Examples.spaceOf B hΛ X hX)).obj.obj
              (op Wc)))) := by
  let V := ((E).thickenedChartFunctor Pp hU hU).obj (Stacks.Deformation.Examples.spaceSurjOverChart B hΛ hSpec X hX toK)
  have hpre : yoneda.preimage (V.obj.hom ≫ (Stacks.Deformation.Examples.spaceSurjToDual B hΛ hSpec X hX toK P).hom) =
      Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P :=
    congrArg (fun m => yoneda.preimage (m ≫ (Stacks.Deformation.Examples.spaceSurjToDual B hΛ hSpec X hX toK P).hom))
      (Stacks.Deformation.Examples.spaceSurjThickenedChart_hom B hΛ hSpec X hX toK P)
  have h1 : (globalFunctionsOfMap (Stacks.Deformation.Examples.spaceSurjToDual B hΛ hSpec X hX toK P)
      (Stacks.Deformation.Examples.spaceDualEps B hΛ hSpec)).val (op V) =
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
        (yoneda.preimage (V.obj.hom ≫ (Stacks.Deformation.Examples.spaceSurjToDual B hΛ hSpec X hX toK P).hom))).appTop.hom
        (Stacks.Deformation.Examples.spaceDualEps B hΛ hSpec) := rfl
  have h2 := congrArg (fun m : (E).chartRealizedSchemeOver hΛ Wc hU ⟶
      Stacks.Deformation.Examples.spaceBaseOver B hΛ hSpec (Stacks.Deformation.Examples.spaceDualNumbers (Λ := Λ) (k := k)) =>
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map m).appTop.hom
    (Stacks.Deformation.Examples.spaceDualEps B hΛ hSpec)) hpre
  change ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
    (Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P)).appTop.hom (Stacks.Deformation.Examples.spaceDualEps B hΛ hSpec) = _
  refine h2.symm.trans (h1.symm.trans ?_)
  refine (Stacks.Deformation.Examples.globalFunctionsOfMap_spaceSurjToDual_val B hΛ hSpec X hX toK P (op V)).trans ?_
  refine (globalFunctionsOfSection_apply (Stacks.Deformation.Examples.spaceSurjEpsSet B hΛ hSpec X hX toK P) (op V)
    default).trans ?_
  exact (E).app_eq_of_globalSectionMap_comp_quotientSheafIso_hom Pp hU hU _ _
    (Stacks.Deformation.Examples.globalSectionMap_spaceSurjEpsSet B hΛ hSpec X hX toK P)
    (Stacks.Deformation.Examples.spaceSurjOverChart B hΛ hSpec X hX toK) default default

/-- The atlas of `X` to `Spec k`. -/
abbrev _root_.Stacks.Deformation.Examples.spaceSurjChartToBase :
    (Stacks.Deformation.Examples.spaceSurjPresentation B hΛ hSpec X hX toK).U ⟶
      Stacks.Deformation.Examples.spaceBaseOver B hΛ hSpec (Stacks.Deformation.Examples.residueFieldBase Λ k) :=
  yoneda.preimage ((Stacks.Deformation.Examples.spaceSurjPresentation B hΛ hSpec X hX toK).toSpace ≫ toK)

/-- `U ⟶ U' ⟶ Spec k[ε] ⟶ Spec k` is `U ⟶ Spec k`. -/
theorem _root_.Stacks.Deformation.Examples.spaceSurjChart_comp_retraction :
    (E).chartInclusionOver Wc hU ≫ Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P ≫
        Stacks.Deformation.Examples.spaceDualRetraction B hΛ hSpec = Stacks.Deformation.Examples.spaceSurjChartToBase B hΛ hSpec X hX toK := by
  refine yoneda.map_injective ?_
  refine Eq.trans ?_
    (yoneda.map_preimage ((Stacks.Deformation.Examples.spaceSurjPresentation B hΛ hSpec X hX toK).toSpace ≫ toK)).symm
  rw [yoneda.map_comp, yoneda.map_comp, Stacks.Deformation.Examples.yoneda_map_spaceSurjChartToDual]
  have hg : (Stacks.Deformation.Examples.spaceSurjToDual B hΛ hSpec X hX toK P).hom ≫
      yoneda.map (Stacks.Deformation.Examples.spaceDualRetraction B hΛ hSpec) =
      (Stacks.Deformation.Examples.spaceSurjToBase B hΛ hSpec X hX toK P).hom :=
    congrArg (fun m => m.hom) (Stacks.Deformation.Examples.spaceSurjToDual_comp B hΛ hSpec X hX toK P)
  have hi : (Stacks.Deformation.Examples.spaceSurjImmersion B hΛ hSpec X hX toK P).hom ≫
      (Stacks.Deformation.Examples.spaceSurjToBase B hΛ hSpec X hX toK P).hom = toK :=
    congrArg (fun m => m.hom) (Stacks.Deformation.Examples.spaceSurjImmersion_comp_toBase B hΛ hSpec X hX toK P)
  have hw := ((E).isPullback_thickeningImmersion Pp hU hU).w
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hg))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) hw.symm).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hi)

/-- `Spec k ⟶ Spec k[ε] ⟶ Spec k` is the identity. -/
theorem _root_.Stacks.Deformation.Examples.spaceDualImmersion_comp_retraction :
    Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec ≫ Stacks.Deformation.Examples.spaceDualRetraction B hΛ hSpec = 𝟙 _ := by
  refine (Stacks.Deformation.Examples.spaceBaseOverMap_comp B hΛ hSpec _ _).symm.trans ?_
  exact (congrArg (Stacks.Deformation.Examples.spaceBaseOverMap B hΛ hSpec) (Stacks.Deformation.Examples.isTerminal_residueFieldBase.hom_ext _ _)).trans
    (Stacks.Deformation.Examples.spaceBaseOverMap_id B hΛ hSpec _)

/-- **`U ⟶ U' ⟶ Spec k[ε]` factors through `Spec k`**, as morphisms of schemes. -/
theorem _root_.Stacks.Deformation.Examples.spaceSurjChart_comm :
    (E).chartInclusion Wc ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
        (Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P) =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceSurjChartToBase B hΛ hSpec X hX toK) ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec) := by
  have := Stacks.Deformation.Examples.isAffine_toScheme_spaceBaseOver B hΛ hSpec (Stacks.Deformation.Examples.spaceDualNumbers (Λ := Λ) (k := k))
  have hL : (E).chartInclusion Wc ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
        (Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P) ≫
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceDualRetraction B hΛ hSpec) =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
          (Stacks.Deformation.Examples.spaceSurjChartToBase B hΛ hSpec X hX toK) := by
    refine (congrArg (· ≫ _) ((E).toScheme_map_chartInclusionOver Wc hU).symm).trans ?_
    refine (congrArg (_ ≫ ·)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map_comp _ _).symm).trans ?_
    refine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map_comp _ _).symm.trans ?_
    exact congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
      (Stacks.Deformation.Examples.spaceSurjChart_comp_retraction B hΛ hSpec X hX toK P)
  have hR : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
        (Stacks.Deformation.Examples.spaceSurjChartToBase B hΛ hSpec X hX toK) ≫
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec) ≫
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceDualRetraction B hΛ hSpec) =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
          (Stacks.Deformation.Examples.spaceSurjChartToBase B hΛ hSpec X hX toK) := by
    refine (congrArg (_ ≫ ·)
      (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map_comp _ _).symm.trans
      ((congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
          (Stacks.Deformation.Examples.spaceDualImmersion_comp_retraction B hΛ hSpec)).trans
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map_id _)))).trans ?_
    exact Category.comp_id _
  refine ext_of_isAffine ?_
  refine CommRingCat.hom_ext ?_
  have key := Stacks.Deformation.Examples.dualNumbers_ringHom_ext k
    (φ := (((E).chartInclusion Wc ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
        (Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P)).appTop.hom).comp
      (Stacks.Deformation.Examples.spaceDualEquiv B hΛ hSpec).toRingHom)
    (ψ := (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
        (Stacks.Deformation.Examples.spaceSurjChartToBase B hΛ hSpec X hX toK) ≫
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
        (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec)).appTop.hom).comp
        (Stacks.Deformation.Examples.spaceDualEquiv B hΛ hSpec).toRingHom)
    (fun a => ?_) ?_
  · ext x
    obtain ⟨a, rfl⟩ := (Stacks.Deformation.Examples.spaceDualEquiv B hΛ hSpec).surjective x
    exact DFunLike.congr_fun key a
  · have hinl : Stacks.Deformation.Examples.spaceDualEquiv B hΛ hSpec (TrivSqZeroExt.inl a) =
        (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
          (Stacks.Deformation.Examples.spaceDualRetraction B hΛ hSpec)).op).hom
          (Stacks.Deformation.Examples.spaceDefoAlgebraEquiv (B := B) (hΛ := hΛ) (hSpec := hSpec) (Stacks.Deformation.Examples.residueFieldBase Λ k) a) :=
      (DFunLike.congr_fun (Stacks.Deformation.Examples.spaceConstants_Γ_comp Λ B hΛ hSpec (FGModuleCat.of k k)) a).symm
    change ((E).chartInclusion Wc ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
        (Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P)).appTop.hom
      (Stacks.Deformation.Examples.spaceDualEquiv B hΛ hSpec (TrivSqZeroExt.inl a)) =
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceSurjChartToBase B hΛ hSpec X hX toK) ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec)).appTop.hom
          (Stacks.Deformation.Examples.spaceDualEquiv B hΛ hSpec (TrivSqZeroExt.inl a))
    rw [hinl]
    change (((E).chartInclusion Wc ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
        (Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P)) ≫
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
        (Stacks.Deformation.Examples.spaceDualRetraction B hΛ hSpec)).appTop.hom _ =
      (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
          (Stacks.Deformation.Examples.spaceSurjChartToBase B hΛ hSpec X hX toK) ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec)) ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
          (Stacks.Deformation.Examples.spaceDualRetraction B hΛ hSpec)).appTop.hom _
    exact congrArg (fun m => (Scheme.Hom.appTop m).hom _)
      (((Category.assoc _ _ _).trans hL).trans ((Category.assoc _ _ _).trans hR).symm)
  · change ((E).chartInclusion Wc).appTop.hom (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
          (Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P)).appTop.hom
        (Stacks.Deformation.Examples.spaceDualEquiv B hΛ hSpec (TrivSqZeroExt.inr 1))) =
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
          (Stacks.Deformation.Examples.spaceSurjChartToBase B hΛ hSpec X hX toK)).appTop.hom
        (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec)).appTop.hom
          (Stacks.Deformation.Examples.spaceDualEquiv B hΛ hSpec (TrivSqZeroExt.inr 1)))
    rw [Stacks.Deformation.Examples.spaceSurjChartToDual_appTop, (E).chartInclusion_appTop_chartRealizedSchemeΓIso,
      ((Stacks.Deformation.Examples.spaceDualImmersion_appTop_eq_zero_iff B hΛ hSpec _).2 rfl), map_zero]
    exact (E).mem_kernel _ _

omit P in
/-- `Spec k ⟶ Spec k[ε]` is a closed immersion. -/
theorem _root_.Stacks.Deformation.Examples.isClosedImmersion_spaceDualImmersion :
    AlgebraicGeometry.IsClosedImmersion
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec)) :=
  (Stacks.Deformation.Examples.isSquareZeroClosedImmersion_spaceBaseOverMap B hΛ hSpec (Stacks.Deformation.Examples.spaceDualResidue Λ k)
    (Stacks.Deformation.Examples.maximalIdeal_sq_squareZeroExtensionArtinian (FGModuleCat.of k k))).1

/-- **`U' ⟶ Spec k[ε]` is flat and `U = Spec k ×_{Spec k[ε]} U'`.** -/
theorem _root_.Stacks.Deformation.Examples.spaceSurjChart_flat_and_isPullback :
    AlgebraicGeometry.Flat ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
        (Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P)) ∧
      IsPullback ((E).chartInclusion Wc)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceSurjChartToBase B hΛ hSpec X hX toK))
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map
          (Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P))
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec)) :=
  have := Stacks.Deformation.Examples.isClosedImmersion_spaceDualImmersion B hΛ hSpec
  (E).flat_and_isPullback_of_generator Wc (Stacks.Deformation.Examples.spaceRankOneSection B hΛ hSpec X hX toK)
    (Stacks.Deformation.Examples.spaceRankOneSectionInv B hΛ hSpec X hX toK) (Stacks.Deformation.Examples.spaceRankOneSection_comp_inv B hΛ hSpec X hX toK)
    (Stacks.Deformation.Examples.spaceRankOneSectionInv_comp B hΛ hSpec X hX toK) _ _ _
    (Stacks.Deformation.Examples.spaceSurjChart_comm B hΛ hSpec X hX toK P) (Stacks.Deformation.Examples.spaceDualEquiv B hΛ hSpec)
    (Stacks.Deformation.Examples.spaceDualImmersion_appTop_eq_zero_iff B hΛ hSpec)
    (Stacks.Deformation.Examples.spaceSurjChartToDual_appTop B hΛ hSpec X hX toK P)

/-- **`X ⟶ X' ⟶ Spec k[ε]` factors through `Spec k`.** -/
theorem _root_.Stacks.Deformation.Examples.spaceSurjImmersion_comp_toDual :
    (Stacks.Deformation.Examples.spaceSurjImmersion B hΛ hSpec X hX toK P).hom ≫ (Stacks.Deformation.Examples.spaceSurjToDual B hΛ hSpec X hX toK P).hom =
      toK ≫ yoneda.map (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec) := by
  have hc : (E).chartInclusionOver Wc hU ≫ Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P =
      Stacks.Deformation.Examples.spaceSurjChartToBase B hΛ hSpec X hX toK ≫ Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec := by
    refine Stacks.AlgebraicGeometry.BigFppfOver.map_toScheme_injective B (Spec (.of Λ)) hΛ ?_
    refine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map_comp _ _).trans ?_
    refine (congrArg (· ≫ _) ((E).toScheme_map_chartInclusionOver Wc hU)).trans ?_
    exact (Stacks.Deformation.Examples.spaceSurjChart_comm B hΛ hSpec X hX toK P).trans
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map_comp _ _).symm
  refine presentation_toSpace_hom_ext (Stacks.Deformation.Examples.spaceSurjPresentation B hΛ hSpec X hX toK)
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of Λ)) hΛ _).isSheaf ?_
  have hw := ((E).isPullback_thickeningImmersion Pp hU hU).w
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) hw).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Stacks.Deformation.Examples.yoneda_map_spaceSurjChartToDual B hΛ hSpec X hX toK P).symm).trans ?_
  refine (yoneda.map_comp _ _).symm.trans ?_
  refine (congrArg yoneda.map hc).trans ?_
  refine (yoneda.map_comp _ _).trans ?_
  refine (congrArg (· ≫ _) (yoneda.map_preimage _)).trans ?_
  exact Category.assoc _ _ _

/-- **`X' ⟶ Spec k[ε]` is flat and `X = Spec k ×_{Spec k[ε]} X'`.** -/
theorem _root_.Stacks.Deformation.Examples.isFlat_and_isPullback_spaceSurjToDual :
    IsFlat B (Spec (.of Λ)) hΛ (Stacks.Deformation.Examples.spaceSurjToDual B hΛ hSpec X hX toK P).hom ∧
      IsPullback (Stacks.Deformation.Examples.spaceSurjImmersion B hΛ hSpec X hX toK P).hom toK
        (Stacks.Deformation.Examples.spaceSurjToDual B hΛ hSpec X hX toK P).hom
        (yoneda.map (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec)) := by
  have hic :
      Stacks.AlgebraicGeometry.Space.IsClosedImmersion B (Spec (.of Λ)) hΛ (Stacks.Deformation.Examples.spaceSurjImmersion B hΛ hSpec X hX toK P).hom :=
    (E).isClosedImmersion_thickeningImmersion Pp hU hU
  have : Mono (Stacks.Deformation.Examples.spaceSurjImmersion B hΛ hSpec X hX toK P).hom :=
    mono_of_isClosedImmersion B (Spec (.of Λ)) hΛ _ hic
  have ht := Stacks.Deformation.Examples.isClosedImmersion_spaceDualImmersion B hΛ hSpec
  let Xs : ClosedSubspaces B (Spec (.of Λ)) hΛ (Stacks.Deformation.Examples.spaceSurjAmbient B hΛ hSpec X hX toK P).obj :=
    ⟨Subfunctor.range (Stacks.Deformation.Examples.spaceSurjImmersion B hΛ hSpec X hX toK P).hom,
      isClosedSubspace_range_of_isClosedImmersion B (Spec (.of Λ)) hΛ _ hX hic⟩
  let Ys : ClosedSubspaces B (Spec (.of Λ)) hΛ
      (Stacks.AlgebraicGeometry.schemeSpace (Stacks.Deformation.Examples.spaceBaseOver B hΛ hSpec (Stacks.Deformation.Examples.spaceDualNumbers (Λ := Λ) (k := k)))).obj :=
    closedSubspaceRange B (Spec (.of Λ)) hΛ (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec) ht
  let eX : X ≅ (Subfunctor.range (Stacks.Deformation.Examples.spaceSurjImmersion B hΛ hSpec X hX toK P).hom).toFunctor :=
    asIso (Subfunctor.toRange (Stacks.Deformation.Examples.spaceSurjImmersion B hΛ hSpec X hX toK P).hom)
  let eY := rangeIsoPresheaf B (Spec (.of Λ)) hΛ (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec) ht
  have hXι : eX.inv ≫ (Stacks.Deformation.Examples.spaceSurjImmersion B hΛ hSpec X hX toK P).hom = Xs.val.ι := by
    rw [Iso.inv_comp_eq]
    exact (Subfunctor.toRange_ι _).symm
  have hYι : eY.hom ≫ Ys.val.ι = yoneda.map (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec) :=
    Subfunctor.toRange_ι _
  let f : (⟨Xs.val.toFunctor, Xs.property.1⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B (Spec (.of Λ)) hΛ) ⟶
      ⟨Ys.val.toFunctor, Ys.property.1⟩ := ObjectProperty.homMk (eX.inv ≫ toK ≫ eY.hom)
  have hsq : subspaceInclusion B (Spec (.of Λ)) hΛ _ Xs ≫ Stacks.Deformation.Examples.spaceSurjToDual B hΛ hSpec X hX toK P =
      f ≫ subspaceInclusion B (Spec (.of Λ)) hΛ _ Ys := by
    refine ObjectProperty.hom_ext _ ?_
    change Xs.val.ι ≫ (Stacks.Deformation.Examples.spaceSurjToDual B hΛ hSpec X hX toK P).hom = (eX.inv ≫ toK ≫
        eY.hom) ≫ Ys.val.ι
    rw [← hXι, Category.assoc, Stacks.Deformation.Examples.spaceSurjImmersion_comp_toDual]
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
    exact congrArg (fun m => eX.inv ≫ toK ≫ m) hYι.symm
  have hα : (E).thickeningQuotientMap Pp hU hU ≫ (Stacks.Deformation.Examples.spaceSurjToDual B hΛ hSpec X hX toK P).hom =
      yoneda.map (Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P) ≫
        yoneda.map (𝟙 (Stacks.Deformation.Examples.spaceBaseOver B hΛ hSpec (Stacks.Deformation.Examples.spaceDualNumbers (Λ := Λ) (k := k)))) := by
    rw [yoneda.map_id, Category.comp_id, Stacks.Deformation.Examples.yoneda_map_spaceSurjChartToDual]
  have hpU : IsPullback ((Stacks.Deformation.Examples.spaceSurjPresentation B hΛ hSpec X hX toK).toSpace ≫ eX.hom)
      (yoneda.map ((E).chartInclusionOver Wc hU)) Xs.val.ι ((E).thickeningQuotientMap Pp hU hU) :=
    ((E).isPullback_thickeningImmersion Pp hU hU).of_iso (Iso.refl _) eX (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by rw [← hXι]; simp) (by simp)
  have hpV : IsPullback eY.hom (yoneda.map (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec)) Ys.val.ι
      (yoneda.map (𝟙 (Stacks.Deformation.Examples.spaceBaseOver B hΛ hSpec (Stacks.Deformation.Examples.spaceDualNumbers (Λ := Λ) (k := k))))) := by
    rw [yoneda.map_id]
    exact (IsPullback.id_horiz (yoneda.map (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec))).of_iso (Iso.refl _) eY
      (Iso.refl _) (Iso.refl _) (by simp) (by simp) ((Category.comp_id _).trans hYι.symm) (by simp)
  have hb'E : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ)).presheaf
        (yoneda.map (𝟙 (Stacks.Deformation.Examples.spaceBaseOver B hΛ hSpec (Stacks.Deformation.Examples.spaceDualNumbers (Λ := Λ) (k := k))))) :=
    (presheaf_yoneda_map_iff B (Spec (.of Λ)) hΛ inferInstance _).mpr
      (by rw [CategoryTheory.Functor.map_id]; infer_instance)
  obtain ⟨hflatα, hpbS⟩ := Stacks.Deformation.Examples.spaceSurjChart_flat_and_isPullback B hΛ hSpec X hX toK P
  have hpb : IsPullback
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map ((E).chartInclusionOver Wc hU))
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceSurjChartToBase B hΛ hSpec X hX toK))
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P))
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (.of Λ)) hΛ).map (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec)) := by
    rwa [(E).toScheme_map_chartInclusionOver Wc hU]
  obtain ⟨hflat, hcart⟩ := isFlat_and_isPullback_of_chartSquare B (Spec (.of Λ)) hΛ Xs Ys
    (Stacks.Deformation.Examples.spaceSurjToDual B hΛ hSpec X hX toK P) f hsq ((E).thickeningQuotientMap Pp hU hU)
    (yoneda.map (𝟙 _)) (Stacks.Deformation.Examples.spaceSurjChartToDual B hΛ hSpec X hX toK P)
    ((E).chartInclusionOver Wc hU) (Stacks.Deformation.Examples.spaceDualImmersion B hΛ hSpec)
    (Stacks.Deformation.Examples.spaceSurjChartToBase B hΛ hSpec X hX toK)
    ((Stacks.Deformation.Examples.spaceSurjPresentation B hΛ hSpec X hX toK).toSpace ≫ eX.hom) eY.hom
    (quotientMap_surjective_unconditional B (Spec (.of Λ)) hΛ _ _)
    (quotientMap_etale_unconditional B (Spec (.of Λ)) hΛ _ _) hb'E hα hpU hpV hflatα hpb
  refine ⟨hflat, ?_⟩
  have hc := Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_hom B (Spec (.of Λ)) hΛ hcart
  exact hc.of_iso eX.symm (Iso.refl _) eY.symm (Iso.refl _) ((Category.comp_id _).trans hXι.symm)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) eY.hom_inv_id).trans (Category.comp_id _)))))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans ((Iso.eq_inv_comp eY).mpr hYι))

end Deformation.Examples

end
