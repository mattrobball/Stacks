module

public import StacksFrontier.AlgebraicGeometry.ChartModuleSystem.Invertible
public import StacksFrontier.AlgebraicGeometry.ChartModuleSystem.Quasicoherent
public import StacksFrontier.AlgebraicGeometry.NaiveCotangentDeterminant.Charts

/-!
# The determinant of the naive cotangent complex of a syntomic morphism

Let `f : Y ⟶ X` be a syntomic morphism of schemes. Then `NL_{Y/X}` is a perfect object of
`D(𝒪_Y)` of Tor amplitude in `[-1, 0]`, and its determinant `det(NL_{Y/X})` is the invertible
`𝒪_Y`-module which on every pair of affine opens `U ⊆ X`, `V ⊆ Y` with `f(V) ⊆ U` is the
determinant `det(NL_{Γ(V)/Γ(U)})` of More on Algebra, Section 0FJI (Derived Categories of
Schemes, Lemma 0FJX, and Discriminants, Section 0FKB). This file constructs it by gluing these
determinants along the charts `(U, V)` of `f`, the transition maps being the base change maps
`det(NL_{Γ(V)/Γ(U)}) → det(NL_{Γ(V')/Γ(U')})` of the squares of restriction maps of nested
charts (`NaiveCotangent.detNLMap`), which identify `det(NL_{Γ(V')/Γ(U')})` with the base change
`Γ(V') ⊗_{Γ(V)} det(NL_{Γ(V)/Γ(U)})`. When `f` is moreover locally quasi-finite, `NL_{Y/X}` has
rank zero and the canonical elements `δ(NL_{Γ(V)/Γ(U)})` glue to the global section
`δ(NL_{Y/X})`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.detNL f hf`: the invertible `𝒪_Y`-module `det(NL_{Y/X})`.
* `AlgebraicGeometry.Scheme.Hom.detNLSectionsEquiv`: its sections over the source open of a
  chart `(U, V)` are `det(NL_{Γ(V)/Γ(U)})`.
* `AlgebraicGeometry.Scheme.Hom.deltaNL f hf`: the global section `δ(NL_{Y/X})`, for `f` locally
  quasi-finite and syntomic.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isInvertibleModule_detNL`: `det(NL_{Y/X})` is invertible.
* `AlgebraicGeometry.Scheme.Hom.detNLSectionsEquiv_deltaNL`: on every chart, `δ(NL_{Y/X})` is
  `δ(NL_{Γ(V)/Γ(U)})`.
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom
open scoped _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Hom

variable {X Y : AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ X) (hf : Syntomic f)

/-- The chart index of `f`: pairs of affine opens `U ⊆ X`, `V ⊆ Y` with `f(V) ⊆ U`. -/
abbrev chartIndex : (AffineChartIndex Y) :=
  Scheme.AffineChartIndex.ofHom f

/-- The module `det(NL_{Γ(V)/Γ(U)})` on a chart `(U, V)` of a syntomic morphism. -/
abbrev detNLChart (c : (Hom.chartIndex f).ι) : ModuleCat.{u} Γ(Y, c.val.2.val) :=
  letI := (chartAlgebra f c.property)
  haveI := (syntomic_chartAlgebra f hf c.val.1 c.val.2 c.property)
  NaiveCotangent.detNL Γ(X, c.val.1.val) Γ(Y, c.val.2.val)

/-- The base change map `det(NL_{Γ(V)/Γ(U)}) → det(NL_{Γ(V')/Γ(U')})` along a refinement of
charts. -/
def detNLChartRestrict {c' c : (Hom.chartIndex f).ι} (h : (Hom.chartIndex f).Refines c' c) :
    (Hom.detNLChart f hf c) →ₛₗ[(Y.presheaf.map (homOfLE h.2.le).op).hom] (Hom.detNLChart f) hf c' :=
  letI := (chartAlgebra f c.property)
  letI := (chartAlgebra f c'.property)
  letI := (restrictAlgebra X h.1.le)
  letI := (restrictAlgebra Y h.2.le)
  letI := (chartAlgebra f (h.2.le.trans c.property))
  haveI := (isScalarTower_chartAlgebra_restrict f c.property c'.property h.1.le h.2.le)
  haveI := (isScalarTower_restrict_chartAlgebra f c.property h.2.le)
  haveI := (syntomic_chartAlgebra f hf c.val.1 c.val.2 c.property)
  haveI := (syntomic_chartAlgebra f hf c'.val.1 c'.val.2 c'.property)
  NaiveCotangent.detNLMap ((isGoodSquare_of_isBasicOpenOf f c.property c'.property h.1 h.2))

/-- The restriction maps of `det(NL)` compose along refinements. -/
theorem detNLChartRestrict_detNLChartRestrict {c'' c' c : (Hom.chartIndex f).ι}
    (h' : (Hom.chartIndex f).Refines c'' c') (h : (Hom.chartIndex f).Refines c' c) (x : (Hom.detNLChart f hf c)) :
    (Hom.detNLChartRestrict f hf h' ((Hom.detNLChartRestrict f hf h x))) =
      (Hom.detNLChartRestrict f hf ((Hom.chartIndex f).refines_trans h' h) x) := by
  let := (chartAlgebra f c.property)
  let := (chartAlgebra f c'.property)
  let := (chartAlgebra f c''.property)
  let := (restrictAlgebra X h.1.le)
  let := (restrictAlgebra Y h.2.le)
  let := (restrictAlgebra X h'.1.le)
  let := (restrictAlgebra Y h'.2.le)
  let := (restrictAlgebra X (h'.1.le.trans h.1.le))
  let := (restrictAlgebra Y (h'.2.le.trans h.2.le))
  let := (chartAlgebra f (h.2.le.trans c.property))
  let := (chartAlgebra f (h'.2.le.trans c'.property))
  let := (chartAlgebra f ((h'.2.le.trans h.2.le).trans c.property))
  have := (isScalarTower_restrictAlgebra X h.1.le h'.1.le)
  have := (isScalarTower_restrictAlgebra Y h.2.le h'.2.le)
  have := (isScalarTower_chartAlgebra_restrict f c.property c'.property h.1.le h.2.le)
  have := (isScalarTower_restrict_chartAlgebra f c.property h.2.le)
  have := (isScalarTower_chartAlgebra_restrict f c'.property c''.property h'.1.le h'.2.le)
  have := (isScalarTower_restrict_chartAlgebra f c'.property h'.2.le)
  have := (isScalarTower_chartAlgebra_restrict f c.property c''.property (h'.1.le.trans h.1.le)
    (h'.2.le.trans h.2.le))
  have := (isScalarTower_restrict_chartAlgebra f c.property (h'.2.le.trans h.2.le))
  have := (syntomic_chartAlgebra f hf c.val.1 c.val.2 c.property)
  have := (syntomic_chartAlgebra f hf c'.val.1 c'.val.2 c'.property)
  have := (syntomic_chartAlgebra f hf c''.val.1 c''.val.2 c''.property)
  exact NaiveCotangent.detNLMap_detNLMap ((isGoodSquare_of_isBasicOpenOf f c.property
      c'.property h.1 h.2))
    ((isGoodSquare_of_isBasicOpenOf f c'.property c''.property h'.1 h'.2))
    ((isGoodSquare_of_isBasicOpenOf f c.property c''.property ((Hom.chartIndex f).refines_trans h' h).1
      ((Hom.chartIndex f).refines_trans h' h).2)) x

/-- The restriction maps of `det(NL)` are injective along a refinement of a chart by itself. -/
theorem detNLChartRestrict_injective (c : (Hom.chartIndex f).ι) :
    Function.Injective ((Hom.detNLChartRestrict f hf ((Hom.chartIndex f).refines_refl c))) := by
  let := (chartAlgebra f c.property)
  let := (restrictAlgebra X (le_refl c.val.1.val))
  let := (restrictAlgebra Y (le_refl c.val.2.val))
  let := (chartAlgebra f ((le_refl c.val.2.val).trans c.property))
  have := (isScalarTower_chartAlgebra_restrict f c.property c.property (le_refl c.val.1.val) (le_refl
      c.val.2.val))
  have := (isScalarTower_restrict_chartAlgebra f c.property (le_refl c.val.2.val))
  have := (syntomic_chartAlgebra f hf c.val.1 c.val.2 c.property)
  exact NaiveCotangent.detNLMap_injective _ ((bijective_restrict_self Y c.val.2.val le_rfl))

/-- The restriction map of `det(NL)` along the refinement of a chart by itself is the
identity. -/
theorem detNLChartRestrict_refl (c : (Hom.chartIndex f).ι) (x : (Hom.detNLChart f hf c)) :
    (Hom.detNLChartRestrict f hf ((Hom.chartIndex f).refines_refl c) x) = x :=
  (Hom.detNLChartRestrict_injective f hf c
    ((Hom.detNLChartRestrict_detNLChartRestrict f hf _ _ x)))

/-- The restriction maps of `det(NL)` exhibit the module on a refinement as a base change. -/
theorem isBaseChangeAlong_detNLChartRestrict {c' c : (Hom.chartIndex f).ι}
    (h : (Hom.chartIndex f).Refines c' c) : (LinearMap.IsBaseChangeAlong ((Hom.detNLChartRestrict f hf h))) := by
  let := (chartAlgebra f c.property)
  let := (chartAlgebra f c'.property)
  let := (restrictAlgebra X h.1.le)
  let := (restrictAlgebra Y h.2.le)
  let := (chartAlgebra f (h.2.le.trans c.property))
  have := (isScalarTower_chartAlgebra_restrict f c.property c'.property h.1.le h.2.le)
  have := (isScalarTower_restrict_chartAlgebra f c.property h.2.le)
  have := (syntomic_chartAlgebra f hf c.val.1 c.val.2 c.property)
  have := (syntomic_chartAlgebra f hf c'.val.1 c'.val.2 c'.property)
  let : Module Γ(Y, c.val.2.val) ((Hom.detNLChart f hf c')) :=
    Module.compHom _ (Y.presheaf.map (homOfLE h.2.le).op).hom
  have : IsScalarTower Γ(Y, c.val.2.val) Γ(Y, c'.val.2.val) ((Hom.detNLChart f hf c')) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact IsBaseChange.of_equiv
    (NaiveCotangent.detNLBaseChangeLinearEquiv
        ((isGoodSquare_of_isBasicOpenOf f c.property c'.property h.1 h.2)))
    (NaiveCotangent.detNLBaseChangeLinearEquiv_one_tmul _)

/-- The system of modules `det(NL_{Γ(V)/Γ(U)})` on the charts of a syntomic morphism, with the
base change maps along refinements. -/
def detNLSystem : ChartModuleSystem (Hom.chartIndex f) where
  M c := (Hom.detNLChart f hf c)
  addCommGroup c := ((Hom.detNLChart f hf c)).isAddCommGroup
  module c := ((Hom.detNLChart f hf c)).isModule
  ρ h := (Hom.detNLChartRestrict f hf h)
  ρ_refl c x := (Hom.detNLChartRestrict_refl f hf c x)
  ρ_ρ h' h x := (Hom.detNLChartRestrict_detNLChartRestrict f hf h' h x)
  isBaseChangeAlong_ρ h := (Hom.isBaseChangeAlong_detNLChartRestrict f hf h)

/-- **The determinant `det(NL_{Y/X})` of the naive cotangent complex of a syntomic morphism**
`f : Y ⟶ X`: the `𝒪_Y`-module which on every chart `(U, V)` of `f` is
`det(NL_{Γ(V)/Γ(U)})` (Derived Categories of Schemes, Lemma 0FJX; Discriminants,
Section 0FKB). -/
def detNL : Y.Modules :=
  ((Hom.detNLSystem f hf)).sheaf

/-- `det(NL_{Y/X})` is an invertible `𝒪_Y`-module. -/
theorem isInvertibleModule_detNL : Stacks.Ample.IsInvertibleModule Y ((Hom.detNL f hf)) :=
  have : ∀ c, Module.Invertible Γ(Y, ((Hom.chartIndex f).V c).val) (((Hom.detNLSystem f hf)).M c) :=
    fun c => by
      let := (chartAlgebra f c.property)
      have := (syntomic_chartAlgebra f hf c.val.1 c.val.2 c.property)
      exact (inferInstance : Module.Invertible Γ(Y, c.val.2.val)
        (NaiveCotangent.detNL Γ(X, c.val.1.val) Γ(Y, c.val.2.val)))
  ((Hom.detNLSystem f hf)).isInvertibleModule_sheaf_of_invertible

/-- `det(NL_{Y/X})` is a quasi-coherent `𝒪_Y`-module. -/
instance isQuasicoherent_detNL : ((Hom.detNL f hf)).IsQuasicoherent :=
  ChartModuleSystem.isQuasicoherent_sheaf _

/-- **The sections of `det(NL_{Y/X})` over the source open `V` of a chart `(U, V)`** are
`det(NL_{Γ(V)/Γ(U)})`. -/
def detNLSectionsEquiv (c : (Hom.chartIndex f).ι) :
    Γ((Hom.detNL f hf), c.val.2.val) ≃ₗ[Γ(Y, c.val.2.val)] (Hom.detNLChart f) hf c :=
  ((Hom.detNLSystem f hf)).sectionsEquiv c

/-- The identification of sections over charts is compatible with restriction to a refinement:
restriction of sections is the base change map of determinants. -/
theorem detNLSectionsEquiv_restrict {c' c : (Hom.chartIndex f).ι} (h : (Hom.chartIndex f).Refines c' c)
    (s : Γ((Hom.detNL f hf), c.val.2.val)) :
    (Hom.detNLSectionsEquiv f hf c' (((Hom.detNL f hf)).presheaf.map
        (homOfLE ((Hom.chartIndex f).le_of_refines h)).op s)) =
      (Hom.detNLChartRestrict f hf h ((Hom.detNLSectionsEquiv f hf c s))) :=
  ((Hom.detNLSystem f hf)).sectionsEquiv_restrict c h s

/-! ### The canonical global section -/

section Delta

variable [AlgebraicGeometry.LocallyQuasiFinite f]

/-- The canonical element `δ(NL_{Γ(V)/Γ(U)})` on a chart of a locally quasi-finite syntomic
morphism. -/
abbrev deltaNLChart (c : (Hom.chartIndex f).ι) : (Hom.detNLChart f hf c) :=
  letI := (chartAlgebra f c.property)
  haveI := (syntomic_chartAlgebra f hf c.val.1 c.val.2 c.property)
  haveI := (quasiFinite_chartAlgebra f inferInstance c.val.1 c.val.2 c.property)
  NaiveCotangent.deltaNL Γ(X, c.val.1.val) Γ(Y, c.val.2.val)

/-- The canonical elements on the charts are compatible with the restriction maps. -/
theorem detNLChartRestrict_deltaNLChart {c' c : (Hom.chartIndex f).ι}
    (h : (Hom.chartIndex f).Refines c' c) :
    (Hom.detNLChartRestrict f hf h ((Hom.deltaNLChart f hf c))) = (Hom.deltaNLChart f hf c') := by
  let := (chartAlgebra f c.property)
  let := (chartAlgebra f c'.property)
  let := (restrictAlgebra X h.1.le)
  let := (restrictAlgebra Y h.2.le)
  let := (chartAlgebra f (h.2.le.trans c.property))
  have := (isScalarTower_chartAlgebra_restrict f c.property c'.property h.1.le h.2.le)
  have := (isScalarTower_restrict_chartAlgebra f c.property h.2.le)
  have := (syntomic_chartAlgebra f hf c.val.1 c.val.2 c.property)
  have := (syntomic_chartAlgebra f hf c'.val.1 c'.val.2 c'.property)
  have := (quasiFinite_chartAlgebra f inferInstance c.val.1 c.val.2 c.property)
  have := (quasiFinite_chartAlgebra f inferInstance c'.val.1 c'.val.2 c'.property)
  exact NaiveCotangent.detNLMap_deltaNL _

/-- **The canonical global section `δ(NL_{Y/X})`** of `det(NL_{Y/X})` for a locally quasi-finite
syntomic morphism: on every chart `(U, V)` it is the canonical element `δ(NL_{Γ(V)/Γ(U)})` of
More on Algebra, Section 0FJI (Derived Categories of Schemes, Lemma 0FJX; Discriminants,
Section 0FKB). -/
def deltaNL : Γ((Hom.detNL f hf), ⊤) :=
  ((Hom.detNLSystem f hf)).globalSectionOfCompatible ((Hom.deltaNLChart f hf))
    fun _ _ h => (Hom.detNLChartRestrict_deltaNLChart f hf h)

/-- On every chart `(U, V)`, `δ(NL_{Y/X})` is `δ(NL_{Γ(V)/Γ(U)})`. -/
theorem detNLSectionsEquiv_deltaNL (c : (Hom.chartIndex f).ι) :
    (Hom.detNLSectionsEquiv f hf c (((Hom.detNL f hf)).presheaf.map (homOfLE le_top).op ((Hom.deltaNL f hf)))) =
      (Hom.deltaNLChart f hf c) :=
  ((Hom.detNLSystem f hf)).sectionsEquiv_globalSectionOfCompatible _ _ c

end Delta

end AlgebraicGeometry.Scheme.Hom

end
end Stacks
