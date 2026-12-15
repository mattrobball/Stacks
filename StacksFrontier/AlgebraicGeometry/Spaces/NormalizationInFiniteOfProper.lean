module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentChartSchemeNonAffine
public import StacksFrontier.AlgebraicGeometry.Spaces.DirectImageSectionsGlobalFunctions
public import StacksFrontier.AlgebraicGeometry.Spaces.NormalizationInChartRelativeSpecIntegral
public import StacksFrontier.AlgebraicGeometry.Spaces.NormalizationInQcqs
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperGlobalFunctionsFiniteOverAffine

/-!
# The normalization in a proper algebraic space over a locally Noetherian base is finite

Let `f : X ⟶ Y` be a proper morphism of algebraic spaces over `S` with `Y` locally Noetherian.
The direct image `f_* 𝒪_X` has finite sections over every affine étale chart `V` of `Y`: they
embed into the global functions of the algebraic space `X ×_Y V`, proper over `V`, and those form
a finite `Γ(V, 𝒪_V)`-module (the degree-zero case of Stacks 08AR for the structure sheaf,
`AlgebraicGeometry.Space.isNoetherian_globalFunctions_of_isProper`).  Hence the integral closure
`𝒪'` of `𝒪_Y` in `f_* 𝒪_X` is a finite `𝒪_Y`-algebra, and its relative spectrum, the
normalization `ν : Y' ⟶ Y` of `Y` in `X` (Stacks 0822), is a finite morphism.  This is
clause (2) of Stacks 0A1B.

## Main results

* `Stacks.RelativeSpec.isFinite_toBase_of_finite_app`: the relative spectrum of a quasi-coherent
  algebra on a scheme whose sections are finite over the base is finite over the base.
* `AlgebraicGeometry.Space.isFinite_chartRelativeSpecQuotientHom`: the relative spectrum of a
  finite quasi-coherent algebra on an algebraic space is a finite morphism of algebraic spaces.
* `AlgebraicGeometry.Space.finite_pushforwardAlgebra_algebraMap_of_isProper`: for proper `f` over
  a locally Noetherian `Y`, the sections of `f_* 𝒪_X` over an affine étale chart form a finite
  module.
* `AlgebraicGeometry.Space.isFinite_normalizationInQcqsHom_of_isProper`: the normalization of `Y`
  in `X` is finite over `Y`.

## References

* [Stacks Project, Tag 0A1B](https://stacks.math.columbia.edu/tag/0A1B)
* [Stacks Project, Tag 08AR](https://stacks.math.columbia.edu/tag/08AR)
* [Stacks Project, Tag 0822](https://stacks.math.columbia.edu/tag/0822)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace Stacks.RelativeSpec

open _root_.AlgebraicGeometry

variable (s : RelativeSpecSituation.{u})

/-- **The relative spectrum of a quasi-coherent algebra whose sections are finite over the base
is finite over the base.**  It is affine over the base, and over an affine open its sections are
those of the algebra followed by an isomorphism. -/
theorem isFinite_toBase_of_finite_app
    (h : ∀ U : s.base.Opens, IsAffineOpen U → (s.algebra.hom.hom.app (.op U)).hom.Finite) :
    IsFinite (gluedSpectrum s).toBase := by
  have : IsAffineHom (gluedSpectrum s).toBase :=
    AffineAlgebraEquivalence.isAffineHom_relativeSpecToBase s.algebra
  have : (RingHom.toMorphismProperty RingHom.Finite).RespectsIso :=
    RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.finite_respectsIso
  refine ⟨fun U hU => ?_⟩
  have _ := isIso_universalAlgebraMap_app s ⟨U, hU⟩
  rw [toBase_app]
  exact MorphismProperty.RespectsIso.postcomp
    (RingHom.toMorphismProperty RingHom.Finite) _ _ (h U hU)

end Stacks.RelativeSpec

namespace AlgebraicGeometry.Space

section Chart

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (A : Stacks.AlgebraicGeometry.Space.AlgebraSheaf.{u, u} B S hS X.obj X.property)
    (hA : A.IsQuasicoherent) (hAfin : A.IsFinite) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)

include hAfin

/-- **The relative spectrum over a chart of a finite quasi-coherent algebra is a finite morphism
of schemes.**  Over an affine open `O` of the chart's scheme its sections are restriction of
regular functions to `O`, an isomorphism, followed by the structure-algebra map of `A` over the
étale chart `O` cuts out, which is finite by hypothesis. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isFinite_chartRelativeSpecToChart :
    _root_.AlgebraicGeometry.IsFinite (Stacks.AlgebraicGeometry.Space.chartRelativeSpecToChart B S hS X A hA V) := by
  have := Stacks.AlgebraicGeometry.Space.isQuasicoherent_chartSchemeAlgebra B S hS X A hA V
  have : (RingHom.toMorphismProperty RingHom.Finite).RespectsIso :=
    RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.finite_respectsIso
  refine Stacks.RelativeSpec.isFinite_toBase_of_finite_app
    (Stacks.AffineAlgebraEquivalence.situation (Stacks.AlgebraicGeometry.Space.chartSchemeAlgebra B S hS X A V))
    fun O hO => ?_
  exact MorphismProperty.RespectsIso.precomp
    (RingHom.toMorphismProperty RingHom.Finite)
    ((Scheme.restrictFunctorΓ (X := Stacks.AlgebraicGeometry.Space.chartScheme V)).inv.app (op O)) _
    (hAfin (Stacks.AlgebraicGeometry.Space.openChart B S hS X.obj V O) hO)

/-- **The relative spectrum over a chart, read in the site, is a finite morphism of algebraic
spaces.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isFinite_yoneda_map_chartRelativeSpecSiteToChart
    (hV : B.Contains (Stacks.AlgebraicGeometry.Space.chartRelativeSpec B S hS X A hA V)) :
    Stacks.AlgebraicGeometry.Space.IsFinite B S hS
      (yoneda.map (Stacks.AlgebraicGeometry.Space.chartRelativeSpecSiteToChart B S hS X A hA V hV)) :=
  (Stacks.AlgebraicGeometry.Space.isFinite_iff_holdsOnAffineBaseChange _).2 <| Stacks.AlgebraicGeometry.Space.HoldsOnAffineBaseChange.of_presheaf
    (fun p hp hZ => Stacks.AlgebraicGeometry.Space.isAffine_of_isFinite p hp hZ)
    ((Stacks.AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      (@_root_.AlgebraicGeometry.IsFinite.{u})
      (Stacks.AlgebraicGeometry.Space.chartRelativeSpecSiteToChart B S hS X A hA V hV)).2
      (Stacks.AlgebraicGeometry.Space.isFinite_chartRelativeSpecToChart B S hS X A hA hAfin V))

end Chart

section Quotient

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (A : Stacks.AlgebraicGeometry.Space.AlgebraSheaf.{u, u} B S hS X.obj X.property)
    (hA : A.IsQuasicoherent) (hAfin : A.IsFinite)
    {V' V₂ : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (pr₁ pr₂ : V' ⟶ V₂)
    (hsq : IsPullback (yoneda.map ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).map pr₁))
      (yoneda.map ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).map pr₂)) V₂.obj.hom V₂.obj.hom)
    (hsurj : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS))
      V₂.obj.hom)
    (hV' : B.Contains (Stacks.AlgebraicGeometry.Space.chartRelativeSpec B S hS X A hA V'))
    (hV₂ : B.Contains (Stacks.AlgebraicGeometry.Space.chartRelativeSpec B S hS X A hA V₂))
    (hV'' : B.Contains (Stacks.AlgebraicGeometry.Space.chartRelativeSpec B S hS X A hA (Limits.pullback pr₁ pr₂)))

include hAfin hsq hsurj hV'' in
/-- **The structure morphism `ν : \underline{Spec}_X(A) ⟶ X` of the relative spectrum of a
finite quasi-coherent algebra is a finite morphism of algebraic spaces.**  Its base change along
the surjective étale chart `V₂` is the structure morphism of the relative spectrum over the
chart (`AlgebraicGeometry.Space.isPullback_chartRelativeSpecQuotientHom`), which is finite, and
finiteness is étale local on the target (Stacks 03ZQ). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isFinite_chartRelativeSpecQuotientHom :
    Stacks.AlgebraicGeometry.Space.IsFinite B S hS
      (Stacks.AlgebraicGeometry.Space.chartRelativeSpecQuotientHom B S hS X A hA pr₁ pr₂ hsq hV' hV₂ hV'').hom := by
  have hsqr := Stacks.AlgebraicGeometry.Space.isPullback_chartRelativeSpecQuotientHom B S hS X A hA pr₁ pr₂ hsq hsurj
    hV' hV₂ hV''
  have : IsIso (𝟙 (yoneda.obj ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).obj V₂))) := inferInstance
  have hiso : IsPullback hsqr.isoPullback.inv
      (pullback.snd (Stacks.AlgebraicGeometry.Space.chartRelativeSpecQuotientHom B S hS X A hA pr₁ pr₂ hsq hV' hV₂ hV'').hom
        V₂.obj.hom)
      (yoneda.map (Stacks.AlgebraicGeometry.Space.chartRelativeSpecSiteToChart B S hS X A hA V₂ hV₂))
      (𝟙 (yoneda.obj ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).obj V₂))) :=
    IsPullback.of_horiz_isIso ⟨hsqr.isoPullback_inv_snd.trans (Category.comp_id _).symm⟩
  exact Stacks.AlgebraicGeometry.Space.isFinite_of_surjectiveEtaleChart B S hS
    (Stacks.AlgebraicGeometry.Space.chartRelativeSpecQuotient B S hS X A hA pr₁ pr₂ hsq hV' hV₂ hV'').property X.property _
    (Stacks.AlgebraicGeometry.Space.isSurjective_of_presheafSurjective B S hS V₂.obj.hom hsurj)
    (Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B S hS V₂.property)
    (Stacks.AlgebraicGeometry.Space.isFinite_of_isPullback B S hS hiso
      (Stacks.AlgebraicGeometry.Space.isFinite_yoneda_map_chartRelativeSpecSiteToChart B S hS X A hA hAfin V₂ hV₂))

end Quotient

section Proper

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- **The sections of `f_* 𝒪_X` over an affine étale chart of a locally Noetherian `Y` form a
finite module, for `f` proper.**  They embed `Γ(V, 𝒪_V)`-linearly into the global functions of
the algebraic space `X ×_Y V` (`AlgebraicGeometry.Space.directImageSectionsToGlobalFunctions`),
which is proper over the Noetherian affine scheme `V`, so that its global functions form a
Noetherian `Γ(V, 𝒪_V)`-module (`AlgebraicGeometry.Space.isNoetherian_globalFunctions_of_isProper`,
the degree-zero case of Stacks 08AR for the structure sheaf). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.finite_pushforwardAlgebra_algebraMap_of_isProper (hf : Stacks.AlgebraicGeometry.Space.IsProper B S hS f.hom)
    (hY : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B S hS Y.obj (fun T : Scheme.{u} => IsLocallyNoetherian T))
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)
    (hV : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V)) :
    RingHom.Finite ((Stacks.AlgebraicGeometry.Space.pushforwardAlgebra B S hS (Over.mk f)).algebraMap (op V)) := by
  let T : Stacks.AlgebraicGeometry.BigFppfOver B S hS := (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).obj V
  have : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T) := hV
  have : IsLocallyNoetherian ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T) :=
    Stacks.AlgebraicGeometry.Space.isLocallyNoetherian_chartScheme B S hS Y hY V
  have : IsNoetherianRing Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  let W := Stacks.AlgebraicGeometry.Space.chartBaseChangeSpace B S hS f V
  let g : W ⟶ Stacks.AlgebraicGeometry.schemeSpace T := Stacks.AlgebraicGeometry.Space.chartBaseChangeProjection B S hS f V
  have hg : Stacks.AlgebraicGeometry.Space.IsProper B S hS g.hom :=
    (Stacks.AlgebraicGeometry.Space.isProper_isStableUnderBaseChange B S hS).of_isPullback
      ((Stacks.AlgebraicGeometry.Space.spacesBaseChange B S hS f).isPullback ((Stacks.AlgebraicGeometry.Space.comparisonFunctor B S hS Y).obj V)).flip hf
  let R₀ := (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS Y.obj Y.property).obj.obj (op V)
  let : Module R₀ (Stacks.AlgebraicGeometry.Space.globalFunctions B S hS W.obj) := Stacks.AlgebraicGeometry.Space.globalFunctionsModuleOfHom B S hS W T g
  have : _root_.IsNoetherian R₀ (Stacks.AlgebraicGeometry.Space.globalFunctions B S hS W.obj) :=
    Stacks.AlgebraicGeometry.Space.isNoetherian_globalFunctions_of_isProper B S hS g hg
  let := ((Stacks.AlgebraicGeometry.Space.pushforwardAlgebra B S hS (Over.mk f)).algebraMap (op V)).toAlgebra
  have hcomm : ∀ r, Stacks.AlgebraicGeometry.Space.directImageSectionsToGlobalFunctions B S hS f V
      ((Stacks.AlgebraicGeometry.Space.pushforwardAlgebra B S hS (Over.mk f)).algebraMap (op V) r) =
      Stacks.AlgebraicGeometry.Space.pullbackToGlobalFunctions B S hS W T g r := fun r =>
    Subtype.ext (funext fun c =>
      Stacks.AlgebraicGeometry.Space.directImageSectionsToGlobalFunctions_algebraMap B S hS f V c.unop r)
  let L : (Stacks.AlgebraicGeometry.Space.pushforwardAlgebra B S hS (Over.mk f)).right.obj.obj (op V) →ₗ[R₀]
      Stacks.AlgebraicGeometry.Space.globalFunctions B S hS W.obj :=
    { toFun := Stacks.AlgebraicGeometry.Space.directImageSectionsToGlobalFunctions B S hS f V
      map_add' := map_add _
      map_smul' := fun r x => by
        change Stacks.AlgebraicGeometry.Space.directImageSectionsToGlobalFunctions B S hS f V
            ((Stacks.AlgebraicGeometry.Space.pushforwardAlgebra B S hS (Over.mk f)).algebraMap (op V) r * x) =
          Stacks.AlgebraicGeometry.Space.pullbackToGlobalFunctions B S hS W T g r *
            Stacks.AlgebraicGeometry.Space.directImageSectionsToGlobalFunctions B S hS f V x
        rw [map_mul, hcomm] }
  have : _root_.IsNoetherian R₀
      ((Stacks.AlgebraicGeometry.Space.pushforwardAlgebra B S hS (Over.mk f)).right.obj.obj (op V)) :=
    isNoetherian_of_injective L (Stacks.AlgebraicGeometry.Space.injective_directImageSectionsToGlobalFunctions B S hS f V)
  exact (inferInstance : Module.Finite R₀
    ((Stacks.AlgebraicGeometry.Space.pushforwardAlgebra B S hS (Over.mk f)).right.obj.obj (op V)))

/-- **The integral closure of `𝒪_Y` in `f_* 𝒪_X` is a finite `𝒪_Y`-algebra**, for `f` proper
and `Y` locally Noetherian: its sections over an affine étale chart are a submodule of those of
`f_* 𝒪_X`, which are finite over the Noetherian ring of the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isFinite_integralClosureSheaf_pushforwardAlgebra_of_isProper (hf : Stacks.AlgebraicGeometry.Space.IsProper B S hS f.hom)
    (hY : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B S hS Y.obj (fun T : Scheme.{u} => IsLocallyNoetherian T)) :
    (Stacks.AlgebraicGeometry.Space.AlgebraSheaf.integralClosureSheaf (Stacks.AlgebraicGeometry.Space.pushforwardAlgebra B S hS (Over.mk f))).IsFinite := by
  intro V hV
  have : IsLocallyNoetherian (unop ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj ⋙
      Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op.obj (op V))) :=
    Stacks.AlgebraicGeometry.Space.isLocallyNoetherian_chartScheme B S hS Y hY V
  have : IsAffine (unop ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj ⋙
      Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op.obj (op V))) := hV
  have : IsNoetherianRing ((Stacks.AlgebraicGeometry.Space.structureSheaf B S hS Y.obj Y.property).obj.obj (op V)) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  let A := Stacks.AlgebraicGeometry.Space.pushforwardAlgebra B S hS (Over.mk f)
  let := (A.algebraMap (op V)).toAlgebra
  let := ((Stacks.AlgebraicGeometry.Space.AlgebraSheaf.integralClosureSheaf A).algebraMap (op V)).toAlgebra
  have : Module.Finite ((Stacks.AlgebraicGeometry.Space.structureSheaf B S hS Y.obj Y.property).obj.obj (op V))
      (A.right.obj.obj (op V)) :=
    Stacks.AlgebraicGeometry.Space.finite_pushforwardAlgebra_algebraMap_of_isProper B S hS f hf hY V hV
  have : _root_.IsNoetherian ((Stacks.AlgebraicGeometry.Space.structureSheaf B S hS Y.obj Y.property).obj.obj (op V))
      (A.right.obj.obj (op V)) := isNoetherian_of_isNoetherianRing_of_finite _ _
  let L : (Stacks.AlgebraicGeometry.Space.AlgebraSheaf.integralClosureSheaf A).right.obj.obj (op V) →ₗ[
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS Y.obj Y.property).obj.obj (op V)] A.right.obj.obj (op V) :=
    { toFun := ((Stacks.AlgebraicGeometry.Space.AlgebraSheaf.integralClosureInclusion A).right.hom.app (op V)).hom
      map_add' := map_add _
      map_smul' := fun _ _ => rfl }
  have : _root_.IsNoetherian ((Stacks.AlgebraicGeometry.Space.structureSheaf B S hS Y.obj Y.property).obj.obj (op V))
      ((Stacks.AlgebraicGeometry.Space.AlgebraSheaf.integralClosureSheaf A).right.obj.obj (op V)) :=
    isNoetherian_of_injective L (Stacks.AlgebraicGeometry.Space.AlgebraSheaf.integralClosureInclusion_app_injective A (op V))
  exact (inferInstance : Module.Finite ((Stacks.AlgebraicGeometry.Space.structureSheaf B S hS Y.obj Y.property).obj.obj (op V))
    ((Stacks.AlgebraicGeometry.Space.AlgebraSheaf.integralClosureSheaf A).right.obj.obj (op V)))

/-- **Stacks 0A1B, clause (2): `π : Y' ⟶ Y` is finite.**  For a proper morphism `f : X ⟶ Y` of
algebraic spaces with `Y` locally Noetherian, the normalization `ν : Y' ⟶ Y` of `Y` in `X`
(Stacks 0822) is a finite morphism: it is the relative spectrum of the integral closure `𝒪'` of
`𝒪_Y` in `f_* 𝒪_X`, which is a finite `𝒪_Y`-algebra. -/
@[stacks 0A1B "part (2): for f proper with Y locally Noetherian, the morphism pi : Y' -> Y \
from the normalization of Y in X (Stacks 0822), through which f factors as X -> Y' -> Y, is \
finite"]
theorem _root_.Stacks.AlgebraicGeometry.Space.isFinite_normalizationInQcqsHom_of_isProper (hf : Stacks.AlgebraicGeometry.Space.IsProper B S hS f.hom)
    (hY : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B S hS Y.obj (fun T : Scheme.{u} => IsLocallyNoetherian T)) :
    Stacks.AlgebraicGeometry.Space.IsFinite B S hS (Stacks.AlgebraicGeometry.Space.normalizationInQcqsHom B S hS f hf.2.1.2
      (Stacks.AlgebraicGeometry.Space.isQuasiSeparated_of_isSeparated B S hS hf.1)).hom :=
  Stacks.AlgebraicGeometry.Space.isFinite_chartRelativeSpecQuotientHom B S hS Y _ _
    (Stacks.AlgebraicGeometry.Space.isFinite_integralClosureSheaf_pushforwardAlgebra_of_isProper B S hS f hf hY) _ _
    (Stacks.AlgebraicGeometry.Space.isPullback_chosenAtlasPair B S hS Y) (Stacks.AlgebraicGeometry.Space.surjective_chosenAtlasPairTarget B S hS Y) _ _ _

end Proper

end AlgebraicGeometry.Space

end
