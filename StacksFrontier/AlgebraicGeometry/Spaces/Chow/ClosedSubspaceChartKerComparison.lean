module

public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant42.FlatPullbackComponent
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ClosedSubspaceChartBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ClosedSubspaceChartMultiplicity
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartZeroSchemeComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierDivisorSum
public import StacksFrontier.AlgebraicGeometry.Spaces.ZeroSchemeChartStalk

/-!
# The chart base change of a closed subspace is the subscheme its chart ideal sheaf cuts out

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site, let `Z ⊆ X` be a
closed subspace and let `V` be an étale scheme chart of `X`.  Two closed subschemes of the chart
scheme have been built out of `Z`:

* the chart base change `V ×_X Z`, which is an étale scheme chart of `Z` and whose projection
  `AlgebraicGeometry.Space.closedSubspaceBaseChangeChartProj` to `V` is a closed immersion of
  schemes;
* the closed subscheme cut out by the quasi-coherent ideal sheaf
  `AlgebraicGeometry.Space.chartKer` of the chart, the kernel of that same base change.

**They are the same closed subscheme of the chart.**  The projection of the chart base change is
*literally* the morphism of schemes whose kernel `chartKer` is
(`AlgebraicGeometry.Space.ker_closedSubspaceBaseChangeChartProj`), so the only difference between
the two is the passage from a closed immersion to the closed subscheme its kernel cuts out, and
that passage is an isomorphism over the chart.  Consequently the multiplicity of Stacks 02QU of a
component is the same whichever of the two presentations it is read on.

The use is a coefficient comparison at a prime divisor.  The multiplicity `m_{W, Z}` of the
algebraic-space theory is read on the chart base change, by
`AlgebraicGeometry.Space.closedSubspaceMultiplicity_eq_componentMultiplicity`; the order of
vanishing of a local equation is read on the closed subscheme of an ideal sheaf, by
`Stacks.Chow.ord_eq_componentMultiplicity`, whose local-equation hypothesis the chart ideal sheaf
of a zero scheme satisfies by
`AlgebraicGeometry.Space.stalk_chartKer_zeroScheme_eq_span_germ`.

## Main definitions

* `AlgebraicGeometry.Space.closedSubspaceBaseChangeChartIsoChartKer`: the isomorphism, over the
  chart, of the chart base change `V ×_X Z` with the closed subscheme cut out by the chart ideal
  sheaf of `Z`.

## Main results

* `AlgebraicGeometry.Space.ker_closedSubspaceBaseChangeChartProj`: the kernel of the projection
  of the chart base change is the chart ideal sheaf.
* `AlgebraicGeometry.Space.componentMultiplicity_closedSubspaceBaseChangeChartProj_eq_chartKer`:
  **the two presentations have the same multiplicities**, at corresponding generic points.
* `AlgebraicGeometry.Space.closedSubspaceMultiplicity_eq_componentMultiplicity_chartKer`: the
  multiplicity `m_{W, Z}` of Stacks 0EE9 read on the closed subscheme of the chart ideal sheaf.
* `AlgebraicGeometry.Space.ord_eq_componentMultiplicity_closedSubspaceBaseChangeChartProj`: the
  order of vanishing of a local equation for `Z` at a codimension-one point of the chart is the
  multiplicity of that component of the chart base change.
* `AlgebraicGeometry.Space.ord_eq_closedSubspaceMultiplicity_zeroScheme`: for the zero scheme of
  a global section of an invertible module the two previous statements compose, with the local
  equation supplied by Stacks 0846.

## Implementation notes

`AlgebraicGeometry.Space.ker_closedSubspaceBaseChangeChartProj` holds by `rfl`.  Both sides are
built from the second projection of the representability datum of the inclusion of the closed
subspace: `AlgebraicGeometry.Space.chartKer` from the datum carried by the second component of
`AlgebraicGeometry.Space.ClosedSubspaces`, and the chart base change from the one carried by
`AlgebraicGeometry.Space.isClosedImmersion_closedSubspaceHom`.  Those are two proofs of one
proposition, hence definitionally equal, so the two morphisms of schemes are the same morphism.
The mathematical content of the comparison is therefore only the universal property of a closed
immersion with a prescribed kernel, `AlgebraicGeometry.IsClosedImmersion.lift` together with
`AlgebraicGeometry.IsClosedImmersion.isIso_lift`.

The generic points of the two presentations are matched by `Stacks.Chow.genericPointsIso`, and
the multiplicity is carried across by `Stacks.Chow.componentMultiplicity_eq_of_iso`.

`AlgebraicGeometry.Space.ord_eq_componentMultiplicity_closedSubspaceBaseChangeChartProj` and
`AlgebraicGeometry.Space.ord_eq_closedSubspaceMultiplicity_zeroScheme` carry
`[AlgebraicGeometry.IsIntegral (chartScheme V)]` as an instance hypothesis, as
`Stacks.Chow.ord_eq_componentMultiplicity` does for its ambient scheme.  **It is a hypothesis,
not a consequence**: an étale chart of an integral algebraic space need not be integral, an étale
chart being free to be disconnected.  The development carries it the same way at
`AlgebraicGeometry.Space.PrimeDivisor.lift_chartMeromorphicFunctionFieldEquiv_eq` and
`AlgebraicGeometry.Space.chartMeromorphicToEtaleFractionRing`.

The point of the chart at which the order of vanishing is taken is presented as a variable `v`
together with the identity `hv` exhibiting it as the image of the generic point `ξ`, rather than
as the image itself: the local equation, its open neighbourhood and the codimension condition are
all conditions at that one point, and presenting it as a variable keeps them from having to be
transported one by one across the isomorphism of the two presentations.

## References

* [Stacks Project, Tag 02MD](https://stacks.math.columbia.edu/tag/02MD)
* [Stacks Project, Tag 02QU](https://stacks.math.columbia.edu/tag/02QU)
* [Stacks Project, Tag 0846](https://stacks.math.columbia.edu/tag/0846)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 0EE9](https://stacks.math.columbia.edu/tag/0EE9)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace Stacks.Chow

/-- **The multiplicity of a component of a closed subscheme depends only on the morphism.**  Two
closed immersions that are equal as morphisms have the same multiplicities, whichever instances
witness that they are closed immersions. -/
theorem componentMultiplicity_congr {X Z : AlgebraicGeometry.Scheme.{u}} {i j : Z ⟶ X}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion j] (h : i = j)
    (ξ : genericPoints Z) :
    componentMultiplicity i ξ = componentMultiplicity j ξ := by
  subst h; rfl

end Stacks.Chow

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The two closed subschemes of the chart -/

/-- **The projection of the chart base change of a closed subspace is the base changed closed
immersion of `AlgebraicGeometry.Space.chartBaseChangeHom`.**  Both are the image under
`AlgebraicGeometry.BigFppfOver.toScheme` of the second projection of the representability datum
of the inclusion of the closed subspace. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartProj_eq_chartBaseChangeHom (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V =
      Stacks.AlgebraicGeometry.Space.chartBaseChangeHom B S hS X Z V :=
  rfl

/-- **The kernel of the projection of the chart base change is the chart ideal sheaf of the
closed subspace.**  This is the identification of the two closed subschemes of the chart, read on
ideal sheaves. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ker_closedSubspaceBaseChangeChartProj (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V).ker =
      Stacks.AlgebraicGeometry.Space.chartKer B S hS X Z V.obj.hom :=
  rfl

/-- The closed subscheme cut out by the chart ideal sheaf has that ideal sheaf as the kernel of
its inclusion, which is the kernel of the projection of the chart base change. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ker_subschemeι_chartKer_eq (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    (Stacks.AlgebraicGeometry.Space.chartKer B S hS X Z V.obj.hom).subschemeι.ker =
      (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V).ker :=
  (Scheme.IdealSheafData.ker_subschemeι _).trans
    (Stacks.AlgebraicGeometry.Space.ker_closedSubspaceBaseChangeChartProj B S hS X Z V).symm

/-- **The chart base change `V ×_X Z` of a closed subspace is the closed subscheme cut out by its
chart ideal sheaf**, as a closed subscheme of the chart: the two closed immersions into the chart
scheme have the same kernel, so a closed immersion with a prescribed kernel identifies their
sources. -/
def _root_.Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartIsoChartKer (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    Stacks.AlgebraicGeometry.Space.chartScheme (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChart B S hS X.property Z.val Z.property V) ≅
      (Stacks.AlgebraicGeometry.Space.chartKer B S hS X Z V.obj.hom).subscheme :=
  haveI := Stacks.AlgebraicGeometry.Space.isClosedImmersion_closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V
  haveI := IsClosedImmersion.isIso_lift (Stacks.AlgebraicGeometry.Space.chartKer B S hS X Z V.obj.hom).subschemeι
    (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V)
    (Stacks.AlgebraicGeometry.Space.ker_subschemeι_chartKer_eq B S hS X Z V)
  asIso (IsClosedImmersion.lift (Stacks.AlgebraicGeometry.Space.chartKer B S hS X Z V.obj.hom).subschemeι
    (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V)
    (Stacks.AlgebraicGeometry.Space.ker_subschemeι_chartKer_eq B S hS X Z V).le)

/-- The identification of the chart base change with the closed subscheme of the chart ideal
sheaf is an identification *over the chart*. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartIsoChartKer_hom_subschemeι (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartIsoChartKer B S hS X Z V).hom ≫
        (Stacks.AlgebraicGeometry.Space.chartKer B S hS X Z V.obj.hom).subschemeι =
      Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V :=
  have := Stacks.AlgebraicGeometry.Space.isClosedImmersion_closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V
  IsClosedImmersion.lift_fac _ _ _

/-- The identification of the two closed subschemes of the chart carries a generic point of the
chart base change to a point with the same image in the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.subschemeι_genericPointsIso_closedSubspaceBaseChangeChartIsoChartKer
    (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (ξ : genericPoints
        (Stacks.AlgebraicGeometry.Space.chartScheme (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChart B S hS X.property Z.val Z.property V))) :
    (Stacks.AlgebraicGeometry.Space.chartKer B S hS X Z V.obj.hom).subschemeι
        (Stacks.Chow.genericPointsIso
          (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartIsoChartKer B S hS X Z V) ξ).val =
      Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V ξ.val := by
  conv_rhs =>
    rw [← Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartIsoChartKer_hom_subschemeι B S hS X Z V]
  rfl

/-! ### The multiplicities of the two closed subschemes -/

/-- **The multiplicity of Stacks 02QU is the same on the two presentations of the closed
subscheme of the chart.**  The multiplicity of a component of the chart base change `V ×_X Z`,
read through its projection to the chart, is the multiplicity of the corresponding component of
the closed subscheme cut out by the chart ideal sheaf of `Z`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.componentMultiplicity_closedSubspaceBaseChangeChartProj_eq_chartKer
    (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (ξ : genericPoints
        (Stacks.AlgebraicGeometry.Space.chartScheme (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChart B S hS X.property Z.val Z.property V))) :
    haveI :=
      Stacks.AlgebraicGeometry.Space.isClosedImmersion_closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V
    Stacks.Chow.componentMultiplicity
        (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V) ξ =
      Stacks.Chow.componentMultiplicity (Stacks.AlgebraicGeometry.Space.chartKer B S hS X Z V.obj.hom).subschemeι
        (Stacks.Chow.genericPointsIso
          (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartIsoChartKer B S hS X Z V) ξ) := by
  have := Stacks.AlgebraicGeometry.Space.isClosedImmersion_closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V
  rw [← Stacks.Chow.componentMultiplicity_eq_of_iso (Stacks.AlgebraicGeometry.Space.chartKer B S hS X Z V.obj.hom).subschemeι
    (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartIsoChartKer B S hS X Z V) ξ]
  exact Stacks.Chow.componentMultiplicity_congr
    (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartIsoChartKer_hom_subschemeι B S hS X Z V).symm ξ

/-- **The multiplicity `m_{W, Z}` of Stacks 0EE9 part (1), read on the closed subscheme cut out
by the chart ideal sheaf.**  This is
`AlgebraicGeometry.Space.closedSubspaceMultiplicity_eq_componentMultiplicity` transported to the
presentation of the closed subscheme of the chart that the multiplicity theory of schemes
consumes. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.closedSubspaceMultiplicity_eq_componentMultiplicity_chartKer
    (C : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    (X : Stacks.AlgebraicGeometry.AlgebraicSpaces C.site C.base C.base_mem)
    (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces C.site C.base C.base_mem X.obj)
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale C.site C.base C.base_mem X.obj)
    (W : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace C.site C.base C.base_mem Z.val.toFunctor)
    (ξ : genericPoints (Stacks.AlgebraicGeometry.Space.chartScheme
      (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChart C.site C.base C.base_mem X.property Z.val Z.property V)))
    (hξ : Stacks.AlgebraicGeometry.Space.chartSchemeToPoints C.site C.base C.base_mem Z.val.toFunctor
        (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChart C.site C.base C.base_mem X.property Z.val Z.property
            V) ξ.val =
      W.ambientGenericPoint C.site C.base C.base_mem) :
    Stacks.AlgebraicGeometry.Space.closedSubspaceMultiplicity C Z.val Z.property W =
      Stacks.Chow.componentMultiplicity
        (Stacks.AlgebraicGeometry.Space.chartKer C.site C.base C.base_mem X Z V.obj.hom).subschemeι
        (Stacks.Chow.genericPointsIso
          (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartIsoChartKer C.site C.base C.base_mem X Z V) ξ) :=
  (Stacks.AlgebraicGeometry.Space.closedSubspaceMultiplicity_eq_componentMultiplicity C X.property Z.val Z.property V W ξ hξ).trans
    (Stacks.AlgebraicGeometry.Space.componentMultiplicity_closedSubspaceBaseChangeChartProj_eq_chartKer
      C.site C.base C.base_mem X Z V ξ)

/-! ### The order of vanishing of a local equation on the chart -/

/-- **The order of vanishing of a local equation for a closed subspace at a codimension-one point
of a chart is the multiplicity of that component of the chart base change.**  Let `Z ⊆ X` be a
closed subspace, `V` an étale scheme chart of `X` whose chart scheme is integral and locally
Noetherian, `ξ` a generic point of the chart base change `V ×_X Z` lying over a point `v` of the
chart of codimension one, and `t` a regular function on an open neighbourhood of `v` generating
the stalk at `v` of the chart ideal sheaf of `Z`.  Then the order of vanishing at `v` of the
rational function `t` represents is the multiplicity of Stacks 02QU of that component of
`V ×_X Z ⊆ V`.

This is `Stacks.Chow.ord_eq_componentMultiplicity` read through the identification of the two
closed subschemes of the chart.  Integrality of the chart scheme is a hypothesis: an étale chart
of an integral algebraic space need not be integral. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ord_eq_componentMultiplicity_closedSubspaceBaseChangeChartProj
    (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (Z : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    [AlgebraicGeometry.IsIntegral (Stacks.AlgebraicGeometry.Space.chartScheme V)]
    [AlgebraicGeometry.IsLocallyNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme V)]
    (ξ : genericPoints
        (Stacks.AlgebraicGeometry.Space.chartScheme (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChart B S hS X.property Z.val Z.property V)))
    (v : Stacks.AlgebraicGeometry.Space.chartScheme V)
    (hv : Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V ξ.val = v)
    (hco : Order.coheight v = 1) {O : (Stacks.AlgebraicGeometry.Space.chartScheme V).Opens} [Nonempty O] (hvO : v ∈ O)
    (t : Γ(Stacks.AlgebraicGeometry.Space.chartScheme V, O)) (ht : t ≠ 0)
    (hZt : Stacks.AlgebraicGeometry.IdealSheafData.stalk (Stacks.AlgebraicGeometry.Space.chartKer B S hS X Z V.obj.hom) v =
      Ideal.span {((Stacks.AlgebraicGeometry.Space.chartScheme V).presheaf.germ O v hvO).hom t}) :
    haveI :=
      Stacks.AlgebraicGeometry.Space.isClosedImmersion_closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V
    (Stacks.AlgebraicGeometry.Space.chartScheme V).ord ((Stacks.AlgebraicGeometry.Space.chartScheme V).germToFunctionField O t) v =
      Stacks.Chow.componentMultiplicity
        (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V) ξ := by
  have := Stacks.AlgebraicGeometry.Space.isClosedImmersion_closedSubspaceBaseChangeChartProj B S hS X.property Z.val Z.property V
  have : AlgebraicGeometry.IsIntegral ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V.obj.left) :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (Stacks.AlgebraicGeometry.Space.chartScheme V))
  have : AlgebraicGeometry.IsLocallyNoetherian
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V.obj.left) :=
    inferInstanceAs (AlgebraicGeometry.IsLocallyNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme V))
  have hv' : (Stacks.AlgebraicGeometry.Space.chartKer B S hS X Z V.obj.hom).subschemeι
      (Stacks.Chow.genericPointsIso
        (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartIsoChartKer B S hS X Z V) ξ).val = v :=
    (Stacks.AlgebraicGeometry.Space.subschemeι_genericPointsIso_closedSubspaceBaseChangeChartIsoChartKer
      B S hS X Z V ξ).trans hv
  subst hv'
  rw [Stacks.AlgebraicGeometry.Space.componentMultiplicity_closedSubspaceBaseChangeChartProj_eq_chartKer B S hS X Z V ξ]
  exact Stacks.Chow.ord_eq_componentMultiplicity (Stacks.AlgebraicGeometry.Space.chartKer B S hS X Z V.obj.hom) _ hco hvO t ht
    hZt

/-- **The coefficient comparison on a chart, for the zero scheme of a global section of an
invertible module.**  Let `L` be an invertible `𝒪_X`-module, `s` a global section of `L`, and `V`
an affine étale chart of `X` on which `L` is free of rank one with generator `b` and coordinate
functional `l₀`, whose chart scheme is integral and locally Noetherian.  Let `W ⊆ Z(s)` be an
integral closed subspace and `ξ` a generic point of the chart `V ×_X Z(s)` of `Z(s)` lying over
the generic point of `W` and over a point `v` of the chart of codimension one.  Then the order of
vanishing at `v` of the rational function `l₀(s|_V)` is the multiplicity `m_{W, Z(s)}` of the
algebraic-space theory.

The local equation is Stacks 0846 part (4) read in the local rings of the chart
(`AlgebraicGeometry.Space.stalk_chartKer_zeroScheme_eq_span_germ`); the two readings of the
multiplicity are identified by
`AlgebraicGeometry.Space.ord_eq_componentMultiplicity_closedSubspaceBaseChangeChartProj` and
`AlgebraicGeometry.Space.closedSubspaceMultiplicity_eq_componentMultiplicity`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ord_eq_closedSubspaceMultiplicity_zeroScheme (C : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    (X : Stacks.AlgebraicGeometry.AlgebraicSpaces C.site C.base C.base_mem)
    (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} C.site C.base C.base_mem X.obj X.property)
    (hinv : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      (Stacks.AlgebraicGeometry.Space.structureCommRings C.site C.base C.base_mem X)
      (Stacks.AlgebraicGeometry.Space.structureRingSheaf C.site C.base C.base_mem X).property L)
    (s : L.sections) (V : Stacks.AlgebraicGeometry.Space.SmallEtale C.site C.base C.base_mem X.obj)
    [IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V)] [AlgebraicGeometry.IsIntegral (Stacks.AlgebraicGeometry.Space.chartScheme V)]
    [AlgebraicGeometry.IsLocallyNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme V)]
    (b : ToType (L.val.obj (op V)))
    (l₀ : Module.Dual ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite C.site C.base C.base_mem X.obj X.property).O).obj.obj (op V))
      (L.val.obj (op V)))
    (hb : ∀ x, l₀ x • b = x)
    (W : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace C.site C.base C.base_mem
      (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s).val.toFunctor)
    (ξ : genericPoints
        (Stacks.AlgebraicGeometry.Space.chartScheme (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChart C.site C.base C.base_mem X.property
      (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s).val
      (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s).property V)))
    (hξ : Stacks.AlgebraicGeometry.Space.chartSchemeToPoints C.site C.base C.base_mem
        (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s).val.toFunctor
        (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChart C.site C.base C.base_mem X.property
          (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s).val
          (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s).property V) ξ.val =
      W.ambientGenericPoint C.site C.base C.base_mem)
    (v : Stacks.AlgebraicGeometry.Space.chartScheme V)
    (hv : Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartProj C.site C.base C.base_mem X.property
      (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s).val
      (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s).property V ξ.val = v)
    (hco : Order.coheight v = 1)
    (ht : l₀ (s.eval (op V)) ≠ 0) :
    haveI : Nonempty ((⊤ : (Stacks.AlgebraicGeometry.Space.chartScheme V).Opens) : Type u) := ⟨⟨v, trivial⟩⟩
    (Stacks.AlgebraicGeometry.Space.chartScheme V).ord
        ((Stacks.AlgebraicGeometry.Space.chartScheme V).germToFunctionField ⊤ (l₀ (s.eval (op V)))) v =
      Stacks.AlgebraicGeometry.Space.closedSubspaceMultiplicity C (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s).val
        (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s).property W := by
  have : Nonempty ((⊤ : (Stacks.AlgebraicGeometry.Space.chartScheme V).Opens) : Type u) := ⟨⟨v, trivial⟩⟩
  rw [Stacks.AlgebraicGeometry.Space.ord_eq_componentMultiplicity_closedSubspaceBaseChangeChartProj C.site C.base C.base_mem
      X (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s) V ξ v hv hco (O := ⊤) trivial
      (l₀ (s.eval (op V))) ht
      (hv ▸ Stacks.AlgebraicGeometry.Space.stalk_chartKer_zeroScheme_eq_span_germ C.site C.base C.base_mem X L hinv s V b l₀ hb
        (Stacks.AlgebraicGeometry.Space.closedSubspaceBaseChangeChartProj C.site C.base C.base_mem X.property
          (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s).val
          (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s).property V ξ.val))]
  exact (Stacks.AlgebraicGeometry.Space.closedSubspaceMultiplicity_eq_componentMultiplicity C X.property
    (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s).val
    (Stacks.AlgebraicGeometry.Space.zeroScheme C.site C.base C.base_mem X L s).property V W ξ hξ).symm

end AlgebraicGeometry.Space

end
