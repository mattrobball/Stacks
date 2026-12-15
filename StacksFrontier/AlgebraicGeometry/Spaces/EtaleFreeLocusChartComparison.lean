module

public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Modules.RestrictFree
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartOpenNeighborhood
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartPullbackRestrictionIdentification
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartRestrictionCoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartRestrictionReadingsFunctor
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartSchemeRestrictionQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleFreeLocus
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteLocallyFreeChartScheme
public import StacksFrontier.AlgebraicGeometry.Spaces.GeometricFibreStalkFiniteFree

/-!
# The Zariski-chart reading of clause (4) of Stacks 0CZS is the étale-site locus of Stacks 0CZT

Clause (4) of Stacks 0CZS says that `F` is *finite free in an étale neighbourhood of `x`*.  This
condition has two readings:

* `AlgebraicGeometry.Space.IsFiniteFreeNearGeometricPoint`, the **Zariski-chart** reading, which is
  the source's own: an étale *scheme* chart `U ⟶ X` carrying a lift of the geometric point `x̄`,
  and a Zariski open `W` of `U` containing the point `u` under that lift, on which the chart
  restriction `F|_U` becomes a free sheaf of finite rank;
* `AlgebraicGeometry.Space.etaleFiniteFreeLocus`, the **small-étale-site** reading, in which the
  locus of Stacks 0CZT is defined: an étale morphism `a : V ⟶ X` of algebraic *spaces* whose image
  on points contains `x` and along which the inverse image of `F` is finite free in the sense of
  Stacks 03DE (2) on the small étale site of `V`.

This file passes from the first to the second.  Doing so needs the chart restriction to be
compatible with shrinking a chart along a Zariski open — the restriction of `F|_U` to `W` is the
chart restriction at the chart `W` cuts out of `U` — and then the comparison of the Zariski site of
a chart scheme with the small étale site of the chart space, in its finite-free form.

## Main results

* `nonempty_restrictToChart_chartOpens`: **the chart restriction shrinks along a Zariski open of
  the chart.**  For a quasi-coherent `𝒪_X`-module `M`, an étale scheme chart `U` of `X` and a
  Zariski open `W` of its scheme, the chart restriction of `M` at the étale chart `W` cuts out of
  `U` is the Zariski restriction to `W` of the chart restriction of `M` at `U`.
* `Stacks.SheafOfModules.isFiniteFree_representedSmallEtaleModule_iff`: finite freeness, Stacks
  03DE (2), is invariant under the comparison equivalence of Stacks 03DX (2) at a representable
  algebraic space.
* `isFiniteFree_chartSmallEtaleRestriction_of_isFiniteFree_chartSchemeModule`: if the Zariski
  chart module of Stacks 03DX (2) is finite free, so is the inverse image of the module to the
  chart space.
* `isFiniteFree_chartSchemeModule_of_isFiniteFree_chartSmallEtaleRestriction`: the converse of
  the previous statement.
* `isFiniteFree_restrictToChart_chartOpens`: a trivialization of the chart restriction on a
  Zariski open of the chart makes the chart restriction at the chart that open cuts out finite
  free.
* `mem_etaleFiniteFreeLocus_of_isFiniteFreeNearGeometricPoint`: **clause (4) of Stacks 0CZS in
  the small-étale-site reading** — the Zariski-chart reading at a geometric point `x̄` puts the
  image point of `x̄` in the finite-free étale locus of Stacks 0CZT.
* `mem_etaleFiniteFreeLocus_of_flat_geometricFibreModuleStalk`: **Stacks 0CZS, (1) implies (4)
  in the small-étale-site reading** — under the source's own hypotheses, flatness of the
  geometric fibre stalk puts the point in that locus.

## References

* [Stacks Project, Tag 0CZS](https://stacks.math.columbia.edu/tag/0CZS)
* [Stacks Project, Tag 0CZT](https://stacks.math.columbia.edu/tag/0CZT)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 05VG](https://stacks.math.columbia.edu/tag/05VG)
* [Stacks Project, Tag 0B8J](https://stacks.math.columbia.edu/tag/0B8J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace Stacks.SheafOfModules

/-- **Finite freeness, Stacks 03DE (2), is invariant under the comparison equivalence of
Stacks 03DX (2) at a representable algebraic space.** -/
theorem isFiniteFree_representedSmallEtaleModule_iff
    (B : AlgebraicGeometry.BigFppfSite.{u}) (S : AlgebraicGeometry.Scheme.{u})
    (hS : B.Contains S) (U : AlgebraicGeometry.BigFppfOver B S hS)
    (M : _root_.SheafOfModules.{u}
      (AlgebraicGeometry.Space.representedSchemeStructureSheaf B S hS U)) :
    IsFiniteFree
        (AlgebraicGeometry.Space.representedStructureRingSheaf B S hS U)
        (AlgebraicGeometry.Space.representedSmallEtaleModule B S hS U M) ↔
      IsFiniteFree
        (AlgebraicGeometry.Space.representedSchemeStructureSheaf B S hS U) M :=
  isFiniteFree_reindex_iff
    (AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U)
    (AlgebraicGeometry.Space.representedSchemeStructureSheaf B S hS U) M

end Stacks.SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Shrinking a chart along a Zariski open -/

/-- **The chart restriction of a module shrinks along a Zariski open of the chart.**  Let `M` be a
quasi-coherent `𝒪_X`-module, let `U` be an étale scheme chart of `X` and let `W` be a Zariski open
of its scheme.  Then the chart restriction of `M` at the étale chart `W` cuts out of `U` is the
Zariski restriction to `W` of the chart restriction of `M` at `U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.nonempty_restrictToChart_chartOpens (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M))
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) (W : (Stacks.AlgebraicGeometry.Space.chartScheme U).Opens) :
    Nonempty ((show (W : Scheme.{u}).Modules from
        Stacks.AlgebraicGeometry.Space.restrictToChart B S hS X.property M ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS U).obj W)) ≅
      Scheme.Modules.restrict
        (show (Stacks.AlgebraicGeometry.Space.chartScheme U).Modules from Stacks.AlgebraicGeometry.Space.restrictToChart B S hS X.property M U) W.ι) := by
  obtain ⟨e⟩ := Stacks.AlgebraicGeometry.Space.nonempty_pullback_restrictToChartScheme B S hS X M hM
    (show (Stacks.AlgebraicGeometry.Space.chartOpens B S hS U).obj W ⟶ U from
      ObjectProperty.homMk (CostructuredArrow.homMk (Stacks.AlgebraicGeometry.Space.chartOpenOverι B S hS U W) rfl))
  rw [show Stacks.AlgebraicGeometry.Space.chartSchemeMap
      (show (Stacks.AlgebraicGeometry.Space.chartOpens B S hS U).obj W ⟶ U from
        ObjectProperty.homMk (CostructuredArrow.homMk (Stacks.AlgebraicGeometry.Space.chartOpenOverι B S hS U W) rfl)) = W.ι from
    rfl] at e
  exact ⟨Stacks.AlgebraicGeometry.Space.restrictToChartIsoRestrictToChartScheme B S hS X.property M _ ≪≫ e.symm ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app
        (Stacks.AlgebraicGeometry.Space.restrictToChartScheme B S hS X.obj X.property M U)).symm ≪≫
    (Scheme.Modules.restrictFunctor W.ι).mapIso
      (Stacks.AlgebraicGeometry.Space.restrictToChartIsoRestrictToChartScheme B S hS X.property M U).symm⟩

/-! ### Finite freeness across the two site comparisons -/

/-- Finite freeness is invariant under isomorphism, as an equivalence. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.isFiniteFree_iff_of_iso {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M N : _root_.SheafOfModules.{u} R} (e : M ≅ N) :
    Stacks.SheafOfModules.IsFiniteFree R M ↔ Stacks.SheafOfModules.IsFiniteFree R N :=
  ⟨Stacks.SheafOfModules.isFiniteFree_of_iso e,
    Stacks.SheafOfModules.isFiniteFree_of_iso e.symm⟩

/-- Finite freeness of the Zariski chart module and of the 04M0 reading of the restriction to the
chart are equivalent. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.isFiniteFree_chartSmallEtaleRestriction_iff
    (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (M : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
    (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M)) (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    Stacks.SheafOfModules.IsFiniteFree (Stacks.AlgebraicGeometry.Space.chartStructureRingSheaf B S hS X A)
        (Stacks.AlgebraicGeometry.Space.chartSmallEtaleRestriction B S hS X M A) ↔
      Stacks.SheafOfModules.IsFiniteFree (Stacks.AlgebraicGeometry.Space.chartScheme A).ringCatSheaf
        (Stacks.AlgebraicGeometry.Space.chartSchemeModule B S hS X M hM A) := by
  have : (Stacks.AlgebraicGeometry.Space.chartSchemeModule B S hS X M hM A).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.Space.isQuasicoherent_chartSchemeModule B S hS X M hM A
  refine (Stacks.AlgebraicGeometry.Space.isFiniteFree_iff_of_iso
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleChartSchemeEtaleModuleIso B S hS X M hM A)).symm.trans ?_
  refine (Stacks.SheafOfModules.isFiniteFree_representedSmallEtaleModule_iff B S hS _ _).trans ?_
  refine (Stacks.AlgebraicGeometry.Space.isFiniteFree_iff_of_iso
    (Stacks.AlgebraicGeometry.Space.associatedModuleChartSchemeModuleIso B S hS X M hM A)).symm.trans ?_
  exact Stacks.AlgebraicGeometry.SmallEtale.isFiniteFree_associatedModule_iff
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) (Stacks.AlgebraicGeometry.Space.chartScheme A)
    ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).obj A).left.property (Stacks.AlgebraicGeometry.Space.chartSchemeModule B S hS X M hM A)

/-- **If the Zariski chart module of Stacks 03DX (2) is finite free, so is the 04M0 reading of the
restriction of the module to the chart.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isFiniteFree_chartSmallEtaleRestriction_of_isFiniteFree_chartSchemeModule
    (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (M : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
    (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M)) (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (h : Stacks.SheafOfModules.IsFiniteFree (Stacks.AlgebraicGeometry.Space.chartScheme A).ringCatSheaf
      (Stacks.AlgebraicGeometry.Space.chartSchemeModule B S hS X M hM A)) :
    Stacks.SheafOfModules.IsFiniteFree (Stacks.AlgebraicGeometry.Space.chartStructureRingSheaf B S hS X A)
      (Stacks.AlgebraicGeometry.Space.chartSmallEtaleRestriction B S hS X M A) :=
  (Stacks.AlgebraicGeometry.Space.isFiniteFree_chartSmallEtaleRestriction_iff B S hS X M hM A).2 h

/-- **The converse: if the 04M0 reading of the restriction of the module to the chart is finite
free, so is the Zariski chart module of Stacks 03DX (2).** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isFiniteFree_chartSchemeModule_of_isFiniteFree_chartSmallEtaleRestriction
    (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (M : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
    (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M)) (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (h : Stacks.SheafOfModules.IsFiniteFree (Stacks.AlgebraicGeometry.Space.chartStructureRingSheaf B S hS X A)
      (Stacks.AlgebraicGeometry.Space.chartSmallEtaleRestriction B S hS X M A)) :
    Stacks.SheafOfModules.IsFiniteFree (Stacks.AlgebraicGeometry.Space.chartScheme A).ringCatSheaf
      (Stacks.AlgebraicGeometry.Space.chartSchemeModule B S hS X M hM A) :=
  (Stacks.AlgebraicGeometry.Space.isFiniteFree_chartSmallEtaleRestriction_iff B S hS X M hM A).1 h

/-- **A trivialization of the chart restriction on a Zariski open of the chart makes the chart
restriction at the chart that open cuts out finite free.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isFiniteFree_restrictToChart_chartOpens (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M))
    (U : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) (W : (Stacks.AlgebraicGeometry.Space.chartScheme U).Opens) (r : ℕ)
    (e : (Stacks.AlgebraicGeometry.Space.restrictToChart B S hS X.property M U).over W ≅
      SheafOfModules.free (ULift.{u} (Fin r))) :
    Stacks.SheafOfModules.IsFiniteFree (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS U).obj W)).ringCatSheaf
      (Stacks.AlgebraicGeometry.Space.restrictToChart B S hS X.property M ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS U).obj W)) := by
  obtain ⟨c⟩ := Stacks.AlgebraicGeometry.Space.nonempty_restrictToChart_chartOpens B S hS X M hM U W
  have e2 : Scheme.Modules.restrict
        (show (Stacks.AlgebraicGeometry.Space.chartScheme U).Modules from Stacks.AlgebraicGeometry.Space.restrictToChart B S hS X.property M U) W.ι ≅
      SheafOfModules.free (R := (W : Scheme.{u}).ringCatSheaf) (ULift.{u} (Fin r)) :=
    ((Scheme.Modules.overFunctorEquiv W).app (Stacks.AlgebraicGeometry.Space.restrictToChart B S hS X.property M U)).symm ≪≫
      (Scheme.Modules.overEquiv W).functor.mapIso e ≪≫
      Stacks.AlgebraicGeometry.Scheme.Modules.overEquivFunctorObjFree W (ULift.{u} (Fin r))
  exact Stacks.SheafOfModules.isFiniteFree_of_iso (c ≪≫ e2).symm
    (Stacks.SheafOfModules.isFiniteFree_freeULift _ r)

/-! ### Clause (4) of Stacks 0CZS in the small-étale-site reading -/

/-- **Clause (4) of Stacks 0CZS in the small-étale-site reading of Stacks 0CZT.**  If a
quasi-coherent `𝒪_X`-module `M` is finite free in an étale neighbourhood of a geometric point `x̄`
of `X` in the Zariski-chart sense of `AlgebraicGeometry.Space.IsFiniteFreeNearGeometricPoint` —
the source's own reading — then the image point of `x̄` lies in the finite-free étale locus
`AlgebraicGeometry.Space.etaleFiniteFreeLocus`, the locus of Stacks 0CZT. -/
@[stacks 0CZS "clause (4) in the SMALL-ETALE-SITE reading: the source's Zariski-chart reading of \
clause (4) at a geometric point xbar implies that the image point of xbar lies in the locus of \
points of |X| admitting an etale morphism of algebraic spaces a : V -> X through them along which \
the inverse image of F is finite free in the sense of 03DE(2), which is the locus of Stacks 0CZT"]
theorem _root_.Stacks.AlgebraicGeometry.Space.mem_etaleFiniteFreeLocus_of_isFiniteFreeNearGeometricPoint
    {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M)) (xbar : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj)
    (h : Stacks.AlgebraicGeometry.Space.IsFiniteFreeNearGeometricPoint B S hS xbar M) :
    xbar.image ∈ Stacks.AlgebraicGeometry.Space.etaleFiniteFreeLocus B S hS M := by
  obtain ⟨N, r, W, hW, ⟨e⟩⟩ := h
  refine ⟨Stacks.AlgebraicGeometry.Space.chartSpace B S hS X ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS N.chart).obj W),
    Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS N.chart).obj W),
    Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS N.chart).obj W), ?_, ?_⟩
  · exact ⟨(Stacks.AlgebraicGeometry.Space.chartFieldValuedPoint (Stacks.AlgebraicGeometry.Space.chartOpenNeighborhood B S hS N W hW)).class B S hS _,
      Stacks.AlgebraicGeometry.Space.chartFieldValuedPoint_pointsMap (Stacks.AlgebraicGeometry.Space.chartOpenNeighborhood B S hS N W hW)⟩
  · have h2 : Stacks.SheafOfModules.IsFiniteFree
        (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS N.chart).obj W)).ringCatSheaf
        (Stacks.AlgebraicGeometry.Space.chartSchemeModule B S hS X M hM ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS N.chart).obj W)) :=
      Stacks.SheafOfModules.isFiniteFree_of_iso
        (Stacks.AlgebraicGeometry.Space.restrictToChartIsoChartSchemeModule B S hS X M hM
          ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS N.chart).obj W))
        (Stacks.AlgebraicGeometry.Space.isFiniteFree_restrictToChart_chartOpens B S hS X M hM N.chart W r e)
    have ei : Stacks.AlgebraicGeometry.Space.chartSmallEtaleRestriction B S hS X M ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS N.chart).obj W) ≅
        (Stacks.AlgebraicGeometry.Space.modulePullback B S hS
          (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS N.chart).obj W))).obj M :=
      ((Stacks.AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback B S hS
            (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS N.chart).obj W))
            (Stacks.AlgebraicGeometry.Space.isEtale_chartToSpace B S hS X ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS N.chart).obj W))).app M ≪≫
          Stacks.AlgebraicGeometry.Space.etaleModulePullbackChartToSpaceIso B S hS X M
            ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS N.chart).obj W)).symm
    exact Stacks.SheafOfModules.isFiniteFree_of_iso ei
      (Stacks.AlgebraicGeometry.Space.isFiniteFree_chartSmallEtaleRestriction_of_isFiniteFree_chartSchemeModule B S hS X M hM
        ((Stacks.AlgebraicGeometry.Space.chartOpens B S hS N.chart).obj W) h2)

/-- **Clause (1) implies clause (4), in the small-étale-site reading of Stacks 0CZT.**  Let
`f : X ⟶ Y` be locally of finite presentation, let `M` be a quasi-coherent `𝒪_X`-module of finite
presentation on charts and let `x̄` be a geometric point of `X`.  If `M` is flat at `x` over `Y`
and the geometric fibre stalk `(M_{ȳ})_{x̄}` is a flat `𝒪_{X_{ȳ}, x̄}`-module, then the image point
of `x̄` lies in the finite-free étale locus of Stacks 0CZT.  The fibre stalk and its base ring are
in the quotient form `M_{x̄} / 𝔪_{ȳ} M_{x̄}` over `𝒪_{X, x̄} / 𝔪_{ȳ} 𝒪_{X, x̄}`. -/
@[stacks 0CZS "(1) implies (4) with clause (4) in the SMALL-ETALE-SITE reading, i.e. membership in \
the locus of Stacks 0CZT; the fibre stalk and its base ring are in the QUOTIENT FORM \
M_xbar / m_ybar M_xbar over O_{X, xbar} / m_ybar O_{X, xbar}, whose identification with the stalk \
on the geometric fibre X_ybar is condition (2) of Stacks 05WY and is not available"]
theorem _root_.Stacks.AlgebraicGeometry.Space.mem_etaleFiniteFreeLocus_of_flat_geometricFibreModuleStalk
    {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y) (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    [(Stacks.SheafOfModules.IsQuasicoherentOnSite M)] (hf : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B S hS f.hom)
    (hfp : Stacks.AlgebraicGeometry.Space.IsFinitePresentationOnCharts B S hS X.property M)
    (xbar : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj)
    (hflat : Stacks.AlgebraicGeometry.Space.IsFlatOverAtGeometricPoint B S hS f M xbar)
    (hfibre : Module.Flat (Stacks.AlgebraicGeometry.Space.geometricFibreLocalRing B S hS f xbar)
      (Stacks.AlgebraicGeometry.Space.geometricFibreModuleStalk B S hS f M xbar)) :
    xbar.image ∈ Stacks.AlgebraicGeometry.Space.etaleFiniteFreeLocus B S hS M :=
  Stacks.AlgebraicGeometry.Space.mem_etaleFiniteFreeLocus_of_isFiniteFreeNearGeometricPoint B S hS M inferInstance xbar
    (Stacks.AlgebraicGeometry.Space.isFiniteFreeNearGeometricPoint_of_flat_geometricFibreModuleStalk B S hS f M hf hfp xbar
      hflat hfibre)

end AlgebraicGeometry.Space

end
