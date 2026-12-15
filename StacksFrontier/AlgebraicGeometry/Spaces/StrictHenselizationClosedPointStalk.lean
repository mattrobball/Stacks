module

public import StacksFrontier.AlgebraicGeometry.Spaces.Flat.StrictHenselizationQuasiFinite
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleStalkAsPullback
public import StacksFrontier.AlgebraicGeometry.Spaces.GeometricModuleStalkGerm
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartFppfDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.FlatComposition
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothAtlas
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.GeometricFibreSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationConeBase
public import StacksFrontier.AlgebraicGeometry.Etale.FShriekGeometricStalkPBCSets
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleLocalRingChart
public import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence
import StacksCore.Tactic.EgaSgaAttribute

/-!
# The closed point of the strict henselization of an algebraic space

Let `X` be an algebraic space over a scheme `S` and let `x̄` be a geometric point of `X`.  The
strict henselization `T = Spec(𝒪_{X, x̄})` and its canonical morphism `h : T ⟶ X` of
Stacks 04KG are `AlgebraicGeometry.Space.strictHenselizationObj` and
`AlgebraicGeometry.Space.strictHenselizationToSpace`.  This file supplies the facts about the
closed geometric point `t̄` of `T` that compute stalks there.

## Main definitions

* `AlgebraicGeometry.Space.strictHenselizationGeometricPoint`: the geometric point `t̄` of `T`
  given by the canonical lift of `x̄`; it lies over the closed point and `h ∘ t̄ = x̄`
  (`AlgebraicGeometry.Space.geometricPointMap_strictHenselizationGeometricPoint`).
* `AlgebraicGeometry.Space.strictHenselizationIdNeighborhood`: the identity chart of `T`
  with the lift `t̄`, as a small étale neighbourhood of `t̄`.

## Main results

* `AlgebraicGeometry.Space.isInitialStrictHenselizationIdNeighborhood`: that neighbourhood is
  initial.  An étale chart of `T` with a lift of `t̄` has a unique section through the lift,
  because `𝒪_{X, x̄}` is strictly henselian and `t̄` lies over its closed point.
* `AlgebraicGeometry.Space.bijective_geometricModuleStalkGerm_of_isInitial` and
  `AlgebraicGeometry.Space.bijective_etaleLocalRingGerm_of_isInitial`: at an initial small étale
  neighbourhood the germ maps of a module and of the structure sheaf are bijective.  So the
  stalk at `t̄` of an `𝒪_T`-module is its module of sections over `T`.
* `AlgebraicGeometry.Space.isFlat_strictHenselizationToSpace`: `h` is flat.

## References

* [Stacks Project, Tag 04KG](https://stacks.math.columbia.edu/tag/04KG)
* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
* [Stacks Project, Tag 03QO](https://stacks.math.columbia.edu/tag/03QO)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

/-! ### Germs at an initial neighbourhood -/

section Initial

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **At an initial small étale neighbourhood the germ map of a module is bijective.**  Every
germ is the germ of a section over some neighbourhood, which restricts to the initial one, and
two sections over the initial neighbourhood with the same germ agree on a refinement, from which
the initial neighbourhood maps back by the identity. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.bijective_geometricModuleStalkGerm_of_isInitial (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS X.obj) (F : Stacks.AlgebraicGeometry.Space.Modules.{u, m} B S hS X.obj X.property)
    {N₀ : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood x} (h : IsInitial N₀) :
    Function.Bijective (Stacks.AlgebraicGeometry.Space.geometricModuleStalkGerm B S hS X x F N₀) := by
  refine ⟨fun s t hst => ?_, fun z => ?_⟩
  · obtain ⟨M, f, hf⟩ := (Stacks.AlgebraicGeometry.Space.geometricModuleStalkGerm_eq_iff B S hS X x F N₀ s t).1 hst
    have key : ∀ u : F.val.obj (Opposite.op N₀.chart),
        F.val.map (h.to M).hom.op (F.val.map f.hom.op u) = u := by
      intro u
      have hcomp : f.hom.op ≫ (h.to M).hom.op = 𝟙 (Opposite.op N₀.chart) := by
        rw [← op_comp]
        change (h.to M ≫ f).hom.op = _
        rw [h.hom_ext (h.to M ≫ f) (𝟙 N₀)]
        rfl
      refine (PresheafOfModules.map_comp_apply F.val f.hom.op (h.to M).hom.op u).symm.trans ?_
      refine (PresheafOfModules.congr_map_apply F.val hcomp u).trans ?_
      have e := F.val.presheaf.map_id (Opposite.op N₀.chart)
      exact congrArg (fun k : F.val.presheaf.obj (Opposite.op N₀.chart) ⟶
        F.val.presheaf.obj (Opposite.op N₀.chart) => ConcreteCategory.hom k u) e
    rw [← key s, ← key t, hf]
  · obtain ⟨N, s, rfl⟩ := Stacks.AlgebraicGeometry.Space.geometricModuleStalkGerm_jointly_surjective B S hS X x F z
    exact ⟨F.val.map (h.to N).hom.op s, Stacks.AlgebraicGeometry.Space.geometricModuleStalkGerm_map B S hS X x F (h.to N) s⟩

/-- **At an initial small étale neighbourhood the germ map of the structure sheaf is
bijective.**  The étale local ring is the colimit of the sections over the opposite of the
neighbourhood category, in which the initial neighbourhood is terminal. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.bijective_etaleLocalRingGerm_of_isInitial {F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS F) {N₀ : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood x} (h : IsInitial N₀) :
    Function.Bijective (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S hS F x (Opposite.op N₀)) := by
  have : IsIso (colimit.ι (Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood.sections (x := x)
      (Stacks.AlgebraicGeometry.Space.liftedStructurePresheaf B S hS F)) (Opposite.op N₀)) :=
    isIso_ι_of_isTerminal h.op _
  unfold Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm
  rw [RingHom.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (colimit.ι (Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood.sections (x := x)
      (Stacks.AlgebraicGeometry.Space.liftedStructurePresheaf B S hS F)) (Opposite.op N₀))).comp
    ULift.ringEquiv.symm.bijective

end Initial

/-! ### The closed geometric point of the strict henselization -/

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS Y)
  (ybar : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS Y)

/-- **The closed geometric point `t̄` of the strict henselization `T = Spec(𝒪_{Y, ȳ})`**: the
canonical lift of `ȳ`, on the same algebraically closed field. -/
def _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationGeometricPoint :
    Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS (yoneda.obj (Stacks.AlgebraicGeometry.Space.strictHenselizationObj hY ybar)) :=
  ⟨Stacks.AlgebraicGeometry.Space.strictHenselizationLiftPoint hY ybar, ybar.property⟩

/-- The canonical morphism `T ⟶ Y` carries the lift of `ȳ` to the section defining `ȳ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationToSpace_app_lift :
    (Stacks.AlgebraicGeometry.Space.strictHenselizationToSpace hY ybar).app (Opposite.op ybar.val.siteObject)
      (Stacks.AlgebraicGeometry.Space.strictHenselizationLift hY ybar) = ybar.val.value := by
  change (Stacks.AlgebraicGeometry.Space.strictHenselizationNbhd hY ybar).chart.obj.hom.app _
    (Stacks.AlgebraicGeometry.Space.strictHenselizationLift hY ybar ≫ Stacks.AlgebraicGeometry.Space.strictHenselizationToChart hY ybar) = _
  rw [Stacks.AlgebraicGeometry.Space.strictHenselizationLift_comp_toChart]
  exact (Stacks.AlgebraicGeometry.Space.strictHenselizationNbhd hY ybar).point_comp

/-- **The canonical morphism `T ⟶ Y` carries `t̄` to `ȳ`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.geometricPointMap_strictHenselizationGeometricPoint :
    Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.strictHenselizationToSpace hY ybar)
      (Stacks.AlgebraicGeometry.Space.strictHenselizationGeometricPoint hY ybar) = ybar :=
  Subtype.ext (congrArg (fun v : Y.obj (Opposite.op ybar.val.siteObject) ↦
    ({ carrier := ybar.val.carrier, field := ybar.val.field,
       contained := ybar.val.contained, toBase := ybar.val.toBase,
       value := v } : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B S hS Y)) (Stacks.AlgebraicGeometry.Space.strictHenselizationToSpace_app_lift hY ybar))

/-- The scheme-level geometric point of `T = Spec(𝒪_{Y, ȳ})` underlying `t̄`: the canonical
lift of the geometric point of the chosen chart. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint :
    Stacks.AlgebraicGeometry.GeometricPoint (Stacks.AlgebraicGeometry.Space.strictHenselizationScheme hY ybar) where
  residueField := (Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar).residueField
  hom := Stacks.AlgebraicGeometry.geometricPointToStrictHenselization (Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar)
    (Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar) (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationSite hY ybar)
    (Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar)

/-- The point `t̄` lies over the closed point of `T`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint_default :
    (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint hY ybar).hom
        (default : (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint hY ybar).source) =
      IsLocalRing.closedPoint _ :=
  Stacks.AlgebraicGeometry.geometricPointToStrictHenselization_base_default _ _ _ _

/-- The lift of `ȳ` to `T`, as a morphism of schemes, is the canonical point of the strict
henselization of the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toScheme_map_strictHenselizationLift :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.strictHenselizationLift hY ybar) =
      (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint hY ybar).hom :=
  Stacks.AlgebraicGeometry.Space.toScheme_map_siteHomMk B S hS _ _

/-- **The identity chart of `T` with the lift `t̄`**, as a small étale neighbourhood of `t̄`. -/
def _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhood :
    Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood (Stacks.AlgebraicGeometry.Space.strictHenselizationGeometricPoint hY ybar) where
  chart := Stacks.AlgebraicGeometry.Space.idChart B S hS (Stacks.AlgebraicGeometry.Space.strictHenselizationObj hY ybar)
  point := Stacks.AlgebraicGeometry.Space.strictHenselizationLift hY ybar
  point_comp := rfl

section Lift

variable {hY ybar}
variable (N : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood (Stacks.AlgebraicGeometry.Space.strictHenselizationGeometricPoint hY ybar))

/-- The structure morphism of an étale chart of `T`, as a morphism of the site. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.chartToStrictHenselization : N.chart.obj.left ⟶ Stacks.AlgebraicGeometry.Space.strictHenselizationObj hY ybar :=
  yonedaEquiv N.chart.obj.hom

/-- The Yoneda image of `chartToStrictHenselization N` is the structure morphism of the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.yoneda_map_chartToStrictHenselization :
    yoneda.map (Stacks.AlgebraicGeometry.Space.chartToStrictHenselization N) = N.chart.obj.hom :=
  yonedaEquiv.injective (yonedaEquiv_yoneda_map _)

/-- The structure morphism of an étale chart of `T`, as a morphism of schemes to `T`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationChartSchemeMap :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N.chart.obj.left ⟶ Stacks.AlgebraicGeometry.Space.strictHenselizationScheme hY ybar :=
  (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.chartToStrictHenselization N)

/-- The structure morphism of an étale chart of `T` is étale. -/
instance _root_.Stacks.AlgebraicGeometry.Space.etale_strictHenselizationChartSchemeMap : Etale (Stacks.AlgebraicGeometry.Space.strictHenselizationChartSchemeMap N) := by
  refine (Stacks.AlgebraicGeometry.Space.presheaf_yoneda_map_etale_iff B S hS (Stacks.AlgebraicGeometry.Space.chartToStrictHenselization N)).1 ?_
  rw [Stacks.AlgebraicGeometry.Space.yoneda_map_chartToStrictHenselization]
  exact N.chart.property

/-- The lift of `t̄` to an étale chart of `T`, as a morphism of schemes out of the field
spectrum of `t̄`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.chartPointToStrictHenselization :
    (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint hY ybar).source ⟶
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N.chart.obj.left :=
  (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map N.point

/-- The lift of `t̄` to the chart, followed by the structure morphism, is the lift of `ȳ` to
`T`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.point_comp_chartToStrictHenselization :
    N.point ≫ Stacks.AlgebraicGeometry.Space.chartToStrictHenselization N = Stacks.AlgebraicGeometry.Space.strictHenselizationLift hY ybar := by
  have h := N.point_comp
  rw [← Stacks.AlgebraicGeometry.Space.yoneda_map_chartToStrictHenselization] at h
  exact h

/-- A composite of morphisms of the site is equal to a third iff it is so on schemes. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.comp_eq_iff_toScheme_map {X Y Z : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} : f ≫ g = h ↔
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h :=
  ⟨fun e => by rw [← Functor.map_comp, e],
    fun e => Stacks.AlgebraicGeometry.Space.hom_ext_toScheme B S hS (by rwa [Functor.map_comp])⟩

/-- On schemes, the lift of `t̄` to the chart, followed by the structure morphism, is `t̄`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartPointToStrictHenselization_comp :
    Stacks.AlgebraicGeometry.Space.chartPointToStrictHenselization N ≫ Stacks.AlgebraicGeometry.Space.strictHenselizationChartSchemeMap N =
      (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint hY ybar).hom :=
  (Stacks.AlgebraicGeometry.Space.comp_eq_iff_toScheme_map.1 (Stacks.AlgebraicGeometry.Space.point_comp_chartToStrictHenselization N)).trans
    (Stacks.AlgebraicGeometry.Space.toScheme_map_strictHenselizationLift hY ybar)

/-- A morphism of the site from `T` to an étale chart of `T` which is a section of the chart's
structure morphism is one on schemes. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toScheme_comp_strictHenselizationChartSchemeMap_eq_id
    {σ : Stacks.AlgebraicGeometry.Space.strictHenselizationObj hY ybar ⟶ N.chart.obj.left}
    (hσ : σ ≫ Stacks.AlgebraicGeometry.Space.chartToStrictHenselization N = 𝟙 _) :
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map σ : Stacks.AlgebraicGeometry.Space.strictHenselizationScheme hY ybar ⟶ _) ≫
        Stacks.AlgebraicGeometry.Space.strictHenselizationChartSchemeMap N = 𝟙 (Stacks.AlgebraicGeometry.Space.strictHenselizationScheme hY ybar) :=
  (Stacks.AlgebraicGeometry.Space.comp_eq_iff_toScheme_map.1 hσ).trans ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_id _)

/-- A section through the lift exists on schemes. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_strictHenselizationSchemeSection :
    ∃ t : Stacks.AlgebraicGeometry.Space.strictHenselizationScheme hY ybar ⟶
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N.chart.obj.left,
      t ≫ Stacks.AlgebraicGeometry.Space.strictHenselizationChartSchemeMap N = 𝟙 (Stacks.AlgebraicGeometry.Space.strictHenselizationScheme hY ybar) ∧
        (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint hY ybar).hom ≫ t = Stacks.AlgebraicGeometry.Space.chartPointToStrictHenselization N :=
  Stacks.AlgebraicGeometry.exists_hom_of_strictlyHenselian (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint hY ybar)
    (𝟙 (Stacks.AlgebraicGeometry.Space.strictHenselizationScheme hY ybar))
    (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint hY ybar).hom (Category.comp_id _)
    (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint_default hY ybar) (Stacks.AlgebraicGeometry.Space.strictHenselizationChartSchemeMap N)
    (Stacks.AlgebraicGeometry.Space.chartPointToStrictHenselization N)
    (Stacks.AlgebraicGeometry.Space.chartPointToStrictHenselization_comp N)

/-- The section through the lift, on schemes. -/
def _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationSchemeSection : Stacks.AlgebraicGeometry.Space.strictHenselizationScheme hY ybar ⟶
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj N.chart.obj.left :=
  (Stacks.AlgebraicGeometry.Space.exists_strictHenselizationSchemeSection N).choose

/-- `strictHenselizationSchemeSection N` is a section of the chart's structure morphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationSchemeSection_comp :
    Stacks.AlgebraicGeometry.Space.strictHenselizationSchemeSection N ≫ Stacks.AlgebraicGeometry.Space.strictHenselizationChartSchemeMap N =
      𝟙 (Stacks.AlgebraicGeometry.Space.strictHenselizationScheme hY ybar) :=
  (Stacks.AlgebraicGeometry.Space.exists_strictHenselizationSchemeSection N).choose_spec.1

/-- `strictHenselizationSchemeSection N` sends `t̄` to the lift of `t̄` to the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.point_comp_strictHenselizationSchemeSection :
    (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint hY ybar).hom ≫ Stacks.AlgebraicGeometry.Space.strictHenselizationSchemeSection N =
      Stacks.AlgebraicGeometry.Space.chartPointToStrictHenselization N :=
  (Stacks.AlgebraicGeometry.Space.exists_strictHenselizationSchemeSection N).choose_spec.2

/-- `strictHenselizationSchemeSection N` is a morphism over the base. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationSchemeSection_comp_structure :
    Stacks.AlgebraicGeometry.Space.strictHenselizationSchemeSection N ≫ B.inclusion.map N.chart.obj.left.hom =
      B.inclusion.map (Stacks.AlgebraicGeometry.Space.strictHenselizationObj hY ybar).hom := by
  have hw' : Stacks.AlgebraicGeometry.Space.strictHenselizationChartSchemeMap N ≫
      B.inclusion.map (Stacks.AlgebraicGeometry.Space.strictHenselizationObj hY ybar).hom =
      B.inclusion.map N.chart.obj.left.hom :=
    (B.inclusion.map_comp _ _).symm.trans
      (congrArg B.inclusion.map (Over.w (Stacks.AlgebraicGeometry.Space.chartToStrictHenselization N)))
  refine (congrArg (fun k => Stacks.AlgebraicGeometry.Space.strictHenselizationSchemeSection N ≫ k) hw').symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ B.inclusion.map (Stacks.AlgebraicGeometry.Space.strictHenselizationObj hY ybar).hom)
    (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemeSection_comp N)).trans ?_
  exact Category.id_comp _

/-- The section through the lift, as a morphism of the site. -/
def _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationSection : Stacks.AlgebraicGeometry.Space.strictHenselizationObj hY ybar ⟶ N.chart.obj.left :=
  Stacks.AlgebraicGeometry.Space.siteHomMk B S hS (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemeSection N)
    (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemeSection_comp_structure N)

/-- On schemes, `strictHenselizationSection N` is `strictHenselizationSchemeSection N`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toScheme_map_strictHenselizationSection :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.strictHenselizationSection N) =
      Stacks.AlgebraicGeometry.Space.strictHenselizationSchemeSection N :=
  Stacks.AlgebraicGeometry.Space.toScheme_map_siteHomMk B S hS _ _

/-- `strictHenselizationSection N` is a section of the chart's structure morphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationSection_comp :
    Stacks.AlgebraicGeometry.Space.strictHenselizationSection N ≫ Stacks.AlgebraicGeometry.Space.chartToStrictHenselization N = 𝟙 _ := by
  refine Stacks.AlgebraicGeometry.Space.comp_eq_iff_toScheme_map.2 ?_
  rw [Stacks.AlgebraicGeometry.Space.toScheme_map_strictHenselizationSection, (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_id]
  exact Stacks.AlgebraicGeometry.Space.strictHenselizationSchemeSection_comp N

/-- `strictHenselizationSection N` sends the lift of `ȳ` to `T` to the lift of `t̄` to the
chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationLift_comp_section :
    Stacks.AlgebraicGeometry.Space.strictHenselizationLift hY ybar ≫ Stacks.AlgebraicGeometry.Space.strictHenselizationSection N = N.point := by
  refine Stacks.AlgebraicGeometry.Space.comp_eq_iff_toScheme_map.2 ?_
  rw [Stacks.AlgebraicGeometry.Space.toScheme_map_strictHenselizationSection, Stacks.AlgebraicGeometry.Space.toScheme_map_strictHenselizationLift]
  exact Stacks.AlgebraicGeometry.Space.point_comp_strictHenselizationSchemeSection N

/-- The morphism of small étale neighbourhoods out of the identity neighbourhood. -/
def _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhoodTo : Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhood hY ybar ⟶ N where
  hom := ObjectProperty.homMk (CostructuredArrow.homMk (Stacks.AlgebraicGeometry.Space.strictHenselizationSection N) (by
    change yoneda.map (Stacks.AlgebraicGeometry.Space.strictHenselizationSection N) ≫ N.chart.obj.hom = 𝟙 _
    rw [← Stacks.AlgebraicGeometry.Space.yoneda_map_chartToStrictHenselization, ← Functor.map_comp,
      Stacks.AlgebraicGeometry.Space.strictHenselizationSection_comp]
    exact yoneda.map_id _))
  point_comp := Stacks.AlgebraicGeometry.Space.strictHenselizationLift_comp_section N

/-- Two morphisms out of the identity neighbourhood agree: both are sections, through the lift,
of an étale morphism to the spectrum of a strictly henselian local ring. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhood_hom_ext
    (m m' : Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhood hY ybar ⟶ N) : m = m' := by
  have hsec : ∀ k : Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhood hY ybar ⟶ N,
      k.hom.hom.left ≫ Stacks.AlgebraicGeometry.Space.chartToStrictHenselization N = 𝟙 _ := by
    intro k
    apply yoneda.map_injective
    refine (yoneda.map_comp _ _).trans ?_
    refine Eq.trans ?_ (yoneda.map_id _).symm
    rw [Stacks.AlgebraicGeometry.Space.yoneda_map_chartToStrictHenselization]
    exact CostructuredArrow.w k.hom.hom
  have hpt : ∀ k : Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhood hY ybar ⟶ N,
      (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint hY ybar).hom ≫
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map k.hom.hom.left = Stacks.AlgebraicGeometry.Space.chartPointToStrictHenselization N := by
    intro k
    rw [← Stacks.AlgebraicGeometry.Space.toScheme_map_strictHenselizationLift]
    exact Stacks.AlgebraicGeometry.Space.comp_eq_iff_toScheme_map.1 k.point_comp
  have heq := Stacks.EtaleCohomology.eq_of_etale_section_of_comp_eq
    (Stacks.AlgebraicGeometry.Space.strictHenselizationChartSchemeMap N)
    (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint hY ybar).hom
    (Stacks.AlgebraicGeometry.Space.strictHenselizationSchemePoint_default hY ybar)
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map m.hom.hom.left)
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map m'.hom.hom.left)
    (Stacks.AlgebraicGeometry.Space.toScheme_comp_strictHenselizationChartSchemeMap_eq_id N (hsec m))
    (Stacks.AlgebraicGeometry.Space.toScheme_comp_strictHenselizationChartSchemeMap_eq_id N (hsec m'))
    ((hpt m).trans (hpt m').symm)
  apply Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood.Hom.ext
  apply ObjectProperty.hom_ext
  apply CostructuredArrow.hom_ext
  exact Stacks.AlgebraicGeometry.Space.hom_ext_toScheme B S hS heq

end Lift

/-- **The identity neighbourhood of `t̄` is initial among the small étale neighbourhoods of
`t̄`.**  This is where `𝒪_{Y, ȳ}` being strictly henselian, with `t̄` over its closed point, is
used. -/
def _root_.Stacks.AlgebraicGeometry.Space.isInitialStrictHenselizationIdNeighborhood :
    IsInitial (Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhood hY ybar) :=
  IsInitial.ofUniqueHom (fun N => Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhoodTo N)
    (fun N m => Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhood_hom_ext N m _)

/-! ### The étale local rings at `ȳ` and at `t̄` -/

section LocalRing

/-- The chosen chart of `Y`, as a small étale neighbourhood of the image `h ∘ t̄` of the closed
point of `T` (which is `ȳ`, by `geometricPointMap_strictHenselizationGeometricPoint`). -/
def _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationImageNbhd :
    Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood (Stacks.AlgebraicGeometry.Space.geometricPointMap (Stacks.AlgebraicGeometry.Space.strictHenselizationToSpace hY ybar)
      (Stacks.AlgebraicGeometry.Space.strictHenselizationGeometricPoint hY ybar)) where
  chart := (Stacks.AlgebraicGeometry.Space.strictHenselizationNbhd hY ybar).chart
  point := (Stacks.AlgebraicGeometry.Space.strictHenselizationNbhd hY ybar).point
  point_comp := (Stacks.AlgebraicGeometry.Space.strictHenselizationNbhd hY ybar).point_comp.trans
    (Stacks.AlgebraicGeometry.Space.strictHenselizationToSpace_app_lift hY ybar).symm

/-- The chosen chart of `Y` lies in the big fppf site. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.contains_strictHenselizationChart : B.Contains (Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar) :=
  (Stacks.AlgebraicGeometry.Space.strictHenselizationNbhd hY ybar).chart.obj.left.left.property

variable {hY ybar} in
/-- A member of the small cofinal family of affine étale neighbourhoods of the geometric point of
the chosen chart lies in the big fppf site: it is affine and étale over the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.contains_strictHenselizationAffineNbhd
    (a : Stacks.AlgebraicGeometry.etaleNeighborhoodAffineIndex (Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar)
      (Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar) (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationSite hY ybar)
      (Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar)) :
    B.Contains ((Stacks.AlgebraicGeometry.etaleNeighborhoodAffineDiagram (Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar)
      (Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar) (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationSite hY ybar)
      (Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar)).obj a) := by
  have : Etale ((Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar).inclusion.map
      ((Stacks.AlgebraicGeometry.etaleNeighborhoodAffineInclusion (Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar)
        (Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar) (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationSite hY ybar)
        (Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar)).obj a).obj.obj.hom) :=
    ((Stacks.AlgebraicGeometry.etaleNeighborhoodAffineInclusion (Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar)
      (Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar) (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationSite hY ybar)
      (Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar)).obj a).obj.property
  have : CompactSpace ((Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar).inclusion.obj
      ((Stacks.AlgebraicGeometry.etaleNeighborhoodAffineInclusion (Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar)
        (Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar) (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationSite hY ybar)
        (Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar)).obj a).obj.obj.left) :=
    (inferInstance : CompactSpace ((Stacks.AlgebraicGeometry.etaleNeighborhoodAffineDiagram (Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar)
      (Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar) (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationSite hY ybar)
      (Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar)).obj a))
  exact (Stacks.AlgebraicGeometry.Scheme.size_le_of_locallyOfFiniteType ((Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar).inclusion.map
      ((Stacks.AlgebraicGeometry.etaleNeighborhoodAffineInclusion (Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar)
        (Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar) (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationSite hY ybar)
        (Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar)).obj a).obj.obj.hom)).trans_lt
    (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationChart hY ybar)

variable {hY ybar} in
/-- A member of the small cofinal family of affine étale neighbourhoods of the chosen chart, as a
refinement of the chosen chart in the small étale neighbourhoods of `h ∘ t̄`. -/
def _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationAffineRefinement
    (a : Stacks.AlgebraicGeometry.etaleNeighborhoodAffineIndex (Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar)
      (Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar) (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationSite hY ybar)
      (Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar)) :
    Over (Stacks.AlgebraicGeometry.Space.strictHenselizationImageNbhd hY ybar) :=
  Stacks.AlgebraicGeometry.Space.chartRefinement (Stacks.AlgebraicGeometry.Space.strictHenselizationImageNbhd hY ybar)
    (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationAffineNbhd a)
    ((Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar).inclusion.map
      ((Stacks.AlgebraicGeometry.etaleNeighborhoodAffineInclusion (Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar)
        (Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar) (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationSite hY ybar)
        (Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar)).obj a).obj.obj.hom)
    ((Stacks.AlgebraicGeometry.etaleNeighborhoodAffineInclusion (Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar)
        (Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar) (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationSite hY ybar)
        (Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar)).obj a).obj.property
    ((Stacks.AlgebraicGeometry.etaleNeighborhoodAffineInclusion (Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar)
        (Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar) (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationSite hY ybar)
        (Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar)).obj a).val.val
    ((Stacks.AlgebraicGeometry.etaleNeighborhoodAffineInclusion (Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar)
        (Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar) (Stacks.AlgebraicGeometry.Space.contains_strictHenselizationSite hY ybar)
        (Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar)).obj a).val.property

end LocalRing

local notation "𝔈" => Stacks.AlgebraicGeometry.Space.strictHenselizationSite hY ybar
local notation "𝔙" => Stacks.AlgebraicGeometry.Space.strictHenselizationChart hY ybar
local notation "𝔥" => Stacks.AlgebraicGeometry.Space.contains_strictHenselizationSite hY ybar
local notation "𝔳" => Stacks.AlgebraicGeometry.Space.strictHenselizationChartPoint hY ybar

variable {hY ybar} in
/-- The leg at a member of the small affine family of the cone exhibiting `T` as the limit of
the étale neighbourhoods of the chosen chart, as a morphism of the site into the corresponding
refinement of the chart. -/
def _root_.Stacks.AlgebraicGeometry.Space.strictHenselizationAffineSection (a : Stacks.AlgebraicGeometry.etaleNeighborhoodAffineIndex 𝔈 𝔙 𝔥 𝔳) :
    Stacks.AlgebraicGeometry.Space.strictHenselizationObj hY ybar ⟶ (Stacks.AlgebraicGeometry.Space.strictHenselizationAffineRefinement a).left.chart.obj.left :=
  Stacks.AlgebraicGeometry.Space.siteHomMk B S hS ((Stacks.AlgebraicGeometry.strictHenselizationAffineCone 𝔈 𝔙 𝔥 𝔳).π.app a) (by
    change (Stacks.AlgebraicGeometry.strictHenselizationAffineCone 𝔈 𝔙 𝔥 𝔳).π.app a ≫
        ((𝔈).inclusion.map ((Stacks.AlgebraicGeometry.etaleNeighborhoodAffineInclusion 𝔈 𝔙 𝔥 𝔳).obj a).obj.obj.hom ≫
          B.inclusion.map (Stacks.AlgebraicGeometry.Space.strictHenselizationNbhd hY ybar).chart.obj.left.hom) =
      Stacks.AlgebraicGeometry.Space.strictHenselizationSchemeToChart hY ybar ≫
        B.inclusion.map (Stacks.AlgebraicGeometry.Space.strictHenselizationNbhd hY ybar).chart.obj.left.hom
    rw [← Category.assoc, Stacks.AlgebraicGeometry.strictHenselizationAffineCone_π_comp_hom_eq]
    rfl)

variable {hY ybar} in
/-- **The canonical homomorphism `𝒪_{Y, ȳ} ⟶ 𝒪_{T, t̄}` on a germ at an affine refinement of the
chosen chart**: the germ of the pullback of the function along the leg of the limit cone, at the
identity neighbourhood of `t̄`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.etaleLocalRingMap_germ_strictHenselizationAffineRefinement
    (a : Stacks.AlgebraicGeometry.etaleNeighborhoodAffineIndex 𝔈 𝔙 𝔥 𝔳)
    (b : Γ((Stacks.AlgebraicGeometry.etaleNeighborhoodAffineDiagram 𝔈 𝔙 𝔥 𝔳).obj a, ⊤)) :
    Stacks.AlgebraicGeometry.Space.etaleLocalRingMap (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS (Stacks.AlgebraicGeometry.Space.strictHenselizationObj hY ybar))
        (Stacks.AlgebraicGeometry.Space.strictHenselizationToSpace hY ybar) (Stacks.AlgebraicGeometry.Space.strictHenselizationGeometricPoint hY ybar)
        (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S hS Y _ (Opposite.op (Stacks.AlgebraicGeometry.Space.strictHenselizationAffineRefinement a).left)
          b) =
      Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S hS _ (Stacks.AlgebraicGeometry.Space.strictHenselizationGeometricPoint hY ybar)
        (Opposite.op (Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhood hY ybar))
        (((Stacks.AlgebraicGeometry.strictHenselizationAffineCone 𝔈 𝔙 𝔥 𝔳).π.app a).appTop.hom b) := by
  let ι := (Stacks.AlgebraicGeometry.Space.strictHenselizationAffineRefinement a).hom
  have hw : yoneda.map ι.hom.hom.left ≫ (Stacks.AlgebraicGeometry.Space.strictHenselizationImageNbhd hY ybar).chart.obj.hom =
      (Stacks.AlgebraicGeometry.Space.strictHenselizationAffineRefinement a).left.chart.obj.hom :=
    CostructuredArrow.w ι.hom.hom
  have hk : Stacks.AlgebraicGeometry.Space.strictHenselizationToChart hY ybar =
      Stacks.AlgebraicGeometry.Space.strictHenselizationAffineSection a ≫ ι.hom.hom.left := by
    refine (Stacks.AlgebraicGeometry.Space.comp_eq_iff_toScheme_map.2 ?_).symm
    exact Stacks.AlgebraicGeometry.strictHenselizationAffineCone_π_comp_hom_eq 𝔈 𝔙 𝔥 𝔳 a
  have hcomm : (Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhood hY ybar).chart.obj.hom ≫
      Stacks.AlgebraicGeometry.Space.strictHenselizationToSpace hY ybar =
      yoneda.map (Stacks.AlgebraicGeometry.Space.strictHenselizationAffineSection a) ≫
        (Stacks.AlgebraicGeometry.Space.strictHenselizationAffineRefinement a).left.chart.obj.hom := by
    have e1 : Stacks.AlgebraicGeometry.Space.strictHenselizationToSpace hY ybar =
        yoneda.map (Stacks.AlgebraicGeometry.Space.strictHenselizationAffineSection a) ≫
          (yoneda.map ι.hom.hom.left ≫ (Stacks.AlgebraicGeometry.Space.strictHenselizationImageNbhd hY ybar).chart.obj.hom) := by
      rw [← Category.assoc, ← Functor.map_comp, ← hk]
      rfl
    rw [hw] at e1
    exact (Category.id_comp _).trans e1
  have hpoint : (Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhood hY ybar).point ≫
      Stacks.AlgebraicGeometry.Space.strictHenselizationAffineSection a = (Stacks.AlgebraicGeometry.Space.strictHenselizationAffineRefinement a).left.point := by
    exact Stacks.AlgebraicGeometry.Space.comp_eq_iff_toScheme_map.2
      (Stacks.AlgebraicGeometry.geometricPointToStrictHenselization_comp_strictHenselizationAffineCone_π_app 𝔈 𝔙 𝔥 𝔳 a)
  exact (RingHom.congr_fun (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap_isEtaleLocalRingMap
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS (Stacks.AlgebraicGeometry.Space.strictHenselizationObj hY ybar))
    (Stacks.AlgebraicGeometry.Space.strictHenselizationToSpace hY ybar) (Stacks.AlgebraicGeometry.Space.strictHenselizationGeometricPoint hY ybar)
    (Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhood hY ybar) (Stacks.AlgebraicGeometry.Space.strictHenselizationAffineRefinement a).left
    (Stacks.AlgebraicGeometry.Space.strictHenselizationAffineSection a) hcomm hpoint) b).symm

variable {hY ybar} in
/-- **The comparison of Stacks 04KF on a germ at an affine refinement of the chosen chart**: it
is the pullback of the function along the leg of the limit cone, read in the étale local ring of
the chart through `Γ(Spec R, 𝒪) = R`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.etaleLocalRingEquivChart_germ_strictHenselizationAffineRefinement
    (a : Stacks.AlgebraicGeometry.etaleNeighborhoodAffineIndex 𝔈 𝔙 𝔥 𝔳)
    (b : Γ((Stacks.AlgebraicGeometry.etaleNeighborhoodAffineDiagram 𝔈 𝔙 𝔥 𝔳).obj a, ⊤)) :
    (Stacks.AlgebraicGeometry.Space.etaleLocalRingEquivChart hY (Stacks.AlgebraicGeometry.Space.strictHenselizationImageNbhd hY ybar) 𝔈 𝔥).val
        (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S hS Y _ (Opposite.op (Stacks.AlgebraicGeometry.Space.strictHenselizationAffineRefinement a).left)
          b) =
      (Scheme.ΓSpecIso (CommRingCat.of ↥(Stacks.AlgebraicGeometry.etaleLocalRing 𝔈 𝔙 𝔥 𝔳))).hom.hom
        (((Stacks.AlgebraicGeometry.strictHenselizationAffineCone 𝔈 𝔙 𝔥 𝔳).π.app a).appTop.hom b) :=
  ((Stacks.AlgebraicGeometry.Space.etaleLocalRingEquivChart hY (Stacks.AlgebraicGeometry.Space.strictHenselizationImageNbhd hY ybar) 𝔈 𝔥).property.2
      (Stacks.AlgebraicGeometry.Space.strictHenselizationAffineRefinement a).left (Stacks.AlgebraicGeometry.Space.strictHenselizationAffineRefinement a).hom
      (Opposite.op ((Stacks.AlgebraicGeometry.etaleNeighborhoodAffineInclusion 𝔈 𝔙 𝔥 𝔳).obj a)) b rfl HEq.rfl
      HEq.rfl).trans
    (Stacks.AlgebraicGeometry.strictHenselizationCone_π_appTop_affine 𝔈 𝔙 𝔥 𝔳 a b).symm

/-- **The canonical homomorphism of étale local rings `𝒪_{Y, ȳ} ⟶ 𝒪_{T, t̄}` is bijective**,
for `T = Spec(𝒪_{Y, ȳ})` and its closed point `t̄`.  It is the composite of the comparison
`𝒪_{Y, ȳ} ≅ R` of Stacks 04KF with the chosen chart, of `R = Γ(T, 𝒪_T)`, and of the germ at the
initial neighbourhood of `t̄`: every germ is the germ at an affine refinement of the chart of a
function whose pullback to `T` along the leg of the limit cone represents it in `R`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.bijective_etaleLocalRingMap_strictHenselizationToSpace :
    Function.Bijective (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS (Stacks.AlgebraicGeometry.Space.strictHenselizationObj hY ybar))
      (Stacks.AlgebraicGeometry.Space.strictHenselizationToSpace hY ybar) (Stacks.AlgebraicGeometry.Space.strictHenselizationGeometricPoint hY ybar)) := by
  let e := (Stacks.AlgebraicGeometry.Space.etaleLocalRingEquivChart hY (Stacks.AlgebraicGeometry.Space.strictHenselizationImageNbhd hY ybar) 𝔈 𝔥).val
  let ρ := (Scheme.ΓSpecIso (CommRingCat.of
    ↥(Stacks.AlgebraicGeometry.etaleLocalRing 𝔈 𝔙 𝔥 𝔳))).commRingCatIsoToRingEquiv
  let g := Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S hS _ (Stacks.AlgebraicGeometry.Space.strictHenselizationGeometricPoint hY ybar)
    (Opposite.op (Stacks.AlgebraicGeometry.Space.strictHenselizationIdNeighborhood hY ybar))
  have hg : Function.Bijective g := Stacks.AlgebraicGeometry.Space.bijective_etaleLocalRingGerm_of_isInitial B S hS _
    (Stacks.AlgebraicGeometry.Space.isInitialStrictHenselizationIdNeighborhood hY ybar)
  have key : ∀ z, Stacks.AlgebraicGeometry.Space.etaleLocalRingMap
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS (Stacks.AlgebraicGeometry.Space.strictHenselizationObj hY ybar))
      (Stacks.AlgebraicGeometry.Space.strictHenselizationToSpace hY ybar) (Stacks.AlgebraicGeometry.Space.strictHenselizationGeometricPoint hY ybar) z =
        g (ρ.symm (e z)) := by
    intro z
    obtain ⟨a, b, hab⟩ := exists_appTop_π_eq_of_isLimit
      (Stacks.AlgebraicGeometry.etaleNeighborhoodAffineDiagram 𝔈 𝔙 𝔥 𝔳) (Stacks.AlgebraicGeometry.strictHenselizationAffineCone 𝔈 𝔙 𝔥 𝔳)
      (Stacks.AlgebraicGeometry.strictHenselizationAffineConeIsLimit 𝔈 𝔙 𝔥 𝔳) (ρ.symm (e z))
    have hz : z = Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S hS Y _
        (Opposite.op (Stacks.AlgebraicGeometry.Space.strictHenselizationAffineRefinement a).left) b := by
      apply e.injective
      refine Eq.trans ?_
        (Stacks.AlgebraicGeometry.Space.etaleLocalRingEquivChart_germ_strictHenselizationAffineRefinement a b).symm
      refine (ρ.apply_symm_apply (e z)).symm.trans ?_
      exact congrArg ρ hab
    rw [hab, hz]
    exact Stacks.AlgebraicGeometry.Space.etaleLocalRingMap_germ_strictHenselizationAffineRefinement a b
  have hb : Function.Bijective (fun z => g (ρ.symm (e z))) :=
    hg.comp (ρ.symm.bijective.comp e.bijective)
  convert hb using 1
  funext z
  exact key z


/-! ### Flatness -/

/-- **The canonical morphism `Spec(𝒪_{Y, ȳ}) ⟶ Y` is flat**: it is the flat morphism of
schemes from the strict henselization of the chosen chart to that chart, followed by the étale
chart. -/
@[sga "4 XVII 5.5.29" "more general"]
theorem _root_.Stacks.AlgebraicGeometry.Space.isFlat_strictHenselizationToSpace :
    Stacks.AlgebraicGeometry.Space.IsFlat B S hS (Stacks.AlgebraicGeometry.Space.strictHenselizationToSpace hY ybar) :=
  Stacks.AlgebraicGeometry.Space.isFlat_comp B S hS (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _) hY
    _ _ ((Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_yoneda_map_iff B S hS Stacks.AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget
      (Stacks.AlgebraicGeometry.Space.strictHenselizationToChart hY ybar)).2 (Stacks.AlgebraicGeometry.Space.flat_strictHenselizationSchemeToChart hY ybar))
    (Stacks.AlgebraicGeometry.Space.isFlat_of_isEtale B S hS (Stacks.AlgebraicGeometry.Space.isEtale_strictHenselizationNbhd_hom hY ybar))

end AlgebraicGeometry.Space

end
