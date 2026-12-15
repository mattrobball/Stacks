module

public import StacksFrontier.AlgebraicGeometry.Spaces.ChartSchemeModuleDirectImage
public import StacksFrontier.AlgebraicGeometry.Spaces.DirectImageCartesianChartSections
public import StacksFrontier.AlgebraicGeometry.Spaces.MeromorphicFunctionsPushforward
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperRepresentableDirectImageCoherence
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartIdealSheafDataComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.GrothendieckExistence.EquivalencePort.InverseImageIdealCartesian
public import StacksFrontier.AlgebraicGeometry.Spaces.GrothendieckExistence.EquivalencePort.DirectImageCompletionComparison
public import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CoherentAdicSystem.Equivalence

namespace Stacks.Scheme.C1573
end Stacks.Scheme.C1573
namespace AlgebraicGeometry.Space.C1573
end AlgebraicGeometry.Space.C1573

/-!
# Reading the direct image along a representable morphism on the chart schemes

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces over a scheme `S`, let `V` be an
étale chart of `Y` and `U = V ×_Y X` the base-changed chart of `X`, with
`f_V : U ⟶ V` the morphism of chart schemes underlying the cartesian projection.  For an
`𝒪_X`-module `N`, write `N|_U` for its restriction to the Zariski site of the chart scheme of
`U` (`AlgebraicGeometry.Space.C1573.chartZariskiModule`, the direct image along the comparison
functor of the chart; its sections over a Zariski open `W` are the sections of `N` over the
étale chart `W` cuts out).  This file identifies the sections of `f_*N` over `V` with the global
sections of `N|_U`, that is, with the sections over `V` of the direct image of `N|_U` along the
morphism of schemes `f_V`:

`(f_*N)(V) ≅ Γ(U, N|_U) = Γ(V, f_{V*}(N|_U))`,

naturally in `N` and linearly over `𝒪_Y(V) = Γ(V, 𝒪_V)`.

## Main definitions

* `AlgebraicGeometry.Space.C1573.chartZariskiModule`: the restriction of `𝒪_X`-modules to the
  Zariski site of a chart scheme, as a functor.
* `AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom`: the morphism of chart schemes `f_V`.
* `AlgebraicGeometry.Space.C1573.baseChangeOpenChartDiagram`: for a Zariski open `W` of the
  chart scheme of `U`, the diagram of étale charts formed by the chart `W` cuts out and `V`.
* `AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsEquiv`: the linear identification
  `(f_*N)(V) ≅ Γ(V, f_{V*}(N|_U))`.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 08BD](https://stacks.math.columbia.edu/tag/08BD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

/-- Restricting `g^♯` on global sections to an open `W` and then further, or restricting it from
`⊤`, give the same map. -/
theorem Stacks.Scheme.C1573.appLE_top_comp_map {X Y : AlgebraicGeometry.Scheme.{u}} (g : X ⟶ Y)
    (W : X.Opens) {U₁ : X.Opens} (i : op W ⟶ op U₁) (j : op ⊤ ⟶ op U₁) :
    g.appLE ⊤ W (le_top : W ≤ (TopologicalSpace.Opens.map g.base).obj ⊤) ≫ X.presheaf.map i =
      g.app ⊤ ≫ X.presheaf.map j :=
  (Category.assoc _ _ _).trans (congrArg (g.app ⊤ ≫ ·)
    ((X.presheaf.map_comp _ _).symm.trans (congrArg X.presheaf.map (Subsingleton.elim _ _))))

namespace AlgebraicGeometry.Space

open _root_.AlgebraicGeometry.Space.C1573
variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Chart

variable (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)

/-- **The restriction of `𝒪_X`-modules to the Zariski site of the scheme of an étale chart**, as
a functor: the direct image along the comparison functor of the chart, whose sections over a
Zariski open `W` are the sections over the étale chart `W` cuts out. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) ⥤ (Stacks.AlgebraicGeometry.Space.chartScheme A).Modules :=
  SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.Space.chartComparisonRingMap B S hS X A)

/-- The morphism of étale charts from the chart cut out by a Zariski open of a chart scheme to the
chart; its underlying morphism of schemes is the open immersion. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS
    X.obj) (W : (Stacks.AlgebraicGeometry.Space.chartScheme A).Opens) :
    Stacks.AlgebraicGeometry.Space.openChartOfComparison B S hS X A W ⟶ A :=
  ((Stacks.AlgebraicGeometry.Space.SmallEtale.chartLocalizationEquivalence B S hS X.obj A).functor.obj
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS X A)).inverse.obj
      (Stacks.AlgebraicGeometry.SmallEtale.opensObj (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        (Stacks.AlgebraicGeometry.Space.chartScheme A) (Stacks.AlgebraicGeometry.Space.chartFppfObject B S hS X A).left.property W))).hom

/-- The morphism of schemes underlying `openChartOfComparisonToChart` is the open immersion
`W.ι`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.toScheme_map_openChartOfComparisonToChart (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (W : (Stacks.AlgebraicGeometry.Space.chartScheme A).Opens) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).map
      (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X A W)) = W.ι := rfl

/-- The chart cut out by `⊤` maps isomorphically onto the chart. -/
instance _root_.Stacks.AlgebraicGeometry.Space.C1573.isIso_openChartOfComparisonToChart_top (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    IsIso (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X A ⊤) := by
  have h : (Stacks.AlgebraicGeometry.Space.openChartOfComparisonTopIso B S hS X A).hom =
      Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X A ⊤ :=
    (Category.comp_id _).symm.trans (Over.w _)
  rw [← h]
  infer_instance

end Chart

section BaseChange

variable {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
  (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj)

/-- **The morphism of chart schemes `f_V : V ×_Y X ⟶ V`** underlying the cartesian projection of
the base change of an étale chart `V` of `Y` along a representable morphism `f`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom :
    Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) ⟶ Stacks.AlgebraicGeometry.Space.chartScheme V :=
  (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map ((Stacks.AlgebraicGeometry.Space.smallBaseChangeProjection B S hS f hf).app V)

/-- The chart diagram formed by the étale chart of `X` which a Zariski open `W` of the chart
scheme of `V ×_Y X` cuts out, the chart `V`, and the composite of the open immersion with
`f_V`. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.baseChangeOpenChartDiagram
    (W : (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).Opens) :
    Stacks.AlgebraicGeometry.Space.ChartDiagram B S hS X.obj Y.obj f.hom where
  U := Stacks.AlgebraicGeometry.Space.openChartOfComparison B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) W
  V := V
  g := (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).map (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X _ W) ≫
    (Stacks.AlgebraicGeometry.Space.smallBaseChangeProjection B S hS f hf).app V
  comm := by
    have h1 := CostructuredArrow.w (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X _ W).hom
    have h2 : ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V).obj.hom ≫ f.hom =
        yoneda.map ((Stacks.AlgebraicGeometry.Space.smallBaseChangeProjection B S hS f hf).app V) ≫ V.obj.hom := hf.w V.obj.hom
    calc _ = (yoneda.map (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X _ W).hom.left ≫
          ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V).obj.hom) ≫ f.hom := by rw [h1]
      _ = yoneda.map (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X _ W).hom.left ≫
          (yoneda.map ((Stacks.AlgebraicGeometry.Space.smallBaseChangeProjection B S hS f hf).app V) ≫ V.obj.hom) := by
        rw [Category.assoc, h2]
      _ = _ := by rw [← Category.assoc, ← Functor.map_comp]; rfl

/-- The morphism of schemes underlying the morphism of charts of `baseChangeOpenChartDiagram` is
the open immersion `W.ι` followed by `f_V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.toScheme_map_openChartDiagram_g
    (W : (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).Opens) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.C1573.baseChangeOpenChartDiagram B S hS f hf V W).g =
      W.ι ≫ Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V :=
  Functor.map_comp _ _ _

/-- **The pullback of functions along the chart diagram of an open `W` is the pullback along
`f_V` restricted to `W`**, read through `Γ(V ×_Y X, W) ≅ Γ(W, ⊤)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartSectionsRingHom_appLE
    (W : (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).Opens) (r : Γ(Stacks.AlgebraicGeometry.Space.chartScheme V, ⊤)) :
    Stacks.AlgebraicGeometry.Space.chartSectionsRingHom B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) W
        ((Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V).appLE ⊤ W le_top r) =
      Stacks.AlgebraicGeometry.Space.chartDiagramPullback B S hS f (Stacks.AlgebraicGeometry.Space.C1573.baseChangeOpenChartDiagram B S hS f hf V W) r := by
  have e1 : Stacks.AlgebraicGeometry.Space.chartDiagramPullback B S hS f (Stacks.AlgebraicGeometry.Space.C1573.baseChangeOpenChartDiagram B S hS f hf V W) r =
      (W.ι ≫ Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V).appTop r := by
    change (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
      (Stacks.AlgebraicGeometry.Space.C1573.baseChangeOpenChartDiagram B S hS f hf V W).g).op) r = _
    rw [Stacks.AlgebraicGeometry.Space.C1573.toScheme_map_openChartDiagram_g]
    rfl
  rw [e1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Opens.ι_appTop]
  change (Scheme.Opens.topIso W).inv
    ((Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V).appLE ⊤ W le_top r) = _
  rw [Scheme.Opens.topIso_inv]
  exact ConcreteCategory.congr_hom (Stacks.Scheme.C1573.appLE_top_comp_map _ W _ _) r

/-- The canonical map of sections `(f_*N)(V) ⟶ N(V ×_Y X)` is bijective, the base-changed chart
representing `V ×_Y X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.bijective_modulePushforwardCounitApp_baseChangeChartDiagram
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    Function.Bijective
      (Stacks.AlgebraicGeometry.Space.modulePushforwardCounitApp B S hS f N (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS f hf V)) :=
  Stacks.AlgebraicGeometry.Space.bijective_modulePushforwardCounitApp_of_isPullback B S hS f N _ (hf.isPullback V.obj.hom)

/-- The map of sections `(f_*N)(V) ⟶ Γ(V ×_Y X, N|_{V ×_Y X})`. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (x : ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj N).val.obj (op V)) :
    Γ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj N, ⊤) :=
  N.val.map (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X _ ⊤).op
    (Stacks.AlgebraicGeometry.Space.modulePushforwardCounitApp B S hS f N (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS f hf V) x)

/-- The map of sections `(f_*N)(V) ⟶ Γ(V ×_Y X, N|_{V ×_Y X})` is bijective. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.bijective_chartBaseChangeSectionsMap (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    Function.Bijective (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V N) :=
  (ConcreteCategory.bijective_of_isIso
    (N.val.presheaf.mapIso (asIso (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X
      ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) ⊤)).op).hom).comp
    (Stacks.AlgebraicGeometry.Space.C1573.bijective_modulePushforwardCounitApp_baseChangeChartDiagram B S hS f hf V N)

/-- The canonical map of sections into the global sections of the chart restriction is natural in
the module. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap_naturality {N N' : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property}
    (φ : N ⟶ N')
    (x : ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj N).val.obj (op V)) :
    Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V N'
        (((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).map φ).val.app (op V) x) =
      ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).map φ).app ⊤
        (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V N x) := by
  have h1 := Stacks.AlgebraicGeometry.Space.modulePushforwardCounitApp_map B S hS f φ (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS f hf V) x
  have h2 := PresheafOfModules.naturality_apply φ.val
    (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) ⊤).op
    (Stacks.AlgebraicGeometry.Space.modulePushforwardCounitApp B S hS f N (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS f hf V) x)
  exact (congrArg (N'.val.map (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X
    ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) ⊤).op) h1).trans h2.symm

/-- The canonical map of sections into the global sections of the chart restriction is
additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap_add (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (x y : ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj N).val.obj (op V)) :
    Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V N (x + y) =
      Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V N x +
        Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V N y :=
  (congrArg (N.val.restrictₛₗ (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X
    ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) ⊤).op)
    (Stacks.AlgebraicGeometry.Space.modulePushforwardCounitApp_add B S hS f N (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS f hf V) x y)).trans
    (map_add _ _ _)

/-- The pullback of a function on `V` to the chart cut out by `⊤` along the chart diagram of the
base change is its pullback along `f_V`, read through `Γ(⊤, ⊤) ≅ Γ(V ×_Y X, ⊤)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartRestrict_chartDiagramPullback_baseChangeChartDiagram
    (r : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property V) :
    Stacks.AlgebraicGeometry.Space.chartRestrict (hF := X.property) (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X
        ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) ⊤)
      (Stacks.AlgebraicGeometry.Space.chartDiagramPullback B S hS f (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS f hf V) r) =
    Stacks.AlgebraicGeometry.Space.chartSectionsRingHom B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) ⊤
      ((Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V).appTop r) := by
  have h : (⊤ : (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).Opens).ι.appTop =
      (⊤ : (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).Opens).topIso.inv := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv]
    exact congrArg (fun k => (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).presheaf.map
      (Quiver.Hom.op k)) (Subsingleton.elim _ _)
  exact congrArg (fun k => k.hom ((Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V).appTop r)) h

/-- The canonical map of sections into the global sections of the chart restriction is
semilinear along pullback of functions by `f_V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap_smul (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (r : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property V)
    (x : ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj N).val.obj (op V)) :
    Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V N (r • x) =
      (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V).appTop r •
        Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V N x := by
  refine (congrArg (N.val.restrictₛₗ (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X
    ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) ⊤).op)
    (Stacks.AlgebraicGeometry.Space.modulePushforwardCounitApp_smul B S hS f N (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS f hf V) r x)).trans
    ?_
  refine (LinearMap.map_smulₛₗ _ _ _).trans ?_
  exact congrArg (· • _) (Stacks.AlgebraicGeometry.Space.C1573.chartRestrict_chartDiagramPullback_baseChangeChartDiagram B S hS f hf V r)

/-- The ring of functions on an étale chart, read as the ring of global functions on its scheme;
this is the identity. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.C1573.chartRingOfTop {Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Z.obj) :
    Γ(Stacks.AlgebraicGeometry.Space.chartScheme A, ⊤) →+* Stacks.AlgebraicGeometry.Space.chartRing B S hS Z.obj Z.property A :=
  RingHom.id _

/-- The sections of an `𝒪_Z`-module over an étale chart, as a module over the global functions
of the chart scheme. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.C1573.chartSectionsTop {Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Z.obj) :
    Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Z.obj Z.property ⥤ ModuleCat.{u} Γ(Stacks.AlgebraicGeometry.Space.chartScheme A, ⊤) :=
  SheafOfModules.evaluation _ (op A) ⋙ ModuleCat.restrictScalars (Stacks.AlgebraicGeometry.Space.C1573.chartRingOfTop B S hS A)

/-- **The sections of `f_*N` over `V` are the global sections of the direct image along `f_V` of
the chart restriction of `N` to `V ×_Y X`**, linearly over `Γ(V, 𝒪_V)`. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsEquiv (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    (Stacks.AlgebraicGeometry.Space.C1573.chartSectionsTop B S hS V).obj ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj N) ≃ₗ[Γ(Stacks.AlgebraicGeometry.Space.chartScheme V, ⊤)]
      Γ((Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)).obj
          ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj N), ⊤) :=
  LinearEquiv.ofBijective
    (({ toFun := Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V N
        map_add' := Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap_add B S hS f hf V N
        map_smul' := fun r x => Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap_smul B S hS f hf V N r x } :
      (Stacks.AlgebraicGeometry.Space.C1573.chartSectionsTop B S hS V).obj ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj N) →ₗ[Γ(Stacks.AlgebraicGeometry.Space.chartScheme V, ⊤)]
        Γ((Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)).obj
          ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj N), ⊤)))
    (Stacks.AlgebraicGeometry.Space.C1573.bijective_chartBaseChangeSectionsMap B S hS f hf V N)

/-- The identification `chartBaseChangeSectionsEquiv` is given by
`chartBaseChangeSectionsMap`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsEquiv_apply (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (x : ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj N).val.obj (op V)) :
    Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsEquiv B S hS f hf V N x =
      Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V N x :=
  rfl

section Ideal

variable (J : (SheafOfModules.unit
    ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))).Submodule)

/-- The ideal of global functions on the chart scheme of `V` given by the sections of `J` over
`V`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal : Ideal Γ(Stacks.AlgebraicGeometry.Space.chartScheme V, ⊤) :=
  Stacks.AlgebraicGeometry.Space.chartIdeal B S hS Y J V

/-- The ring map of global functions along the open immersion of `W` followed by `f_V` is the
pullback of functions along the morphism of charts of the chart diagram of `W`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartSectionsRestrict_comp_chartIdealPullbackHom
    (W : (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).Opens)
    (r : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property V) :
    Stacks.AlgebraicGeometry.Space.chartSectionsRestrict B S hS X (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X _ W)
        (Stacks.AlgebraicGeometry.Space.chartIdealPullbackHom B S hS f hf V r) =
      (W.ι ≫ Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V).appTop r := by
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- **The inverse image of the ideal sheaf `J(V)~` along `f_V`, over an affine open `W` of the
chart scheme of `V ×_Y X`, is the ideal of sections of the inverse-image ideal `f⁻¹J · 𝒪_X` over
the étale chart `W` cuts out**, read through `Γ(W, ⊤) ≅ Γ(V ×_Y X, W)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.map_chartSectionsRingHom_ideal_comap [IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V)]
    (hJ : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts J.toSheafOfModules)
    (W : (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).Opens) (hW : IsAffineOpen W) :
    Ideal.map (Stacks.AlgebraicGeometry.Space.chartSectionsRingHom B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) W)
        (((Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J)).comap
          (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)).ideal ⟨W, hW⟩) =
      Stacks.AlgebraicGeometry.Space.chartIdeal B S hS X (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J)
        (Stacks.AlgebraicGeometry.Space.openChartOfComparison B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) W) := by
  have : IsAffine W.toScheme := hW
  have h1 := Stacks.IdealSheaf.ideal_comap_ι_top
    ((Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J)).comap
      (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)) hW (isAffineOpen_top W.toScheme)
  rw [← Scheme.IdealSheafData.comap_comp,
    Stacks.IdealSheaf.ideal_comap_top_of_isAffine, Stacks.Coherent.ofIdealTop_ideal_top] at h1
  change Ideal.map W.topIso.inv.hom _ = _
  rw [← h1]
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.Space.C1573.pullbackIdealSubsheaf_obj_of_isAffine B S hS f hf J hJ V ‹_›
    (Stacks.AlgebraicGeometry.Space.openChartOfComparison B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) W)
    (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X _ W) hW).symm
  rw [Ideal.map_map]
  exact congrArg (fun φ => Ideal.map φ (Stacks.AlgebraicGeometry.Space.chartIdeal B S hS Y J V))
    (RingHom.ext fun r => (Stacks.AlgebraicGeometry.Space.C1573.chartSectionsRestrict_comp_chartIdealPullbackHom B S hS f hf V W r).symm)

end Ideal

end BaseChange

end AlgebraicGeometry.Space
