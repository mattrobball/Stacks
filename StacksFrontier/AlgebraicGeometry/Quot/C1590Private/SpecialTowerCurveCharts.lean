module

public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.SpecialTowerDescent
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.SpecialTowerSpecTower
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.TwoChartEtaleCovers
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.TwoChartTowerEffective
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.TwoChartDatumThickening
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.CurvesFormalEffective
public import StacksFrontier.AlgebraicGeometry.FormalSpace.LiftAlongAffineStages

/-!
# Local effectivity data for towers of families of curves

Let `Wₙ ⟶ V` be an étale limit tower (`AlgebraicGeometry.C1590Private.IsEtaleLimitTower`) whose
first level is locally Noetherian and whose levels are square-zero thickenings of the first, and
let `y₀ → y₁ → ⋯` be families of curves over the levels, the transition morphisms lying over those
of the tower. This file produces local effectivity data for the tower
(`AlgebraicGeometry.C1590Private.TowerChartData`): an étale covering of `V` by affines `Qᵢ`,
families of curves `Ŷᵢ` over `Qᵢ`, and compatible morphisms from the restricted levels to the `Ŷᵢ`.
This is the chart step of piece (G) of the special-tower route to Stacks 0D5A; the descent of the
local limit families is `AlgebraicGeometry.C1590Private.TowerChartData.towerIsEffective`.

## The construction, around a point of `W₀`

* Piece (C) (`AlgebraicGeometry.C1590Private.hasTwoChartEtaleCovers`) gives an affine étale chart
  `U ⟶ W₀` through the point, over which `y₀` is a scheme `Z` with a good two-chart datum.
* The chart lifts to an affine `Q` étale over `V` with `U = Q ×_V W₀` (Stacks 039R,
  `AlgebraicGeometry.FormalSpace.exists_isPullback_affine_etale_lift_of_isThickening`).
* The chosen base changes `yₙ|_{Q ×_V Wₙ}` form a tower of families over an étale limit tower over
  `Q`; the first is `Z`, so all of them are schemes (Stacks 05ZR,
  `AlgebraicGeometry.CurveFamily.isRepresentable_total_of_hom`).
* Their rings `R'ₙ = Γ(Q ×_V Wₙ)` form a tower with surjective transition maps, square-zero kernels
  over `R'₀` (by the pushout along the étale `Q ⟶ V`) and Noetherian `R'₀`; the datum moves to the
  first level by (D) along an isomorphism. Piece (E)
  (`AlgebraicGeometry.C1590Private.twoChartTowerEffective`) gives a flat proper
  `Y ⟶ Spec (lim R'ₙ)` restricting to the levels, and `lim R'ₙ = Γ(Q)` because the tower is an
  étale limit tower.
* `Y ⟶ Q` is a family of curves: its fibres are homeomorphic to those of the first level.

## Main results

* `AlgebraicGeometry.C1590Private.nonempty_towerChartData_curves`.
* `AlgebraicGeometry.C1590Private.TowerCharts.exists_limit_chart`: the limit family over one
  chart.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Functor
open _root_.Stacks.Deformation.Artin.SquareZeroTower

universe u

namespace AlgebraicGeometry.C1590Private

/-! ### The scheme of a family of curves whose total space is a scheme -/

namespace CurveFamilyScheme

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hZ : B.Contains Stacks.AlgebraicGeometry.integerBase}

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ

variable {x : Stacks.AlgebraicGeometry.CurveFamily B hZ} (hx : x.total.obj.IsRepresentable)

/-- The identification of the algebraic space of `CurveFamily.totalSite hx` with the total
space. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso : Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.CurveFamily.totalSite hx) ≅ x.total :=
  ObjectProperty.isoMk _ (Stacks.AlgebraicGeometry.CurveFamily.totalSiteIso hx)

/-- `totalSpaceIso` lies over the projection of the total space to the base. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso_hom_toBase :
    (Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso hx).hom ≫ x.toBase = Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.CurveFamily.totalSiteToBase hx) :=
  ObjectProperty.hom_ext _ (Stacks.AlgebraicGeometry.CurveFamily.yoneda_map_totalSiteToBase hx).symm

/-- The total space of `x` is the base change of `CurveFamily.totalSite hx` along the identity
of the base. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.isPullback_totalSpaceIso :
    IsPullback (Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso hx).hom (Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.CurveFamily.totalSiteToBase hx)) x.toBase
      (Stacks.AlgebraicGeometry.schemeSpaceMap (𝟙 x.base)) := by
  have : IsIso (Stacks.AlgebraicGeometry.schemeSpaceMap (𝟙 x.base)) :=
    inferInstanceAs (IsIso ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase hZ).map (𝟙 _)))
  refine IsPullback.of_horiz_isIso ⟨ObjectProperty.hom_ext _ ?_⟩
  change (Stacks.AlgebraicGeometry.CurveFamily.totalSiteIso hx).hom ≫ x.toBase.hom =
    yoneda.map (Stacks.AlgebraicGeometry.CurveFamily.totalSiteToBase hx) ≫ yoneda.map (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Stacks.AlgebraicGeometry.CurveFamily.yoneda_map_totalSiteToBase]
  exact (Category.comp_id _).symm

/-- The fibres of the scheme of a family of curves over its base have dimension at most `1`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.topologicalKrullDim_fiber_totalSiteToBase_le (s : (𝒯).obj x.base) :
    topologicalKrullDim (((𝒯).map (Stacks.AlgebraicGeometry.CurveFamily.totalSiteToBase hx)).fiber s) ≤
      ((1 : ℕ) : WithBot ℕ∞) :=
  x.topologicalKrullDim_fiber_toScheme_map_le_of_isPullback (Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.isPullback_totalSpaceIso hx)
    (by rw [CategoryTheory.Functor.map_id]; infer_instance) s

variable {x' : Stacks.AlgebraicGeometry.CurveFamily B hZ} (hx' : x'.total.obj.IsRepresentable) (φ : x ⟶ x')

/-- `totalSpaceIso` is natural in morphisms of families of curves. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso_hom_totalMap :
    (Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso hx).hom ≫ φ.totalMap =
      Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.CurveFamily.totalSiteMap hx' hx φ) ≫ (Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso hx').hom :=
  ObjectProperty.hom_ext _ (by
    change (Stacks.AlgebraicGeometry.CurveFamily.totalSiteIso hx).hom ≫ φ.totalMap.hom =
      yoneda.map (Stacks.AlgebraicGeometry.CurveFamily.totalSiteMap hx' hx φ) ≫ (Stacks.AlgebraicGeometry.CurveFamily.totalSiteIso hx').hom
    simp only [Stacks.AlgebraicGeometry.CurveFamily.yoneda_map_totalSiteMap, Category.assoc, Iso.inv_hom_id,
      Category.comp_id])

end CurveFamilyScheme

/-- The base ring map of `f ≫ Y.toSpecΓ` is `f` on global sections. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.baseOfSpec_comp_toSpecΓ {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Stacks.AlgebraicGeometry.C1590Private.TwoChartDatum.baseOfSpec (X := X) (R := Γ(Y, ⊤)) (f ≫ Y.toSpecΓ) = f.appTop.hom := by
  ext r
  simp only [Stacks.AlgebraicGeometry.C1590Private.TwoChartDatum.baseOfSpec, Scheme.Hom.comp_appTop, RingHom.comp_apply]
  rw [← CommRingCat.comp_apply, Scheme.toSpecΓ_appTop,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]


/-- **Fibre dimensions along a thickening.** In a commutative square `j ≫ g = h₀ ≫ a` with `j` a
surjective embedding and `a` bijective on points (as for the base change of a thickening), the
fibres of `g` are homeomorphic to those of `h₀`, so a bound on the dimension of the fibres of `h₀`
bounds those of `g`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.topologicalKrullDim_fiber_le_of_comm {X₀ Y S₀ S : Scheme.{u}} (j : X₀ ⟶ Y) (h₀ : X₀ ⟶ S₀)
    (g : Y ⟶ S) (a : S₀ ⟶ S) (hw : j ≫ g = h₀ ≫ a) (hj : Topology.IsEmbedding j)
    (hjs : Function.Surjective j) (ha : Function.Injective a) (has : Function.Surjective a)
    {d : WithBot ℕ∞} (hfib : ∀ s₀, topologicalKrullDim (h₀.fiber s₀) ≤ d) (s : S) :
    topologicalKrullDim (g.fiber s) ≤ d := by
  obtain ⟨s₀, rfl⟩ := has s
  have hw' : ∀ x, g (j x) = a (h₀ x) := fun x => by
    rw [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply]
  have himage : j '' (h₀ ⁻¹' {s₀}) = g ⁻¹' {a s₀} := by
    ext z
    obtain ⟨x, rfl⟩ := hjs z
    simp only [hj.injective.mem_set_image, Set.mem_preimage, Set.mem_singleton_iff, hw', ha.eq_iff]
  calc topologicalKrullDim (g.fiber (a s₀))
      = topologicalKrullDim (g ⁻¹' {a s₀}) :=
        IsHomeomorph.topologicalKrullDim_eq _ (g.fiberHomeo _).isHomeomorph
    _ = topologicalKrullDim (j '' (h₀ ⁻¹' {s₀})) := by rw [himage]
    _ = topologicalKrullDim (h₀ ⁻¹' {s₀}) :=
        (IsHomeomorph.topologicalKrullDim_eq _ (hj.homeomorphImage _).isHomeomorph).symm
    _ = topologicalKrullDim (h₀.fiber s₀) :=
        (IsHomeomorph.topologicalKrullDim_eq _ (h₀.fiberHomeo _).isHomeomorph).symm
    _ ≤ d := hfib s₀

/-! ### The base change of a tower of families of curves to an affine étale chart of its top -/

namespace TowerCharts

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hZ : B.Contains Stacks.AlgebraicGeometry.integerBase}

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ

/-- Pullback squares along an equality of corners. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_eqToHom_comp {C : Type*} [Category C] {P P' X Y Z : C} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (hP : P' = P) :
    IsPullback (eqToHom hP ≫ fst) (eqToHom hP ≫ snd) f g := by
  subst hP
  simpa using h

/-- A commuting square of composites of a tower's transition maps. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.towerToLevel_comm {W W' : ℕ → Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {ℓ : ∀ n, W n ⟶ W (n + 1)}
    {c : ∀ n, W' n ⟶ W' (n + 1)} (b : ∀ n, W' n ⟶ W n) (h : ∀ n, c n ≫ b (n + 1) = b n ≫ ℓ n)
    (n : ℕ) : Stacks.AlgebraicGeometry.C1590Private.towerToLevel c n ≫ b n = b 0 ≫ Stacks.AlgebraicGeometry.C1590Private.towerToLevel ℓ n := by
  induction n with
  | zero => simp [Stacks.AlgebraicGeometry.C1590Private.towerToLevel]
  | succ n ih => rw [Stacks.AlgebraicGeometry.C1590Private.towerToLevel, Category.assoc, h n, ← Category.assoc, ih, Category.assoc]; rfl

variable [(Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsFibered]
  {V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {y : ℕ → Stacks.AlgebraicGeometry.CurveFamily B hZ}
  {κ : ∀ n, (y n).base ⟶ V} {ℓ : ∀ n, (y n).base ⟶ (y (n + 1)).base}
  (hW : Stacks.AlgebraicGeometry.C1590Private.IsEtaleLimitTower (fun n => (y n).base) κ ℓ)
  (t : ∀ n, y n ⟶ y (n + 1)) (ht : ∀ n, (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsHomLift (ℓ n) (t n))
  {Q : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} (e : Q ⟶ V)

variable (κ) in
/-- The chosen base change of the `n`-th member of the tower to `Q ×_V Wₙ`. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev (n : ℕ) : Stacks.AlgebraicGeometry.CurveFamily B hZ :=
  (Stacks.CategoryTheory.Functor.pullbackFiber (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) ⟨y n, rfl⟩ (pullback.snd e (κ n))).val

variable (κ) in
/-- The base of the `n`-th level of the base change is `Q ×_V Wₙ`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev_base (n : ℕ) : (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base = pullback e (κ n) :=
  (Stacks.CategoryTheory.Functor.pullbackFiber (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) ⟨y n, rfl⟩ (pullback.snd e (κ n))).property

variable (κ) in
/-- The chosen cartesian morphism from the base change to the `n`-th member. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ (n : ℕ) : Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n ⟶ y n :=
  IsPreFibered.pullbackMap (p := Stacks.AlgebraicGeometry.curvesProjectionOver B hZ)
    (rfl : (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).obj (y n) = (y n).base) (pullback.snd e (κ n))

/-- `levπ` is cartesian. -/
instance _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ_isCartesian (n : ℕ) :
    (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsCartesian (pullback.snd e (κ n)) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n) :=
  IsPreFibered.pullbackMap.IsCartesian _ _

/-- `levπ` lies over the second projection of `Q ×_V Wₙ`. -/
instance _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ_isHomLift (n : ℕ) :
    (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsHomLift (pullback.snd e (κ n)) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n) :=
  (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ_isCartesian e n).toIsHomLift

/-- `levπ` is strongly cartesian. -/
instance _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ_isStronglyCartesian (n : ℕ) :
    (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsStronglyCartesian (pullback.snd e (κ n)) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n) :=
  IsFibered.isStronglyCartesian_of_isCartesian _ _ _

omit [(Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsFibered] in
/-- The base map of a morphism of families of curves lying over `g` is `g`, up to the
identifications of the bases. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.baseMap_of_isHomLift {x x' : Stacks.AlgebraicGeometry.CurveFamily B hZ} {T T' : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ}
    (g : T ⟶ T') (φ : x ⟶ x') [(Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsHomLift g φ] (hx : x.base = T)
    (hx' : x'.base = T') :
    φ.baseMap = eqToHom hx ≫ g ≫ eqToHom hx'.symm :=
  IsHomLift.fac' (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) g φ

/-- The base map of `levπ` is the second projection of `Q ×_V Wₙ`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ_baseMap (n : ℕ) :
    (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n).baseMap = eqToHom (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev_base κ e n) ≫ pullback.snd e (κ n) := by
  simpa using Stacks.AlgebraicGeometry.C1590Private.TowerCharts.baseMap_of_isHomLift (pullback.snd e (κ n)) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev_base κ e n) rfl

omit [(Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsFibered] in
include ht in
/-- The base map of a transition morphism of the tower of families is the transition map of the
base tower. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.t_baseMap (n : ℕ) : (t n).baseMap = ℓ n := by
  have := ht n
  simpa using Stacks.AlgebraicGeometry.C1590Private.TowerCharts.baseMap_of_isHomLift (ℓ n) (t n) rfl rfl

omit [(Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsFibered] in
include hW in
/-- The second projections of the base changes commute with the transition maps. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.snd_comp_ℓ (n : ℕ) :
    pullback.snd e (κ n) ≫ ℓ n = Stacks.AlgebraicGeometry.C1590Private.towerPullbackMap hW e n ≫ pullback.snd e (κ (n + 1)) := by
  simp [Stacks.AlgebraicGeometry.C1590Private.towerPullbackMap]

/-- The transition maps of the base change of the tower. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT (n : ℕ) : Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n ⟶ Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e (n + 1) :=
  haveI := ht n
  IsStronglyCartesian.map (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) (pullback.snd e (κ (n + 1)))
    (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e (n + 1)) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.snd_comp_ℓ hW e n)
    (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n ≫ t n)

/-- `levT` lies over the transition map of the base change of the base tower. -/
instance _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_isHomLift (n : ℕ) :
    (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsHomLift (Stacks.AlgebraicGeometry.C1590Private.towerPullbackMap hW e n) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n) := by
  have := ht n
  unfold Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT
  infer_instance

/-- `levT` commutes with the projections `levπ` and the transition morphisms of the tower. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_fac (n : ℕ) : Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n ≫ Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e (n + 1) = Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n ≫ t n := by
  have := ht n
  unfold Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT
  exact IsStronglyCartesian.fac _ _ _ _ _

/-- `levT` is the unique morphism over the transition map of the base change commuting with the
projections `levπ`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_uniq (n : ℕ) (w : Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n ⟶ Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e (n + 1))
    [(Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsHomLift (Stacks.AlgebraicGeometry.C1590Private.towerPullbackMap hW e n) w]
    (hw : w ≫ Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e (n + 1) = Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n ≫ t n) :
    w = Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n := by
  have := ht n
  exact IsStronglyCartesian.map_uniq _ _ _ _ _ w hw

variable (κ) in
/-- The projection of the `n`-th level of the base change to `Q`. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA (n : ℕ) : (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base ⟶ Q := eqToHom (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev_base κ e n) ≫ pullback.fst e (κ n)

/-- The base map of `levT` is the transition map of the base change of the base tower. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_baseMap (n : ℕ) : (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n).baseMap =
    eqToHom (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev_base κ e n) ≫ Stacks.AlgebraicGeometry.C1590Private.towerPullbackMap hW e n ≫ eqToHom (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev_base κ e (n + 1)).symm :=
  Stacks.AlgebraicGeometry.C1590Private.TowerCharts.baseMap_of_isHomLift _ _ (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev_base κ e n) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev_base κ e (n + 1))

/-- The transition maps of the bases of the levels commute with the projections to `Q`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_baseMap_levA (n : ℕ) :
    (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n).baseMap ≫ Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e (n + 1) = Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e n := by
  simp [Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_baseMap, Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA, Stacks.AlgebraicGeometry.C1590Private.towerPullbackMap]

/-- The transition maps of the bases of the levels commute with the base maps of `levπ`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_baseMap_levπ (n : ℕ) :
    (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n).baseMap ≫ (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e (n + 1)).baseMap = (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n).baseMap ≫ ℓ n := by
  have h := congrArg Stacks.AlgebraicGeometry.CurveFamily.Hom.baseMap (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_fac hW t ht e n)
  rw [← Stacks.AlgebraicGeometry.C1590Private.TowerCharts.t_baseMap t ht n]
  exact h

/-- The base of the `n`-th level is the pullback of `e` and `κ n`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_lev (n : ℕ) : IsPullback (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e n) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n).baseMap e (κ n) := by
  rw [Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ_baseMap]
  exact Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_eqToHom_comp (IsPullback.of_hasPullback e (κ n)) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev_base κ e n)

attribute [local instance] Stacks.AlgebraicGeometry.Space.preservesLimitsOfShape_walkingCospan_toScheme

/-- `isPullback_lev` on underlying schemes. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_lev_toScheme (n : ℕ) :
    IsPullback ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e n)) ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n).baseMap) ((𝒯).map e)
      ((𝒯).map (κ n)) :=
  (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_lev e n).map 𝒯

/-- The base change of the tower to an affine `Q` étale over its top is an étale limit tower over
`Q`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isEtaleLimitTower_lev (he : Etale ((𝒯).map e)) (hQ : IsAffine ((𝒯).obj Q)) :
    Stacks.AlgebraicGeometry.C1590Private.IsEtaleLimitTower (fun n => (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e)
      (fun n => (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n).baseMap) :=
  hW.of_isPullback e he hQ _ _ _ _ (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_lev_toScheme e) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_baseMap_levA hW t ht e)
    (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_baseMap_levπ hW t ht e)

/-! #### The first level is the chart -/

section Chart

variable {U Z : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {φ : U ⟶ (y 0).base} {qZ : Z ⟶ U}
  {pZ : Stacks.AlgebraicGeometry.schemeSpace Z ⟶ (y 0).total}
  (hpbZ : IsPullback pZ (Stacks.AlgebraicGeometry.schemeSpaceMap qZ) (y 0).toBase (Stacks.AlgebraicGeometry.schemeSpaceMap φ))
  {b : U ⟶ Q} (hb : IsPullback b φ e (κ 0))

/-- The base of the first level of the base change is the chart `U`. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levIso0 : (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e 0).base ≅ U := (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_lev e 0).isoIsPullback _ _ hb

/-- `levIso0` is compatible with the maps to the first level of the tower. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levIso0_hom_φ : (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levIso0 e hb).hom ≫ φ = (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e 0).baseMap :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- `levIso0` is compatible with the maps to `Q`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levIso0_hom_b : (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levIso0 e hb).hom ≫ b = Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e 0 :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

include hpbZ in
/-- The chart scheme `Z` is the base change of `y₀` along the base map of `levπ κ e 0`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_chart0 :
    IsPullback pZ (Stacks.AlgebraicGeometry.schemeSpaceMap qZ ≫ Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levIso0 e hb).inv) (y 0).toBase
      (Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e 0).baseMap) := by
  refine hpbZ.of_iso (Iso.refl _) (Iso.refl _)
    ((Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase hZ).mapIso (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levIso0 e hb)).symm (Iso.refl _)
    (by simp) (by rw [Iso.refl_hom, Category.id_comp]; rfl) (by simp) ?_
  rw [← Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levIso0_hom_φ e hb]
  change (Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase hZ).map φ ≫ 𝟙 _ =
    (Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase hZ).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levIso0 e hb).inv ≫
      (Stacks.AlgebraicGeometry.schemeSpaceFunctor B Stacks.AlgebraicGeometry.integerBase hZ).map ((Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levIso0 e hb).hom ≫ φ)
  rw [← Functor.map_comp, Iso.inv_hom_id_assoc, Category.comp_id]

/-- The total space of the first level of the base change is the chart scheme `Z`. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.totalIso0 : Stacks.AlgebraicGeometry.schemeSpace Z ≅ (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e 0).total :=
  (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_chart0 e hpbZ hb).isoIsPullback _ _ (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e 0).cartesian

/-- `totalIso0` is compatible with the projections to the bases. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.totalIso0_hom_toBase :
    (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.totalIso0 e hpbZ hb).hom ≫ (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e 0).toBase =
      Stacks.AlgebraicGeometry.schemeSpaceMap qZ ≫ Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levIso0 e hb).inv :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

include hpbZ hb in
/-- The total space of the first level of the base change is representable. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isRepresentable_lev_zero : (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e 0).total.obj.IsRepresentable :=
  have : (yoneda.obj Z).IsRepresentable := inferInstance
  isRepresentable_of_natIso (yoneda.obj Z) ((ObjectProperty.ι _).mapIso (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.totalIso0 e hpbZ hb))

include hW t ht hpbZ hb in
/-- The total spaces of all levels of the base change are representable: each level is a
thickening of the first. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isRepresentable_lev (he : Etale ((𝒯).map e)) (hQ : IsAffine ((𝒯).obj Q)) (n : ℕ) :
    (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).total.obj.IsRepresentable := by
  induction n with
  | zero => exact Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isRepresentable_lev_zero e hpbZ hb
  | succ n ih =>
    exact Stacks.AlgebraicGeometry.CurveFamily.isRepresentable_total_of_hom (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n)
      ((Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isEtaleLimitTower_lev hW t ht e he hQ).isThickening_ℓ n) ih

end Chart

/-! #### The tower of rings and of schemes over the levels -/

section Tower

variable (κ) in
/-- The ring of global sections of the `n`-th level of the base change. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringLev (n : ℕ) : Type u := Γ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base, ⊤)

/-- The transition maps of the rings of the levels. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringT (n : ℕ) : Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringLev κ e (n + 1) →+* Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringLev κ e n :=
  ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n).baseMap).appTop.hom

/-- The composite of the transition maps of the rings is the map on global sections of the
composite of the transition maps of the bases. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.toBase_ringT (n : ℕ) :
    toBase (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringT hW t ht e) n =
      ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.towerToLevel (fun n => (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n).baseMap) n)).appTop.hom := by
  induction n with
  | zero =>
    simp only [Stacks.AlgebraicGeometry.C1590Private.towerToLevel, CategoryTheory.Functor.map_id]
    rfl
  | succ n ih =>
    ext r
    simp only [toBase_succ, Stacks.AlgebraicGeometry.C1590Private.towerToLevel, Functor.map_comp, Scheme.Hom.comp_appTop,
      CommRingCat.hom_comp, RingHom.comp_apply, ih]
    rfl

/-- The composite transition maps of the bases of the levels commute with the base maps of
`levπ`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.towerToLevel_levπ (n : ℕ) :
    Stacks.AlgebraicGeometry.C1590Private.towerToLevel (fun n => (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n).baseMap) n ≫ (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n).baseMap =
      (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e 0).baseMap ≫ Stacks.AlgebraicGeometry.C1590Private.towerToLevel ℓ n :=
  Stacks.AlgebraicGeometry.C1590Private.TowerCharts.towerToLevel_comm (fun n => (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n).baseMap) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_baseMap_levπ hW t ht e) n

/-- The first level sits in the `n`-th as the base change of `W₀ ⟶ Wₙ`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_towerToLevel (he : Etale ((𝒯).map e)) (hQ : IsAffine ((𝒯).obj Q)) (n : ℕ) :
    IsPullback ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.towerToLevel (fun n => (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n).baseMap) n))
      ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e 0).baseMap) ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n).baseMap)
      ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.towerToLevel ℓ n)) := by
  refine IsPullback.of_right ?_ (by rw [← Functor.map_comp, ← Functor.map_comp,
    Stacks.AlgebraicGeometry.C1590Private.TowerCharts.towerToLevel_levπ]) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_lev_toScheme e n)
  rw [← Functor.map_comp, ← Functor.map_comp,
    (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isEtaleLimitTower_lev hW t ht e he hQ).towerToLevel_comp n, hW.towerToLevel_comp n]
  exact Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_lev_toScheme e 0

/-- The transition maps of the rings of the levels are surjective. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringT_surjective (haff : ∀ n, IsAffine ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base))
    (he : Etale ((𝒯).map e)) (hQ : IsAffine ((𝒯).obj Q)) (n : ℕ) :
    Function.Surjective (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringT hW t ht e n) := by
  have := haff (n + 1)
  have := ((Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isEtaleLimitTower_lev hW t ht e he hQ).isThickening_ℓ n).1
  exact (IsClosedImmersion.isAffine_surjective_of_isAffine _).2

/-- The kernels of the maps from the rings of the levels to the first one are square-zero. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ker_toBase_ringT_sq (haff : ∀ n, IsAffine ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base))
    (haffW : ∀ n, IsAffine ((𝒯).obj (y n).base)) (he : Etale ((𝒯).map e))
    (hQ : IsAffine ((𝒯).obj Q))
    (hsq : ∀ n, RingHom.ker ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.towerToLevel ℓ n)).appTop.hom ^ 2 = ⊥) (n : ℕ) :
    RingHom.ker (toBase (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringT hW t ht e) n) ^ 2 = ⊥ := by
  have := haff n
  have := haffW n
  have := haffW 0
  rw [Stacks.AlgebraicGeometry.C1590Private.TowerCharts.toBase_ringT]
  have hpo := isPushout_appTop_of_isPullback (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_towerToLevel hW t ht e he hQ n)
  have := (hW.isThickening_towerToLevel n).1
  obtain ⟨-, hker⟩ := Stacks.AlgebraicGeometry.C1590Private.surjective_and_ker_eq_of_isPushout hpo
    (IsClosedImmersion.isAffine_surjective_of_isAffine _).2
  rw [hker, ← Ideal.map_pow, hsq n, Ideal.map_bot]

/-- The ring of the first level is Noetherian. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isNoetherianRing_ringLev_zero (he : Etale ((𝒯).map e))
    (hnoeth : IsLocallyNoetherian ((𝒯).obj (y 0).base))
    (haff0 : IsAffine ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e 0).base)) : IsNoetherianRing (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringLev κ e 0) := by
  have : Etale ((𝒯).map e) := he
  have : Etale ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e 0).baseMap) :=
    MorphismProperty.of_isPullback (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_lev_toScheme e 0) he
  have : IsLocallyNoetherian ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e 0).base) :=
    LocallyOfFiniteType.isLocallyNoetherian ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e 0).baseMap)
  exact IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩

variable (hrep : ∀ n, (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).total.obj.IsRepresentable)

variable (κ) in
/-- The scheme of the `n`-th level of the base change. -/
abbrev _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeLev (n : ℕ) : Scheme.{u} := (𝒯).obj (Stacks.AlgebraicGeometry.CurveFamily.totalSite (hrep n))

variable (κ) in
/-- The structure morphism of the `n`-th level, to the spectrum of its ring. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ (n : ℕ) : Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeLev κ e hrep n ⟶ Spec (.of (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringLev κ e n)) :=
  (𝒯).map (Stacks.AlgebraicGeometry.CurveFamily.totalSiteToBase (hrep n)) ≫ ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base).toSpecΓ

/-- The transition maps of the schemes of the levels. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeι (n : ℕ) : Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeLev κ e hrep n ⟶ Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeLev κ e hrep (n + 1) :=
  (𝒯).map (Stacks.AlgebraicGeometry.CurveFamily.totalSiteMap (hrep (n + 1)) (hrep n) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n))

/-- Each level of schemes is the base change of the next along the map of spectra of the
transition map of rings. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_scheme (haff : ∀ n, IsAffine ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base)) (n : ℕ) :
    IsPullback (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeι hW t ht e hrep n) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ κ e hrep n) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ κ e hrep (n + 1))
      (Spec.map (CommRingCat.ofHom (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringT hW t ht e n))) := by
  have := haff n
  have := haff (n + 1)
  refine ((Stacks.AlgebraicGeometry.CurveFamily.isPullback_totalSite (hrep (n + 1)) (hrep n)
    (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n)).map 𝒯).paste_vert ?_
  exact IsPullback.of_vert_isIso ⟨Scheme.toSpecΓ_naturality _⟩

/-- The structure morphisms of the levels are flat. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.flat_schemeπ (haff : ∀ n, IsAffine ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base)) (n : ℕ) :
    Flat (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ κ e hrep n) := by
  have := haff n
  have := Stacks.AlgebraicGeometry.CurveFamily.flat_toScheme_map_totalSiteToBase (hrep n)
  unfold Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ
  infer_instance

/-- The structure morphisms of the levels are proper. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isProper_schemeπ (haff : ∀ n, IsAffine ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base)) (n : ℕ) :
    IsProper (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ κ e hrep n) := by
  have := haff n
  have := Stacks.AlgebraicGeometry.CurveFamily.isProper_toScheme_map_totalSiteToBase (hrep n)
  unfold Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ
  infer_instance

/-- The structure morphisms of the levels are locally of finite presentation. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.locallyOfFinitePresentation_schemeπ (haff : ∀ n, IsAffine ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base))
    (n : ℕ) : LocallyOfFinitePresentation (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ κ e hrep n) := by
  have := haff n
  have := Stacks.AlgebraicGeometry.CurveFamily.locallyOfFinitePresentation_toScheme_map_totalSiteToBase (hrep n)
  unfold Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ
  infer_instance

end Tower

/-! #### The good two-chart datum on the first level -/

section Datum

variable {U Z : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {φ : U ⟶ (y 0).base} {qZ : Z ⟶ U}
  {pZ : Stacks.AlgebraicGeometry.schemeSpace Z ⟶ (y 0).total}
  (hpbZ : IsPullback pZ (Stacks.AlgebraicGeometry.schemeSpaceMap qZ) (y 0).toBase (Stacks.AlgebraicGeometry.schemeSpaceMap φ))
  {b : U ⟶ Q} (hb : IsPullback b φ e (κ 0))
  (hrep : ∀ n, (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).total.obj.IsRepresentable)

/-- The chart scheme `Z` is the scheme of the first level. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.chartIso : Z ≅ Stacks.AlgebraicGeometry.CurveFamily.totalSite (hrep 0) :=
  Yoneda.fullyFaithful.preimageIso
    ((ObjectProperty.ι _).mapIso (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.totalIso0 e hpbZ hb) ≪≫ (Stacks.AlgebraicGeometry.CurveFamily.totalSiteIso (hrep 0)).symm)

/-- `chartIso` is compatible with the projections to the bases. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.chartIso_hom_hom :
    (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.chartIso e hpbZ hb hrep).hom ≫ Stacks.AlgebraicGeometry.CurveFamily.totalSiteToBase (hrep 0) =
      qZ ≫ (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levIso0 e hb).inv := by
  apply yoneda.map_injective
  rw [Functor.map_comp, Stacks.AlgebraicGeometry.CurveFamily.yoneda_map_totalSiteToBase, Functor.map_comp]
  have h1 : yoneda.map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.chartIso e hpbZ hb hrep).hom =
      (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.totalIso0 e hpbZ hb).hom.hom ≫ (Stacks.AlgebraicGeometry.CurveFamily.totalSiteIso (hrep 0)).inv :=
    Yoneda.fullyFaithful.map_preimage _
  have h2 := congrArg (fun k => k.hom) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.totalIso0_hom_toBase e hpbZ hb)
  rw [h1]
  exact ((Category.assoc _ _ _).trans
    (congrArg (fun k => (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.totalIso0 e hpbZ hb).hom.hom ≫ k) (Iso.inv_hom_id_assoc _ _))).trans h2

include hpbZ hb in
/-- **The good two-chart datum of the chart moves to the first level of the base change.** -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.exists_isGood_schemeLev_zero (haff : ∀ n, IsAffine ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base))
    (D : Stacks.AlgebraicGeometry.C1590Private.TwoChartDatum ((𝒯).obj Z)) (hD : D.IsGood ((𝒯).map qZ).appTop.hom) :
    ∃ D' : Stacks.AlgebraicGeometry.C1590Private.TwoChartDatum (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeLev κ e hrep 0),
      D'.IsGood (Stacks.AlgebraicGeometry.C1590Private.TwoChartDatum.baseOfSpec (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ κ e hrep 0)) := by
  have := haff 0
  set ε := Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levIso0 e hb
  let g : Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringLev κ e 0 →+* Γ((𝒯).obj U, ⊤) := ((𝒯).map ε.inv).appTop.hom
  have : IsIso ((𝒯).map ε.inv).appTop := inferInstanceAs (IsIso (((𝒯).map ε.inv).app ⊤))
  have hbij : Function.Bijective g := ConcreteCategory.bijective_of_isIso ((𝒯).map ε.inv).appTop
  have hker : RingHom.ker g = ⊥ := (RingHom.injective_iff_ker_eq_bot g).1 hbij.1
  have hker2 : RingHom.ker g ^ 2 = ⊥ := by rw [hker]; simp
  let πZ : (𝒯).obj Z ⟶ Spec (.of Γ((𝒯).obj U, ⊤)) := (𝒯).map qZ ≫ ((𝒯).obj U).toSpecΓ
  have : IsIso (Spec.map (CommRingCat.ofHom g)) :=
    inferInstanceAs (IsIso (Spec.map ((𝒯).map ε.inv).appTop))
  have hsq : IsPullback ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.chartIso e hpbZ hb hrep).hom) πZ (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ κ e hrep 0)
      (Spec.map (CommRingCat.ofHom g)) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    have h := Stacks.AlgebraicGeometry.C1590Private.TowerCharts.chartIso_hom_hom e hpbZ hb hrep
    change (𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.chartIso e hpbZ hb hrep).hom ≫ (𝒯).map (Stacks.AlgebraicGeometry.CurveFamily.totalSiteToBase (hrep 0)) ≫
      ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e 0).base).toSpecΓ = ((𝒯).map qZ ≫ ((𝒯).obj U).toSpecΓ) ≫
        Spec.map ((𝒯).map ε.inv).appTop
    rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
      Category.assoc, Scheme.toSpecΓ_naturality]
  have hflat := Stacks.AlgebraicGeometry.C1590Private.TowerCharts.flat_schemeπ e hrep haff 0
  have hDπ : D.IsGood (Stacks.AlgebraicGeometry.C1590Private.TwoChartDatum.baseOfSpec πZ) := by
    rw [Stacks.AlgebraicGeometry.C1590Private.baseOfSpec_comp_toSpecΓ]
    exact hD
  obtain ⟨D', hU', hV', h1, h2, h3, h4⟩ :=
    Stacks.AlgebraicGeometry.C1590Private.twoChartDatumLifts _ _ g hbij.2 hker2 _ _ πZ (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ κ e hrep 0) _ hsq hflat D hDπ
  exact ⟨D', (Stacks.AlgebraicGeometry.C1590Private.twoChartGoodOfThickening _ _ g hbij.2 hker2 _ _ πZ _ _ hsq hflat D D' hU' hV'
    h1 h2 h3 h4 hDπ).1⟩

end Datum

/-! #### The limit object over the chart -/

section Effective

/-- Global sections over `Q`, as compatible systems of sections over the levels. -/
def _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.limitRingHom : Γ((𝒯).obj Q, ⊤) →+* Stacks.Deformation.Artin.SquareZeroTower.limit (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringT hW t ht e) :=
  (RingHom.pi fun n => ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e n)).appTop.hom).codRestrict _ fun g n => by
    change Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringT hW t ht e n (((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e (n + 1))).appTop g) =
      ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e n)).appTop g
    rw [Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringT, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Functor.map_comp,
      Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_baseMap_levA]

/-- Global sections over `Q` are the limit of the rings of the levels. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.limitRingHom_bijective (he : Etale ((𝒯).map e)) (hQ : IsAffine ((𝒯).obj Q)) :
    Function.Bijective (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.limitRingHom hW t ht e) := by
  have hWQ := Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isEtaleLimitTower_lev hW t ht e he hQ
  have hid : Etale ((𝒯).map (𝟙 Q)) := by
    rw [CategoryTheory.Functor.map_id]; infer_instance
  have hpb : ∀ n, IsPullback ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e n)) ((𝒯).map (𝟙 _)) ((𝒯).map (𝟙 Q))
      ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e n)) := fun n => by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact IsPullback.id_vert _
  have key := fun (s : ∀ n, Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringLev κ e n) (hs : ∀ n, Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringT hW t ht e n (s (n + 1)) = s n) =>
    hWQ.existsUnique (𝟙 Q) hid hQ (fun n => (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e) (fun n => 𝟙 _)
      (fun n => (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n).baseMap) hpb (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_baseMap_levA hW t ht e) (fun n => by simp)
      s hs
  refine ⟨fun g g' h => ?_, fun s => ?_⟩
  · obtain ⟨g₀, -, hu⟩ := key (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.limitRingHom hW t ht e g).val (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.limitRingHom hW t ht e g).property
    refine (hu g fun n => rfl).trans (hu g' fun n => ?_).symm
    exact (congrFun (congrArg Subtype.val h) n).symm
  · obtain ⟨g₀, hg₀, -⟩ := key s.val s.property
    exact ⟨g₀, Subtype.ext (funext hg₀)⟩

include ht in
/-- **The limit object over an affine étale chart of the top.** Given the representability of the
levels of the base change of the tower to `Q` and a good two-chart datum on its first level, (E)
produces a family of curves `Ŷ` over `Q` with compatible morphisms from the levels. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.TowerCharts.exists_limit_chart (he : Etale ((𝒯).map e)) (hQ : IsAffine ((𝒯).obj Q))
    (hsq : ∀ n, RingHom.ker ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.towerToLevel ℓ n)).appTop.hom ^ 2 = ⊥)
    (hnoeth : IsLocallyNoetherian ((𝒯).obj (y 0).base))
    (haffW : ∀ n, IsAffine ((𝒯).obj (y n).base))
    (haff : ∀ n, IsAffine ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base))
    (hrep : ∀ n, (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).total.obj.IsRepresentable)
    (D : Stacks.AlgebraicGeometry.C1590Private.TwoChartDatum (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeLev κ e hrep 0))
    (hD : D.IsGood (Stacks.AlgebraicGeometry.C1590Private.TwoChartDatum.baseOfSpec (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ κ e hrep 0))) :
    ∃ (Ŷ : Stacks.AlgebraicGeometry.CurveFamily B hZ) (_ : (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).obj Ŷ = Q)
      (j : ∀ n, Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n ⟶ Ŷ),
      (∀ n, (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsHomLift (pullback.fst e (κ n)) (j n)) ∧
      ∀ n (w : Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n ⟶ Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e (n + 1)),
        (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsHomLift (Stacks.AlgebraicGeometry.C1590Private.towerPullbackMap hW e n) w →
        w ≫ Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e (n + 1) = Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ e n ≫ t n → w ≫ j (n + 1) = j n := by
  have := hQ
  have hfR := Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringT_surjective hW t ht e haff he hQ
  have hsqR := Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ker_toBase_ringT_sq hW t ht e haff haffW he hQ hsq
  obtain ⟨Y, πY, jE, hflatY, hpropY, hlfpY, hpbY, hcompY⟩ :=
    Stacks.AlgebraicGeometry.C1590Private.twoChartTowerEffective (fun n => Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringLev κ e n) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringT hW t ht e) hfR hsqR
      (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isNoetherianRing_ringLev_zero e he hnoeth (haff 0))
      (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeLev κ e hrep) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ κ e hrep) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeι hW t ht e hrep)
      (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isPullback_scheme hW t ht e hrep haff) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.flat_schemeπ e hrep haff)
      (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isProper_schemeπ e hrep haff 0) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.locallyOfFinitePresentation_schemeπ e hrep haff 0) D hD
  have hθ := Stacks.AlgebraicGeometry.C1590Private.TowerCharts.limitRingHom_bijective hW t ht e he hQ
  have : IsIso (CommRingCat.ofHom (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.limitRingHom hW t ht e)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hθ
  let ψ : Spec (.of (Stacks.Deformation.Artin.SquareZeroTower.limit (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringT hW t ht e))) ⟶ (𝒯).obj Q :=
    Spec.map (CommRingCat.ofHom (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.limitRingHom hW t ht e)) ≫ ((𝒯).obj Q).isoSpec.inv
  let gY : Y ⟶ (𝒯).obj Q := πY ≫ ψ
  have := hpropY
  have := hflatY
  have := hlfpY
  have hY : B.Contains Y := Stacks.AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact gY Q.left.property
  let T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ := Stacks.AlgebraicGeometry.CurveFamily.ofScheme Y hY
  let gS : T ⟶ Q := Stacks.AlgebraicGeometry.CurveFamily.homOfScheme gY
  have hsq' : ∀ n, IsPullback (jE n) ((𝒯).map (Stacks.AlgebraicGeometry.CurveFamily.totalSiteToBase (hrep n)))
      gY ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e n)) := by
    intro n
    have := haff n
    refine (hpbY n).of_iso (Iso.refl _) (Iso.refl _)
      (asIso ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n).base).toSpecΓ).symm (asIso ψ) (by simp) ?_ (by simp [gY]) ?_
    · simp [Stacks.AlgebraicGeometry.C1590Private.TowerCharts.schemeπ]
    · have h1 : CommRingCat.ofHom (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.limitRingHom hW t ht e) ≫
          CommRingCat.ofHom (Stacks.AlgebraicGeometry.C1590Private.towerLimitProj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.ringT hW t ht e) n) =
            ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e n)).appTop := rfl
      change Spec.map _ ≫ Spec.map _ ≫ _ = _
      rw [← Category.assoc, ← Spec.map_comp, h1, Scheme.isoSpec_inv_naturality]
      rfl
  have hWQ := Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isEtaleLimitTower_lev hW t ht e he hQ
  have hj0 : Stacks.Thickenings.IsThickening (jE 0) :=
    Stacks.Thickenings.isThickening_of_isPullback (hpbY 0)
      (Stacks.AlgebraicGeometry.C1590Private.isThickening_specMap_of_isNilpotent _ (Stacks.AlgebraicGeometry.C1590Private.towerLimitProj_zero_surjective _ hfR)
        (fun _ hr => Stacks.AlgebraicGeometry.C1590Private.isNilpotent_of_towerLimitProj_zero _ hsqR hr))
  have hfib : ∀ s, topologicalKrullDim (((𝒯).map gS).fiber s) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    have := hj0.1
    have := hWQ.isThickening_zero.1
    exact Stacks.AlgebraicGeometry.C1590Private.topologicalKrullDim_fiber_le_of_comm (jE 0) _ gY _ (hsq' 0).w
      (jE 0).isClosedEmbedding.isEmbedding hj0.2
      ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e 0)).isClosedEmbedding.isEmbedding.injective hWQ.isThickening_zero.2
      (Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.topologicalKrullDim_fiber_totalSiteToBase_le (hrep 0))
  let Ŷ : Stacks.AlgebraicGeometry.CurveFamily B hZ := Stacks.AlgebraicGeometry.C1590Private.CurvesFormal.curveFamilyOfFiberDimensionLE B hZ gS
    (inferInstanceAs (Flat gY)) (inferInstanceAs (IsProper gY))
    (inferInstanceAs (LocallyOfFinitePresentation gY)) hfib
  have hS : ∀ n, IsPullback
      (Stacks.AlgebraicGeometry.CurveFamily.homOfScheme (jE n) : Stacks.AlgebraicGeometry.CurveFamily.totalSite (hrep n) ⟶ T)
      (Stacks.AlgebraicGeometry.CurveFamily.totalSiteToBase (hrep n)) gS (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e n) := fun n =>
    Stacks.AlgebraicGeometry.CurveFamily.isPullback_of_isPullback_toScheme_map ((𝒯).map_injective (hsq' n).w) (hsq' n)
  let j : ∀ n, Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ e n ⟶ Ŷ := fun n =>
    { baseMap := Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e n
      totalMap := (Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso (hrep n)).inv ≫
        Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.CurveFamily.homOfScheme (jE n) : Stacks.AlgebraicGeometry.CurveFamily.totalSite (hrep n) ⟶ T)
      cartesian := by
        refine (Stacks.AlgebraicGeometry.CurveFamily.isPullback_schemeSpaceMap_of_isPullback (hS n)).of_iso
          (Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso (hrep n)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
          ((Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm) ?_
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)
        rw [Iso.refl_hom, Category.comp_id, Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso_hom_toBase] }
  refine ⟨Ŷ, rfl, j, fun n => ?_, fun n w hw hfac => ?_⟩
  · refine IsHomLift.of_fac' _ _ _ (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev_base κ e n) rfl ?_
    change Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA κ e n = _
    rw [Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levA]
    congr 1
  · have := hw
    rw [Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_uniq hW t ht e n w hfac]
    refine Stacks.AlgebraicGeometry.CurveFamily.Hom.ext (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT_baseMap_levA hW t ht e n) ?_
    change (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n).totalMap ≫ (Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso (hrep (n + 1))).inv ≫
        Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.CurveFamily.homOfScheme (jE (n + 1)) :
          Stacks.AlgebraicGeometry.CurveFamily.totalSite (hrep (n + 1)) ⟶ T) =
      (Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso (hrep n)).inv ≫
        Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.CurveFamily.homOfScheme (jE n) : Stacks.AlgebraicGeometry.CurveFamily.totalSite (hrep n) ⟶ T)
    have h1 : (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n).totalMap ≫ (Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso (hrep (n + 1))).inv =
        (Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso (hrep n)).inv ≫
          Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.CurveFamily.totalSiteMap (hrep (n + 1)) (hrep n) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n)) := by
      rw [Iso.comp_inv_eq, Category.assoc, ← Stacks.AlgebraicGeometry.C1590Private.CurveFamilyScheme.totalSpaceIso_hom_totalMap,
        Iso.inv_hom_id_assoc]
    have h2 : Stacks.AlgebraicGeometry.CurveFamily.totalSiteMap (hrep (n + 1)) (hrep n) (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levT hW t ht e n) ≫
        (Stacks.AlgebraicGeometry.CurveFamily.homOfScheme (jE (n + 1)) : Stacks.AlgebraicGeometry.CurveFamily.totalSite (hrep (n + 1)) ⟶ T) =
        Stacks.AlgebraicGeometry.CurveFamily.homOfScheme (jE n) :=
      (𝒯).map_injective (by rw [Functor.map_comp]; exact hcompY n)
    rw [← Category.assoc, h1, Category.assoc, ← Stacks.AlgebraicGeometry.schemeSpaceMap_comp, h2]

end Effective

end TowerCharts

/-! ### Local effectivity data for towers of families of curves -/

section Main

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hZ : B.Contains Stacks.AlgebraicGeometry.integerBase}

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ

open TowerCharts in
/-- **Local effectivity data for a tower of families of curves over an étale limit tower.** Let
`Wₙ ⟶ V` be an étale limit tower whose first level is locally Noetherian and whose levels are
square-zero thickenings of the first (`Ker(Γ(Wₙ) → Γ(W₀))² = 0`), and let `y₀ → y₁ → ⋯` be
families of curves over the levels with transition morphisms over those of the tower. Then the
tower has local effectivity data (`AlgebraicGeometry.C1590Private.TowerChartData`): an étale
covering of `V` by affines `Qᵢ`, families of curves `Ŷᵢ` over `Qᵢ`, and compatible morphisms from
the restricted levels.

Around every point of `W₀` there is an étale chart `U ⟶ W₀` over which `y₀` is a scheme with a good
two-chart datum (piece (C), `AlgebraicGeometry.C1590Private.hasTwoChartEtaleCovers`). The chart
lifts to an affine `Q` étale over `V` (Stacks 039R), the levels of the tower over `Q` are schemes
(Stacks 05ZR), their rings form a tower with square-zero kernels whose limit is `Γ(Q)` (the
tower is an étale limit tower), and piece (E)
(`AlgebraicGeometry.C1590Private.twoChartTowerEffective`) gives the limit family over `Q`. -/
theorem _root_.Stacks.AlgebraicGeometry.C1590Private.nonempty_towerChartData_curves [(Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsFibered]
    {V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} {y : ℕ → Stacks.AlgebraicGeometry.CurveFamily B hZ}
    {κ : ∀ n, (y n).base ⟶ V} {ℓ : ∀ n, (y n).base ⟶ (y (n + 1)).base}
    (hW : Stacks.AlgebraicGeometry.C1590Private.IsEtaleLimitTower (fun n => (y n).base) κ ℓ)
    (t : ∀ n, y n ⟶ y (n + 1)) (ht : ∀ n, (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsHomLift (ℓ n) (t n))
    (hsq : ∀ n, RingHom.ker ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.towerToLevel ℓ n)).appTop.hom ^ 2 = ⊥)
    (hnoeth : IsLocallyNoetherian ((𝒯).obj (y 0).base)) :
    Nonempty (Stacks.AlgebraicGeometry.C1590Private.TowerChartData (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ) hW y (fun _ => rfl) t) := by
  have := hW.isAffine
  have := hW.isThickening_zero.1
  have haffW0 : IsAffine ((𝒯).obj (y 0).base) := isAffine_of_isAffineHom ((𝒯).map (κ 0))
  have haffW : ∀ n, IsAffine ((𝒯).obj (y n).base) := fun n =>
    Stacks.Thickenings.isAffine_of_isThickening (hW.isThickening_towerToLevel n)
  -- an étale chart with a good two-chart datum through every point of `W₀`
  have hC := fun s => Stacks.AlgebraicGeometry.C1590Private.hasTwoChartEtaleCovers B hZ (y 0) haffW0 hnoeth s
  choose U Z φ qZ pZ hφ hs hU hpbZ D hD using hC
  -- its lift to an affine étale chart of `V`
  have hL := fun s => Stacks.AlgebraicGeometry.FormalSpace.exists_isPullback_affine_etale_lift_of_isThickening (κ 0)
    hW.isThickening_zero (U s) (hU s) (φ s) (hφ s)
  choose Q e b hQ he hb using hL
  -- the limit family over each chart
  have hY : ∀ s, ∃ (Ŷ : Stacks.AlgebraicGeometry.CurveFamily B hZ) (_ : (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).obj Ŷ = Q s)
      (j : ∀ n, Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ (e s) n ⟶ Ŷ),
      (∀ n, (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsHomLift (pullback.fst (e s) (κ n)) (j n)) ∧
      ∀ n (w : Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ (e s) n ⟶ Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ (e s) (n + 1)),
        (Stacks.AlgebraicGeometry.curvesProjectionOver B hZ).IsHomLift (Stacks.AlgebraicGeometry.C1590Private.towerPullbackMap hW (e s) n) w →
        w ≫ Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ (e s) (n + 1) = Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levπ κ (e s) n ≫ t n → w ≫ j (n + 1) = j n := by
    intro s
    have hWQ := Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isEtaleLimitTower_lev hW t ht (e s) (he s) (hQ s)
    have := hU s
    have haff0 : IsAffine ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ (e s) 0).base) :=
      IsAffine.of_isIso ((𝒯).map (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.levIso0 (e s) (hb s)).hom)
    have haff : ∀ n, IsAffine ((𝒯).obj (Stacks.AlgebraicGeometry.C1590Private.TowerCharts.lev κ (e s) n).base) := fun n =>
      Stacks.Thickenings.isAffine_of_isThickening (hWQ.isThickening_towerToLevel n)
    have hrep := Stacks.AlgebraicGeometry.C1590Private.TowerCharts.isRepresentable_lev hW t ht (e s) (hpbZ s) (hb s) (he s) (hQ s)
    obtain ⟨D', hD'⟩ := Stacks.AlgebraicGeometry.C1590Private.TowerCharts.exists_isGood_schemeLev_zero (e s) (hpbZ s) (hb s) hrep haff (D s) (hD s)
    exact Stacks.AlgebraicGeometry.C1590Private.TowerCharts.exists_limit_chart hW t ht (e s) (he s) (hQ s) hsq hnoeth haffW haff hrep D' hD'
  choose Ŷ hŶ j hj hcompat using hY
  refine ⟨{ I := (𝒯).obj (y 0).base
            Q := Q
            q := e
            etale := he
            isAffine := hQ
            covers := fun v => ?_
            Y := Ŷ
            hY := hŶ
            j := j
            isHomLift_j := hj
            compat := fun i n u hu hc => ?_ }⟩
  · obtain ⟨s, rfl⟩ := hW.isThickening_zero.2 v
    obtain ⟨x, hx⟩ := hs s
    refine ⟨s, (𝒯).map (b s) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, (hb s).w, Functor.map_comp,
      Scheme.Hom.comp_apply, hx]
  · have := hu
    exact hcompat i n u hu hc

end Main

end AlgebraicGeometry.C1590Private

end
