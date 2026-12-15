module

public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentAdicChartBeta
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartBaseChangeOpenInterchange
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartIdealSupportUnitLocus
public import StacksFrontier.AlgebraicGeometry.Spaces.IdealComplementChartOpen

/-!
# Stacks 08BD on an affine chart: the scheme lemma 088B on the chart's scheme

Let `f : X ⟶ Y` be a representable proper morphism of algebraic spaces and `V` a Noetherian affine
étale chart of `Y`, with base-change morphism `g : V ×_Y X ⟶ V` of chart schemes.  This file
assembles, on the chart's scheme of `V`, the data of the scheme lemma Stacks 088B
(`Stacks.Coherent.isKernelCokernelAnnihilatedByPower_of_isNoetherian`) out of the data of
Stacks 08BD, and reads its conclusion back on the sections over `V`.

## Main results

* `AlgebraicGeometry.Space.isIso_chartBaseChangeMorphism_restrict` — if `f` is an isomorphism
  over `Y ∖ V(𝓚)`, then `g` is an isomorphism over the complement of the support of the
  chartwise ideal of `𝓚`.
* `AlgebraicGeometry.Space.chartBetaIso` — the scheme-side `β` as an isomorphism of coherent adic
  systems.
* `AlgebraicGeometry.Space.chartTildeMap_comp_pushforwardCompletionComparison` — the scheme-side
  `α` satisfies the defining equation `α ≫ c = γ` of Stacks 088B.
* `AlgebraicGeometry.Space.exists_pow_smul_chart_kernel_cokernel` — **one power of `𝓚(V)` kills
  the kernels of the maps `α_k` on the sections over `V` and carries the sections of their targets
  into their images, for all `k` at once.**

## References

* [Stacks Project, Tag 08BD](https://stacks.math.columbia.edu/tag/08BD)
* [Stacks Project, Tag 088B](https://stacks.math.columbia.edu/tag/088B)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

section Restrict

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)

/-- **A representable morphism which is an isomorphism over `Y ∖ V(𝓚)` has, on every étale chart
`V` of `Y`, base-change morphism an isomorphism over the complement of the support of the
chartwise ideal of `𝓚`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_chartBaseChangeMorphism_restrict
    (K : (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Y)).Submodule)
    (hK : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts K.toSheafOfModules)
    (hiso : IsIso ((Stacks.AlgebraicGeometry.Space.idealComplementSubfunctor B S hS Y K).fromPreimage f.hom))
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) :
    IsIso (Stacks.AlgebraicGeometry.Space.chartBaseChangeMorphism B S hS f hf V ∣_
      (Stacks.AlgebraicGeometry.Space.idealSheafDataOfChart B S hS Y K hK V).support.compl) := by
  set O := (Stacks.AlgebraicGeometry.Space.idealSheafDataOfChart B S hS Y K hK V).support.compl
  obtain ⟨gO, hgO⟩ := Stacks.AlgebraicGeometry.Space.exists_hom_comp_idealComplementι_eq B S hS Y K hK V (le_refl O)
  have hA := (Stacks.CategoryTheory.Subfunctor.isPullback_fromPreimage (Stacks.AlgebraicGeometry.Space.idealComplementSubfunctor B S hS Y K) f.hom).flip
  have hB := hf.isPullback (Stacks.AlgebraicGeometry.Space.openChart B S hS Y.obj V O).obj.hom
  have hw : hf.fst (Stacks.AlgebraicGeometry.Space.openChart B S hS Y.obj V O).obj.hom ≫ f.hom =
      (yoneda.map (hf.snd (Stacks.AlgebraicGeometry.Space.openChart B S hS Y.obj V O).obj.hom) ≫ gO) ≫
        (Stacks.AlgebraicGeometry.Space.idealComplementSubfunctor B S hS Y K).ι := by
    refine hB.w.trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg _ hgO.symm
  let t := hA.lift _ _ hw
  have hbig : IsPullback (t ≫ ((Stacks.AlgebraicGeometry.Space.idealComplementSubfunctor B S hS Y K).preimage f.hom).ι)
      (yoneda.map (hf.snd (Stacks.AlgebraicGeometry.Space.openChart B S hS Y.obj V O).obj.hom)) f.hom
      (gO ≫ (Stacks.AlgebraicGeometry.Space.idealComplementSubfunctor B S hS Y K).ι) := by
    have e1 : t ≫ ((Stacks.AlgebraicGeometry.Space.idealComplementSubfunctor B S hS Y K).preimage f.hom).ι =
        hf.fst (Stacks.AlgebraicGeometry.Space.openChart B S hS Y.obj V O).obj.hom := hA.lift_fst _ _ hw
    have e2 :
        gO ≫ (Stacks.AlgebraicGeometry.Space.idealComplementSubfunctor B S hS Y K).ι = (Stacks.AlgebraicGeometry.Space.openChart B S hS Y.obj V O).obj.hom :=
      hgO
    exact e1 ▸ e2 ▸ hB
  have hC := IsPullback.of_right hbig (hA.lift_snd _ _ hw) hA
  have := hC.isIso_snd_of_isIso hiso
  have : IsIso (hf.snd (Stacks.AlgebraicGeometry.Space.openChart B S hS Y.obj V O).obj.hom) :=
    isIso_of_fully_faithful yoneda _
  have h1 := Stacks.AlgebraicGeometry.Space.openChartBaseChangeIso_hom_comp_projection B S hS f hf V O
  have : IsIso (Stacks.AlgebraicGeometry.Space.openChartSmallBaseChangeProjection B S hS f hf V O) := by
    have : IsIso ((Stacks.AlgebraicGeometry.Space.openChartBaseChangeIso B S hS f hf V O).hom ≫
        Stacks.AlgebraicGeometry.Space.openChartSmallBaseChangeProjection B S hS f hf V O) := h1 ▸ inferInstance
    exact IsIso.of_isIso_comp_left (Stacks.AlgebraicGeometry.Space.openChartBaseChangeIso B S hS f hf V O).hom _
  exact (inferInstance : IsIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
    (Stacks.AlgebraicGeometry.Space.openChartSmallBaseChangeProjection B S hS f hf V O)))

end Restrict

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (J : (SheafOfModules.unit.{u}
      ((Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))).Submodule)
    (hJ : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts J.toSheafOfModules)
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) [hV : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V)]
    (G : Stacks.AlgebraicGeometry.Space.CoherentAdicSystems B S hS Y.obj Y.property J)
    (hIcart : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts (hF := X.property)
      (Stacks.AlgebraicGeometry.Space.pullbackIdealSubsheaf B S hS f hf J).toSheafOfModules)
    [hXloc : Fact
        (Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B S hS X.obj (fun V : Scheme.{u} => IsLocallyNoetherian V))]
    (hIq : (Stacks.SheafOfModules.IsQuasicoherentOnSite (Stacks.AlgebraicGeometry.Space.pullbackIdealSubsheaf B S hS f hf J).toSheafOfModules))
    [hWN : IsLocallyNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V))]
    (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (hF : Stacks.AlgebraicGeometry.Space.IsCoherent B S hS X.obj X.property F)
    (β : G.obj ⋙ Stacks.AlgebraicGeometry.Space.modulePullback B S hS f ≅
      ((Stacks.AlgebraicGeometry.Space.completionFunctor B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.pullbackIdealSubsheaf B S hS f hf J) hIq).obj
        ⟨F, hF⟩).obj)
    [hVN : IsNoetherianRing Γ(Stacks.AlgebraicGeometry.Space.chartScheme V, ⊤)]

include hJ in
/-- **The scheme-side `β` as an isomorphism of coherent adic systems.** -/
def _root_.Stacks.AlgebraicGeometry.Space.chartBetaIso
    [_root_.AlgebraicGeometry.IsNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V))]
    [_root_.AlgebraicGeometry.IsNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme V)] :
    (Stacks.Coherent.coherentAdicPullback (Stacks.AlgebraicGeometry.Space.chartBaseChangeMorphism B S hS f hf V)
        (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.chartSectionsIdeal B S hS Y J V))).obj
        (Stacks.AlgebraicGeometry.Space.chartTildeSystem B S hS J hJ V G) ≅
      (Stacks.Algebraization.completionFunctor (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V))
        (Stacks.AlgebraicGeometry.Space.chartBaseChangeIdeal B S hS f hf J V)).obj
        (Stacks.AlgebraicGeometry.Space.chartRestrictionCoherent B S hS X F hF ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)) :=
  have hiso : ∀ n, IsIso ((Stacks.AlgebraicGeometry.Space.chartBetaSystem B S hS J hJ V G f hf hIcart hIq F hF β).app n) :=
    fun n =>
      haveI : ((Stacks.AlgebraicGeometry.Space.chartTildeSystem B S hS J hJ V G).obj.obj (op n.unop)).IsQuasicoherent :=
        Stacks.Coherent.affineTilde_quasicoherent (Stacks.AlgebraicGeometry.Space.chartScheme V) _
      Stacks.Algebraization.isIso_of_affine_sections_bijective _
        (Stacks.AlgebraicGeometry.Space.bijective_chartBetaSystem_app B S hS f hf J hJ V G hIcart hIq F hF β n.unop)
  ObjectProperty.isoMk _ (@asIso _ _ _ _ (Stacks.AlgebraicGeometry.Space.chartBetaSystem B S hS J hJ V G f hf hIcart hIq F hF β)
    (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ hiso))

variable [hVL : IsLocallyNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme V)]
    [hgp : _root_.AlgebraicGeometry.IsProper (Stacks.AlgebraicGeometry.Space.chartBaseChangeMorphism B S hS f hf V)]
    [hYloc : Fact
        (Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B S hS Y.obj (fun V : Scheme.{u} => IsLocallyNoetherian V))]
    (hJq : (Stacks.SheafOfModules.IsQuasicoherentOnSite J.toSheafOfModules))
    (hFF : Stacks.AlgebraicGeometry.Space.IsCoherent B S hS Y.obj Y.property ((Stacks.AlgebraicGeometry.Space.baseChangeDirectImage B S hS f hf).obj F))

omit hVN in
include hJ in
/-- The sections over `V` of `α`, read in the base tower and followed by the comparison of
Stacks 088B on the chart, are the sections over `V` of `γ`, read in the completion tower. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartTower_comp_eq_chartGammaTower
    (α : G ⟶ (Stacks.AlgebraicGeometry.Space.completionFunctor B S hS Y.obj Y.property J hJq).obj ⟨_, hFF⟩)
    (hα : α.hom ≫ Stacks.AlgebraicGeometry.Space.directImageCompletionComparison B S hS f hf J hJq hIq ⟨F, hF⟩ hFF =
      Stacks.AlgebraicGeometry.Space.directImageChartComparison B S hS f hf (Stacks.AlgebraicGeometry.Space.pullbackIdealSubsheaf B S hS f hf J) hIq G.obj
        ⟨F, hF⟩ β) :
    (Functor.whiskerRight α.hom (SheafOfModules.evaluation
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O)
          (op V)) ≫
      (Stacks.AlgebraicGeometry.Space.completionDirectImageTowerIso B S hS f hf J hJ V F hF hJq hFF).hom) ≫
        Stacks.AlgebraicGeometry.Space.chartPushforwardCompletionComparisonTower B S hS f hf J V F hF =
      Stacks.AlgebraicGeometry.Space.chartGammaTower B S hS J hJ V G f hf hIcart hIq F hF β := by
  rw [Category.assoc, ← Stacks.AlgebraicGeometry.Space.directImageCompletionComparisonTower_comp_iso B S hS f hf J hJ hIcart hIq V
    F hF hJq hFF, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  exact (Functor.whiskerRight_comp _ _ _).symm.trans
    (congrArg (fun φ => Functor.whiskerRight φ _) hα)

include hJ in
/-- **The defining equation of the scheme-side `α`**: the transpose along `affineTilde` of the
sections over `V` of `α`, followed by the comparison `c` of Stacks 088B on the chart, is the map
`γ` of Stacks 088B attached to the scheme-side `β`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartTildeMap_comp_pushforwardCompletionComparison
    [_root_.AlgebraicGeometry.IsNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V))]
    [_root_.AlgebraicGeometry.IsNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme V)]
    (α : G ⟶ (Stacks.AlgebraicGeometry.Space.completionFunctor B S hS Y.obj Y.property J hJq).obj ⟨_, hFF⟩)
    (hα : α.hom ≫ Stacks.AlgebraicGeometry.Space.directImageCompletionComparison B S hS f hf J hJq hIq ⟨F, hF⟩ hFF =
      Stacks.AlgebraicGeometry.Space.directImageChartComparison B S hS f hf (Stacks.AlgebraicGeometry.Space.pullbackIdealSubsheaf B S hS f hf J) hIq G.obj
        ⟨F, hF⟩ β) :
    (Stacks.AlgebraicGeometry.Space.chartTildeMap B S hS J hJ V G f hf F hF hJq hFF α).hom ≫
        @Stacks.Coherent.pushforwardCompletionComparison _ _ hWN hVL
          (Stacks.AlgebraicGeometry.Space.chartBaseChangeMorphism B S hS f hf V)
          (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.chartSectionsIdeal B S hS Y J V))
          (Stacks.AlgebraicGeometry.Space.chartRestrictionSheaf B S hS X F ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V))
          (Stacks.AlgebraicGeometry.Space.chartRestrictionCoherent B S hS X F hF ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).property
          (Stacks.AlgebraicGeometry.Space.chartDirectImageCoherent B S hS f hf V F hF).property =
      Stacks.Coherent.directImageComparison (Stacks.AlgebraicGeometry.Space.chartBaseChangeMorphism B S hS f hf V)
        (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.chartSectionsIdeal B S hS Y J V))
        (Stacks.AlgebraicGeometry.Space.chartTildeSystem B S hS J hJ V G)
        (Stacks.AlgebraicGeometry.Space.chartRestrictionCoherent B S hS X F hF ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V))
        (Stacks.AlgebraicGeometry.Space.chartBetaIso B S hS f hf J hJ V G hIcart hIq F hF β) := by
  refine NatTrans.ext (funext fun n => ?_)
  apply ((Stacks.AlgebraicGeometry.Space.affineTildeChartGlobalSectionsAdjunction B S hS V).homEquiv _ _).injective
  refine ((Stacks.AlgebraicGeometry.Space.affineTildeChartGlobalSectionsAdjunction B S hS V).homEquiv_naturality_right
    _ _).trans ?_
  refine (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans ?_
  refine (congrArg (fun φ => NatTrans.app φ n) (Stacks.AlgebraicGeometry.Space.chartTower_comp_eq_chartGammaTower B S hS f hf J hJ
    V G hIcart hIq F hF β hJq hFF α hα)).trans ?_
  refine Eq.trans ?_ (congrArg ((Stacks.AlgebraicGeometry.Space.affineTildeChartGlobalSectionsAdjunction B S hS V).homEquiv _ _)
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (Stacks.AlgebraicGeometry.Space.chartBaseChangeMorphism B S hS f hf V)).homEquiv_unit _ _ _))
  refine Eq.trans ?_ (congrArg ((Stacks.AlgebraicGeometry.Space.affineTildeChartGlobalSectionsAdjunction B S hS V).homEquiv _ _)
    (Equiv.apply_symm_apply _ _).symm)
  exact (Equiv.apply_symm_apply _ _).symm

/-- The terms of the completion of a coherent module on a locally Noetherian scheme are
quasi-coherent. -/
theorem _root_.Stacks.Algebraization.isQuasicoherent_completionFunctor_obj_obj {T : Scheme.{u}}
    [IsLocallyNoetherian T] (I : T.IdealSheafData)
    (M : Stacks.AlgebraicGeometry.SheafOfModules.CoherentModules T.ringCatSheaf) (k : ℕᵒᵖ) :
    (((Stacks.Algebraization.completionFunctor T I).obj M).obj.obj k).IsQuasicoherent :=
  have := ((Stacks.Algebraization.completionFunctor T I).obj M).property.1 k.unop
  Stacks.isQuasicoherent_of_isCoherent _

omit hVN hVL hYloc in
/-- `Stacks.Coherent.smul_eq_zero_of_app_eq_zero_affine` on the global sections over the chart's
scheme of `V`, read as modules over the functions on `V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smul_eq_zero_of_chartGlobalSections_map_eq_zero {M N : (Stacks.AlgebraicGeometry.Space.chartScheme V).Modules}
    (φ : M ⟶ N) {Kb : (Stacks.AlgebraicGeometry.Space.chartScheme V).IdealSheafData} {t : ℕ}
    (hker : Stacks.Algebraization.idealPowerMultiple Kb t (kernel φ) = ⊥)
    {r : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property V}
    (hr : r ∈ Kb.ideal ⟨⊤, isAffineOpen_top (Stacks.AlgebraicGeometry.Space.chartScheme V)⟩ ^ t)
    {y : (Stacks.AlgebraicGeometry.Space.chartGlobalSections B S hS V).obj M}
    (hy : ((Stacks.AlgebraicGeometry.Space.chartGlobalSections B S hS V).map φ).hom y = 0) : r • y = 0 :=
  Stacks.Coherent.smul_eq_zero_of_app_eq_zero_affine φ hker
    ⟨⊤, isAffineOpen_top (Stacks.AlgebraicGeometry.Space.chartScheme V)⟩ hr hy

omit hVN hVL hYloc in
/-- `Stacks.Coherent.smul_mem_range_of_cokernel_eq_bot_affine` on the global sections over the
chart's scheme of `V`, read as modules over the functions on `V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_chartGlobalSections_map_eq_smul {M N : (Stacks.AlgebraicGeometry.Space.chartScheme V).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) {Kb : (Stacks.AlgebraicGeometry.Space.chartScheme V).IdealSheafData}
    {t : ℕ} (hcok : Stacks.Algebraization.idealPowerMultiple Kb t (cokernel φ) = ⊥)
    {r : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property V}
    (hr : r ∈ Kb.ideal ⟨⊤, isAffineOpen_top (Stacks.AlgebraicGeometry.Space.chartScheme V)⟩ ^ t)
    (y : (Stacks.AlgebraicGeometry.Space.chartGlobalSections B S hS V).obj N) :
    ∃ x : (Stacks.AlgebraicGeometry.Space.chartGlobalSections B S hS V).obj M,
      ((Stacks.AlgebraicGeometry.Space.chartGlobalSections B S hS V).map φ).hom x = r • y :=
  Stacks.Coherent.smul_mem_range_of_cokernel_eq_bot_affine φ hcok
    ⟨⊤, isAffineOpen_top (Stacks.AlgebraicGeometry.Space.chartScheme V)⟩ hr y

omit hVN hVL hYloc in
/-- A section `x` with `a x = 0` is killed by `r`, if `a` is read on the global sections over the
chart's scheme of `V` through an injective `u` and a linear equivalence `e`, as `φ`, and a power
of an ideal containing `r` kills the kernel of `φ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smul_eq_zero_of_chartGlobalSections_comparison {M N : (Stacks.AlgebraicGeometry.Space.chartScheme V).Modules}
    (φ : M ⟶ N) {Kb : (Stacks.AlgebraicGeometry.Space.chartScheme V).IdealSheafData} {t : ℕ}
    (hker : Stacks.Algebraization.idealPowerMultiple Kb t (kernel φ) = ⊥)
    {r : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property V}
    (hr : r ∈ Kb.ideal ⟨⊤, isAffineOpen_top (Stacks.AlgebraicGeometry.Space.chartScheme V)⟩ ^ t)
    {P Q : ModuleCat.{u} (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property V)} (a : P ⟶ Q)
    (u : P ⟶ (Stacks.AlgebraicGeometry.Space.chartGlobalSections B S hS V).obj M) (hu : Function.Injective u.hom)
    (e : Q ≃ₗ[Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property V] (Stacks.AlgebraicGeometry.Space.chartGlobalSections B S hS V).obj N)
    (h : ∀ x, ((Stacks.AlgebraicGeometry.Space.chartGlobalSections B S hS V).map φ).hom (u x) = e (a x)) {x : P}
    (hx : a x = 0) : r • x = 0 := by
  refine hu ((u.hom.map_smul r x).trans ?_)
  exact (Stacks.AlgebraicGeometry.Space.smul_eq_zero_of_chartGlobalSections_map_eq_zero B S hS V φ hker hr
    ((h x).trans ((congrArg e hx).trans (map_zero e)))).trans (map_zero u.hom).symm

omit hVN hVL hYloc in
/-- Every `r • y` is a value of `a`, if `a` is read on the global sections over the chart's
scheme of `V` through a surjective `u` and a linear equivalence `e`, as `φ`, and a power of an
ideal containing `r` kills the cokernel of `φ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_eq_smul_of_chartGlobalSections_comparison {M N : (Stacks.AlgebraicGeometry.Space.chartScheme V).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) {Kb : (Stacks.AlgebraicGeometry.Space.chartScheme V).IdealSheafData}
    {t : ℕ} (hcok : Stacks.Algebraization.idealPowerMultiple Kb t (cokernel φ) = ⊥)
    {r : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property V}
    (hr : r ∈ Kb.ideal ⟨⊤, isAffineOpen_top (Stacks.AlgebraicGeometry.Space.chartScheme V)⟩ ^ t)
    {P Q : ModuleCat.{u} (Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property V)} (a : P ⟶ Q)
    (u : P ⟶ (Stacks.AlgebraicGeometry.Space.chartGlobalSections B S hS V).obj M) (hu : Function.Surjective u.hom)
    (e : Q ≃ₗ[Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property V] (Stacks.AlgebraicGeometry.Space.chartGlobalSections B S hS V).obj N)
    (h : ∀ x, ((Stacks.AlgebraicGeometry.Space.chartGlobalSections B S hS V).map φ).hom (u x) = e (a x)) (y : Q) :
    ∃ x, a x = r • y := by
  obtain ⟨x', hx'⟩ := Stacks.AlgebraicGeometry.Space.exists_chartGlobalSections_map_eq_smul B S hS V φ hcok hr (e y)
  obtain ⟨x, rfl⟩ := hu x'
  exact ⟨x, e.injective ((h x).symm.trans (hx'.trans (e.map_smul r y).symm))⟩

omit hXloc in
include hJ in
/-- `AlgebraicGeometry.Space.completionDirectImageTowerEquiv`, with its source spelled as the
sections over `V` of the completion of `f_*𝓕`. -/
def _root_.Stacks.AlgebraicGeometry.Space.completionDirectImageSectionsEquiv (k : ℕ) :
    ((((Stacks.AlgebraicGeometry.Space.completionFunctor B S hS Y.obj Y.property J hJq).obj ⟨_, hFF⟩).obj.obj (op k)).val.obj
      (op V) : Type u) ≃ₗ[Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property V]
      (Stacks.AlgebraicGeometry.Space.chartDirectImageCompletionTower B S hS f hf J V F hF).obj (op k) :=
  Stacks.AlgebraicGeometry.Space.completionDirectImageTowerEquiv B S hS f hf J hJ V F hF hJq hFF k

omit hXloc in
include hJ in
/-- The unit of `affineTilde ⊣ Γ` carries the sections over `V` of `α_k` to the global sections of
the scheme-side `α_k`, read through the base tower isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartTildeMap_app_unit
    (α : G ⟶ (Stacks.AlgebraicGeometry.Space.completionFunctor B S hS Y.obj Y.property J hJq).obj ⟨_, hFF⟩) (k : ℕ)
    (x : (G.obj.obj (op k)).val.obj (op V)) :
    ((Stacks.AlgebraicGeometry.Space.chartGlobalSections B S hS V).map
        ((Stacks.AlgebraicGeometry.Space.chartTildeMap B S hS J hJ V G f hf F hF hJq hFF α).hom.app (op k))).hom
        (((Stacks.AlgebraicGeometry.Space.affineTildeChartGlobalSectionsAdjunction B S hS V).unit.app
          ((Stacks.AlgebraicGeometry.Space.chartSectionsSystem B S hS Y.obj Y.property G.obj V).obj (op k))) x) =
      Stacks.AlgebraicGeometry.Space.completionDirectImageSectionsEquiv B S hS f hf J hJ V F hF hJq hFF k
        ((α.hom.app (op k)).val.app (op V) x) :=
  congrArg (fun φ => φ.hom x)
    ((Stacks.CategoryTheory.Adjunction.unit_comp_map_homEquiv_symm (Stacks.AlgebraicGeometry.Space.affineTildeChartGlobalSectionsAdjunction B S hS V)
    ((Functor.whiskerRight α.hom (SheafOfModules.evaluation
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O)
          (op V)) ≫
      (Stacks.AlgebraicGeometry.Space.completionDirectImageTowerIso B S hS f hf J hJ V F hF hJq hFF).hom).app (op k))))

include hJ in
omit hXloc in
/-- A power of an ideal killing the kernel of the scheme-side `α_k` kills the kernel of `α_k` on
the sections over `V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.smul_eq_zero_of_chartTildeMap_kernel
    (α : G ⟶ (Stacks.AlgebraicGeometry.Space.completionFunctor B S hS Y.obj Y.property J hJq).obj ⟨_, hFF⟩) (k t : ℕ)
    (Kb : (Stacks.AlgebraicGeometry.Space.chartScheme V).IdealSheafData)
    (hker : Stacks.Algebraization.idealPowerMultiple Kb t
      (kernel ((Stacks.AlgebraicGeometry.Space.chartTildeMap B S hS J hJ V G f hf F hF hJq hFF α).hom.app (op k))) = ⊥)
    {r : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property V}
    (hr : r ∈ Kb.ideal ⟨⊤, isAffineOpen_top (Stacks.AlgebraicGeometry.Space.chartScheme V)⟩ ^ t)
    {x : (G.obj.obj (op k)).val.obj (op V)} (hx : (α.hom.app (op k)).val.app (op V) x = 0) :
    r • x = 0 :=
  Stacks.AlgebraicGeometry.Space.smul_eq_zero_of_chartGlobalSections_comparison B S hS V
    ((Stacks.AlgebraicGeometry.Space.chartTildeMap B S hS J hJ V G f hf F hF hJq hFF α).hom.app (op k)) hker hr
    ((α.hom.app (op k)).val.app (op V))
    ((Stacks.AlgebraicGeometry.Space.affineTildeChartGlobalSectionsAdjunction B S hS V).unit.app
      ((Stacks.AlgebraicGeometry.Space.chartSectionsSystem B S hS Y.obj Y.property G.obj V).obj (op k)))
    (Stacks.AlgebraicGeometry.Space.bijective_chartTildeAdjunction_unit_app B S hS J V G k).1
    (Stacks.AlgebraicGeometry.Space.completionDirectImageSectionsEquiv B S hS f hf J hJ V F hF hJq hFF k)
    (Stacks.AlgebraicGeometry.Space.chartTildeMap_app_unit B S hS f hf J hJ V G F hF hJq hFF α k) hx

include hJ hVL in
omit hXloc in
/-- A power of an ideal killing the cokernel of the scheme-side `α_k` carries the sections over
`V` of the target into the image of `α_k`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_eq_smul_of_chartTildeMap_cokernel
    (α : G ⟶ (Stacks.AlgebraicGeometry.Space.completionFunctor B S hS Y.obj Y.property J hJq).obj ⟨_, hFF⟩) (k t : ℕ)
    (Kb : (Stacks.AlgebraicGeometry.Space.chartScheme V).IdealSheafData)
    (hcok : Stacks.Algebraization.idealPowerMultiple Kb t
      (cokernel ((Stacks.AlgebraicGeometry.Space.chartTildeMap B S hS J hJ V G f hf F hF hJq hFF α).hom.app (op k))) = ⊥)
    {r : Stacks.AlgebraicGeometry.Space.chartRing B S hS Y.obj Y.property V}
    (hr : r ∈ Kb.ideal ⟨⊤, isAffineOpen_top (Stacks.AlgebraicGeometry.Space.chartScheme V)⟩ ^ t)
    (y : (((Stacks.AlgebraicGeometry.Space.completionFunctor B S hS Y.obj Y.property J hJq).obj ⟨_, hFF⟩).obj.obj (op k)).val.obj
      (op V)) :
    ∃ x, (α.hom.app (op k)).val.app (op V) x = r • y :=
  have : ((Stacks.AlgebraicGeometry.Space.chartTildeSystem B S hS J hJ V G).obj.obj (op k)).IsQuasicoherent :=
    Stacks.Coherent.affineTilde_quasicoherent (Stacks.AlgebraicGeometry.Space.chartScheme V) _
  have := @Stacks.Algebraization.isQuasicoherent_completionFunctor_obj_obj (Stacks.AlgebraicGeometry.Space.chartScheme V) hVL
    (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.chartSectionsIdeal B S hS Y J V))
    (Stacks.AlgebraicGeometry.Space.chartDirectImageCoherent B S hS f hf V F hF) (op k)
  Stacks.AlgebraicGeometry.Space.exists_eq_smul_of_chartGlobalSections_comparison B S hS V
    ((Stacks.AlgebraicGeometry.Space.chartTildeMap B S hS J hJ V G f hf F hF hJq hFF α).hom.app (op k)) hcok hr
    ((α.hom.app (op k)).val.app (op V))
    ((Stacks.AlgebraicGeometry.Space.affineTildeChartGlobalSectionsAdjunction B S hS V).unit.app
      ((Stacks.AlgebraicGeometry.Space.chartSectionsSystem B S hS Y.obj Y.property G.obj V).obj (op k)))
    (Stacks.AlgebraicGeometry.Space.bijective_chartTildeAdjunction_unit_app B S hS J V G k).2
    (Stacks.AlgebraicGeometry.Space.completionDirectImageSectionsEquiv B S hS f hf J hJ V F hF hJq hFF k)
    (Stacks.AlgebraicGeometry.Space.chartTildeMap_app_unit B S hS f hf J hJ V G F hF hJq hFF α k) y

include hJ hIcart in
/-- **The kernel–cokernel bound of Stacks 08BD on the sections over an affine chart.**  Over a
Noetherian affine chart `V` of `Y`, the scheme lemma Stacks 088B applied on the chart's scheme
gives one exponent `t` with `𝓚(V) ^ t` killing the kernel of `α_k` on the sections over `V` and
carrying the sections of the target into the image of `α_k`, for every `k`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_pow_smul_chart_kernel_cokernel
    (K : (SheafOfModules.unit
      ((Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))).Submodule)
    (hK : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts K.toSheafOfModules)
    (hiso : IsIso ((Stacks.AlgebraicGeometry.Space.idealComplementSubfunctor B S hS Y K).fromPreimage f.hom))
    (α : G ⟶ (Stacks.AlgebraicGeometry.Space.completionFunctor B S hS Y.obj Y.property J hJq).obj ⟨_, hFF⟩)
    (hα : α.hom ≫ Stacks.AlgebraicGeometry.Space.directImageCompletionComparison B S hS f hf J hJq hIq ⟨F, hF⟩ hFF =
      Stacks.AlgebraicGeometry.Space.directImageChartComparison B S hS f hf (Stacks.AlgebraicGeometry.Space.pullbackIdealSubsheaf B S hS f hf J) hIq G.obj
        ⟨F, hF⟩ β) :
    ∃ t : ℕ, 0 < t ∧ ∀ k : ℕ,
      (∀ r ∈ Stacks.AlgebraicGeometry.Space.chartSectionIdeal B S hS Y.obj Y.property K V ^ t,
          ∀ x : (G.obj.obj (op k)).val.obj (op V),
        (α.hom.app (op k)).val.app (op V) x = 0 → r • x = 0) ∧
      (∀ r ∈ Stacks.AlgebraicGeometry.Space.chartSectionIdeal B S hS Y.obj Y.property K V ^ t,
        ∀ y : (((Stacks.AlgebraicGeometry.Space.completionFunctor B S hS Y.obj Y.property J hJq).obj ⟨_, hFF⟩).obj.obj
            (op k)).val.obj
          (op V), ∃ x, (α.hom.app (op k)).val.app (op V) x = r • y) := by
  have : _root_.AlgebraicGeometry.IsNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme V) :=
    { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }
  have : _root_.AlgebraicGeometry.IsNoetherian
      (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)) :=
    { toIsLocallyNoetherian := inferInstance,
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace
        (Stacks.AlgebraicGeometry.Space.chartBaseChangeMorphism B S hS f hf V) }
  have : (Stacks.Root.SheafOfModules.IsCoherent (Stacks.AlgebraicGeometry.Space.chartRestrictionSheaf B S hS X F ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V))) :=
    (Stacks.AlgebraicGeometry.Space.chartRestrictionCoherent B S hS X F hF ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).property
  obtain ⟨t, ht, h⟩ := Stacks.Coherent.isKernelCokernelAnnihilatedByPower_of_isNoetherian
    (X := Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)) (Y := Stacks.AlgebraicGeometry.Space.chartScheme V)
    (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.chartSectionsIdeal B S hS Y J V))
    (Stacks.AlgebraicGeometry.Space.idealSheafDataOfChart B S hS Y K hK V) (Stacks.AlgebraicGeometry.Space.chartBaseChangeMorphism B S hS f hf V)
    (Stacks.AlgebraicGeometry.Space.isIso_chartBaseChangeMorphism_restrict B S hS f hf K hK hiso V)
    (Stacks.AlgebraicGeometry.Space.chartTildeSystem B S hS J hJ V G)
    (Stacks.AlgebraicGeometry.Space.chartRestrictionSheaf B S hS X F ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V))
    (Stacks.AlgebraicGeometry.Space.chartBetaIso B S hS f hf J hJ V G hIcart hIq F hF β)
    (Stacks.AlgebraicGeometry.Space.chartTildeMap B S hS J hJ V G f hf F hF hJq hFF α)
    (Stacks.AlgebraicGeometry.Space.chartTildeMap_comp_pushforwardCompletionComparison B S hS f hf J hJ V G hIcart hIq F hF β
      hJq hFF α hα)
  have hT : (Stacks.AlgebraicGeometry.Space.idealSheafDataOfChart B S hS Y K hK V).ideal ⟨⊤, isAffineOpen_top (Stacks.AlgebraicGeometry.Space.chartScheme V)⟩ =
      Stacks.AlgebraicGeometry.Space.chartSectionIdeal B S hS Y.obj Y.property K V :=
    (Scheme.IdealSheafData.ker_subschemeι_app _ ⟨⊤, isAffineOpen_top (Stacks.AlgebraicGeometry.Space.chartScheme V)⟩).symm.trans
      (Stacks.AlgebraicGeometry.Space.ker_appTop_subschemeι_idealSheafDataOfChart B S hS Y K hK V hV)
  refine ⟨t, ht, fun k => ⟨fun r hr x hx => ?_, fun r hr y => ?_⟩⟩
  · exact Stacks.AlgebraicGeometry.Space.smul_eq_zero_of_chartTildeMap_kernel B S hS f hf J hJ V G F hF hJq hFF α k t _ (h k).1
      (hT ▸ hr) hx
  · exact Stacks.AlgebraicGeometry.Space.exists_eq_smul_of_chartTildeMap_cokernel B S hS f hf J hJ V G F hF hJq hFF α k t _
      (h k).2 (hT ▸ hr) y

end AlgebraicGeometry.Space
