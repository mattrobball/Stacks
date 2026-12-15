module

public import StacksFrontier.AlgebraicGeometry.Spaces.GrothendieckExistence.EquivalencePort.ChartDirectImageTransport
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentChartSchemeNonAffine
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartRestrictionCoherent
public import StacksFrontier.AlgebraicGeometry.C1573Port.PullbackSections.AffineAdjointIso
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFunctor.AffineSections
public import StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.Filtration
public import StacksFrontier.AlgebraicGeometry.Spaces.IdealPowerChartComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentAdicAffineQuotientSections
public import StacksFrontier.AlgebraicGeometry.Spaces.GrothendieckExistence.EquivalencePort.AdicQuotientAffineSections
public import StacksFrontier.AlgebraicGeometry.C1573Port.FormalGeometry.CompletionFunctor.AffineSectionProjection
public import StacksFrontier.AlgebraicGeometry.C1573Port.FormalGeometry.CompletionProper.ExceptionalComparisonMapAdjoint

attribute [local instance] Stacks.AlgebraicGeometry.Space.hasCokernel_modules
attribute [local instance] Stacks.AlgebraicGeometry.Space.moduleChartSections
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

namespace Stacks.Submodule.C1573
end Stacks.Submodule.C1573
namespace Stacks.Algebraization.C1573
end Stacks.Algebraization.C1573
namespace AlgebraicGeometry.Space.C1573
end AlgebraicGeometry.Space.C1573

/-!
# The adic quotients of a module, read on the chart scheme of a base change

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces, `V` an affine étale chart of
`Y`, `U = V ×_Y X` the base-changed chart and `f_V : U ⟶ V` the morphism of chart schemes.  For a
sheaf of ideals `𝒥 ⊆ 𝒪_Y` cartesian on affine charts let `𝓘 = f⁻¹𝒥 · 𝒪_X` and let `ℐ` be the
inverse image along `f_V` of the ideal sheaf `𝒥(V)~` of the affine scheme `V`.  For a coherent
`𝒪_X`-module `𝓕` with chart restriction `𝓕|_U`, the chart restriction of `𝓕 / 𝓘ⁿ⁺¹𝓕` is
`𝓕|_U / ℐⁿ⁺¹ 𝓕|_U`, compatibly with the projections
(`AlgebraicGeometry.Space.C1573.chartAdicQuotientIso`).

## Main definitions

* `AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal`: the ideal sheaf `ℐ` on the chart scheme
  of `U`.
* `AlgebraicGeometry.Space.C1573.chartAdicQuotientIso`: the identification of the chart
  restriction of `𝓕 / 𝓘ⁿ⁺¹𝓕` with `𝓕|_U / ℐⁿ⁺¹ 𝓕|_U`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

/-- The preimage of `I • ⊤` under a linear equivalence is `I • ⊤`. -/
theorem Stacks.Submodule.C1573.comap_equiv_smul_top {A M N : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (I : Ideal A) :
    Submodule.comap e.toLinearMap (I • (⊤ : Submodule A N)) = I • ⊤ := by
  rw [Submodule.comap_equiv_eq_map_symm, Submodule.map_smul'', Submodule.map_top,
    LinearMap.range_eq_top.mpr e.symm.surjective]

/-- A subsheaf contained in the kernel submodule of a morphism of `𝒪_X`-modules is killed by
it. -/
theorem Stacks.Algebraization.C1573.ι_comp_eq_zero_of_le_kernelSubmodule
    {T : AlgebraicGeometry.Scheme.{u}}
    {M N : T.Modules} (h : M ⟶ N) (P : M.Submodule)
    (hP : P ≤ Stacks.Algebraization.kernelSubmodule h) :
    (P.ι : (P.toSheafOfModules : T.Modules) ⟶ M) ≫ h =
      (HasZeroMorphisms.zero (C := T.Modules) (P.toSheafOfModules : T.Modules) N).zero := by
  refine AlgebraicGeometry.Scheme.Modules.hom_ext _ _ fun U => ?_
  ext x
  have hx := hP (op U) x.property
  rwa [Stacks.Algebraization.kernelSubmodule_toSubmodule_obj] at hx

namespace AlgebraicGeometry.Space

open _root_.Stacks.AlgebraicGeometry.C1573 _root_.AlgebraicGeometry.Space.C1573
variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The chart restriction of a coherent module to a locally Noetherian chart scheme is
coherent.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.isCoherent_chartZariskiModule (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (hM : Stacks.AlgebraicGeometry.Space.IsCoherent B S hS X.obj X.property M)
    (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) (hA : IsLocallyNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme A)) :
    Stacks.Root.SheafOfModules.IsCoherent ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X A).obj M) :=
  Stacks.AlgebraicGeometry.IrreducibleDevissage.isCoherent_of_iso'
    ((Stacks.AlgebraicGeometry.Space.restrictToChartSchemeIsoChartComparisonPushforward B S hS X A M).symm ≪≫
      Stacks.AlgebraicGeometry.Space.restrictToChartSchemeIsoChartSchemeModule B S hS X M hM.toIsQuasicoherentOnSite A)
    (Stacks.AlgebraicGeometry.Space.isCoherent_chartSchemeModule_of_isLocallyNoetherian B S hS X M hM A hA)

variable {X Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
  (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj) [IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V)]
  (J : (SheafOfModules.unit
    ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS Y.obj Y.property).O))).Submodule)

/-- The inverse image along `f_V` of the ideal sheaf `𝒥(V)~` of the affine scheme `V`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal :
    (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J)).comap
    (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)

variable [IsLocallyNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V))]
  (F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (hF : Stacks.AlgebraicGeometry.Space.IsCoherent B S hS X.obj X.property F)

/-- The chart restriction of a coherent module, as a coherent module on the chart scheme. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.C1573.chartCoherentModule :
    Stacks.AlgebraicGeometry.SheafOfModules.CoherentModules
      (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).ringCatSheaf :=
  ⟨(Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj F,
    Stacks.AlgebraicGeometry.Space.C1573.isCoherent_chartZariskiModule B S hS X F hF _ inferInstance⟩

omit [IsLocallyNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V))] in
/-- The chart restriction of `𝓕 / 𝓘ⁿ⁺¹𝓕` is annihilated by `ℐⁿ⁺¹` on every affine open. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotient_annihilated (n : ℕ)
    (hJ : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts J.toSheafOfModules)
    (W : (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).affineOpens) :
    (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J).ideal W ^ (n + 1) •
      (⊤ : Submodule Γ(Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V), W.val)
        Γ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj
          (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J)
              (n + 1) F),
          W.val)) = ⊥ := by
  obtain ⟨W, hW⟩ := W
  refine le_antisymm (Submodule.smul_le.2 fun r hr x _ => ?_) bot_le
  let g : Γ(Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V), W) →+*
      Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property
        (Stacks.AlgebraicGeometry.Space.openChartOfComparison B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) W) :=
    Stacks.AlgebraicGeometry.Space.chartSectionsRingHom B S hS X _ W
  have hmem := (Ideal.map_pow g _ (n + 1)).le (Ideal.mem_map_of_mem g hr)
  rw [show Ideal.map g ((Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J).ideal ⟨W, hW⟩) =
    Stacks.AlgebraicGeometry.Space.chartIdeal B S hS X (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J)
      (Stacks.AlgebraicGeometry.Space.openChartOfComparison B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) W) from
    Stacks.AlgebraicGeometry.Space.C1573.map_chartSectionsRingHom_ideal_comap B S hS f hf V J hJ W hW] at hmem
  exact Stacks.AlgebraicGeometry.Space.isPowAnnihilated_smallEtaleAdicQuotient B S hS X.obj X.property
    (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J) (n + 1) F _ _ hmem x

/-- **The comparison `𝓕|_U / ℐⁿ⁺¹ 𝓕|_U ⟶ (𝓕 / 𝓘ⁿ⁺¹𝓕)|_U`**, induced by the chart restriction of
the projection `𝓕 ⟶ 𝓕 / 𝓘ⁿ⁺¹𝓕`. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientHom (hJ : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts J.toSheafOfModules) (n : ℕ) :
    ((Stacks.Algebraization.completionFunctor _ (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J)).obj
        (Stacks.AlgebraicGeometry.Space.C1573.chartCoherentModule B S hS f hf V F hF)).obj.obj (op n) ⟶
      (Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj
        (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J)
            (n + 1) F) :=
  eqToHom (Stacks.Algebraization.completionFunctor_obj _ _ _ n) ≫
    cokernel.desc (C := (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).Modules) _
      ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).map
        (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientProjection B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J)
          (n + 1) F))
      (Stacks.Algebraization.C1573.ι_comp_eq_zero_of_le_kernelSubmodule _ _
        (Stacks.Coherent.idealPowerMultiple_le_kernelSubmodule _ (n + 1) _
          (Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotient_annihilated B S hS f hf V J F n hJ)))

/-- The comparison carries the projection of the chart restriction to the chart restriction of
the projection. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.completionProjection_comp_chartAdicQuotientHom
    (hJ : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts J.toSheafOfModules) (n : ℕ) :
    Stacks.Algebraization.completionProjection _ (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J)
        (Stacks.AlgebraicGeometry.Space.C1573.chartCoherentModule B S hS f hf V F hF) n ≫
        Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientHom B S hS f hf V J F hF hJ n =
      (Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).map
        (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientProjection B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J)
          (n + 1) F) := by
  rw [Stacks.Algebraization.completionProjection, Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientHom]
  refine (Category.assoc (obj := (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).Modules)
    _ _ _).trans ?_
  have key : ∀ {C : Type (u + 1)} [Category.{u} C] {A P P' D : C} (π : A ⟶ P) (h : P' = P)
      (d : P ⟶ D), π ≫ eqToHom h.symm ≫ eqToHom h ≫ d = π ≫ d := by
    intros
    simp
  exact (key _ _ _).trans
    (cokernel.π_desc (C := (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).Modules) _ _ _)

/-- **The comparison `𝓕|_U / ℐⁿ⁺¹ 𝓕|_U ⟶ (𝓕 / 𝓘ⁿ⁺¹𝓕)|_U` is an isomorphism**, for `𝒥` cartesian
on affine charts with finitely generated ideals of sections over the affine charts: over an
affine open `W` both sides are the quotient of the sections of `𝓕` over the chart `W` cuts out by
the `(n+1)`-st power of one ideal. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.isIso_chartAdicQuotientHom (hJ : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts J.toSheafOfModules)
    (hJfg : ∀ Q : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj, IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme Q) →
      (Stacks.AlgebraicGeometry.Space.chartSectionsIdeal B S hS Y J Q).FG) (n : ℕ) :
    IsIso (Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientHom B S hS f hf V J F hF hJ n) := by
  have hIcart := Stacks.AlgebraicGeometry.Space.C1573.isCartesianOnAffineCharts_pullbackIdealSubsheaf B S hS f hf J hJ hJfg
  have hFcart := Stacks.AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.obj X.property F
    hF.toIsQuasicoherentOnSite
  refine Stacks.AlgebraicGeometry.Scheme.Modules.C1573.isIso_of_bijective_app_affineOpens _ fun ⟨W, hW⟩ => ?_
  have hWc : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme
      (Stacks.AlgebraicGeometry.Space.openChartOfComparison B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) W)) := hW
  have hcomp := congrArg (fun k => k.val.app (op W))
    (Stacks.AlgebraicGeometry.Space.C1573.completionProjection_comp_chartAdicQuotientHom B S hS f hf V J F hF hJ n)
  have hπ := Stacks.AlgebraicGeometry.Space.surjective_val_app_idealPowerQuotient_π B S hS X.obj X.property
    (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J) hIcart F hFcart (n + 1) hWc
  have hπk := Stacks.AlgebraicGeometry.Space.ker_val_app_idealPowerQuotient_π B S hS X.obj X.property
    (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J) hIcart F hFcart (n + 1) hWc
  have hx : ∀ x : Γ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj F, W),
      (Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientHom B S hS f hf V J F hF hJ n).app W
        ((Stacks.Algebraization.completionProjection _ (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J)
          (Stacks.AlgebraicGeometry.Space.C1573.chartCoherentModule B S hS f hf V F hF) n).val.app (op W) x) =
      (cokernel.π
          (Stacks.AlgebraicGeometry.Space.idealPowerMultiple B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J) (n + 1)
        F).ι).val.app (op (Stacks.AlgebraicGeometry.Space.openChartOfComparison B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) W))
          x :=
    fun x => ConcreteCategory.congr_hom hcomp x
  change Function.Bijective ((Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientHom B S hS f hf V J F hF hJ n).app W)
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun z => ?_⟩
  · obtain ⟨x, rfl⟩ := Stacks.Algebraization.completionProjection_app_surjective _
      (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J) (Stacks.AlgebraicGeometry.Space.C1573.chartCoherentModule B S hS f hf V F hF) n ⟨W, hW⟩ y
    replace hy := (hx x).symm.trans hy
    let g : Γ(Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V), W) →+*
        Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property
          (Stacks.AlgebraicGeometry.Space.openChartOfComparison B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) W) :=
      Stacks.AlgebraicGeometry.Space.chartSectionsRingHom B S hS X _ W
    have hg : Ideal.map g ((Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J).ideal ⟨W, hW⟩) =
        Stacks.AlgebraicGeometry.Space.chartSectionIdeal B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J)
          (Stacks.AlgebraicGeometry.Space.openChartOfComparison B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) W) :=
      Stacks.AlgebraicGeometry.Space.C1573.map_chartSectionsRingHom_ideal_comap B S hS f hf V J hJ W hW
    have hmem : x ∈ (Ideal.map g ((Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J).ideal ⟨W, hW⟩)) ^ (n + 1) •
          (⊤ : Submodule (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.openChartOfComparison B S hS X
            ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) W)) (F.val.obj (op (Stacks.AlgebraicGeometry.Space.openChartOfComparison B S hS X
            ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) W)))) := by
      rwa [hg, ← hπk]
    have hmem' := Stacks.Submodule.mem_pow_smul_top_of_mem_map_pow_smul_top g
      (Stacks.AlgebraicGeometry.Space.surjective_chartSectionsRingHom B S hS X _ W)
      (show Γ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj
        F, W) ≃+ F.val.obj (op (Stacks.AlgebraicGeometry.Space.openChartOfComparison B S hS X
          ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) W)) from AddEquiv.refl _)
      (fun _ _ => rfl) _ (n + 1) hmem
    exact (Stacks.Algebraization.completionProjection_app_ker _
      (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J) (Stacks.AlgebraicGeometry.Space.C1573.chartCoherentModule B S hS f hf V F hF) n
        ⟨W, hW⟩).ge hmem'
  · obtain ⟨x, rfl⟩ := hπ z
    exact ⟨_, hx x⟩

/-- **The chart restriction of `𝓕 / 𝓘ⁿ⁺¹𝓕` is `𝓕|_U / ℐⁿ⁺¹ 𝓕|_U`.** -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientIso (hJ : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts J.toSheafOfModules)
    (hJfg : ∀ Q : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj, IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme Q) →
      (Stacks.AlgebraicGeometry.Space.chartSectionsIdeal B S hS Y J Q).FG) (n : ℕ) :
    ((Stacks.Algebraization.completionFunctor _ (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J)).obj
        (Stacks.AlgebraicGeometry.Space.C1573.chartCoherentModule B S hS f hf V F hF)).obj.obj (op n) ≅
      (Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj
        (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J)
            (n + 1) F) :=
  haveI := Stacks.AlgebraicGeometry.Space.C1573.isIso_chartAdicQuotientHom B S hS f hf V J F hF hJ hJfg n
  asIso (Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientHom B S hS f hf V J F hF hJ n)

/-- **The sections over `V` of the direct image of `𝓕 / 𝓘ⁿ⁺¹𝓕` are the global sections of
`𝓕|_U / ℐⁿ⁺¹ 𝓕|_U`**, linearly over `Γ(V, 𝒪_V)`. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.chartDirectImageAdicQuotientIso (hJ : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts J.toSheafOfModules)
    (hJfg : ∀ Q : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj, IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme Q) →
      (Stacks.AlgebraicGeometry.Space.chartSectionsIdeal B S hS Y J Q).FG) (n : ℕ) :
    (Stacks.AlgebraicGeometry.Space.C1573.chartSectionsTop B S hS V).obj ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj
        (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J)
            (n + 1) F)) ≅
      (Stacks.Algebraization.affineSectionFunctor ⟨⊤, isAffineOpen_top (Stacks.AlgebraicGeometry.Space.chartScheme V)⟩).obj
        ((Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)).obj
          (((Stacks.Algebraization.completionFunctor _ (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J)).obj
            (Stacks.AlgebraicGeometry.Space.C1573.chartCoherentModule B S hS f hf V F hF)).obj.obj (op n))) :=
  (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsEquiv B S hS f hf V _).toModuleIso ≪≫
    (Stacks.Algebraization.affineSectionFunctor ⟨⊤, isAffineOpen_top (Stacks.AlgebraicGeometry.Space.chartScheme V)⟩).mapIso
      ((Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)).mapIso
        (Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientIso B S hS f hf V J F hF hJ hJfg n).symm)

/-- The identification `chartDirectImageAdicQuotientIso` sends a section `y` of the direct image
of `𝓕 / 𝓘ⁿ⁺¹𝓕` over `V` to the image under the inverse of `chartAdicQuotientIso` of its section
over the chart scheme of `U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartDirectImageAdicQuotientIso_hom_apply
    (hJ : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts J.toSheafOfModules)
    (hJfg : ∀ Q : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj, IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme Q) →
      (Stacks.AlgebraicGeometry.Space.chartSectionsIdeal B S hS Y J Q).FG) (n : ℕ)
    (y : ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS X.obj X.property
      (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J) (n + 1) F)).val.obj (op V)) :
    (Stacks.AlgebraicGeometry.Space.C1573.chartDirectImageAdicQuotientIso B S hS f hf V J F hF hJ hJfg n).hom y =
      (Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientIso B S hS f hf V J F hF hJ hJfg n).inv.app _
        (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V _ y) :=
  rfl

/-- Equal morphisms of `𝒪_T`-modules agree on sections. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.hom_app_apply_congr {T : AlgebraicGeometry.Scheme.{u}} {M N : T.Modules}
    {a b : M ⟶ N} (h : a = b) (W : T.Opens) (x : Γ(M, W)) :
    Scheme.Modules.Hom.app a W x = Scheme.Modules.Hom.app b W x :=
  h ▸ rfl

/-- The identification of the sections of the direct image of `𝓕 / 𝓘ⁿ⁺¹𝓕` carries the direct
image of the projection to the projection of the chart restriction. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartDirectImageAdicQuotientIso_hom_projection
    (hJ : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts J.toSheafOfModules)
    (hJfg : ∀ Q : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj, IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme Q) →
      (Stacks.AlgebraicGeometry.Space.chartSectionsIdeal B S hS Y J Q).FG) (n : ℕ)
    (x : ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F).val.obj (op V)) :
    (Stacks.AlgebraicGeometry.Space.C1573.chartDirectImageAdicQuotientIso B S hS f hf V J F hF hJ hJfg n).hom
        (((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).map (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientProjection B S hS X.obj X.property
          (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J) (n + 1) F)).val.app (op V) x) =
      ((Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)).map
        (Stacks.Algebraization.completionProjection _ (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J)
          (Stacks.AlgebraicGeometry.Space.C1573.chartCoherentModule B S hS f hf V F hF) n)).app ⊤
        (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V F x) := by
  rw [Stacks.AlgebraicGeometry.Space.C1573.chartDirectImageAdicQuotientIso_hom_apply, Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap_naturality]
  have h2 : (Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).map
      (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientProjection B S hS X.obj X.property
          (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J) (n + 1)
        F) ≫
      (Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientIso B S hS f hf V J F hF hJ hJfg n).inv =
      Stacks.Algebraization.completionProjection _ (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J)
        (Stacks.AlgebraicGeometry.Space.C1573.chartCoherentModule B S hS f hf V F hF) n := by
    rw [← Stacks.AlgebraicGeometry.Space.C1573.completionProjection_comp_chartAdicQuotientHom B S hS f hf V J F hF hJ n]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientIso B S hS f hf V J F hF hJ hJfg n).hom_inv_id) |>.trans
      (Category.comp_id _)
  exact Stacks.AlgebraicGeometry.Space.hom_app_apply_congr h2 _ _

omit [IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V)]
  [IsLocallyNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V))] in
/-- The chart cut out by an open, mapped into the chart cut out by `⊤`, is the chart of the
open. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonHom_comp_toChart
    (W : (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).Opens) :
    Stacks.AlgebraicGeometry.Space.openChartOfComparisonHom B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) (le_top : W ≤ ⊤) ≫
        Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X _ ⊤ =
      Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X _ W := by
  refine Stacks.AlgebraicGeometry.Space.hom_ext_of_toScheme_map_eq B S hS ?_
  rw [Functor.map_comp, Functor.map_comp, Stacks.AlgebraicGeometry.Space.C1573.toScheme_map_openChartOfComparisonToChart,
    Stacks.AlgebraicGeometry.Space.C1573.toScheme_map_openChartOfComparisonToChart, Stacks.AlgebraicGeometry.Space.toScheme_map_toOver_map_openChartOfComparisonHom]
  exact Scheme.homOfLE_ι _ _

/-- **The comparison `𝓕|_U / ℐⁿ⁺¹ ≅ (𝓕/𝓘ⁿ⁺¹𝓕)|_U`, at an open `W` of the chart scheme, carries
the restriction to `W` of the image of a section of `f_*(𝓕/𝓘ⁿ⁺¹𝓕)` over `V` to the canonical map
of sections at the chart diagram of `W`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientHom_app_restrict (hJ : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts J.toSheafOfModules)
    (hJfg : ∀ Q : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj, IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme Q) →
      (Stacks.AlgebraicGeometry.Space.chartSectionsIdeal B S hS Y J Q).FG) (n : ℕ)
    (W : (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).Opens)
    (y : ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS X.obj X.property
      (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J) (n + 1) F)).val.obj (op V)) :
    (Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientHom B S hS f hf V J F hF hJ n).app W
        ((((Stacks.Algebraization.completionFunctor _ (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J)).obj
          (Stacks.AlgebraicGeometry.Space.C1573.chartCoherentModule B S hS f hf V F hF)).obj.obj (op n)).presheaf.map
            (homOfLE (le_top : W ≤ ⊤)).op
          ((Stacks.AlgebraicGeometry.Space.C1573.chartDirectImageAdicQuotientIso B S hS f hf V J F hF hJ hJfg n).hom y)) =
      Stacks.AlgebraicGeometry.Space.modulePushforwardCounitApp B S hS f _ (Stacks.AlgebraicGeometry.Space.C1573.baseChangeOpenChartDiagram B S hS f hf V W) y := by
  rw [Stacks.AlgebraicGeometry.Space.C1573.chartDirectImageAdicQuotientIso_hom_apply]
  have h1 := ConcreteCategory.congr_hom
    ((Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientHom B S hS f hf V J F hF hJ n).mapPresheaf.naturality
      (homOfLE (le_top : W ≤ ⊤)).op)
    ((Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientIso B S hS f hf V J F hF hJ hJfg n).inv.app ⊤
      (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V _ y))
  refine h1.trans ?_
  have h2 := Stacks.AlgebraicGeometry.Space.hom_app_apply_congr (Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientIso B S hS f hf V J F hF hJ hJfg n).inv_hom_id
    ⊤ (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V _ y)
  refine (congrArg (fun z =>
    ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj
      (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J) (n + 1)
        F)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op z) h2).trans ?_
  have hcond : (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).map (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X _ W) ≫
      (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS f hf V).g =
      (Stacks.AlgebraicGeometry.Space.C1573.baseChangeOpenChartDiagram B S hS f hf V W).g ≫ (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).map (𝟙 V) :=
    (Category.comp_id _).symm.trans
      (congrArg (fun k => (Stacks.AlgebraicGeometry.Space.C1573.baseChangeOpenChartDiagram B S hS f hf V W).g ≫ k)
        ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS Y.obj).map_id V).symm)
  have h3 := Stacks.AlgebraicGeometry.Space.modulePushforwardCounitApp_naturality B S hS f
    (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J) (n + 1) F)
    (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS f hf V) (Stacks.AlgebraicGeometry.Space.C1573.baseChangeOpenChartDiagram B S hS f hf V W)
    (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X _ W) (𝟙 V) hcond y
  have h4 : ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS X.obj X.property
      (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J) (n + 1) F)).val.map (𝟙 V).op y = y :=
    ConcreteCategory.congr_hom (((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS
      X.obj X.property (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J) (n + 1) F)).val.presheaf.map_id (op V)) y
  have h3' := (congrArg (Stacks.AlgebraicGeometry.Space.modulePushforwardCounitApp B S hS f
    (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J) (n + 1) F)
    (Stacks.AlgebraicGeometry.Space.C1573.baseChangeOpenChartDiagram B S hS f hf V W)) h4).symm.trans h3
  refine Eq.trans ?_ h3'.symm
  exact (PresheafOfModules.map_comp_apply
    (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.C1573.inverseImageIdeal B S hS f hf J) (n + 1) F).val
    (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonToChart B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) ⊤).op
    (Stacks.AlgebraicGeometry.Space.openChartOfComparisonHom B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V) (le_top : W ≤ ⊤)).op
    _).symm.trans (PresheafOfModules.congr_map_apply _
      (op_comp.symm.trans (congrArg Quiver.Hom.op
        (Stacks.AlgebraicGeometry.Space.C1573.openChartOfComparisonHom_comp_toChart B S hS f hf V W))) _)

section DirectImage

attribute [local instance] Stacks.Algebraization.sectionsModuleΓSheafVal
  Stacks.Algebraization.sectionsModuleΓ

variable [IsNoetherianRing Γ(Stacks.AlgebraicGeometry.Space.chartScheme V, ⊤)]

namespace C1573
/-- The affine chart scheme of `V` with Noetherian ring of global sections is Noetherian. -/
instance _root_.Stacks.AlgebraicGeometry.Space.C1573.instIsNoetherianChartScheme : _root_.AlgebraicGeometry.IsNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme V) :=
  haveI := Stacks.Coherent.isLocallyNoetherian_of_isNoetherianRing_top (Stacks.AlgebraicGeometry.Space.chartScheme V)
  ⟨⟩

end C1573
omit [IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V)]
  [IsLocallyNoetherian (Stacks.AlgebraicGeometry.Space.chartScheme ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V))]
  [IsNoetherianRing Γ(Stacks.AlgebraicGeometry.Space.chartScheme V, ⊤)] in
/-- The morphism of chart schemes `f_V : U ⟶ V` is proper when `f` is. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.isProper_chartBaseChangeSchemeHom (hfp : Stacks.AlgebraicGeometry.Space.IsProper B S hS f.hom) :
    _root_.AlgebraicGeometry.IsProper (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V) :=
  Stacks.AlgebraicGeometry.Space.isProper_toScheme_smallBaseChangeProjection B S hS f hf hfp V

variable (hfp : Stacks.AlgebraicGeometry.Space.IsProper B S hS f.hom)

include hfp hF in
/-- For `f` proper and `𝓕` coherent, the direct image along `f_V` of the chart restriction
`𝓕|_U` is coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.isCoherent_pushforward_chartZariskiModule :
    (Stacks.Root.SheafOfModules.IsCoherent ((Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)).obj
      ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj F))) :=
  have := Stacks.AlgebraicGeometry.Space.C1573.isProper_chartBaseChangeSchemeHom B S hS f hf V hfp
  have := Stacks.AlgebraicGeometry.Space.C1573.isCoherent_chartZariskiModule B S hS X F hF ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)
    inferInstance
  Stacks.AlgebraicGeometry.ProperCoherenceWitness.isCoherent_pushforward _ _

/-- The direct image along `f_V` of the chart restriction of `𝓕`, as a coherent module. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardCoherent :
    Stacks.AlgebraicGeometry.SheafOfModules.CoherentModules (Stacks.AlgebraicGeometry.Space.chartScheme V).ringCatSheaf :=
  ⟨(Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)).obj
      ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj F),
    Stacks.AlgebraicGeometry.Space.C1573.isCoherent_pushforward_chartZariskiModule B S hS f hf V F hF hfp⟩

variable (hJ : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts J.toSheafOfModules)
  (hM : Stacks.AlgebraicGeometry.Space.IsCartesianOnAffineCharts ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F))

/-- The sections over `V` of `(f_*𝓕) / 𝒥ⁿ⁺¹(f_*𝓕)` are `(f_*𝓕)(V) / 𝒥(V)ⁿ⁺¹`, read over
`Γ(V, 𝒪_V)`. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientSectionsEquiv (n : ℕ) :
    (Stacks.AlgebraicGeometry.Space.C1573.chartSectionsTop B S hS V).obj (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS Y.obj Y.property J (n + 1)
        ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F)) ≃ₗ[Γ(Stacks.AlgebraicGeometry.Space.chartScheme V, ⊤)]
      (Stacks.AlgebraicGeometry.Space.C1573.chartSectionsTop B S hS V).obj ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F) ⧸
        (Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J ^ (n + 1) •
          (⊤ : Submodule Γ(Stacks.AlgebraicGeometry.Space.chartScheme V, ⊤)
            ((Stacks.AlgebraicGeometry.Space.C1573.chartSectionsTop B S hS V).obj ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F)))) :=
  Stacks.AlgebraicGeometry.Space.C1573.adicQuotientSectionsEquivOfIsAffine B S hS Y.obj Y.property J hJ _ hM (n +
      1) ‹IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V)›

/-- The projection of the global sections of `f_{V*}𝓕|_U` onto those of its `n`-th completion
term, read on the sections of `f_*𝓕` over `V`. -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardProjection (n : ℕ) :
    (Stacks.AlgebraicGeometry.Space.C1573.chartSectionsTop B S hS V).obj ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F) →ₗ[Γ(Stacks.AlgebraicGeometry.Space.chartScheme V, ⊤)]
      Γ(((Stacks.Algebraization.completionFunctor _
          (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J))).obj
            (Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardCoherent B S hS f hf V F hF hfp)).obj.obj (op n), ⊤) :=
  (Stacks.AlgebraicGeometry.Scheme.Modules.sectionsLinearMap (Stacks.Algebraization.completionProjection _ _
      (Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardCoherent B S hS f hf V F hF hfp) n) ⊤).comp
    (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsEquiv B S hS f hf V F).toLinearMap

/-- `chartPushforwardProjection` applied to a section `x` of `f_*𝓕` over `V` is the projection
onto the `n`-th completion term of the corresponding global section of `f_{V*}𝓕|_U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardProjection_apply (n : ℕ)
    (x : ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F).val.obj (op V)) :
    Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardProjection B S hS f hf V J F hF hfp n x =
      Scheme.Modules.Hom.app (Stacks.Algebraization.completionProjection _
        (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J))
        (Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardCoherent B S hS f hf V F hF hfp) n) ⊤
        (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V F x) :=
  rfl

/-- The projection `chartPushforwardProjection` is surjective. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.surjective_chartPushforwardProjection (n : ℕ) :
    Function.Surjective (Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardProjection B S hS f hf V J F hF hfp n) :=
  (Stacks.Algebraization.completionProjection_app_surjective _ _
    (Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardCoherent B S hS f hf V F hF hfp) n ⟨⊤, isAffineOpen_top _⟩).comp
    (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsEquiv B S hS f hf V F).surjective

/-- The kernel of `chartPushforwardProjection` is `𝒥(V)ⁿ⁺¹ • ⊤`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.ker_chartPushforwardProjection (n : ℕ) :
    LinearMap.ker (Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardProjection B S hS f hf V J F hF hfp n) =
      Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J ^ (n + 1) • ⊤ := by
  have h := Stacks.Algebraization.completionProjection_app_ker _
    (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J))
    (Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardCoherent B S hS f hf V F hF hfp) n ⟨⊤, isAffineOpen_top _⟩
  rw [Stacks.Coherent.ofIdealTop_ideal_top] at h
  have h' : LinearMap.ker (Stacks.AlgebraicGeometry.Scheme.Modules.sectionsLinearMap
      (Stacks.Algebraization.completionProjection _
        (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J))
        (Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardCoherent B S hS f hf V F hF hfp) n) ⊤) =
        Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J ^ (n + 1) • ⊤ :=
    SetLike.ext fun x => SetLike.ext_iff.mp h x
  rw [Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardProjection, LinearMap.ker_comp, h']
  exact Stacks.Submodule.C1573.comap_equiv_smul_top _ _

/-- **The sections over `V` of `(f_*𝓕) / 𝒥ⁿ⁺¹(f_*𝓕)` are the global sections of the `n`-th term
of the completion of `f_{V*}𝓕|_U` along `𝒥(V)~`.** -/
def _root_.Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardAdicQuotientEquiv (n : ℕ) :
    (Stacks.AlgebraicGeometry.Space.C1573.chartSectionsTop B S hS V).obj (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS Y.obj Y.property J (n + 1)
        ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F)) ≃ₗ[Γ(Stacks.AlgebraicGeometry.Space.chartScheme V, ⊤)]
      Γ(((Stacks.Algebraization.completionFunctor _
          (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J))).obj
            (Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardCoherent B S hS f hf V F hF hfp)).obj.obj (op n), ⊤) :=
  (Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientSectionsEquiv B S hS f V J F hJ hM n).trans
    ((Submodule.quotEquivOfEq _ _
      (Stacks.AlgebraicGeometry.Space.C1573.ker_chartPushforwardProjection B S hS f hf V J F hF hfp n).symm).trans
      (LinearMap.quotKerEquivOfSurjective _
        (Stacks.AlgebraicGeometry.Space.C1573.surjective_chartPushforwardProjection B S hS f hf V J F hF hfp n)))

/-- The identification carries the projection of `f_*𝓕` to the projection of `f_{V*}𝓕|_U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardAdicQuotientEquiv_projection (n : ℕ)
    (x : ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F).val.obj (op V)) :
    Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardAdicQuotientEquiv B S hS f hf V J F hF hfp hJ hM n
        ((Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientProjection B S hS Y.obj Y.property J (n + 1)
          ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F)).val.app (op V) x) =
      Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardProjection B S hS f hf V J F hF hfp n x := by
  have h : Stacks.AlgebraicGeometry.Space.C1573.chartAdicQuotientSectionsEquiv B S hS f V J F hJ hM n
      ((Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientProjection B S hS Y.obj Y.property J (n + 1)
        ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F)).val.app (op V) x) = Submodule.Quotient.mk x :=
    Stacks.AlgebraicGeometry.Space.C1573.adicQuotientSectionsEquivOfIsAffine_projection B S hS Y.obj Y.property J hJ _ hM (n + 1)
      ‹IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V)› x
  exact (congrArg (fun z => ((Submodule.quotEquivOfEq _ _
    (Stacks.AlgebraicGeometry.Space.C1573.ker_chartPushforwardProjection B S hS f hf V J F hF hfp n).symm).trans
      (LinearMap.quotKerEquivOfSurjective _
        (Stacks.AlgebraicGeometry.Space.C1573.surjective_chartPushforwardProjection B S hS f hf V J F hF hfp n))) z) h).trans rfl

/-- **The comparison `(f_*𝓕)/𝒥ⁿ⁺¹ ⟶ f_*(𝓕/𝓘ⁿ⁺¹𝓕)` on the sections over `V` is the scheme
comparison `(f_{V*}𝓕|_U)^ ⟶ f_{V*}(𝓕|_U^)` of Stacks 088B on global sections**, through the two
identifications of sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.C1573.chartDirectImageAdicQuotientIso_comparison
    (hJfg : ∀ Q : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Y.obj, IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme Q) →
      (Stacks.AlgebraicGeometry.Space.chartSectionsIdeal B S hS Y J Q).FG) (n : ℕ)
    (y : (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotient B S hS Y.obj Y.property J (n + 1)
      ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F)).val.obj (op V)) :
    haveI := Stacks.AlgebraicGeometry.Space.C1573.isCoherent_chartZariskiModule B S hS X F hF ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)
      inferInstance
    haveI := Stacks.AlgebraicGeometry.Space.C1573.isCoherent_pushforward_chartZariskiModule B S hS f hf V F hF hfp
    (Stacks.AlgebraicGeometry.Space.C1573.chartDirectImageAdicQuotientIso B S hS f hf V J F hF hJ hJfg n).hom
        ((Stacks.AlgebraicGeometry.Space.C1573.directImageQuotientComparison B S hS f hf J F (n + 1)).val.app (op V) y) =
      (Scheme.Modules.Hom.app ((Stacks.Coherent.pushforwardCompletionComparison
        (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)
        (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J))
        ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj F)).app (op n)) ⊤
        (Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardAdicQuotientEquiv B S hS f hf V J F hF hfp hJ hM n y) :
        ↑((Stacks.Algebraization.affineSectionFunctor ⟨⊤, isAffineOpen_top (Stacks.AlgebraicGeometry.Space.chartScheme V)⟩).obj
          ((Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)).obj
            (((Stacks.Algebraization.completionFunctor _ (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J)).obj
              (Stacks.AlgebraicGeometry.Space.C1573.chartCoherentModule B S hS f hf V F hF)).obj.obj (op n))))) := by
  have := Stacks.AlgebraicGeometry.Space.C1573.isCoherent_chartZariskiModule B S hS X F hF ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)
    inferInstance
  have := Stacks.AlgebraicGeometry.Space.C1573.isCoherent_pushforward_chartZariskiModule B S hS f hf V F hF hfp
  obtain ⟨x, rfl⟩ : ∃ x, (Stacks.AlgebraicGeometry.Space.smallEtaleAdicQuotientProjection B S hS Y.obj Y.property J (n + 1)
      ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS f).obj F)).val.app (op V) x = y :=
    Stacks.AlgebraicGeometry.Space.surjective_val_app_idealPowerQuotient_π B S hS Y.obj Y.property J hJ _ hM (n + 1)
      ‹IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V)› y
  have h1 := congrArg (fun k => k.val.app (op V) x)
    (Stacks.AlgebraicGeometry.Space.C1573.projection_directImageQuotientComparison B S hS f hf J F (n + 1))
  refine (congrArg (Stacks.AlgebraicGeometry.Space.C1573.chartDirectImageAdicQuotientIso B S hS f hf V J F hF hJ hJfg n).hom h1).trans ?_
  refine (Stacks.AlgebraicGeometry.Space.C1573.chartDirectImageAdicQuotientIso_hom_projection B S hS f hf V J F hF hJ hJfg n x).trans ?_
  refine Eq.trans ?_ (congrArg (Scheme.Modules.Hom.app
      ((Stacks.Coherent.pushforwardCompletionComparison
        (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)
        (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J))
        ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj F)).app (op n)) ⊤)
    (Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardAdicQuotientEquiv_projection B S hS f hf V J F hF hfp hJ hM n x).symm)
  rw [Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardProjection_apply]
  have h2 : Stacks.Algebraization.completionProjection _
      (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J))
      (Stacks.AlgebraicGeometry.Space.C1573.chartPushforwardCoherent B S hS f hf V F hF hfp) n ≫
        (Stacks.Coherent.pushforwardCompletionComparison (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)
          (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J))
          ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj F)).app (op n) =
      (Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)).map
        (Stacks.Algebraization.completionProjection _ (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeIdeal B S hS f hf V J)
          (Stacks.AlgebraicGeometry.Space.C1573.chartCoherentModule B S hS f hf V F hF) n) :=
    Stacks.Coherent.pushforwardCompletionComponent_π
      (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSchemeHom B S hS f hf V)
      (Scheme.IdealSheafData.ofIdealTop (Stacks.AlgebraicGeometry.Space.C1573.chartTopIdeal B S hS V J))
      ((Stacks.AlgebraicGeometry.Space.C1573.chartZariskiModule B S hS X ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS f hf).obj V)).obj F) n
  exact (Stacks.AlgebraicGeometry.Space.hom_app_apply_congr h2 ⊤ (Stacks.AlgebraicGeometry.Space.C1573.chartBaseChangeSectionsMap B S hS f hf V F x)).symm

end DirectImage

end AlgebraicGeometry.Space
