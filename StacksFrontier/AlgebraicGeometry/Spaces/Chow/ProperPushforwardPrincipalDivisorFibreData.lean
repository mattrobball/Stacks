module

public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardPrincipalDivisorChartRing
public import StacksFrontier.AlgebraicGeometry.Spaces.RationalFunctionsMeromorphicChartFraction

/-!
# The generic fibres of the chart of Stacks 0EQ4, as the data of the algebraic identity

-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry

/-- **A cocartesian square of commutative rings along a localization is a localization.** If
`A ⟶ F` is a localization at `M` and the square `A ⟶ C`, `A ⟶ F`, `C ⟶ T`, `F ⟶ T` is a pushout,
then `C ⟶ T` is the localization of `C` at the image of `M`. -/
theorem _root_.Stacks.AlgebraicGeometry.isLocalization_of_isPushout_commRingCat {A F C T : CommRingCat.{u}} (a : A ⟶ C)
    (b : A ⟶ F) (c : C ⟶ T) (d : F ⟶ T) (h : IsPushout a b c d) (M : Submonoid A)
    (hF : letI := b.hom.toAlgebra; IsLocalization M F) :
    letI := c.hom.toAlgebra
    IsLocalization (M.map a.hom) T := by
  let : Algebra A C := a.hom.toAlgebra
  let : Algebra A F := b.hom.toAlgebra
  let : Algebra C T := c.hom.toAlgebra
  let : Algebra F T := d.hom.toAlgebra
  let : Algebra A T := (c.hom.comp a.hom).toAlgebra
  have : IsScalarTower A C T := .of_algebraMap_eq' rfl
  have hw : c.hom.comp a.hom = d.hom.comp b.hom := by
    simpa only [CommRingCat.hom_comp] using congrArg CommRingCat.Hom.hom h.w
  have : IsScalarTower A F T := .of_algebraMap_eq' hw
  have := hF
  have h' : IsPushout (CommRingCat.ofHom (algebraMap A C)) (CommRingCat.ofHom (algebraMap A F))
      (CommRingCat.ofHom (algebraMap C T)) (CommRingCat.ofHom (algebraMap F T)) := h
  exact (Algebra.isLocalization_iff_isPushout M F (T := C) (B := T)).mpr
    (CommRingCat.isPushout_iff_isPushout.mp h')

end AlgebraicGeometry

namespace Stacks.NormBranches

section FibreData

variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C] (𝔭 : Ideal A) [𝔭.IsPrime]

local notation "Aₚ" => Localization.AtPrime 𝔭
local notation "Cₚ" => Localization (Algebra.algebraMapSubmonoid C 𝔭.primeCompl)

omit [𝔭.IsPrime] in
/-- For a minimal prime `Q` of `A_𝔭` and `a ∈ A`, the images of `a` in the fibre ring `D_Q` via
the fibre field `O_Q` and via `C` agree. -/
theorem algebraMap_fibreField_fibreRing_algebraMap [𝔭.IsPrime] (Q : minimalPrimes Aₚ) (a : A) :
    algebraMap (fibreField Q) (fibreRing (D := Cₚ) Q) (algebraMap A (fibreField Q) a) =
      algebraMap C (fibreRing (D := Cₚ) Q) (algebraMap A C a) := by
  have := Q.property.1.1
  rw [IsScalarTower.algebraMap_apply A Aₚ (fibreField Q),
    ← IsScalarTower.algebraMap_apply Aₚ (fibreField Q) (fibreRing (D := Cₚ) Q),
    IsScalarTower.algebraMap_apply Aₚ Cₚ (fibreRing (D := Cₚ) Q),
    IsScalarTower.algebraMap_apply C Cₚ (fibreRing (D := Cₚ) Q),
    ← IsScalarTower.algebraMap_apply A Aₚ Cₚ, ← IsScalarTower.algebraMap_apply A C Cₚ]

/-- **A generic fibre given by two cocartesian squares is the generic fibre `D_Q` of the
localization.** Let `F` be the localization of `A` at the contraction `Q'` of a minimal prime `Q`
of `A_𝔭`, and suppose the squares `A ⟶ C, A ⟶ F, C ⟶ T, F ⟶ T` and `K ⟶ F, K ⟶ L, F ⟶ T, L ⟶ T`
are pushouts. Then `F ≃ O_Q` over `A`, `T ≃ D_Q` over `C`, and `L/K` base changes along
`K ⟶ F ≃ O_Q` to `D_Q/O_Q`. -/
theorem exists_ringEquiv_fibre_of_isPushout (Q : minimalPrimes Aₚ) {F T K L : Type u}
    [CommRing F] [CommRing T] [CommRing K] [CommRing L] (b : A →+* F)
    (hF : letI := b.toAlgebra; haveI := Q.property.1.1;
      IsLocalization (Q.val.comap (algebraMap A Aₚ)).primeCompl F)
    (c : C →+* T) (dF : F →+* T)
    (h2 : IsPushout (CommRingCat.ofHom (algebraMap A C)) (CommRingCat.ofHom b)
      (CommRingCat.ofHom c) (CommRingCat.ofHom dF))
    (φ : K →+* F) (ψ : K →+* L) (j : L →+* T)
    (h1 : IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ) (CommRingCat.ofHom dF)
      (CommRingCat.ofHom j)) :
    ∃ (ε : F ≃+* fibreField Q) (ε' : T ≃+* fibreRing (D := Cₚ) Q),
      (∀ a, ε (b a) = algebraMap A (fibreField Q) a) ∧
      (∀ x, ε' (c x) = algebraMap C (fibreRing (D := Cₚ) Q) x) ∧
      IsPushout (CommRingCat.ofHom (ε.toRingHom.comp φ)) (CommRingCat.ofHom ψ)
        (CommRingCat.ofHom (algebraMap (fibreField Q) (fibreRing (D := Cₚ) Q)))
        (CommRingCat.ofHom (ε'.toRingHom.comp j)) := by
  have := Q.property.1.1
  let : Algebra A F := b.toAlgebra
  let : Algebra C T := c.toAlgebra
  have hT : IsLocalization (Algebra.algebraMapSubmonoid C
      (Q.val.comap (algebraMap A Aₚ)).primeCompl)
      T :=
    AlgebraicGeometry.isLocalization_of_isPushout_commRingCat _ _ _ _ h2 _ hF
  have := isLocalization_fibreRing (C := C) 𝔭 Q
  let ε : F ≃ₐ[A] fibreField Q :=
    IsLocalization.algEquiv (Q.val.comap (algebraMap A Aₚ)).primeCompl _ _
  let ε' : T ≃ₐ[C] fibreRing (D := Cₚ) Q :=
    IsLocalization.algEquiv (Algebra.algebraMapSubmonoid C
        (Q.val.comap (algebraMap A Aₚ)).primeCompl)
      _ _
  have hε : ∀ a, ε (b a) = algebraMap A (fibreField Q) a := ε.commutes
  have hε' : ∀ x, ε' (c x) = algebraMap C (fibreRing (D := Cₚ) Q) x := ε'.commutes
  refine ⟨ε.toRingEquiv, ε'.toRingEquiv, hε, hε', ?_⟩
  refine h1.of_iso (Iso.refl _) ε.toRingEquiv.toCommRingCatIso (Iso.refl _)
    ε'.toRingEquiv.toCommRingCatIso ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · ext1
    refine IsLocalization.ringHom_ext (Q.val.comap (algebraMap A Aₚ)).primeCompl (S := F) ?_
    ext a
    have hw := congrArg (fun f => f.hom a) h2.w
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at hw
    change ε' (dF (b a)) =
      algebraMap (fibreField Q) (fibreRing (D := Cₚ) Q) (ε (b a))
    rw [← hw, hε', hε, algebraMap_fibreField_fibreRing_algebraMap]
  · rfl

omit [𝔭.IsPrime] in
/-- Reading a fraction of `A` in the field `O_Q` through any model `F` of `O_Q`. -/
theorem locFracO_fracMapOfLocalization_eq [𝔭.IsPrime] [IsReduced A] (Q : minimalPrimes Aₚ)
    {F : Type u} [CommRing F] (b : A →+* F) (ε : F ≃+* fibreField Q)
    (hε : ∀ a, ε (b a) = algebraMap A (fibreField Q) a) (ρ : FractionRing A →+* F)
    (hρ : ∀ a, ρ (algebraMap A (FractionRing A) a) = b a) (z : FractionRing A) :
    locFracO Q (fracMapOfLocalization 𝔭.primeCompl Aₚ z) = ε (ρ z) := by
  have h : (locFracO Q).comp (fracMapOfLocalization 𝔭.primeCompl Aₚ) = ε.toRingHom.comp ρ := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a => ?_)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [IsLocalization.map_eq, locFracO_algebraMap, hρ, hε]
    exact (IsScalarTower.algebraMap_apply A Aₚ (fibreField Q) a).symm
  exact RingHom.congr_fun h z

omit [𝔭.IsPrime] in
/-- **A model `T` of the generic fibre `D_Q` receives the total ring of fractions of `C`**,
compatibly with the reading `Q(C) → Q(C_𝔭) → D_Q`. -/
theorem exists_ringHom_fractionRing_of_ringEquiv_fibreRing [𝔭.IsPrime] [Module.Finite A C]
    [IsNoetherianRing A] [IsNoetherianRing C] [IsReduced A] [IsReduced C]
    (htf : ∀ P ∈ minimalPrimes C, P.comap (algebraMap A C) ∈ minimalPrimes A)
    (Q : minimalPrimes Aₚ) [Ring.KrullDimLE 1 Cₚ] {T : Type u} [CommRing T] (c : C →+* T)
    (ε' : T ≃+* fibreRing (D := Cₚ) Q)
    (hε' : ∀ x, ε' (c x) = algebraMap C (fibreRing (D := Cₚ) Q) x) :
    ∃ ρ : FractionRing C →+* T, (∀ x, ρ (algebraMap C (FractionRing C) x) = c x) ∧
      ∀ z, locFracD (comap_mem_minimalPrimes_localization 𝔭 htf) Q
        (fracMapOfLocalization (Algebra.algebraMapSubmonoid C 𝔭.primeCompl) Cₚ z) = ε' (ρ z) := by
  refine ⟨ε'.symm.toRingHom.comp ((locFracD (comap_mem_minimalPrimes_localization 𝔭 htf) Q).comp
    (fracMapOfLocalization (Algebra.algebraMapSubmonoid C 𝔭.primeCompl) Cₚ)), fun x => ?_,
    fun z => ?_⟩
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [IsLocalization.map_eq, locFracD_algebraMap, ← IsScalarTower.algebraMap_apply, ← hε',
      RingEquiv.symm_apply_apply]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply]

end FibreData

end Stacks.NormBranches

namespace AlgebraicGeometry

namespace Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **A morphism into an affine object of the site factors through the spectrum of its total ring
of fractions as soon as the nonzerodivisors become units.** Given `ρ : Q(Γ(U)) → Γ(G)` extending
`u^*`, the morphism `G ⟶ U` factors through `Spec Q(Γ(U)) ⟶ U` by a morphism of the site whose
pullback on global sections is `ρ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_hom_totalFractionObject {G U : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj G)] [IsAffine U.left.obj] (u : G ⟶ U)
    (ρ : FractionRing Γ(U.left.obj, ⊤) →+* Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj G, ⊤))
    (hρ : ∀ c : Γ(U.left.obj, ⊤),
      ρ (algebraMap _ _ c) = ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u).appTop c) :
    ∃ k : G ⟶ Stacks.AlgebraicGeometry.Space.totalFractionObject B S hS U, k ≫ Stacks.AlgebraicGeometry.Space.totalFractionObjectMap B S hS U = u ∧
      ∀ y, ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map k).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (FractionRing Γ(U.left.obj, ⊤)))).inv y) = ρ y := by
  let ρc : CommRingCat.of (FractionRing Γ(U.left.obj, ⊤)) ⟶
      Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj G, ⊤) := CommRingCat.ofHom ρ
  let kₛ : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj G ⟶
      Spec (CommRingCat.of (FractionRing Γ(U.left.obj, ⊤))) :=
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj G).toSpecΓ ≫ Spec.map ρc
  have happ : ∀ y, kₛ.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (FractionRing Γ(U.left.obj, ⊤)))).inv y) = ρ y := by
    intro y
    have h1 : kₛ.appTop =
        (Scheme.ΓSpecIso (CommRingCat.of (FractionRing Γ(U.left.obj, ⊤)))).hom ≫ ρc := by
      simp only [kₛ, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
      exact Scheme.ΓSpecIso_naturality ρc
    rw [h1, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
    rfl
  have hcomp : kₛ ≫ (Stacks.AlgebraicGeometry.Scheme.fromSpecTotalFractionRing U.left.obj) = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u := by
    refine ext_of_isAffine ?_
    ext c
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have h3 : (Stacks.AlgebraicGeometry.Scheme.fromSpecTotalFractionRing U.left.obj).appTop c =
        (Scheme.ΓSpecIso (CommRingCat.of (FractionRing Γ(U.left.obj, ⊤)))).inv
          (algebraMap Γ(U.left.obj, ⊤) (FractionRing Γ(U.left.obj, ⊤)) c) := by
      rw [← Stacks.AlgebraicGeometry.ΓSpecIso_hom_fromSpecTotalFractionRing_appTop U.left.obj c, Iso.hom_inv_id_apply]
    rw [h3, happ, hρ]
  have hw' : kₛ ≫ B.inclusion.map (Stacks.AlgebraicGeometry.Space.totalFractionObject B S hS U).hom =
      B.inclusion.map G.hom := by
    have hu : B.inclusion.map (u.left ≫ U.hom) = B.inclusion.map G.hom := by rw [Over.w u]
    rw [Functor.map_comp] at hu
    refine Eq.trans ?_ hu
    have ht : B.inclusion.map (Stacks.AlgebraicGeometry.Space.totalFractionObject B S hS U).hom =
        (Stacks.AlgebraicGeometry.Scheme.fromSpecTotalFractionRing U.left.obj) ≫ B.inclusion.map U.hom := rfl
    rw [ht, ← Category.assoc, hcomp]
    rfl
  obtain ⟨k, hk⟩ := Stacks.AlgebraicGeometry.Space.exists_siteHom_toScheme_map_eq B S hS (A := G)
    (A' := Stacks.AlgebraicGeometry.Space.totalFractionObject B S hS U) kₛ hw'
  refine ⟨k, ?_, fun y => by rw [hk]; exact happ y⟩
  apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
  rwa [Functor.map_comp, hk, Stacks.AlgebraicGeometry.Space.toScheme_map_totalFractionObjectMap]

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

section Chart

variable (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    {X Y : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    (sX : X ⟶ D.space) (hX : D.IsGood sX) (sY : Y ⟶ D.space) (hY : D.IsGood sY)
    (hintX : Stacks.AlgebraicGeometry.Space.IsIntegralSpace D.site D.base D.base_mem X)
    (hintY : Stacks.AlgebraicGeometry.Space.IsIntegralSpace D.site D.base D.base_mem Y)
    {p : X ⟶ Y} (d : Stacks.AlgebraicGeometry.Space.ChartDiagram D.site D.base D.base_mem X Y p)

attribute [local instance] Stacks.AlgebraicGeometry.Space.chartRingAlgebra

variable [IsAffine d.U.obj.left.left.obj] [IsAffine d.V.obj.left.left.obj]
  [IsReduced d.U.obj.left.left.obj] [IsReduced d.V.obj.left.left.obj]
  [IsLocallyNoetherian d.U.obj.left.left.obj] [IsLocallyNoetherian d.V.obj.left.left.obj]

omit [IsReduced d.U.obj.left.left.obj] [IsReduced d.V.obj.left.left.obj]
  [IsLocallyNoetherian d.U.obj.left.left.obj] [IsLocallyNoetherian d.V.obj.left.left.obj] in
/-- The generic fibre `U ×_V Spec κ(w)` of an affine chart is affine. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isAffine_toScheme_chartGenericFibre (w : Stacks.AlgebraicGeometry.Space.chartScheme d.V) :
    IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj (Stacks.AlgebraicGeometry.Space.chartGenericFibre D d w)) := by
  have : PreservesLimitsOfShape WalkingCospan (Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem) := by
    dsimp [Stacks.AlgebraicGeometry.BigFppfOver.toScheme]
    infer_instance
  exact @IsAffine.of_isIso _ _
    (PreservesPullback.iso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem)
      d.g (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).siteHom).hom inferInstance
    (@Scheme.Pullback.isAffine_of_isAffine_isAffine_isAffine _ _ _ _ _
      ‹IsAffine d.U.obj.left.left.obj›
      (inferInstanceAs (IsAffine (Spec (CommRingCat.of _)))) ‹IsAffine d.V.obj.left.left.obj›)

omit [IsAffine d.U.obj.left.left.obj] [IsReduced d.U.obj.left.left.obj]
  [IsLocallyNoetherian d.U.obj.left.left.obj] in
/-- **The reading of `R(Y)` in the field `O_Q` at a minimal prime of `Γ(V)_𝔭`**, through any
identification `κ(w) ≃ O_Q` over `Γ(V)` at the generic point `w` of `V` cut out by `Q`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.locFracO_rationalFunctionsToTotalFractionRing_eq (𝔭 : Ideal Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤))
    [𝔭.IsPrime] [_root_.IsReduced Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤)]
    (Q : minimalPrimes (Localization.AtPrime 𝔭))
    (w : Stacks.AlgebraicGeometry.Space.chartScheme d.V) (hw : IsField ((Stacks.AlgebraicGeometry.Space.chartScheme d.V).presheaf.stalk w))
    (ε : (Stacks.AlgebraicGeometry.Space.chartScheme d.V).residueField w ≃+* Stacks.NormBranches.fibreField Q)
    (hε : ∀ a, ε ((Stacks.AlgebraicGeometry.Space.chartScheme d.V).Γevaluation w a) =
      algebraMap Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤) (Stacks.NormBranches.fibreField Q) a)
    (g : Stacks.AlgebraicGeometry.Space.rationalFunctions D.site D.base D.base_mem hY.1) :
    Stacks.NormBranches.locFracO Q
        (Stacks.NormBranches.fracMapOfLocalization 𝔭.primeCompl (Localization.AtPrime 𝔭)
          (Stacks.AlgebraicGeometry.Space.rationalFunctionsToTotalFractionRing D.site D.base D.base_mem hY.1 d.V.obj.left
            d.V.obj.hom ((Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda D.site D.base D.base_mem
              d.V.obj.hom).2 d.V.property) g)) =
      ε (Stacks.AlgebraicGeometry.Scheme.totalFractionRingToResidueField (T := d.V.obj.left.left.obj) w hw
        (Stacks.AlgebraicGeometry.Space.rationalFunctionsToTotalFractionRing D.site D.base D.base_mem hY.1 d.V.obj.left
          d.V.obj.hom ((Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda D.site D.base D.base_mem
            d.V.obj.hom).2 d.V.property) g)) :=
  Stacks.NormBranches.locFracO_fracMapOfLocalization_eq 𝔭 Q _ ε hε
    (Stacks.AlgebraicGeometry.Scheme.totalFractionRingToResidueField (T := d.V.obj.left.left.obj) w hw)
    (fun a =>
        Stacks.AlgebraicGeometry.Scheme.totalFractionRingToResidueField_algebraMap (T := d.V.obj.left.left.obj) w hw a) _

omit [IsReduced d.V.obj.left.left.obj] [IsLocallyNoetherian d.V.obj.left.left.obj] in
/-- **The reading of `R(X)` in the generic fibre `D_Q` at a minimal prime of `Γ(V)_𝔭`**, through
any identification of the global sections of `U ×_V Spec κ(w)` with `D_Q` over `Γ(U)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.locFracD_rationalFunctionsToTotalFractionRing_eq
    [Module.Finite Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤) Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤)]
    [IsNoetherianRing Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤)] [IsNoetherianRing Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤)]
    [_root_.IsReduced Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤)] [_root_.IsReduced Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤)]
    (htf : ∀ P ∈ minimalPrimes Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤),
      P.comap (algebraMap Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤) Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤)) ∈
        minimalPrimes Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤))
    (𝔭 : Ideal Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤)) [𝔭.IsPrime] (Q : minimalPrimes (Localization.AtPrime 𝔭))
    [Ring.KrullDimLE 1 (Localization (Algebra.algebraMapSubmonoid
      Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤) 𝔭.primeCompl))]
    (w : Stacks.AlgebraicGeometry.Space.chartScheme d.V)
    (r : Stacks.AlgebraicGeometry.Space.chartGenericFibre D d w ⟶ (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem X
      hintX.2.1 (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX)).val.siteObject
        D.site D.base D.base_mem X)
    (hr : yoneda.map r ≫ Stacks.AlgebraicGeometry.Space.residueFieldMorphism D.site D.base D.base_mem X hintX.2.1
        (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX) =
      yoneda.map (Limits.pullback.fst d.g (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).siteHom) ≫ d.U.obj.hom)
    (ε' : Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).obj (Stacks.AlgebraicGeometry.Space.chartGenericFibre D d w), ⊤) ≃+*
      Stacks.NormBranches.fibreRing (D := Localization (Algebra.algebraMapSubmonoid
        Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤) 𝔭.primeCompl)) Q)
    (hε' : ∀ x, ε' (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map
        (Limits.pullback.fst d.g (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).siteHom)).appTop x) =
      algebraMap Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤) (Stacks.NormBranches.fibreRing (D := Localization
        (Algebra.algebraMapSubmonoid Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤) 𝔭.primeCompl)) Q) x)
    (f : Stacks.AlgebraicGeometry.Space.rationalFunctions D.site D.base D.base_mem hX.1) :
    Stacks.NormBranches.locFracD (Stacks.NormBranches.comap_mem_minimalPrimes_localization 𝔭
        htf) Q
      (Stacks.NormBranches.fracMapOfLocalization
        (Algebra.algebraMapSubmonoid Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤) 𝔭.primeCompl) _
        (Stacks.AlgebraicGeometry.Space.rationalFunctionsToTotalFractionRing D.site D.base D.base_mem hX.1 d.U.obj.left
          d.U.obj.hom ((Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda D.site D.base D.base_mem
            d.U.obj.hom).2 d.U.property) f)) =
      ε' (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map r).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem X hintX.2.1
          (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX)))).inv
          (Stacks.AlgebraicGeometry.Space.evalRingHom D.site D.base D.base_mem hX.1 hintX
            (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem X hintX.2.1
              (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX)).val
            (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem X hintX.2.1 _).property.1
                f))) := by
  have := Stacks.AlgebraicGeometry.Space.isAffine_toScheme_chartGenericFibre D d w
  obtain ⟨ρ, hρ, hρread⟩ :=
    Stacks.NormBranches.exists_ringHom_fractionRing_of_ringEquiv_fibreRing
      (C := Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤)) 𝔭 htf Q
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map
        (Limits.pullback.fst d.g (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).siteHom)).appTop.hom ε' hε'
  obtain ⟨k, hk1, hk2⟩ := Stacks.AlgebraicGeometry.Space.exists_hom_totalFractionObject D.site D.base D.base_mem
    (G := Stacks.AlgebraicGeometry.Space.chartGenericFibre D d w) (U := d.U.obj.left)
    (Limits.pullback.fst d.g (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).siteHom) ρ hρ
  have hcomm : yoneda.map (k ≫ Stacks.AlgebraicGeometry.Space.totalFractionObjectMap D.site D.base D.base_mem d.U.obj.left) ≫
      d.U.obj.hom = yoneda.map r ≫ Stacks.AlgebraicGeometry.Space.fieldMorphism D.site D.base D.base_mem X
        (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem X hintX.2.1
          (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX)).val := by
    rw [hk1]
    exact hr.symm
  have hread := Stacks.AlgebraicGeometry.Space.appTop_evalRingHom_eq_appTop_rationalFunctionsToTotalFractionRing D.site D.base
    D.base_mem hX.1 hintX d.U.obj.left d.U.obj.hom ((Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda D.site
      D.base D.base_mem d.U.obj.hom).2 d.U.property) k _
    (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem X hintX.2.1
      (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX)).property.1 r hcomm f
  exact (hρread _).trans (congrArg ε' ((hk2 _).symm.trans hread.symm))

omit [IsAffine d.U.obj.left.left.obj] [IsAffine d.V.obj.left.left.obj]
  [IsReduced d.U.obj.left.left.obj] [IsReduced d.V.obj.left.left.obj]
  [IsLocallyNoetherian d.U.obj.left.left.obj] [IsLocallyNoetherian d.V.obj.left.left.obj] in
/-- Pulling back global sections along the field point `Spec κ(w) ⟶ V` is evaluation at `w`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.appTop_map_fibreChartFieldPoint_siteHom_comp_ΓSpecIso_hom (w : Stacks.AlgebraicGeometry.Space.chartScheme d.V) :
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map
      (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).siteHom).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ((Stacks.AlgebraicGeometry.Space.chartScheme d.V).residueField w))).hom =
      (Stacks.AlgebraicGeometry.Space.chartScheme d.V).Γevaluation w := by
  have hmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map
      (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d w).siteHom = (Stacks.AlgebraicGeometry.Space.chartScheme d.V).fromSpecResidueField w :=
    Stacks.AlgebraicGeometry.Space.map_siteFieldPointOfSchemeMap_value_left _ _ _ _ _ _
  rw [hmap]
  exact Stacks.AlgebraicGeometry.fromSpecResidueField_appTop w

include hintY in
/-- **The generic fibres of the chart at the minimal primes of `Γ(V)_𝔭`, as the data of the
algebraic identity `Stacks.NormBranches.ordTotalFracInt_atPrime_eq_finsum`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_fibreData (hpB : p ≫ sY = sX) (hproper : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem p)
    (hgen : Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X p
        (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX) =
      Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hY.1 hintY)
    (hdim : Stacks.AlgebraicGeometry.Space.deltaDimensionClosed D sX hX Set.univ isClosed_univ =
      Stacks.AlgebraicGeometry.Space.deltaDimensionClosed D sY hY Set.univ isClosed_univ)
    (hd : IsPullback d.U.obj.hom (yoneda.map d.g) p d.V.obj.hom)
    [Module.Finite Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤) Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤)]
    [IsNoetherianRing Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤)] [IsNoetherianRing Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤)]
    [_root_.IsReduced Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤)] [_root_.IsReduced Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤)]
    (htf : ∀ P ∈ minimalPrimes Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤),
      P.comap (algebraMap Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤) Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤)) ∈
        minimalPrimes Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤))
    (𝔭 : Ideal Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤)) [𝔭.IsPrime]
    [Ring.KrullDimLE 1 (Localization.AtPrime 𝔭)]
    (Q : minimalPrimes (Localization.AtPrime 𝔭)) :
    haveI : Ring.KrullDimLE 1 (Localization (Algebra.algebraMapSubmonoid
        Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤) 𝔭.primeCompl)) :=
      Stacks.Chow.krullDimLE_one_of_isIntegral (Localization.AtPrime 𝔭) _
    ∃ (κQ : Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem Y hintY.2.1
          (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X p
            (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX)) →+*
          Stacks.NormBranches.fibreField Q)
      (lamQ : Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem X hintX.2.1
          (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX) →+*
          Stacks.NormBranches.fibreRing (D := Localization (Algebra.algebraMapSubmonoid
            Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤) 𝔭.primeCompl)) Q),
      IsPushout (CommRingCat.ofHom κQ) (CommRingCat.ofHom (Stacks.AlgebraicGeometry.Space.residueFieldHom D.site D.base
          D.base_mem X Y hY.1 hintX.2.1 hintY.2.1 p
          (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX)))
        (CommRingCat.ofHom (algebraMap (Stacks.NormBranches.fibreField Q)
          (Stacks.NormBranches.fibreRing (D := Localization (Algebra.algebraMapSubmonoid
            Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤) 𝔭.primeCompl)) Q)))
        (CommRingCat.ofHom lamQ) ∧
      (∀ g : Stacks.AlgebraicGeometry.Space.rationalFunctions D.site D.base D.base_mem hY.1,
        Stacks.NormBranches.locFracO Q
          (Stacks.NormBranches.fracMapOfLocalization 𝔭.primeCompl (Localization.AtPrime 𝔭)
            (Stacks.AlgebraicGeometry.Space.rationalFunctionsToTotalFractionRing D.site D.base D.base_mem hY.1 d.V.obj.left
              d.V.obj.hom ((Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda D.site D.base D.base_mem
                d.V.obj.hom).2 d.V.property) g)) =
          κQ (Stacks.AlgebraicGeometry.Space.evalRingHom D.site D.base D.base_mem hY.1 hintY
            (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem Y hintY.2.1
              (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X p
                (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX))).val
            ((Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem Y hintY.2.1
                _).property.1.trans hgen)
            g)) ∧
      (∀ f : Stacks.AlgebraicGeometry.Space.rationalFunctions D.site D.base D.base_mem hX.1,
        Stacks.NormBranches.locFracD (Stacks.NormBranches.comap_mem_minimalPrimes_localization 𝔭
            htf) Q
          (Stacks.NormBranches.fracMapOfLocalization
            (Algebra.algebraMapSubmonoid Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤) 𝔭.primeCompl) _
            (Stacks.AlgebraicGeometry.Space.rationalFunctionsToTotalFractionRing D.site D.base D.base_mem hX.1 d.U.obj.left
              d.U.obj.hom ((Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda D.site D.base D.base_mem
                d.U.obj.hom).2 d.U.property) f)) =
          lamQ (Stacks.AlgebraicGeometry.Space.evalRingHom D.site D.base D.base_mem hX.1 hintX
            (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem X hintX.2.1
              (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX)).val
            (Stacks.AlgebraicGeometry.Space.residueFieldRepresentative D.site D.base D.base_mem X hintX.2.1 _).property.1 f)) := by
  have : Ring.KrullDimLE 1 (Localization (Algebra.algebraMapSubmonoid
      Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤) 𝔭.primeCompl)) :=
    Stacks.Chow.krullDimLE_one_of_isIntegral (Localization.AtPrime 𝔭) _
  have := Q.property.1.1
  have hVaff : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme d.V) := ‹IsAffine d.V.obj.left.left.obj›
  have hUaff : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme d.U) := ‹IsAffine d.U.obj.left.left.obj›
  have hVred : IsReduced (Stacks.AlgebraicGeometry.Space.chartScheme d.V) := ‹IsReduced d.V.obj.left.left.obj›
  -- the minimal prime `Q'` of `Γ(V)` below `Q`, and the generic point `w` of `V` it cuts out
  obtain ⟨Q', hQ'⟩ : ∃ Q' : Ideal Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤),
      Q.val.comap (algebraMap _ (Localization.AtPrime 𝔭)) = Q' := ⟨_, rfl⟩
  have hQ'min : Q' ∈ minimalPrimes Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤) := hQ' ▸
    Stacks.MinimalPrimeResidueLocalization.under_mem_minimalPrimes _ 𝔭.primeCompl _ Q.property
  have hQ'p : Q'.IsPrime := hQ'min.1.1
  obtain ⟨x, hx⟩ := Stacks.AlgebraicGeometry.Space.exists_primeIdealOf_eq (Stacks.AlgebraicGeometry.Space.chartScheme d.V) ⟨Q', hQ'p⟩
  have hxQ : ((isAffineOpen_top (Stacks.AlgebraicGeometry.Space.chartScheme d.V)).primeIdealOf x).asIdeal = Q' := by rw [hx]
  have hw : IsField ((Stacks.AlgebraicGeometry.Space.chartScheme d.V).presheaf.stalk x.val) :=
    Stacks.AlgebraicGeometry.Space.isField_stalk_of_mem_minimalPrimes (Stacks.AlgebraicGeometry.Space.chartScheme d.V) x (by rwa [hxQ])
  have key := @Stacks.AlgebraicGeometry.Space.exists_isPushout_chartGenericFibre D X Y sX hX sY hY
    hintX hintY p d ‹_› ‹_› ‹_› ‹_› hpB hproper hgen hdim hd x.val hw
  obtain ⟨φ, key⟩ := key
  obtain ⟨r, hP1, hP2, hr, hφread⟩ := key
  -- the field `κ(w)` as the localization of `Γ(V)` at `Q'`
  rw [Stacks.AlgebraicGeometry.Space.appTop_map_fibreChartFieldPoint_siteHom_comp_ΓSpecIso_hom D d x.val] at hP2
  have hcongr : ∀ {S : Type u} [CommRing S] [Algebra Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤) S]
      (I J : Ideal Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.V, ⊤)) [I.IsPrime] [J.IsPrime], I = J →
        IsLocalization I.primeCompl S → IsLocalization J.primeCompl S := by
    rintro S _ _ I J _ _ rfl h
    exact h
  have hF : let := ((Stacks.AlgebraicGeometry.Space.chartScheme d.V).Γevaluation x.val).hom.toAlgebra
      IsLocalization (Q.val.comap (algebraMap _ (Localization.AtPrime 𝔭))).primeCompl
        ((Stacks.AlgebraicGeometry.Space.chartScheme d.V).residueField x.val) :=
    let := ((Stacks.AlgebraicGeometry.Space.chartScheme d.V).Γevaluation x.val).hom.toAlgebra
    hcongr _ _ (hxQ.trans hQ'.symm)
      (Stacks.AlgebraicGeometry.Space.isLocalization_residueField_of_isField (Stacks.AlgebraicGeometry.Space.chartScheme d.V) x hw)
  have key := Stacks.NormBranches.exists_ringEquiv_fibre_of_isPushout
    (C := Γ(Stacks.AlgebraicGeometry.Space.chartScheme d.U, ⊤)) 𝔭 Q ((Stacks.AlgebraicGeometry.Space.chartScheme d.V).Γevaluation x.val).hom hF
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map
      (Limits.pullback.fst d.g (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d x.val).siteHom)).appTop.hom
    ((Scheme.ΓSpecIso (CommRingCat.of ((Stacks.AlgebraicGeometry.Space.chartScheme d.V).residueField x.val))).inv ≫
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map
        (Limits.pullback.snd d.g (Stacks.AlgebraicGeometry.Space.fibreChartFieldPoint D d x.val).siteHom)).appTop).hom
    hP2 φ (Stacks.AlgebraicGeometry.Space.residueFieldHom D.site D.base D.base_mem X Y hY.1 hintX.2.1 hintY.2.1 p
      (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX))
    ((Scheme.ΓSpecIso (CommRingCat.of (Stacks.AlgebraicGeometry.Space.residueField D.site D.base D.base_mem X hintX.2.1
        (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hintX)))).inv ≫
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem).map r).appTop).hom hP1
  obtain ⟨ε, key⟩ := key
  obtain ⟨ε', hε, hε', hpush⟩ := key
  exact ⟨ε.toRingHom.comp φ, ε'.toRingHom.comp _, hpush,
    fun g => (Stacks.AlgebraicGeometry.Space.locFracO_rationalFunctionsToTotalFractionRing_eq D sY hY d 𝔭 Q x.val hw ε hε
      g).trans (congrArg ε (hφread g).symm),
    fun f => Stacks.AlgebraicGeometry.Space.locFracD_rationalFunctionsToTotalFractionRing_eq D sX hX hintX d htf 𝔭 Q x.val r hr
      ε' hε' f⟩

end Chart

end Space

end AlgebraicGeometry

end
