module

public import StacksFrontier.AlgebraicGeometry.Spaces.ProjectiveCompletionChartSplitting
public import StacksFrontier.AlgebraicGeometry.Spaces.ProjectiveBundleTwistPullback
public import StacksFrontier.AlgebraicGeometry.Groupoids.QuasicoherentFromBase
public import StacksFrontier.AlgebraicGeometry.Spaces.ProjectiveBundleHyperplaneReadingChart

/-!
# The reading of the tautological quotient on `U ×_X V`

Let `X` be an algebraic space, `ℰ` a finite locally free `𝒪_X`-module, `P = 𝐏(ℰ ⊕ 𝒪_X)` its
projective completion with affine part `ι : U ⟶ P`, and `V` an étale chart of `X` with a morphism
`m` to the presenting chart. The object `A = U ×_X V` of the site is an étale chart `U_V` of `U`.
This file reads, on the scheme of `A`, the inverse image along `U_V ⟶ U` of
`u^*𝓜 ⟶ ι^*π^*(ℰ ⊕ 𝒪) ⟶ ι^*𝒪_P(1)` for `σ₀ : 𝓜 ⟶ ℰ ⊕ 𝒪`: it is `g^*σ₀_V` followed by the
pulled-back tautological quotient of `𝐏((ℰ ⊕ 𝒪)|_V)` along `A ⟶ 𝐏((ℰ ⊕ 𝒪)|_V)`, through the
*canonical* identifications of the sources and an identification of the targets which does not
depend on `σ₀`.

## Main definitions

* `AlgebraicGeometry.Space.affinePartChartOverChart`: the étale chart `U_V` of `U`.

## Main results

* `AlgebraicGeometry.Space.exists_quotientReadingHyp_comp_projectiveBundleTautological`: the
  reading on `A` of `c^*ι^*(π^*σ₀ ≫ (π^*ℰ ⟶ 𝒪(1)))`, for a morphism `ι : U ⟶ 𝐏(ℰ)` and a
  morphism `c : A ⟶ U` with `A ⟶ P_U ⟶ 𝐏(ℰ)` equal to `c ≫ ι`.

## References

* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
* [Stacks Project, Tag 0ERW](https://stacks.math.columbia.edu/tag/0ERW)
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasWeakSheafify_over
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective_over

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

/-! ### Pulling a base change of tautological quotients back along a further morphism -/

namespace Stacks.RelativeProj

open _root_.AlgebraicGeometry

/-- The abstract shape of the coherence of the comparisons of iterated pullbacks around a base
change square. -/
theorem coherence_shape {C : Type*} [Category C] {o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 : C}
    (α : o2 ≅ o1) (P1 : o3 ≅ o9) (P2 : o4 ≅ o10) (Q2 : o7 ≅ o10) (γ3 : o8 ≅ o7) (γ4 : o5 ≅ o8)
    (β : o5 ≅ o4) (X : o2 ⟶ o3) (Bc : o3 ⟶ o4) (R1 : o1 ⟶ o6) (Q1 : o6 ⟶ o9) (Cg : o9 ⟶ o10)
    {R2 : o6 ⟶ o7}
    (a₁ : X ≫ P1.hom = α.hom ≫ R1 ≫ Q1) (a₂ : β.hom ≫ P2.hom = γ4.hom ≫ γ3.hom ≫ Q2.hom)
    (c₁ : P1.inv ≫ Bc ≫ P2.hom = Cg) (e : Q1 ≫ Cg ≫ Q2.inv = R2) :
    α.inv ≫ X ≫ Bc ≫ β.inv = R1 ≫ R2 ≫ γ3.inv ≫ γ4.inv := by
  have hB : Bc = P1.hom ≫ Cg ≫ P2.inv := by
    rw [← c₁]; simp
  have hX : α.inv ≫ X ≫ P1.hom = R1 ≫ Q1 := by
    rw [a₁, Iso.inv_hom_id_assoc]
  have h2 : P2.inv ≫ β.inv = Q2.inv ≫ γ3.inv ≫ γ4.inv := by
    rw [Iso.inv_comp_eq]
    refine Iso.inv_ext ?_
    rw [reassoc_of% a₂]
    simp
  rw [hB, ← e]
  simp only [Category.assoc]
  rw [h2, reassoc_of% hX]

/-- The abstract shape of the pullback along `f` of a base change of quotients. -/
theorem tail_shape {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {d1 d2 d3 d4 d5 d6 : D} {c1 c2 c3 c4 c5 cL cL' : C}
    (t : d1 ⟶ d2) (I1 : d2 ⟶ d2) (A : d2 ⟶ G.obj cL) (A₀ : d1 ⟶ G.obj c1) (bτ : c1 ⟶ cL)
    (tw : cL ⟶ cL') (X1 : c1 ⟶ c2) (B₁ : c2 ⟶ c3) (Y1 : c3 ⟶ c4) (Θ : c4 ⟶ c5) (τ' : c5 ⟶ cL')
    (R1 : d1 ⟶ d3) (R2 : d3 ⟶ d4) (R3 : d4 ⟶ d5) (Θg : d5 ⟶ d6) (I2 : d6 ⟶ d6)
    (R4' : d6 ⟶ G.obj c5) (R4 : d5 ⟶ G.obj c4)
    (h₁ : I1 = 𝟙 _) (h₂ : I2 = 𝟙 _) (n₁ : t ≫ A = A₀ ≫ G.map bτ)
    (hsp : bτ ≫ tw = X1 ≫ B₁ ≫ Y1 ≫ Θ ≫ τ') (n₂ : Θg ≫ R4' = R4 ≫ G.map Θ)
    (core : A₀ ≫ G.map X1 ≫ G.map B₁ ≫ G.map Y1 = R1 ≫ R2 ≫ R3 ≫ R4) :
    t ≫ I1 ≫ A ≫ G.map tw = R1 ≫ R2 ≫ R3 ≫ Θg ≫ I2 ≫ R4' ≫ G.map τ' := by
  subst h₁ h₂
  simp only [Category.id_comp]
  rw [reassoc_of% n₁, ← G.map_comp, hsp, reassoc_of% n₂]
  simp only [G.map_comp]
  rw [reassoc_of% core]

/-- Transports along three equalities of morphisms compose. -/
theorem pullbackCongr_hom_app_trans_trans_inv {T Y : Scheme.{u}} {p q r w : T ⟶ Y} (h₁ : p = q)
    (h₂ : q = r) (h₃ : w = r) (h : p = w) (F : Y.Modules) :
    (Scheme.Modules.pullbackCongr h₁).hom.app F ≫ (Scheme.Modules.pullbackCongr h₂).hom.app F ≫
      (Scheme.Modules.pullbackCongr h₃).inv.app F = (Scheme.Modules.pullbackCongr h).hom.app F := by
  subst h₁ h₂ h₃
  simp [Scheme.Modules.pullbackCongr]

/-- **The base change of a tautological quotient, pulled back along `f`.** Let `b : P' ⟶ P` lie
over `ms : Y' ⟶ Y` and carry `τ : ρ^*F ⟶ L` to `τ' : ρ'^*F' ⟶ L'` along `F' ≅ ms^*F` and
`b^*L ≅ L'` (`hspec`, the shape of Stacks 01O3). For `f : T ⟶ P'`, the pullback of `τ` along
`kk = f ≫ b` is the pullback of `τ'` along `f`, through the comparisons of iterated pullbacks
along `kk ≫ ρ = gg ≫ ms` with `gg = f ≫ ρ'`. -/
theorem pullback_map_comp_eq_of_baseChange_of_comp {T P' P Y' Y : Scheme.{u}} (f : T ⟶ P')
    (b : P' ⟶ P) {ρ : P ⟶ Y} {ρ' : P' ⟶ Y'} {ms : Y' ⟶ Y} (hw : b ≫ ρ = ρ' ≫ ms)
    {F : Y.Modules} {F' : Y'.Modules} (θF : F' ≅ (Scheme.Modules.pullback ms).obj F)
    {L : P.Modules} {L' : P'.Modules} (τ : (Scheme.Modules.pullback ρ).obj F ⟶ L)
    (τ' : (Scheme.Modules.pullback ρ').obj F' ⟶ L') (tw : (Scheme.Modules.pullback b).obj L ≅ L')
    (hspec : (Scheme.Modules.pullback b).map τ ≫ tw.hom =
      (Scheme.Modules.pullbackComp b ρ).hom.app F ≫ (Scheme.Modules.pullbackCongr hw).hom.app F ≫
        (Scheme.Modules.pullbackComp ρ' ms).inv.app F ≫ (Scheme.Modules.pullback ρ').map θF.inv ≫
          τ')
    (kk : T ⟶ P) (hkk : f ≫ b = kk) (gg : T ⟶ Y') (hg : f ≫ ρ' = gg) (hk : kk ≫ ρ = gg ≫ ms) :
    (Scheme.Modules.pullback kk).map τ ≫ ((Scheme.Modules.pullbackCongr hkk).inv.app L ≫
        (Scheme.Modules.pullbackComp f b).inv.app L ≫ (Scheme.Modules.pullback f).map tw.hom) =
      (Scheme.Modules.pullbackComp kk ρ).hom.app F ≫ (Scheme.Modules.pullbackCongr hk).hom.app F ≫
        (Scheme.Modules.pullbackComp gg ms).inv.app F ≫ (Scheme.Modules.pullback gg).map θF.inv ≫
        ((Scheme.Modules.pullbackCongr hg).inv.app F' ≫
          (Scheme.Modules.pullbackComp f ρ').inv.app F' ≫ (Scheme.Modules.pullback f).map τ') := by
  subst hkk hg
  have core : (Scheme.Modules.pullbackComp f b).inv.app ((Scheme.Modules.pullback ρ).obj F) ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp b ρ).hom.app F) ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackCongr hw).hom.app F) ≫
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp ρ' ms).inv.app F) =
      (Scheme.Modules.pullbackComp (f ≫ b) ρ).hom.app F ≫
        (Scheme.Modules.pullbackCongr hk).hom.app F ≫
        (Scheme.Modules.pullbackComp (f ≫ ρ') ms).inv.app F ≫
        (Scheme.Modules.pullbackComp f ρ').inv.app ((Scheme.Modules.pullback ms).obj F) :=
    coherence_shape ((Scheme.Modules.pullbackComp f b).app ((Scheme.Modules.pullback ρ).obj F))
      ((Scheme.Modules.pullbackComp f (b ≫ ρ)).app F)
      ((Scheme.Modules.pullbackComp f (ρ' ≫ ms)).app F)
      ((Scheme.Modules.pullbackCongr (Category.assoc f ρ' ms)).app F)
      ((Scheme.Modules.pullbackComp (f ≫ ρ') ms).app F)
      ((Scheme.Modules.pullbackComp f ρ').app ((Scheme.Modules.pullback ms).obj F))
      ((Scheme.Modules.pullback f).mapIso ((Scheme.Modules.pullbackComp ρ' ms).app F))
      _ _ _ _ _
      (Stacks.Groupoids.map_pullbackComp_hom_app_comp f b ρ F)
      (Stacks.Groupoids.map_pullbackComp_hom_app_comp f ρ' ms F)
      (Stacks.Groupoids.pullbackComp_congr_app f hw F)
      (pullbackCongr_hom_app_trans_trans_inv (Category.assoc f b ρ)
        (by rw [hw] : f ≫ b ≫ ρ = f ≫ ρ' ≫ ms) (Category.assoc f ρ' ms) hk F)
  exact tail_shape (Scheme.Modules.pullback f) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl
    ((Scheme.Modules.pullbackComp f b).inv.naturality τ) hspec
    ((Scheme.Modules.pullbackComp f ρ').inv.naturality θF.inv) core

end Stacks.RelativeProj

namespace AlgebraicGeometry.Space

/-- The abstract shape of the coherence of the comparisons of iterated inverse images along two
factorizations `c' ≫ ι = rk ≫ at` of a morphism to `P`, followed by `π`. -/
theorem _root_.Stacks.CategoryTheory.two_factorization_coherence_shape {C C₁ C₂ : Type*} [Category C]
    [Category C₁] [Category C₂] (G₁ : C₁ ⥤ C) (G₂ : C₂ ⥤ C) {c d : C} {x₁ y₁ : C₁}
    {x₂ y₂ : C₂} (P1 : x₁ ≅ y₁) (P2 : d ≅ G₁.obj y₁) (T1 : c ≅ G₁.obj x₁)
    (Qi : c ≅ d) (T2 : c ≅ G₂.obj x₂) (P4 : x₂ ≅ y₂) (P3 : d ≅ G₂.obj y₂)
    (h₁ : T1 ≪≫ G₁.mapIso P1 = Qi ≪≫ P2) (h₂ : T2 ≪≫ G₂.mapIso P4 = Qi ≪≫ P3) :
    G₁.map P1.hom ≫ P2.inv ≫ P3.hom = T1.inv ≫ T2.hom ≫ G₂.map P4.hom := by
  have k₁ := congrArg Iso.hom h₁
  have k₂ := congrArg Iso.hom h₂
  simp only [Iso.trans_hom, Functor.mapIso_hom] at k₁ k₂
  have hC : G₁.map P1.hom = T1.inv ≫ Qi.hom ≫ P2.hom := by
    rw [Iso.eq_inv_comp]; exact k₁
  rw [hC]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [k₂]

/-- The abstract shape of the factorization of `c^*ι^*(π^*σ₀ ≫ τ)` through the inverse image of
the chart quotient along `rk`. -/
theorem _root_.Stacks.CategoryTheory.chart_quotient_factor_shape {C C' : Type*} [Category C]
    [Category C'] (G : C' ⥤ C) {n₁ n₂ n₃ o₁ o₂ n₆ n₇ : C} {a b t' o' e8 e8' : C'}
    (q' : n₁ ⟶ o₁) (Cm : n₁ ⟶ n₂) (L1 : n₂ ⟶ o₁) (hq' : q' = Cm ≫ L1)
    (P2 : n₃ ≅ n₂) (Xφ : n₃ ⟶ o₂) (P2' : o₂ ≅ o₁) (hL1 : L1 = P2.inv ≫ Xφ ≫ P2'.hom)
    (P3 : n₃ ≅ G.obj a) (P3' : o₂ ≅ G.obj o') (Rφ' : a ⟶ o')
    (hX : G.map Rφ' = P3.inv ≫ Xφ ≫ P3'.hom)
    (Ys' : a ⟶ b) (Qc : b ⟶ t') (twAt : o' ≅ t') (hA : Rφ' = Ys' ≫ Qc ≫ twAt.inv)
    (κ' : n₁ ⟶ n₆) (Sσ : n₆ ⟶ n₇) (K1 : n₇ ⟶ G.obj e8) (K1M : n₆ ⟶ G.obj e8')
    (σ8 : e8' ⟶ e8) (N1 : Sσ ≫ K1 = K1M ≫ G.map σ8)
    (pE : e8 ⟶ b) (pM : e8' ⟶ a) (N2 : σ8 ≫ pE = pM ≫ Ys')
    (κ₀inv : n₇ ⟶ G.obj b) (hκ : κ₀inv = K1 ≫ G.map pE)
    (τhom : G.obj t' ⟶ o₁) (hτ : τhom = G.map twAt.inv ≫ P3'.inv ≫ P2'.hom)
    (coh : Cm ≫ P2.inv ≫ P3.hom = κ' ≫ K1M ≫ G.map pM) :
    q' = κ' ≫ Sσ ≫ κ₀inv ≫ G.map Qc ≫ τhom := by
  have hXφ : Xφ = P3.hom ≫ G.map Ys' ≫ G.map Qc ≫ G.map twAt.inv ≫ P3'.inv := by
    have h0 : Xφ = P3.hom ≫ G.map Rφ' ≫ P3'.inv := by rw [hX]; simp
    rw [h0, hA]; simp only [G.map_comp, Category.assoc]
  rw [hq', hL1, hXφ, hκ, hτ]
  simp only [Category.assoc]
  rw [reassoc_of% N1, ← G.map_comp_assoc σ8 pE, N2, G.map_comp_assoc]
  simp only [← Category.assoc] at coh ⊢
  rw [coh]

/-! ### Two factorizations of a morphism to `P`, at the level of modules -/

section Factor

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`c^*ι^*(π^*σ₀ ≫ τ)` through the inverse image along `rk` of a factorization of `at^*τ`**,
for two factorizations `rk ≫ at = c ≫ ι` of a morphism to `P`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullback_map_comp_eq_of_two_factorizations {A' U P Pu X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (c : A' ⟶ U) (ι : U ⟶ P) (π : P ⟶ X) (rk : A' ⟶ Pu) (at' : Pu ⟶ P) (H : rk ≫ at' = c ≫ ι)
    (wk : rk ≫ (at' ≫ π) = c ≫ (ι ≫ π)) {E M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} (σ₀ : M ⟶ E)
    {O : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS P.obj P.property} (τ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).obj E ⟶ O)
    {Lc : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Pu.obj Pu.property}
    (cq : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS at').obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).obj E) ⟶ Lc)
    (tw : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS at').obj O ≅ Lc)
    (hc : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS at').map τ ≫ tw.hom = cq) :
    (Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).map
        ((Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS ι π (ι ≫ π) rfl M).hom ≫
          (Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).map ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).map σ₀ ≫ τ)) =
      (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS c (ι ≫ π) (c ≫ (ι ≫ π)) rfl M).symm.hom ≫
        (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (c ≫ (ι ≫ π))).map σ₀ ≫
        ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS rk).mapIso
            (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS at' π _ rfl E).symm ≪≫
          (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS rk (at' ≫ π) _ wk E).symm).inv ≫
        (Stacks.AlgebraicGeometry.Space.modulePullback B S hS rk).map cq ≫
        ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS rk).mapIso tw.symm ≪≫
          (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS rk at' (c ≫ ι) H O).symm ≪≫
          Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS c ι (c ≫ ι) rfl O).hom := by
  have hc' : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS at').map τ = cq ≫ tw.inv := by
    rw [← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hst : (c ≫ ι) ≫ π = c ≫ (ι ≫ π) := Category.assoc _ _ _
  refine Stacks.CategoryTheory.chart_quotient_factor_shape (Stacks.AlgebraicGeometry.Space.modulePullback B S hS rk) _ _ _ (Functor.map_comp _ _ _)
    _ _ _ (Stacks.AlgebraicGeometry.Space.modulePullback_map_modulePullback_map_eq c ι (c ≫ ι) rfl _) _ _ _
    (Stacks.AlgebraicGeometry.Space.modulePullback_map_modulePullback_map_eq rk at' (c ≫ ι) H _) _ _ _
    (((Stacks.AlgebraicGeometry.Space.modulePullback B S hS at').map_comp _ _).trans (congrArg (_ ≫ ·) hc')) _ _ _ _ _
    (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison_naturality B S hS rk (at' ≫ π) _ wk σ₀) _ _
    (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison_naturality B S hS at' π _ rfl σ₀) _
    (by simp) _ (by simp) ?_
  exact Stacks.CategoryTheory.two_factorization_coherence_shape (Stacks.AlgebraicGeometry.Space.modulePullback B S hS c) (Stacks.AlgebraicGeometry.Space.modulePullback B S hS rk)
    _ _ _ (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS (c ≫ ι) π _ hst M) _ _ _
    (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison_trans B S hS c ι π _ rfl (c ≫ ι) rfl _ rfl hst M)
    (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison_trans B S hS rk at' π _ rfl (c ≫ ι) H _ wk hst M)

/-- `AlgebraicGeometry.Space.modulePullback_map_comp_eq_of_two_factorizations`, with the
identifications given as variables. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullback_map_comp_eq_of_two_factorizations' {A' U P Pu X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (c : A' ⟶ U) (ι : U ⟶ P) (π : P ⟶ X) (rk : A' ⟶ Pu) (at' : Pu ⟶ P) (H : rk ≫ at' = c ≫ ι)
    (wk : rk ≫ (at' ≫ π) = c ≫ (ι ≫ π)) {E M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property} (σ₀ : M ⟶ E)
    {O : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS P.obj P.property} (τ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).obj E ⟶ O)
    {Lc : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Pu.obj Pu.property}
    (cq : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS at').obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).obj E) ⟶ Lc)
    (tw : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS at').obj O ≅ Lc)
    (hc : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS at').map τ ≫ tw.hom = cq)
    (κ₀ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS rk).obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS at').obj
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).obj E)) ≅ (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (c ≫ (ι ≫ π))).obj E)
    (hκ₀ : κ₀ = (Stacks.AlgebraicGeometry.Space.modulePullback B S hS rk).mapIso
            (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS at' π _ rfl E).symm ≪≫
          (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS rk (at' ≫ π) _ wk E).symm)
    (θ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS rk).obj Lc ≅
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).obj O))
    (hθ : θ = (Stacks.AlgebraicGeometry.Space.modulePullback B S hS rk).mapIso tw.symm ≪≫
          (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS rk at' (c ≫ ι) H O).symm ≪≫
          Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS c ι (c ≫ ι) rfl O) :
    (Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).map
        ((Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS ι π (ι ≫ π) rfl M).hom ≫
          (Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).map ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS π).map σ₀ ≫ τ)) =
      (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS c (ι ≫ π) (c ≫ (ι ≫ π)) rfl M).symm.hom ≫
        (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (c ≫ (ι ≫ π))).map σ₀ ≫ κ₀.inv ≫
        (Stacks.AlgebraicGeometry.Space.modulePullback B S hS rk).map cq ≫ θ.hom := by
  subst hκ₀ hθ
  exact Stacks.AlgebraicGeometry.Space.modulePullback_map_comp_eq_of_two_factorizations c ι π rk at' H wk σ₀ τ cq tw hc

end Factor

/-! ### Precomposing a read quotient -/

section Precomp

/-- The abstract shape of the reading of a quotient precomposed with the inverse image of a
morphism of modules. -/
theorem _root_.Stacks.CategoryTheory.precomp_reading_shape {C₀ : Type*} [Category C₀]
    {a a' b b' k k' ρE ρM t₀ : C₀} (Zq' : a' ⟶ b') (K' : a' ≅ k') (Zs : k' ⟶ k) (K : a ≅ k)
    (Zq : a ⟶ b) (Zτ : b ≅ b') (SF : ρE ≅ k) (SM : ρM ≅ k') (Rs : ρM ⟶ ρE) (univ : ρE ⟶ t₀)
    (ε : b ≅ t₀) (hZ : Zq' = K'.hom ≫ Zs ≫ K.inv ≫ Zq ≫ Zτ.hom)
    (hq : Zq = K.hom ≫ SF.inv ≫ univ ≫ ε.inv) (hnat : Rs ≫ SF.hom = SM.hom ≫ Zs) :
    Zq' = K'.hom ≫ SM.inv ≫ (Rs ≫ univ) ≫ (Zτ.symm ≪≫ ε).inv := by
  have hnat' : Zs ≫ SF.inv = SM.inv ≫ Rs := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [hZ, hq]
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hnat']

attribute [local implicit_reducible] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-- **A read quotient precomposed with the inverse image of `σ₀ : 𝓜 ⟶ ℰ` is read as
`ρ^*σ₀_Y` followed by the reading.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.quotientReadingHyp_precomp (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property)
    (hE : (Stacks.SheafOfModules.IsQuasicoherentOnSite E)) {T Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {ρ : T ⟶ Y}
    {ψY : Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS Y ⟶ X} {ψU : Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS T ⟶ X}
    (wρ : Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS ρ ≫ ψY = ψU)
    {TU : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T).Modules}
    (univ : (Scheme.Modules.pullback
      (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) ρ.left)).obj
        (Stacks.AlgebraicGeometry.Space.schemeReading E ψY) ⟶ TU)
    {N L N' L' : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)}
    (εL : Stacks.AlgebraicGeometry.Space.representedZariskiModule B S hS T L ≅ TU) (q : N ⟶ L)
    (κ₀ : N ≅ (Stacks.AlgebraicGeometry.Space.modulePullback B S hS ψU).obj E) (hq : Stacks.AlgebraicGeometry.Space.QuotientReadingHyp E hE wρ univ εL q κ₀)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M)) (σ₀ : M ⟶ E)
    (q' : N' ⟶ L') (κ' : N' ≅ (Stacks.AlgebraicGeometry.Space.modulePullback B S hS ψU).obj M) (τ : L ≅ L')
    (h' : q' = κ'.hom ≫ (Stacks.AlgebraicGeometry.Space.modulePullback B S hS ψU).map σ₀ ≫ κ₀.inv ≫ q ≫ τ.hom) :
    Stacks.AlgebraicGeometry.Space.QuotientReadingHyp M hM wρ
      ((Scheme.Modules.pullback
        (Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) ρ.left)).map
          (Stacks.AlgebraicGeometry.Space.schemeReadingMap ψY σ₀) ≫ univ)
      (((Stacks.AlgebraicGeometry.SmallEtale.restrictModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T) T.left.property).mapIso
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B S hS T).inverse.mapIso τ)).symm ≪≫ εL)
      q' κ' := by
  unfold Stacks.AlgebraicGeometry.Space.QuotientReadingHyp Stacks.AlgebraicGeometry.Space.quotientReadingOf at hq ⊢
  subst h'
  refine Stacks.CategoryTheory.precomp_reading_shape _ _
    (Stacks.AlgebraicGeometry.Space.schemeReadingMap ψU σ₀) _ _ _ (Stacks.AlgebraicGeometry.Space.schemeReadingPullbackIso E hE ρ wρ)
    (Stacks.AlgebraicGeometry.Space.schemeReadingPullbackIso M hM ρ wρ) _ univ εL ?_ hq
    (Stacks.AlgebraicGeometry.Space.schemeReadingPullbackIso_hom_naturality ρ wρ hM hE σ₀)
  simp only [Functor.map_comp, Functor.mapIso_hom, Functor.mapIso_inv]

end Precomp

/-! ### The reading on an object over a chart bundle, for a general module -/

section General

attribute [local implicit_reducible] Stacks.AlgebraicGeometry.Space.CartesianChartFamily.site
  Stacks.AlgebraicGeometry.BigFppfOver.siteObjectOver
  Stacks.AlgebraicGeometry.Space.CartesianChartFamily.siteToChart
  Stacks.AlgebraicGeometry.BigFppfOver.siteMapOver

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
  (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) [hE : (Stacks.SheafOfModules.IsQuasicoherentOnSite E)]
  (hfree : Stacks.SheafOfModules.IsFiniteLocallyFreeOnSite E)
  {V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (m : V ⟶ Stacks.AlgebraicGeometry.Space.bundleBaseChart X) {A : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
  (h : A ⟶ (Stacks.AlgebraicGeometry.Space.projectiveBundleChartFamily E hfree).site V)
  {ψR : Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS A ⟶ X}
  (wk : Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h) ≫
    (Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas E hfree ≫ Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree) = ψR)
  (wρ : Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (h ≫ (Stacks.AlgebraicGeometry.Space.projectiveBundleChartFamily E hfree).siteToChart V) ≫
    Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X V = ψR)

/-- The morphism `A ⟶ P_V ⟶ P_U` followed by the projection `P_U ⟶ U` equals the composite
`A ⟶ 𝐏(ℰ|_V) ⟶ V ⟶ U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting_comp_chartProj :
    Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h ≫ Stacks.AlgebraicGeometry.Space.projectiveBundleChartProj E hfree =
      (h ≫ (Stacks.AlgebraicGeometry.Space.projectiveBundleChartFamily E hfree).siteToChart V) ≫
        (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).map m := by
  rw [Category.assoc, Category.assoc, Stacks.AlgebraicGeometry.Space.siteMap_comp_siteToChart E hfree m]

/-- The morphism `A ⟶ 𝐏(ℰ|_V)` followed by the structure morphism `𝐏(ℰ|_V) ⟶ V` is the
morphism of schemes underlying `A ⟶ V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite_comp_chartBundleToChart :
    Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite E hfree h ≫ Stacks.AlgebraicGeometry.Space.chartBundleToChart E V =
      Stacks.AlgebraicGeometry.SmallEtale.schemeHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        (h ≫ (Stacks.AlgebraicGeometry.Space.projectiveBundleChartFamily E hfree).siteToChart V).left :=
  rfl

include wk wρ in
/-- **The tautological quotient of the presenting chart bundle, pulled back along `A ⟶ P_V ⟶ P_U`,
reads as the tautological quotient of `𝐏(ℰ|_V)` pulled back along `A ⟶ 𝐏(ℰ|_V)`**, through the
canonical identification of the sources (Stacks 01O3 along `m`). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_quotientReadingHyp_chartBundleHomOfSiteToPresenting :
    ∃ ε, Stacks.AlgebraicGeometry.Space.QuotientReadingHyp E hE wρ
      ((Stacks.RelativeProj.tautologicalDatum (Stacks.AlgebraicGeometry.Space.chartBundleModule E V)).overQuotientMap
        (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite E hfree h) (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite_comp_chartBundleToChart E hfree h)) ε
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS
        (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h))).map
        (Stacks.AlgebraicGeometry.Space.projectiveBundleChartQuotient E hfree))
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS
          (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h))).mapIso
        (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS (Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas E hfree)
          (Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree) _ rfl E).symm ≪≫
        (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h))
          (Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas E hfree ≫ Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree) ψR wk E).symm) :=
  ⟨_, Stacks.AlgebraicGeometry.Space.quotientReadingHyp_modulePullback E hE (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h)
    (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting_comp_chartProj E hfree m h)
    (Stacks.AlgebraicGeometry.Space.representedSpaceMap_projectiveBundleChartProj_comp E hfree) wk
    (Stacks.AlgebraicGeometry.Space.representedSpaceMap_toOver_map_comp_chartToSpace m) wρ
    (Stacks.AlgebraicGeometry.Space.chartBundleTautological E (Stacks.AlgebraicGeometry.Space.bundleBaseChart X))
    ((Stacks.RelativeProj.tautologicalDatum (Stacks.AlgebraicGeometry.Space.chartBundleModule E V)).overQuotientMap
        (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite E hfree h) (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite_comp_chartBundleToChart E hfree h))
    ((Scheme.Modules.pullbackCongr
        (Stacks.AlgebraicGeometry.Space.schemeHom_chartBundleHomOfSiteToPresenting E hfree m h).symm).symm.app _ ≪≫
      (Scheme.Modules.pullbackComp (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite E hfree h) (Stacks.AlgebraicGeometry.Space.chartBundleMap E m)).symm.app
        _ ≪≫
      (Scheme.Modules.pullback (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite E hfree h)).mapIso (Stacks.AlgebraicGeometry.Space.chartBundleTwistIso E m))
    (Stacks.RelativeProj.pullback_map_comp_eq_of_baseChange_of_comp
      (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite E hfree h) (Stacks.AlgebraicGeometry.Space.chartBundleMap E m)
      (Stacks.RelativeProj.projectiveBundleBaseChange_comp_projectiveBundleToBase
        (Stacks.AlgebraicGeometry.Space.chartSchemeMapOfSite m) (Stacks.AlgebraicGeometry.Space.chartBundleModule E (Stacks.AlgebraicGeometry.Space.bundleBaseChart X)) (Stacks.AlgebraicGeometry.Space.chartBundleModule E V)
        (Stacks.AlgebraicGeometry.Space.chartBundleModuleIso E m))
      (Stacks.AlgebraicGeometry.Space.chartBundleModuleIso E m) (Stacks.AlgebraicGeometry.Space.chartBundleTautological E (Stacks.AlgebraicGeometry.Space.bundleBaseChart X))
      (Stacks.AlgebraicGeometry.Space.chartBundleTautological E V) (Stacks.AlgebraicGeometry.Space.chartBundleTwistIso E m) (Stacks.AlgebraicGeometry.Space.chartBundleTwistIso_spec E m) _
      (Stacks.AlgebraicGeometry.Space.schemeHom_chartBundleHomOfSiteToPresenting E hfree m h).symm _
      (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite_comp_chartBundleToChart E hfree h)
      (Stacks.AlgebraicGeometry.Space.schemeHom_comp_eq_of_eq (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting_comp_chartProj E hfree m h)))
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_projectiveBundleChartModule E hfree)
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_projectiveBundleChartTwist E hfree)
    (Stacks.AlgebraicGeometry.Space.projectiveBundleChartTwistReadingIso E hfree) (Stacks.AlgebraicGeometry.Space.projectiveBundleChartQuotient E hfree)
    (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS (Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas E hfree)
      (Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree) _ rfl E).symm
    (Stacks.AlgebraicGeometry.Space.quotientReadingHyp_projectiveBundle E hfree)⟩

include wk wρ in
/-- `AlgebraicGeometry.Space.exists_quotientReadingHyp_chartBundleHomOfSiteToPresenting`, with
the identification of the sources given as a variable. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_quotientReadingHyp_chartBundleHomOfSiteToPresenting_of_eq
    (κ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS
        (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h))).obj (Stacks.AlgebraicGeometry.Space.projectiveBundleChartModule E hfree) ≅
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS ψR).obj E)
    (hκ : κ = (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS
          (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h))).mapIso
        (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS (Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas E hfree)
          (Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree) _ rfl E).symm ≪≫
        (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h))
          (Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas E hfree ≫ Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree) ψR wk E).symm) :
    ∃ ε, Stacks.AlgebraicGeometry.Space.QuotientReadingHyp E hE wρ
      ((Stacks.RelativeProj.tautologicalDatum (Stacks.AlgebraicGeometry.Space.chartBundleModule E V)).overQuotientMap
        (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite E hfree h) (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite_comp_chartBundleToChart E hfree h)) ε
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS
        (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h))).map
        (Stacks.AlgebraicGeometry.Space.projectiveBundleChartQuotient E hfree))
      κ := by
  subst hκ
  exact Stacks.AlgebraicGeometry.Space.exists_quotientReadingHyp_chartBundleHomOfSiteToPresenting E hfree m h wk wρ

end General

section Tautological

attribute [local implicit_reducible] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite
  Stacks.AlgebraicGeometry.Space.CartesianChartFamily.site
  Stacks.AlgebraicGeometry.BigFppfOver.siteObjectOver
  Stacks.AlgebraicGeometry.Space.CartesianChartFamily.siteToChart
  Stacks.AlgebraicGeometry.BigFppfOver.siteMapOver

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
  (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) [hE : (Stacks.SheafOfModules.IsQuasicoherentOnSite E)]
  (hfree : Stacks.SheafOfModules.IsFiniteLocallyFreeOnSite E)
  {V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (m : V ⟶ Stacks.AlgebraicGeometry.Space.bundleBaseChart X) {A : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
  (h : A ⟶ (Stacks.AlgebraicGeometry.Space.projectiveBundleChartFamily E hfree).site V)
  {U : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (ι : U ⟶ Stacks.AlgebraicGeometry.Space.projectiveBundle E hfree)
  (c : Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS A ⟶ U)
  (H : Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h) ≫
    Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas E hfree = c ≫ ι)

include H in
/-- If `A ⟶ P_U ⟶ P` equals `c ≫ ι`, then its composite with the projection `P ⟶ X` is
`c ≫ ι ≫ (P ⟶ X)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedSpaceMap_chartBundleHomOfSiteToPresenting_comp_proj :
    Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h) ≫
      (Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas E hfree ≫ Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree) =
    c ≫ (ι ≫ Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree) :=
  by rw [← Category.assoc, H, Category.assoc]

include H in
/-- **The reading on `A` of `c^*ι^*(π^*σ₀ ≫ (π^*ℰ ⟶ 𝒪(1)))`** for a morphism `ι : U ⟶ P` and a
morphism `c : A ⟶ U` with `A ⟶ P_U ⟶ P` equal to `c ≫ ι`: it is `g^*σ₀_V` followed by the
pulled-back tautological quotient of `𝐏(ℰ|_V)` along `A ⟶ 𝐏(ℰ|_V)`, through the canonical
identifications of the sources and an identification of the targets independent of `σ₀`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_quotientReadingHyp_comp_projectiveBundleTautological
    (wρ : Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (h ≫ (Stacks.AlgebraicGeometry.Space.projectiveBundleChartFamily E hfree).siteToChart V) ≫
      Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X V = c ≫ (ι ≫ Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree)) :
    ∃ ε : Stacks.AlgebraicGeometry.Space.representedZariskiModule B S hS A ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).obj
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).obj (Stacks.AlgebraicGeometry.Space.projectiveBundleTwist E hfree).obj)) ≅
        (Scheme.Modules.pullback (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite E hfree h)).obj (Stacks.AlgebraicGeometry.Space.chartBundleTwist E V),
      ∀ (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M)) (σ₀ : M ⟶ E),
        Stacks.AlgebraicGeometry.Space.QuotientReadingHyp M hM wρ
          ((Scheme.Modules.pullback (Stacks.AlgebraicGeometry.SmallEtale.schemeHom
              (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
              (h ≫ (Stacks.AlgebraicGeometry.Space.projectiveBundleChartFamily E hfree).siteToChart V).left)).map
            (Stacks.AlgebraicGeometry.Space.schemeReadingMap (Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X V) σ₀) ≫
            (Stacks.RelativeProj.tautologicalDatum (Stacks.AlgebraicGeometry.Space.chartBundleModule E V)).overQuotientMap
              (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite E hfree h)
              (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSite_comp_chartBundleToChart E hfree h)) ε
          ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).map
            ((Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS ι (Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree)
                (ι ≫ Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree) rfl M).hom ≫
              (Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).map ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS
                (Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree)).map σ₀ ≫
                (Stacks.AlgebraicGeometry.Space.projectiveBundleTautological E hfree).hom)))
          (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS c (ι ≫ Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree)
            (c ≫ (ι ≫ Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree)) rfl M).symm := by
  have wk := Stacks.AlgebraicGeometry.Space.representedSpaceMap_chartBundleHomOfSiteToPresenting_comp_proj E hfree m h ι c H
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS
        (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h))).obj (Stacks.AlgebraicGeometry.Space.projectiveBundleChartModule E hfree) ≅
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (c ≫ (ι ≫ Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree))).obj E,
      κ₀ = (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS
          (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h))).mapIso
        (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS (Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas E hfree)
          (Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree) _ rfl E).symm ≪≫
        (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h))
          (Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas E hfree ≫ Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree) _ wk E).symm := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS
        (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h))).obj (Stacks.AlgebraicGeometry.Space.projectiveBundleChartTwist E hfree) ≅
      (Stacks.AlgebraicGeometry.Space.modulePullback B S hS c).obj ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS ι).obj
        (Stacks.AlgebraicGeometry.Space.projectiveBundleTwist E hfree).obj),
      θ = (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS
          (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h))).mapIso
          (Stacks.AlgebraicGeometry.Space.projectiveBundleTwistAtlasIso E hfree).symm ≪≫
        (Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h))
          (Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas E hfree) (c ≫ ι) H (Stacks.AlgebraicGeometry.Space.projectiveBundleTwist E hfree).obj).symm ≪≫
        Stacks.AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison B S hS c ι (c ≫ ι) rfl
          (Stacks.AlgebraicGeometry.Space.projectiveBundleTwist E hfree).obj := ⟨_, rfl⟩
  obtain ⟨ε₁, h₁⟩ := Stacks.AlgebraicGeometry.Space.exists_quotientReadingHyp_chartBundleHomOfSiteToPresenting_of_eq E hfree m h
    wk wρ κ₀ hκ₀
  have hc0 : (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas E hfree)).map
      (X := (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree)).obj E)
      (Stacks.AlgebraicGeometry.Space.projectiveBundleTautological E hfree).hom ≫ (Stacks.AlgebraicGeometry.Space.projectiveBundleTwistAtlasIso E hfree).hom =
        Stacks.AlgebraicGeometry.Space.projectiveBundleChartQuotient E hfree :=
    Stacks.AlgebraicGeometry.Space.modulePullback_map_projectiveBundleTautological E hfree
  refine ⟨_, fun M hM σ₀ => Stacks.AlgebraicGeometry.Space.quotientReadingHyp_precomp E hE wρ _ ε₁ _ κ₀ h₁ M hM σ₀ _ _ θ ?_⟩
  have key := Stacks.AlgebraicGeometry.Space.modulePullback_map_comp_eq_of_two_factorizations'
    (A' := Stacks.AlgebraicGeometry.Space.representedAlgebraicSpace B S hS A) (Pu := (Stacks.AlgebraicGeometry.Space.projectiveBundleGroupoid E hfree).objects)
    c ι (Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree)
    (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (Stacks.AlgebraicGeometry.Space.chartBundleHomOfSiteToPresenting E hfree m h))
    (Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas E hfree) H wk σ₀ (Stacks.AlgebraicGeometry.Space.projectiveBundleTautological E hfree).hom
    (Stacks.AlgebraicGeometry.Space.projectiveBundleChartQuotient E hfree) (Stacks.AlgebraicGeometry.Space.projectiveBundleTwistAtlasIso E hfree)
    hc0 κ₀ (hκ₀.trans (by with_reducible rfl)) θ (hθ.trans (by with_reducible rfl))
  with_reducible exact key

end Tautological


variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) {r : ℕ}
    (hr : Stacks.AlgebraicGeometry.RingedSite.IsFiniteLocallyFreeOfRank (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property) E r)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree
      (show SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X) from E)]
    {V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (m : V ⟶ Stacks.AlgebraicGeometry.Space.bundleBaseChart X)

omit [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (have this := E; this)] in
/-- The morphism `U ×_X V ⟶ U` is étale: it is the base change of the chart `V ⟶ X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isEtale_projectiveCompletionAffinePartOverChartToAffinePart :
    Stacks.AlgebraicGeometry.Space.IsEtale B S hS (Stacks.AlgebraicGeometry.Space.projectiveCompletionAffinePartOverChartToAffinePart E hr m) := by
  have : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS))).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  exact (Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda B S hS _).2
    (MorphismProperty.of_isPullback (Stacks.AlgebraicGeometry.Space.isPullback_projectiveCompletionAffinePart_toChart E hr m).flip
      V.property)

/-- **The étale chart `U_V = U ×_X V` of the affine part `U`.** -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.affinePartChartOverChart : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (Stacks.AlgebraicGeometry.Space.projectiveCompletionAffinePart E hr).obj :=
  Stacks.AlgebraicGeometry.Space.etaleChartOfIsEtale B S hS (Stacks.AlgebraicGeometry.Space.projectiveCompletionAffinePartOverChartToAffinePart E hr m)
    (Stacks.AlgebraicGeometry.Space.isEtale_projectiveCompletionAffinePartOverChartToAffinePart E hr m)

example : (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS _).obj (Stacks.AlgebraicGeometry.Space.affinePartChartOverChart E hr m) =
    Stacks.AlgebraicGeometry.Space.projectiveCompletionAffinePartOverChart E hr m := rfl

omit [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (have this := E; this)] in
/-- The chart `U_V ⟶ U` followed by `u : U ⟶ X` is `U_V ⟶ V ⟶ X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedSpaceMap_affinePartOverChartToChart_comp :
    Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (Stacks.AlgebraicGeometry.Space.projectiveCompletionAffinePartOverChartToChart E hr m) ≫
        Stacks.AlgebraicGeometry.Space.chartToSpace B S hS X V =
      Stacks.AlgebraicGeometry.Space.chartToSpace B S hS _ (Stacks.AlgebraicGeometry.Space.affinePartChartOverChart E hr m) ≫
        Stacks.AlgebraicGeometry.Space.projectiveCompletionAffinePartProj E hr :=
  ObjectProperty.hom_ext _ (Stacks.AlgebraicGeometry.Space.isPullback_projectiveCompletionAffinePart_toChart E hr m).w.symm

attribute [local implicit_reducible] Stacks.AlgebraicGeometry.Space.CartesianChartFamily.site
  Stacks.AlgebraicGeometry.BigFppfOver.siteObjectOver
  Stacks.AlgebraicGeometry.Space.CartesianChartFamily.siteToChart
  Stacks.AlgebraicGeometry.BigFppfOver.siteMapOver

/-- The morphism `A = U ×_X V ⟶ P_V ⟶ P_U` of the site to the presenting chart bundle. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.affinePartOverChartToPresenting :
    Stacks.AlgebraicGeometry.Space.projectiveCompletionAffinePartOverChart E hr m ⟶
      (@Stacks.AlgebraicGeometry.Space.projectiveBundleChartPresentation B S hS X (Stacks.AlgebraicGeometry.Space.addUnit X.property E)
        (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_addUnit hr) (Stacks.AlgebraicGeometry.Space.isFiniteLocallyFreeOnSite_addUnit hr)).U :=
  @Stacks.AlgebraicGeometry.Space.splitEpiComplementChartHom B S hS X (Stacks.AlgebraicGeometry.Space.addUnit X.property E) E
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_addUnit hr) (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isFiniteLocallyFreeOfRank
        X.property hr)
    biprod.fst biprod.inl biprod.inl_fst (Stacks.AlgebraicGeometry.Space.isFiniteLocallyFreeOnSite_addUnit hr)
    hr.isFiniteLocallyFreeOnSite V m ≫
    (@Stacks.AlgebraicGeometry.Space.projectiveBundleChartFamily B S hS X (Stacks.AlgebraicGeometry.Space.addUnit X.property E) (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_addUnit hr)
      (Stacks.AlgebraicGeometry.Space.isFiniteLocallyFreeOnSite_addUnit hr)).siteMap m

omit [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (have this := E; this)] in
/-- The morphism `A ⟶ P_V ⟶ P_U` followed by the projection `P_U ⟶ U` equals `A ⟶ V ⟶ U`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.affinePartOverChartToPresenting_comp_chartProj :
    Stacks.AlgebraicGeometry.Space.affinePartOverChartToPresenting E hr m ≫
        @Stacks.AlgebraicGeometry.Space.projectiveBundleChartProj B S hS X (Stacks.AlgebraicGeometry.Space.addUnit X.property
            E) (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_addUnit hr)
          (Stacks.AlgebraicGeometry.Space.isFiniteLocallyFreeOnSite_addUnit hr) =
      Stacks.AlgebraicGeometry.Space.projectiveCompletionAffinePartOverChartToChart E hr m ≫
        (Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).map m := by
  rw [Category.assoc, @Stacks.AlgebraicGeometry.Space.siteMap_comp_siteToChart B S hS X (Stacks.AlgebraicGeometry.Space.addUnit X.property E)
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_addUnit hr) (Stacks.AlgebraicGeometry.Space.isFiniteLocallyFreeOnSite_addUnit hr) _ _ m]
  rfl

omit [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (have this := E; this)] in
/-- The chart `U_V ⟶ U ⟶ P` is `A ⟶ P_U ⟶ P`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedSpaceMap_affinePartOverChartToPresenting_comp :
    Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (Stacks.AlgebraicGeometry.Space.affinePartOverChartToPresenting E hr m) ≫
        (@Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas B S hS X (Stacks.AlgebraicGeometry.Space.addUnit X.property E) (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_addUnit hr)
          (Stacks.AlgebraicGeometry.Space.isFiniteLocallyFreeOnSite_addUnit hr) ≫
        @Stacks.AlgebraicGeometry.Space.projectiveBundleProj B S hS X (Stacks.AlgebraicGeometry.Space.addUnit X.property E) (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_addUnit hr)
          (Stacks.AlgebraicGeometry.Space.isFiniteLocallyFreeOnSite_addUnit hr)) =
      Stacks.AlgebraicGeometry.Space.chartToSpace B S hS _ (Stacks.AlgebraicGeometry.Space.affinePartChartOverChart E hr m) ≫
        Stacks.AlgebraicGeometry.Space.projectiveCompletionAffinePartProj E hr := by
  have h := (@Stacks.AlgebraicGeometry.Space.isPullback_splitEpiComplementChart B S hS X (Stacks.AlgebraicGeometry.Space.addUnit X.property E) E
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_addUnit hr)
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isFiniteLocallyFreeOfRank X.property hr)
    biprod.fst biprod.inl biprod.inl_fst (Stacks.AlgebraicGeometry.Space.isFiniteLocallyFreeOnSite_addUnit hr)
    hr.isFiniteLocallyFreeOnSite V m).w
  have H : Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS (Stacks.AlgebraicGeometry.Space.affinePartOverChartToPresenting E hr m) ≫
      @Stacks.AlgebraicGeometry.Space.projectiveBundleAtlas B S hS X (Stacks.AlgebraicGeometry.Space.addUnit X.property E) (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_addUnit hr)
          (Stacks.AlgebraicGeometry.Space.isFiniteLocallyFreeOnSite_addUnit hr) =
      Stacks.AlgebraicGeometry.Space.chartToSpace B S hS _ (Stacks.AlgebraicGeometry.Space.affinePartChartOverChart E hr m) ≫
        Stacks.AlgebraicGeometry.Space.projectiveCompletionAffinePartHom E hr := by
    refine ObjectProperty.hom_ext _ ?_
    refine Eq.trans ?_ h.symm
    exact (congrArg (· ≫ _) (yoneda.map_comp _ _)).trans (Category.assoc _ _ _)
  rw [← Category.assoc, H]
  exact Category.assoc _ _ _

end AlgebraicGeometry.Space

end
