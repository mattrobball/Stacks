/-
Copyright (c) 2026 Stacks Project Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Quot.HilbertPolynomialEmbeddingChain
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.DirectImage
public import StacksFrontier.AlgebraicGeometry.Quot.HilbertProjectiveSpaceRepresented
public import StacksFrontier.AlgebraicGeometry.Quot.HilbertFunctorOpenImmersionQuasiCompact
public import StacksFrontier.AlgebraicGeometry.Quot.RelativeMorphismsIsoLocusQuasiCompact
public import StacksFrontier.AlgebraicGeometry.Quot.RelativeMorphismsHilbertPolynomialProperties
public import StacksFrontier.AlgebraicGeometry.Quot.RelativelyAmpleAffineEmbedding
public import StacksFrontier.AlgebraicGeometry.Quot.HilbertFunctorClosedImmersionLocus
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactRepresentableOfAffine
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.CoverSeparated
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.QuasiAffineClosedInFinitePresentation

/-!
# `Mor^{P, ℳ}_T(Z, X)` over an affine base is a quasi-compact scheme

Let `T` be an affine scheme, `z : Z ⟶ h_T` flat, proper, of finite presentation and representable,
`x : X ⟶ h_T` separated, of finite presentation and representable, `ℳ` an invertible module on
`Z ×_T X` ample over `T` and `P` a numerical polynomial.  Then `Mor^{P, ℳ}_T(Z, X)` is represented
by a scheme which is quasi-compact and locally of finite type over `T`.

This is the core of the proof of Stacks 0DPR, carried out without the Noetherian approximation of
the source: `Z ×_T X` is a scheme `U` with a closed immersion `c : U ⟶ V` into a quasi-compact
open `V ⊆ ℙⁿ_T` with `ℳ^{⊗ d} ≅ (c ≫ o)^* 𝒪(1)` (Stacks 01VS, 0DNK); the graph (Stacks 0D1A) and
the images along `c` (Stacks 0DPF) and `o` (Stacks 0DPE) embed `Mor^{P, ℳ}_T(Z, X)` into
`Hilb^{P(d ·), 𝒪(1)}_{ℙⁿ_T/T}`, which is a scheme `H` proper over `T` (Stacks 0DPB, 0D00).  Each
step is representable by an immersion of schemes, and quasi-compact over the quasi-compact
quasi-separated `H`: the image along `o` because `V` is quasi-compact (Chevalley, Stacks 0ECX),
the graph because the locus where a family is a graph is quasi-compact (Stacks 05XD after
Noetherian approximation).

## Main results

* `AlgebraicGeometry.Space.exists_isPullback_relativeHomHilbertPolynomial_of_isAffine`.
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.isInvertible_productTwistingModule

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace
  _root_.Stacks.AlgebraicGeometry.ProjectiveQuot

universe u

namespace AlgebraicGeometry.Space

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}}

local notation "ℤS" => B.contains_integerBase

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase ℤS

/-- A morphism of presheaves representable with property `P` has, over every scheme, a represented
base change with property `P`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_isPullback_of_presheaf {P : MorphismProperty Scheme.{u}}
    {F G : (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase ℤS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : (P.inverseImage (𝒯)).presheaf f) {W : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase ℤS}
    (ξ : yoneda.obj W ⟶ G) :
    ∃ (V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase ℤS) (s : yoneda.obj V ⟶ F) (q : V ⟶ W),
      IsPullback s (yoneda.map q) f ξ ∧ P ((𝒯).map q) :=
  ⟨_, hf.rep.fst ξ, hf.rep.snd ξ, hf.rep.isPullback ξ, hf.property_snd ξ⟩

/-- The projection `ℙⁿ × T ⟶ T` of algebraic spaces is separated. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.isSeparated_productSnd_schemeSpace (n : ℕ) (T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase ℤS) :
    Stacks.AlgebraicGeometry.Space.IsSeparated B Stacks.AlgebraicGeometry.integerBase ℤS (productSnd n (Stacks.AlgebraicGeometry.schemeSpace T)).hom := by
  let κ := Stacks.AlgebraicGeometry.Space.QuotSituation.projectiveSiteProductIso n T
  let bP := productSnd n (Stacks.AlgebraicGeometry.schemeSpace T)
  have : _root_.AlgebraicGeometry.IsProper ((𝒯).map (projectiveSiteStructure B n T)) :=
    Stacks.AlgebraicGeometry.isProper_projectiveSpaceOver n ((𝒯).obj T)
  have : IsIso κ.inv.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).mapIso κ).inv)
  have h : Stacks.AlgebraicGeometry.Space.IsSeparated B Stacks.AlgebraicGeometry.integerBase ℤS (κ.hom.hom ≫ bP.hom) := by
    rw [show κ.hom.hom ≫ bP.hom = yoneda.map (projectiveSiteStructure B n T) from
      congrArg (fun k => k.hom) (Stacks.AlgebraicGeometry.Space.QuotSituation.projectiveSiteProductIso_hom_productSnd n T)]
    exact (Stacks.AlgebraicGeometry.Space.isSeparated_yoneda_map_iff B Stacks.AlgebraicGeometry.integerBase ℤS (projectiveSiteStructure B n T)).2
      inferInstance
  have e : κ.inv.hom ≫ κ.hom.hom ≫ bP.hom = bP.hom := by
    rw [← Category.assoc]
    exact (congrArg (fun k => k.hom ≫ bP.hom) κ.inv_hom_id).trans (Category.id_comp _)
  have h' := Stacks.AlgebraicGeometry.Space.isSeparated_comp B Stacks.AlgebraicGeometry.integerBase ℤS κ.inv.hom _
    (Stacks.AlgebraicGeometry.Space.isSeparated_of_isIso B Stacks.AlgebraicGeometry.integerBase ℤS κ.inv.hom) h
  rwa [e] at h'

/-- If `p` takes the values of `P` on the integers, then `p(d X)` takes the values of `P(d ·)`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.eval_comp_C_mul_X_of_eval {P : ℤ → ℤ} {p : Polynomial ℚ}
    (hP : ∀ m : ℤ, p.eval (m : ℚ) = (P m : ℚ)) (d : ℕ) (m : ℤ) :
    (p.comp (Polynomial.C (d : ℚ) * Polynomial.X)).eval (m : ℚ) = (P ((d : ℤ) * m) : ℚ) := by
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact_mod_cast hP ((d : ℤ) * m)

/-- A quasi-compact open of `ℙⁿ_T` is of finite presentation over an affine `T`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.isFinitePresentation_schemeSpaceMap_comp_projectiveSiteStructure {n : ℕ}
    {T V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase ℤS} [IsAffine ((𝒯).obj T)] (o : V ⟶ projectiveSite B n T)
    [CompactSpace ((𝒯).obj V)] [_root_.AlgebraicGeometry.IsOpenImmersion ((𝒯).map o)] :
    Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase ℤS
      (Stacks.AlgebraicGeometry.schemeSpaceMap (o ≫ projectiveSiteStructure B n T)).hom := by
  have : _root_.AlgebraicGeometry.IsProper ((𝒯).map (projectiveSiteStructure B n T)) :=
    Stacks.AlgebraicGeometry.isProper_projectiveSpaceOver n ((𝒯).obj T)
  refine Stacks.AlgebraicGeometry.Space.isFinitePresentation_yoneda_map B Stacks.AlgebraicGeometry.integerBase ℤS _ ?_
  rw [Functor.map_comp]
  have : LocallyOfFinitePresentation ((𝒯).map (projectiveSiteStructure B n T)) :=
    (finitePresentation_projectiveSpaceOver n ((𝒯).obj T)).1
  have : QuasiCompact ((𝒯).map o ≫ (𝒯).map (projectiveSiteStructure B n T)) :=
    quasiCompact_of_compactSpace _
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- **`Mor^{P, ℳ}_T(Z, X)` over an affine `T` is a scheme quasi-compact and locally of finite type
over `T`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_isPullback_relativeHomHilbertPolynomial_of_isAffine
    (T : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase ℤS) [IsAffine ((𝒯).obj T)]
    {Z X : (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase ℤS)ᵒᵖ ⥤ Type u} {z : Z ⟶ yoneda.obj T}
    {x : X ⟶ yoneda.obj T}
    (hZ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase ℤS Z) (hX : Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase ℤS X)
    (hQ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase ℤS (yoneda.obj T))
    (hsep : Stacks.AlgebraicGeometry.Space.IsSeparated B Stacks.AlgebraicGeometry.integerBase ℤS x) (hxfp : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase ℤS x)
    (hfp : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase ℤS z) (hflat : Stacks.AlgebraicGeometry.Space.IsFlat B Stacks.AlgebraicGeometry.integerBase ℤS z)
    (hproper : Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase ℤS z)
    (hzrep : yoneda.relativelyRepresentable z) (hxrep : yoneda.relativelyRepresentable x)
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase ℤS (Stacks.AlgebraicGeometry.Space.graphAmbient B Stacks.AlgebraicGeometry.integerBase ℤS z x hZ hX hQ).obj
      (Stacks.AlgebraicGeometry.Space.graphAmbient B Stacks.AlgebraicGeometry.integerBase ℤS z x hZ hX hQ).property)
    [hM : Stacks.SheafOfModules.IsInvertible
      (Stacks.AlgebraicGeometry.Space.structurePresheaf B Stacks.AlgebraicGeometry.integerBase ℤS (Stacks.AlgebraicGeometry.Space.graphAmbient B Stacks.AlgebraicGeometry.integerBase ℤS z x hZ hX hQ).obj)
      ((Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase ℤS
        (Stacks.AlgebraicGeometry.Space.graphAmbient B Stacks.AlgebraicGeometry.integerBase ℤS z x hZ hX hQ).obj
        (Stacks.AlgebraicGeometry.Space.graphAmbient B Stacks.AlgebraicGeometry.integerBase ℤS z x hZ hX hQ).property).O)).property M]
    (hMa : Stacks.AlgebraicGeometry.Space.IsRelativelyAmple B Stacks.AlgebraicGeometry.integerBase ℤS (Stacks.AlgebraicGeometry.Space.graphAmbientMap B Stacks.AlgebraicGeometry.integerBase ℤS z x hZ hX hQ) M)
    {P : ℤ → ℤ} {p : Polynomial ℚ} (hP : ∀ m : ℤ, p.eval (m : ℚ) = (P m : ℚ)) :
    ∃ (Y : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase ℤS)
      (s : yoneda.obj Y ⟶
        (Stacks.AlgebraicGeometry.Space.relativeHomHilbertPolynomial hZ hX hQ hsep hxfp hfp hflat hproper M P).toFunctor)
      (q : Y ⟶ T),
      IsPullback s (yoneda.map q)
        ((Stacks.AlgebraicGeometry.Space.relativeHomHilbertPolynomial hZ hX hQ hsep hxfp hfp hflat hproper M P).ι ≫
          Stacks.AlgebraicGeometry.Space.relativeHomProjection B Stacks.AlgebraicGeometry.integerBase ℤS Z X (yoneda.obj T) z x hZ hX hQ) (𝟙 _) ∧
      Stacks.AlgebraicGeometry.Space.QuasiCompactFiniteType ((𝒯).map q) := by
  classical
  let G := Stacks.AlgebraicGeometry.Space.graphAmbient B Stacks.AlgebraicGeometry.integerBase ℤS z x hZ hX hQ
  let f : G ⟶ Stacks.AlgebraicGeometry.schemeSpace T := Stacks.AlgebraicGeometry.Space.graphAmbientMap B Stacks.AlgebraicGeometry.integerBase ℤS z x hZ hX hQ
  have hfG : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase ℤS f.hom :=
    Stacks.AlgebraicGeometry.Space.isFinitePresentation_graphAmbientMap z x hZ hX hQ hfp hxfp
  obtain ⟨U, p₀, q₀, hsq, hinv, n, d, hd, V, c, o, hc, ho, hVc, hco, ⟨e⟩⟩ :=
    Stacks.AlgebraicGeometry.Space.QuotSituation.exists_immersionData_of_isRelativelyAmple T f hfG M hMa
  have : IsIso p₀ := hsq.isIso_fst_of_isIso (inferInstanceAs (IsIso (yoneda.map (𝟙 T))))
  let ep := asIso p₀
  let p' : Stacks.AlgebraicGeometry.schemeSpace U ⟶ G := ObjectProperty.homMk p₀
  let pinv : G ⟶ Stacks.AlgebraicGeometry.schemeSpace U := ObjectProperty.homMk ep.inv
  have hpp : pinv ≫ p' = 𝟙 G := ObjectProperty.hom_ext _ ep.inv_hom_id
  let κ := Stacks.AlgebraicGeometry.Space.QuotSituation.projectiveSiteProductIso n T
  have hκ : IsIso κ.hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).mapIso κ).hom)
  let π₁ : G ⟶ Stacks.AlgebraicGeometry.schemeSpace V := pinv ≫ Stacks.AlgebraicGeometry.schemeSpaceMap c
  let π₂ : Stacks.AlgebraicGeometry.schemeSpace V ⟶ productSpace n (Stacks.AlgebraicGeometry.schemeSpace T) :=
    Stacks.AlgebraicGeometry.schemeSpaceMap o ≫ κ.hom
  let bV : Stacks.AlgebraicGeometry.schemeSpace V ⟶ Stacks.AlgebraicGeometry.schemeSpace T := Stacks.AlgebraicGeometry.schemeSpaceMap (o ≫ projectiveSiteStructure B n T)
  let bP := productSnd n (Stacks.AlgebraicGeometry.schemeSpace T)
  have hpq : p₀ ≫ f.hom = yoneda.map q₀ := hsq.w.trans (Category.comp_id _)
  have hπ₁ : π₁ ≫ bV = f := ObjectProperty.hom_ext _ (by
    change ep.inv ≫ yoneda.map c ≫ yoneda.map (o ≫ projectiveSiteStructure B n T) = f.hom
    rw [← Functor.map_comp, hco, ← hpq]
    exact ep.inv_hom_id_assoc f.hom)
  have hπ₂ : π₂ ≫ bP = bV := by
    change (Stacks.AlgebraicGeometry.schemeSpaceMap o ≫ κ.hom) ≫ bP = bV
    rw [Category.assoc, Stacks.AlgebraicGeometry.Space.QuotSituation.projectiveSiteProductIso_hom_productSnd]
    exact ObjectProperty.hom_ext _ (yoneda.map_comp _ _).symm
  have hclosed : Stacks.AlgebraicGeometry.Space.IsClosedImmersion B Stacks.AlgebraicGeometry.integerBase ℤS π₁.hom :=
    Stacks.AlgebraicGeometry.Space.isClosedImmersion_comp B Stacks.AlgebraicGeometry.integerBase ℤS ep.inv (yoneda.map c)
      (Stacks.AlgebraicGeometry.Space.isClosedImmersion_of_isIso B Stacks.AlgebraicGeometry.integerBase ℤS ep.inv)
      ((Stacks.AlgebraicGeometry.Space.presheaf_yoneda_map_iff B Stacks.AlgebraicGeometry.integerBase ℤS inferInstance c).2 hc)
  have hopen : Stacks.AlgebraicGeometry.Space.IsOpenImmersion B Stacks.AlgebraicGeometry.integerBase ℤS π₂.hom :=
    Stacks.AlgebraicGeometry.Space.isOpenImmersion_comp B Stacks.AlgebraicGeometry.integerBase ℤS (yoneda.map o) κ.hom.hom
      ((Stacks.AlgebraicGeometry.Space.presheaf_yoneda_map_iff B Stacks.AlgebraicGeometry.integerBase ℤS inferInstance o).2 ho)
      (Stacks.AlgebraicGeometry.Space.isOpenImmersion_of_isIso B Stacks.AlgebraicGeometry.integerBase ℤS κ.hom.hom)
  have : _root_.AlgebraicGeometry.IsProper ((𝒯).map (projectiveSiteStructure B n T)) :=
    Stacks.AlgebraicGeometry.isProper_projectiveSpaceOver n ((𝒯).obj T)
  have : QuasiSeparatedSpace ((𝒯).obj (projectiveSite B n T)) :=
    quasiSeparatedSpace_of_quasiSeparated ((𝒯).map (projectiveSiteStructure B n T))
  have hqc₂ : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B Stacks.AlgebraicGeometry.integerBase ℤS π₂.hom :=
    (@Stacks.AlgebraicGeometry.Space.isQuasiCompact_comp_isIso_iff B Stacks.AlgebraicGeometry.integerBase ℤS _ _ _ (yoneda.map o) κ.hom.hom hκ).2
      (Stacks.AlgebraicGeometry.Space.isQuasiCompact_yoneda_map_of_compactSpace B Stacks.AlgebraicGeometry.integerBase ℤS o hVc inferInstance)
  have hsepP : Stacks.AlgebraicGeometry.Space.IsSeparated B Stacks.AlgebraicGeometry.integerBase ℤS bP.hom := Stacks.AlgebraicGeometry.Space.isSeparated_productSnd_schemeSpace n T
  have : CompactSpace ((𝒯).obj V) := hVc
  have : _root_.AlgebraicGeometry.IsOpenImmersion ((𝒯).map o) := ho
  have : _root_.AlgebraicGeometry.IsClosedImmersion ((𝒯).map c) := hc
  have hfV : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase ℤS bV.hom :=
    Stacks.AlgebraicGeometry.Space.isFinitePresentation_schemeSpaceMap_comp_projectiveSiteStructure o
  have hfP : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase ℤS bP.hom := isFinitePresentation_productSnd n _
  let MG := Stacks.AlgebraicGeometry.Space.HilbertPresheafModel.canonical f
  let MV := Stacks.AlgebraicGeometry.Space.HilbertPresheafModel.canonical bV
  let MP := Stacks.AlgebraicGeometry.Space.HilbertPresheafModel.canonical bP
  -- the twisting modules
  let O := Stacks.AlgebraicGeometry.Space.productTwistingModule n (Stacks.AlgebraicGeometry.schemeSpace T)
  have hOqc : (Stacks.SheafOfModules.IsQuasicoherentOnSite O) :=
    Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isInvertible B Stacks.AlgebraicGeometry.integerBase ℤS _ O
      (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
        (Stacks.AlgebraicGeometry.Space.isInvertible_productTwistingModule n (Stacks.AlgebraicGeometry.schemeSpace T)))
  let M₀ := (Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase ℤS p').obj M
  have hM₀ : Stacks.SheafOfModules.IsInvertible
      (Stacks.AlgebraicGeometry.Space.structurePresheaf B Stacks.AlgebraicGeometry.integerBase ℤS (yoneda.obj U))
      ((Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase ℤS
        (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase ℤS U)).O)).property M₀ :=
    Stacks.AlgebraicGeometry.Space.isInvertible_modulePullback B Stacks.AlgebraicGeometry.integerBase ℤS p' M
  have hM₀qc : (Stacks.SheafOfModules.IsQuasicoherentOnSite M₀) :=
    Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isInvertible p' M hM
  let eρ := Stacks.AlgebraicGeometry.Space.QuotSituation.modulePullbackProjectiveSiteIso (c ≫ o) O hOqc
      (Stacks.AlgebraicGeometry.Space.QuotSituation.isoReadingTwistingModuleIso n T) ≪≫
    (Stacks.AlgebraicGeometry.Space.QuotSituation.associatedSpaceModule U).mapIso e.symm ≪≫
    (Stacks.AlgebraicGeometry.Space.QuotSituation.invertibleTensorPowerAssociatedIso U M₀ (hM₀ := hM₀) hM₀qc (hN := hinv)
      (d : ℤ)).symm
  have hπ₁₂ : π₁ ≫ π₂ = pinv ≫ (Stacks.AlgebraicGeometry.schemeSpaceMap (c ≫ o) ≫ κ.hom) := by
    change (pinv ≫ Stacks.AlgebraicGeometry.schemeSpaceMap c) ≫ Stacks.AlgebraicGeometry.schemeSpaceMap o ≫ κ.hom = _
    rw [Category.assoc, ← Category.assoc (Stacks.AlgebraicGeometry.schemeSpaceMap c)]
    congr 2
  let eM : (Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase ℤS π₁).obj ((Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase ℤS π₂).obj O) ≅
      Stacks.AlgebraicGeometry.Space.invertibleTensorPower B Stacks.AlgebraicGeometry.integerBase ℤS G.obj G.property M (d : ℤ) :=
    (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B Stacks.AlgebraicGeometry.integerBase ℤS π₁ π₂).app O ≪≫
      eqToIso (congrArg (fun k => (Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase ℤS k).obj O) hπ₁₂) ≪≫
      Stacks.AlgebraicGeometry.Space.modulePullbackCompIsoInvertibleTensorPower pinv p' hpp _ O M (d : ℤ) eρ
  -- the Hilbert scheme of `ℙⁿ_T`
  obtain ⟨H, ξH, qH, hmono, hrange, hbase, hHprop⟩ :=
    Stacks.AlgebraicGeometry.Space.exists_mono_hilbertPolynomialSubfunctor_productSnd n T MP (Stacks.AlgebraicGeometry.Space.eval_comp_C_mul_X_of_eval hP d)
  have : _root_.AlgebraicGeometry.IsProper ((𝒯).map qH) := hHprop
  have : CompactSpace ((𝒯).obj H) := QuasiCompact.compactSpace_of_compactSpace ((𝒯).map qH)
  have : QuasiSeparatedSpace ((𝒯).obj H) := quasiSeparatedSpace_of_quasiSeparated ((𝒯).map qH)
  -- the chain of embeddings
  let μG := Stacks.AlgebraicGeometry.Space.morToHilbertModel z x hZ hX hQ MG hsep hfp hflat hproper
  let μ₁ := Stacks.AlgebraicGeometry.Space.hilbertModelMapOfClosed hπ₁ hclosed MG MV
  let μ₂ := Stacks.AlgebraicGeometry.Space.hilbertModelMap hπ₂ hopen hsepP MV MP
  let F := Stacks.AlgebraicGeometry.Space.relativeHomHilbertPolynomial hZ hX hQ hsep hxfp hfp hflat hproper M P
  have hle : Subfunctor.range (F.ι ≫ μG ≫ μ₁ ≫ μ₂) ≤ Subfunctor.range ξH := by
    rintro ⟨T'⟩ _ ⟨w, rfl⟩
    refine (hrange T' _).2 ?_
    have hG : MG.familyEquiv T' (μG.app (Opposite.op T') w.val) =
        (Stacks.AlgebraicGeometry.Space.graphTransformation hZ hX hQ hsep hfp hflat hproper).app (Opposite.op T')
          (ULift.up w.val) :=
      types_congr_hom (MG.iso.inv_hom_id_app (Opposite.op T'))
        ((Stacks.AlgebraicGeometry.Space.graphTransformation hZ hX hQ hsep hfp hflat hproper).app (Opposite.op T')
          (ULift.up w.val))
    have hw : MG.familyEquiv T' (μG.app (Opposite.op T') w.val) ∈
        (Stacks.AlgebraicGeometry.Space.hilbertPolynomialSubfunctor f hfG M P).obj (Opposite.op T') := by
      rw [hG]
      exact w.property
    exact Stacks.AlgebraicGeometry.Space.familyEquiv_hilbertModelMapOfClosed_comp_mem hπ₁ hclosed hπ₂ hopen hsepP hfG hfV hfP
      MG MV MP O M (d : ℤ) eM P _ hw
  let φ : F.toFunctor ⟶ yoneda.obj H :=
    Subfunctor.lift (F.ι ≫ μG ≫ μ₁ ≫ μ₂) hle ≫ inv (Subfunctor.toRange ξH)
  have hφ : φ ≫ ξH = F.ι ≫ μG ≫ μ₁ ≫ μ₂ := by
    rw [← Subfunctor.toRange_ι ξH, Category.assoc, IsIso.inv_hom_id_assoc, Subfunctor.lift_ι]
  -- base changes along `ξH`
  obtain ⟨V₂, s₂, q₂, hpb₂, ho₂, hc₂⟩ :=
    Stacks.AlgebraicGeometry.Space.exists_isPullback_compactSpace_hilbertModelMap hπ₂ hopen hsepP hqc₂ MV MP H ξH
  have : _root_.AlgebraicGeometry.IsOpenImmersion ((𝒯).map q₂) := ho₂
  have : QuasiSeparatedSpace ((𝒯).obj V₂) := quasiSeparatedSpace_of_quasiSeparated ((𝒯).map q₂)
  obtain ⟨C₁, s₃, q₃, hpb₃, hc₃⟩ := Stacks.AlgebraicGeometry.Space.exists_isPullback_of_presheaf
    (Stacks.AlgebraicGeometry.Space.isClosedImmersion_hilbertModelMapOfClosed hπ₁ hclosed hfV MG MV) s₂
  have : _root_.AlgebraicGeometry.IsClosedImmersion ((𝒯).map q₃) := hc₃
  have : CompactSpace ((𝒯).obj C₁) := QuasiCompact.compactSpace_of_compactSpace ((𝒯).map q₃)
  have : QuasiSeparatedSpace ((𝒯).obj C₁) := quasiSeparatedSpace_of_quasiSeparated ((𝒯).map q₃)
  obtain ⟨O₃, s₄, q₄, hpb₄, ho₄, hc₄⟩ :=
    Stacks.AlgebraicGeometry.Space.exists_isPullback_compactSpace_morToHilbertModel hZ hX hQ hsep hfp hflat hproper hzrep hxrep
      MG C₁ s₃
  have : _root_.AlgebraicGeometry.IsOpenImmersion ((𝒯).map q₄) := ho₄
  obtain ⟨Y, s₅, q₅, hpb₅, hc₅⟩ := Stacks.AlgebraicGeometry.Space.exists_isPullback_of_presheaf
    (Stacks.AlgebraicGeometry.Space.isOpenImmersion_and_isClosedImmersion_relativeHomHilbertPolynomial_ι hZ hX hQ hsep hxfp hfp
      hflat hproper M P).2 s₄
  have : _root_.AlgebraicGeometry.IsClosedImmersion ((𝒯).map q₅) := hc₅
  have : CompactSpace ((𝒯).obj Y) := QuasiCompact.compactSpace_of_compactSpace ((𝒯).map q₅)
  have hall := hpb₅.paste_vert (hpb₄.paste_vert (hpb₃.paste_vert hpb₂))
  -- `s₅` is an isomorphism
  have hs₅φ : s₅ ≫ φ = yoneda.map q₅ ≫ yoneda.map q₄ ≫ yoneda.map q₃ ≫ yoneda.map q₂ := by
    rw [← cancel_mono ξH, Category.assoc, hφ]
    exact hall.w
  let l := hall.lift (𝟙 F.toFunctor) φ (by rw [Category.id_comp, hφ])
  have hl₁ : l ≫ s₅ = 𝟙 _ := hall.lift_fst _ _ _
  have hl₂ : l ≫ (yoneda.map q₅ ≫ yoneda.map q₄ ≫ yoneda.map q₃ ≫ yoneda.map q₂) = φ :=
    hall.lift_snd _ _ _
  have : IsIso s₅ := ⟨⟨l, hall.hom_ext (by rw [Category.assoc, hl₁, Category.comp_id,
      Category.id_comp]) (by rw [Category.assoc, hl₂, hs₅φ, Category.id_comp]), hl₁⟩⟩
  -- the base
  have h₂b : μ₂ ≫ MP.toBase = MV.toBase := Stacks.AlgebraicGeometry.Space.hilbertModelMap_comp_toBase hπ₂ hopen hsepP MV MP
  have h₁b : μ₁ ≫ MV.toBase = MG.toBase := Stacks.AlgebraicGeometry.Space.hilbertModelMapOfClosed_comp_toBase hπ₁ hclosed MG MV
  have h₀b : μG ≫ MG.toBase =
      Stacks.AlgebraicGeometry.Space.relativeHomProjection B Stacks.AlgebraicGeometry.integerBase ℤS Z X (yoneda.obj T) z x hZ hX hQ :=
    Stacks.AlgebraicGeometry.Space.morToHilbertModel_comp_toBase z x hZ hX hQ MG hsep hfp hflat hproper
  have hproj : F.ι ≫ Stacks.AlgebraicGeometry.Space.relativeHomProjection B Stacks.AlgebraicGeometry.integerBase ℤS Z X (yoneda.obj T) z x hZ hX hQ =
      φ ≫ yoneda.map qH := by
    have e1 : (F.ι ≫ μG ≫ μ₁ ≫ μ₂) ≫ MP.toBase =
        F.ι ≫ Stacks.AlgebraicGeometry.Space.relativeHomProjection B Stacks.AlgebraicGeometry.integerBase ℤS Z X (yoneda.obj T) z x hZ hX hQ := by
      rw [Category.assoc, Category.assoc, Category.assoc, h₂b, h₁b, h₀b]
      rfl
    have e2 : (F.ι ≫ μG ≫ μ₁ ≫ μ₂) ≫ MP.toBase = φ ≫ yoneda.map qH := by
      rw [← hφ, Category.assoc, hbase]
      rfl
    exact e1.symm.trans e2
  refine ⟨Y, s₅, q₅ ≫ q₄ ≫ q₃ ≫ q₂ ≫ qH, IsPullback.of_horiz_isIso ⟨?_⟩, ?_, ?_⟩
  · rw [hproj, ← Category.assoc, hs₅φ, Category.comp_id]
    simp only [Functor.map_comp, Category.assoc]
  · exact quasiCompact_of_compactSpace _
  · simp only [Functor.map_comp]
    have : LocallyOfFiniteType ((𝒯).map qH) := inferInstance
    have : LocallyOfFiniteType ((𝒯).map q₂) := inferInstance
    have : LocallyOfFiniteType ((𝒯).map q₃) := inferInstance
    have : LocallyOfFiniteType ((𝒯).map q₄) := inferInstance
    have : LocallyOfFiniteType ((𝒯).map q₅) := inferInstance
    exact inferInstance

end AlgebraicGeometry.Space

end
