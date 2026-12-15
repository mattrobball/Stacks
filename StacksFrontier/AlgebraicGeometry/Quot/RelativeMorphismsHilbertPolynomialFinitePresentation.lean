/-
Copyright (c) 2026 Stacks Project Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Quot.RelativeMorphismsHilbertPolynomialAffine
public import StacksFrontier.AlgebraicGeometry.Quot.RelativeMorphismsHilbertPolynomialBaseChange
public import StacksFrontier.AlgebraicGeometry.Quot.GraphAmbientTensorAmple
public import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedVariants
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.ProperCriteria
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationBaseChange
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FlatLocalAtSource

/-!
# `Mor^{P, ℳ}_B(Y, X) ⟶ B` is separated and of finite presentation (Stacks 0DPR)

Let `B` be an algebraic space over `Spec ℤ`, `Y ⟶ B` flat, proper and of finite presentation and
`X ⟶ B` separated and of finite presentation; below, `Y ⟶ B` is `z : Z ⟶ Q` and `X ⟶ B` is
`x : X ⟶ Q`. Let `𝒩` be ample on `Y/B` and `ℒ` ample on `X/B` (Stacks 0D31),
`ℳ = pr₁^*𝒩 ⊗ pr₂^*ℒ` on `Y ×_B X` and `P` a numerical polynomial. Then `Mor^{P, ℳ}_B(Y, X)` is
an algebraic space and `Mor^{P, ℳ}_B(Y, X) ⟶ B` is separated and of finite presentation.

## Main results

* `AlgebraicGeometry.Space.isSeparated_and_isFinitePresentation_relativeHomHilbertPolynomial`:
  `Mor^{P, ℳ}_B(Y, X)` is an algebraic space, separated and of finite presentation over `B`.

## References

* [Stacks Project, Tag 0DPR](https://stacks.math.columbia.edu/tag/0DPR)
* [Stacks Project, Tag 0D31](https://stacks.math.columbia.edu/tag/0D31)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}}

local notation "ℤS" => B.contains_integerBase

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase ℤS

/-- Let `Q` be an algebraic space over `Spec ℤ`, `z : Z ⟶ Q` flat, proper and of finite
presentation, `x : X ⟶ Q` separated and of finite presentation, `N` an invertible module ample on
`Z/Q` and `L` an invertible module ample on `X/Q` (Stacks 0D31), and `P` a numerical polynomial.
Then for `ℳ = pr₁^*N ⊗ pr₂^*L` on `Z ×_Q X` (`AlgebraicGeometry.Space.graphAmbientTensor`),
`Mor^{P, ℳ}_Q(Z, X)` (`AlgebraicGeometry.Space.relativeHomHilbertPolynomial`) is an algebraic
space and its morphism to `Q` is separated and of finite presentation. -/
@[stacks 0DPR]
theorem _root_.Stacks.AlgebraicGeometry.Space.isSeparated_and_isFinitePresentation_relativeHomHilbertPolynomial
    {Z X Q : (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase ℤS)ᵒᵖ ⥤ Type u} {z : Z ⟶ Q} {x : X ⟶ Q}
    (hZ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase ℤS Z) (hX : Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase ℤS X)
    (hQ : Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase ℤS Q)
    (hsep : Stacks.AlgebraicGeometry.Space.IsSeparated B Stacks.AlgebraicGeometry.integerBase ℤS x) (hxfp : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase ℤS x)
    (hfp : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase ℤS z) (hflat : Stacks.AlgebraicGeometry.Space.IsFlat B Stacks.AlgebraicGeometry.integerBase ℤS z)
    (hproper : Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase ℤS z)
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase ℤS Z hZ)
    [hNi : Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structurePresheaf B Stacks.AlgebraicGeometry.integerBase ℤS Z)
      ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase ℤS Z hZ).O)).property N]
    (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase ℤS X hX)
    [hLi : Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structurePresheaf B Stacks.AlgebraicGeometry.integerBase ℤS X)
      ((Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase ℤS X hX).O)).property L]
    (hN : Stacks.AlgebraicGeometry.Space.IsRelativelyAmple B Stacks.AlgebraicGeometry.integerBase ℤS
      (ObjectProperty.homMk z : (⟨Z, hZ⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase ℤS) ⟶ ⟨Q, hQ⟩) N)
    (hL : Stacks.AlgebraicGeometry.Space.IsRelativelyAmple B Stacks.AlgebraicGeometry.integerBase ℤS
      (ObjectProperty.homMk x : (⟨X, hX⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase ℤS) ⟶ ⟨Q, hQ⟩) L)
    {P : ℤ → ℤ} {p : Polynomial ℚ} (hP : ∀ m : ℤ, p.eval (m : ℚ) = (P m : ℚ)) :
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B Stacks.AlgebraicGeometry.integerBase ℤS (Stacks.AlgebraicGeometry.Space.relativeHomHilbertPolynomial hZ hX hQ hsep hxfp hfp hflat
        hproper (Stacks.AlgebraicGeometry.Space.graphAmbientTensor z x hZ hX hQ N L) P).toFunctor ∧
      Stacks.AlgebraicGeometry.Space.IsSeparated B Stacks.AlgebraicGeometry.integerBase ℤS ((Stacks.AlgebraicGeometry.Space.relativeHomHilbertPolynomial hZ hX hQ hsep hxfp hfp hflat
        hproper (Stacks.AlgebraicGeometry.Space.graphAmbientTensor z x hZ hX hQ N L) P).ι ≫
          Stacks.AlgebraicGeometry.Space.relativeHomProjection B Stacks.AlgebraicGeometry.integerBase ℤS Z X Q z x hZ hX hQ) ∧
      Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase ℤS ((Stacks.AlgebraicGeometry.Space.relativeHomHilbertPolynomial hZ hX hQ hsep hxfp hfp
        hflat hproper (Stacks.AlgebraicGeometry.Space.graphAmbientTensor z x hZ hX hQ N L) P).ι ≫
          Stacks.AlgebraicGeometry.Space.relativeHomProjection B Stacks.AlgebraicGeometry.integerBase ℤS Z X Q z x hZ hX hQ) := by
  have hMa := Stacks.AlgebraicGeometry.Space.isRelativelyAmple_graphAmbientTensor N L hN hL
  set M := Stacks.AlgebraicGeometry.Space.graphAmbientTensor z x hZ hX hQ N L
  have hzr : yoneda.relativelyRepresentable z := hN.1
  have hxr : yoneda.relativelyRepresentable x := hL.1
  have hsepF := Stacks.AlgebraicGeometry.Space.isSeparated_relativeHomHilbertPolynomial_comp hZ hX hQ hsep hxfp hfp hflat hproper
    M P
  have hlfpF := Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_relativeHomHilbertPolynomial_comp hZ hX hQ hsep hxfp
    hfp hflat hproper M P
  obtain ⟨halg, hqc⟩ := Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_isQuasiCompact_of_isAffine B Stacks.AlgebraicGeometry.integerBase ℤS
    (Stacks.AlgebraicGeometry.Space.isSheaf_relativeHomHilbertPolynomial hZ hX hQ hsep hxfp hfp hflat hproper M P) hQ _
    (fun W ξ hW => by
      have : IsAffine ((𝒯).obj W) := hW
      let hW' := Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase ℤS W
      let z' := pullback.fst ξ z
      let x' := pullback.fst ξ x
      have hZ' := Stacks.AlgebraicGeometry.isAlgebraicSpace_pullback B Stacks.AlgebraicGeometry.integerBase ℤS ξ z hW' hZ hQ
      have hX' := Stacks.AlgebraicGeometry.isAlgebraicSpace_pullback B Stacks.AlgebraicGeometry.integerBase ℤS ξ x hW' hX hQ
      have hsep' : Stacks.AlgebraicGeometry.Space.IsSeparated B Stacks.AlgebraicGeometry.integerBase ℤS x' :=
        Stacks.AlgebraicGeometry.Space.isSeparated_pullbackFst B Stacks.AlgebraicGeometry.integerBase ℤS ξ hsep
      have hxfp' : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase ℤS x' :=
        (Stacks.AlgebraicGeometry.Space.isFinitePresentation_isStableUnderBaseChange B Stacks.AlgebraicGeometry.integerBase ℤS).of_isPullback
          (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B Stacks.AlgebraicGeometry.integerBase ℤS
            (ObjectProperty.homMk ξ : (⟨_, hW'⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase ℤS) ⟶ ⟨Q, hQ⟩)
            (ObjectProperty.homMk x : (⟨X, hX⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase ℤS) ⟶ ⟨Q, hQ⟩)).flip
          hxfp
      have hfp' : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase ℤS z' :=
        (Stacks.AlgebraicGeometry.Space.isFinitePresentation_isStableUnderBaseChange B Stacks.AlgebraicGeometry.integerBase ℤS).of_isPullback
          (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B Stacks.AlgebraicGeometry.integerBase ℤS
            (ObjectProperty.homMk ξ : (⟨_, hW'⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase ℤS) ⟶ ⟨Q, hQ⟩)
            (ObjectProperty.homMk z : (⟨Z, hZ⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase ℤS) ⟶ ⟨Q, hQ⟩)).flip
          hfp
      have hflat' : Stacks.AlgebraicGeometry.Space.IsFlat B Stacks.AlgebraicGeometry.integerBase ℤS z' :=
        (Stacks.AlgebraicGeometry.Space.isFlat_isStableUnderBaseChange B Stacks.AlgebraicGeometry.integerBase ℤS).of_isPullback
          (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct B Stacks.AlgebraicGeometry.integerBase ℤS
            (ObjectProperty.homMk ξ : (⟨_, hW'⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase ℤS) ⟶ ⟨Q, hQ⟩)
            (ObjectProperty.homMk z : (⟨Z, hZ⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase ℤS) ⟶ ⟨Q, hQ⟩)).flip
          hflat
      have hproper' : Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase ℤS z' :=
        Stacks.AlgebraicGeometry.Space.isProper_pullback_fst B Stacks.AlgebraicGeometry.integerBase ℤS hZ hQ hW' z ξ hproper
      have hzr' : yoneda.relativelyRepresentable z' := MorphismProperty.pullback_fst ξ z hzr
      have hxr' : yoneda.relativelyRepresentable x' := MorphismProperty.pullback_fst ξ x hxr
      have hMa' := Stacks.AlgebraicGeometry.Space.isRelativelyAmple_baseChange
        (Stacks.AlgebraicGeometry.Space.isPullback_graphAmbientBaseChangeHom hZ hX hQ ξ hZ' hX' hW') M hMa
      have := Stacks.AlgebraicGeometry.Space.stacksIsInvertible_modulePullback_obj B Stacks.AlgebraicGeometry.integerBase ℤS
        (Stacks.AlgebraicGeometry.Space.graphAmbientBaseChangeHom hZ hX hQ ξ hZ' hX' hW') M
      obtain ⟨t, ht⟩ := Stacks.AlgebraicGeometry.Space.exists_isPullback_relativeHomHilbertPolynomial_baseChange hZ hX hQ hsep
        hxfp hfp hflat hproper ξ hZ' hX' hW' hsep' hxfp' hfp' hflat' hproper' M P
      obtain ⟨Y, s, q, hs, hq⟩ := Stacks.AlgebraicGeometry.Space.exists_isPullback_relativeHomHilbertPolynomial_of_isAffine W
        hZ' hX' hW' hsep' hxfp' hfp' hflat' hproper' hzr' hxr'
        ((Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase ℤS (Stacks.AlgebraicGeometry.Space.graphAmbientBaseChangeHom hZ hX hQ ξ hZ' hX' hW')).obj M)
        hMa' hP
      refine ⟨Y, s ≫ t, q, ?_, hq⟩
      have h := hs.paste_horiz ht
      rwa [Category.id_comp] at h)
  exact ⟨halg, hsepF, hlfpF, hqc, Stacks.AlgebraicGeometry.Space.isQuasiSeparated_of_isSeparated B Stacks.AlgebraicGeometry.integerBase ℤS hsepF⟩

end AlgebraicGeometry.Space

end
