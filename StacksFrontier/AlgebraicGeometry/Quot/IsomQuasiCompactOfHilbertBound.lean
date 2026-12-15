/-
Copyright (c) 2026 Stacks Project Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.ProjectiveMorFunctorsAlgebraic
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.ProjectiveSpaceHilbertModels
public import StacksFrontier.AlgebraicGeometry.Quot.HilbertPresheafCanonicalModel
public import StacksFrontier.AlgebraicGeometry.Quot.IsomorphismLocusInRelativeMorphisms
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.WeaklyAssociatedPushforward
public import StacksFrontier.AlgebraicGeometry.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated
public import StacksFrontier.AlgebraicGeometry.Spaces.PointsBaseChange

/-!
# `Isom_U(Z, X)` is quasi-compact once its graphs have finitely many Hilbert polynomials

Let `U` be a Noetherian affine object of the big fppf site over `Spec ℤ`, let `z : Z ⟶ U` be
flat, proper and of finite presentation and `x : X ⟶ U` separated and proper, and let
`π : Z ×_U X ⟶ ℙⁿ_U` be a closed immersion over `U`. Sending a relative morphism to its graph and
the graph to its image in `ℙⁿ_U` is an immersion `Mor_U(Z, X) ⟶ Hilb_{ℙⁿ_U/U}` (Stacks 0D1B and
0DPF, `AlgebraicGeometry.Space.morToHilbertModel_isOpenImmersion` and
`AlgebraicGeometry.Space.isClosedImmersion_hilbertModelMapOfClosed`), read in the model of the
Hilbert functor of `ℙⁿ_U` built from the Hilbert schemes `Hilb^P_{ℙⁿ_ℤ/ℤ}`
(`AlgebraicGeometry.C1590Private.projectiveSpaceHilbertModel`), which is the disjoint union of
its open subfunctors `Hilb^P`, each represented by `U ×_ℤ Hilb^P_{ℙⁿ_ℤ/ℤ}`, a Noetherian scheme
proper over `U`.

If the graph of every field-valued point of `Isom_U(Z, X) ⊆ Mor_U(Z, X)` lies in `Hilb^P` for `P`
in one finite set, then `Isom_U(Z, X)` is covered by the finitely many base changes of the
immersion to the `Hilb^P`, schemes immersed in Noetherian schemes, hence quasi-compact; so
`Isom_U(Z, X)` is a quasi-compact algebraic space (Stacks 040W) and its morphism to the affine `U`
is quasi-compact (Stacks 073B). This is the last paragraph of the proof of Stacks 0DSQ, the
boundedness of the Hilbert polynomials being supplied by Riemann–Roch.

## Main definitions

* `AlgebraicGeometry.Space.graphHilbertModelMap`: the immersion
  `Mor_U(Z, X) ⟶ Hilb_{ℙⁿ_U/U}`.

## Main results

* `AlgebraicGeometry.Space.isImmersion_graphHilbertModelMap`.
* `AlgebraicGeometry.Space.isQuasiCompact_isomSubfunctor_of_hilbertBound`.

## References

* [Stacks Project, Tag 0DSQ](https://stacks.math.columbia.edu/tag/0DSQ)
* [Stacks Project, Tag 0D1B](https://stacks.math.columbia.edu/tag/0D1B)
* [Stacks Project, Tag 0DPF](https://stacks.math.columbia.edu/tag/0DPF)
* [Stacks Project, Tag 0DPR](https://stacks.math.columbia.edu/tag/0DPR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}}

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

/-- The objects of the site over `Spec ℤ` have binary products, from the terminal object and
pullbacks. -/
local instance _root_.Stacks.AlgebraicGeometry.Space.instHasBinaryProductsBigFppfOverIntegerBase : HasBinaryProducts (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) :=
  hasBinaryProducts_of_hasTerminal_and_pullbacks _

section

variable {U Z₁ Z₂ : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase} (q₁ : Z₁ ⟶ U) (q₂ : Z₂ ⟶ U)
  (n : ℕ)
  (π : Stacks.AlgebraicGeometry.Space.graphAmbient B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.map q₁) (yoneda.map q₂)
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₁)
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₂)
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase U) ⟶
      Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSite B n U))
  (hπ : π ≫ Stacks.AlgebraicGeometry.schemeSpaceMap (Stacks.AlgebraicGeometry.ProjectiveQuot.projectiveSiteStructure B n U) =
    Stacks.AlgebraicGeometry.Space.graphAmbientMap B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.map q₁) (yoneda.map q₂)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₁)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₂)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase U))
  (hclosed : Stacks.AlgebraicGeometry.Space.IsClosedImmersion B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase π.hom)
  (hsep : Stacks.AlgebraicGeometry.Space.IsSeparated B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.map q₂))
  (hfp : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.map q₁))
  (hflat : Stacks.AlgebraicGeometry.Space.IsFlat B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.map q₁))
  (hproper : Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.map q₁))

/-- **The graph of a relative morphism, read in the Hilbert functor of `ℙⁿ_U`.** The graph
transformation `Mor_U(Z, X) ⟶ Hilb_{Z ×_U X/U}` of Stacks 0D1A followed by the morphism of
Hilbert functors induced by the closed immersion `π : Z ×_U X ⟶ ℙⁿ_U` (Stacks 0DPF), landing in
the model `AlgebraicGeometry.C1590Private.projectiveSpaceHilbertModel` of `Hilb_{ℙⁿ_U/U}`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.graphHilbertModelMap :
    Stacks.AlgebraicGeometry.Space.relativeHom B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.obj Z₁) (yoneda.obj Z₂) (yoneda.obj U)
        (yoneda.map q₁) (yoneda.map q₂)
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₁)
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₂)
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase U) ⟶
      (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceHilbertModel n U).presheaf :=
  Stacks.AlgebraicGeometry.Space.morToHilbertModel (yoneda.map q₁) (yoneda.map q₂)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₁)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₂)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase U)
      (Stacks.AlgebraicGeometry.Space.HilbertPresheafModel.canonical _) hsep hfp hflat hproper ≫
    Stacks.AlgebraicGeometry.Space.hilbertModelMapOfClosed hπ hclosed (Stacks.AlgebraicGeometry.Space.HilbertPresheafModel.canonical _)
      (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceHilbertModel n U)

include hπ hclosed in
/-- **The graph map `Mor_U(Z, X) ⟶ Hilb_{ℙⁿ_U/U}` is an immersion**: an open immersion
(Stacks 0D1B) followed by a closed immersion (Stacks 0DPF). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isImmersion_graphHilbertModelMap :
    Stacks.AlgebraicGeometry.Space.IsImmersion B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.Space.graphHilbertModelMap q₁ q₂ n π hπ hclosed hsep hfp hflat hproper) :=
  Stacks.AlgebraicGeometry.Space.isImmersion_comp B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ _
    (Stacks.AlgebraicGeometry.Space.isImmersion_of_isOpenImmersion B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.Space.morToHilbertModel_isOpenImmersion _ _ _ _ _ _ hsep hfp hflat hproper))
    (Stacks.AlgebraicGeometry.Space.isImmersion_of_isClosedImmersion B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.Space.isClosedImmersion_hilbertModelMapOfClosed hπ hclosed
        (Stacks.AlgebraicGeometry.Space.isFinitePresentation_yoneda_map B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _
          (Stacks.AlgebraicGeometry.ProjectiveQuot.finitePresentation_projectiveSpaceOver n _)) _ _))

/-- The object `U ×_ℤ Hilb^P_{ℙⁿ_ℤ/ℤ}` representing `Hilb^P_{ℙⁿ_U/U}` is Noetherian when `U` is. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isNoetherian_hilbertQuotSite_prod
    (hUn : _root_.AlgebraicGeometry.IsNoetherian ((𝒯).obj U)) (P : Polynomial ℚ) :
    _root_.AlgebraicGeometry.IsNoetherian ((𝒯).obj (U ⨯ Stacks.AlgebraicGeometry.C1590Private.hilbertQuotSite B n P)) := by
  set H := Stacks.AlgebraicGeometry.C1590Private.hilbertQuotSite B n P
  let f := terminal.from U
  let g := terminal.from H
  have _ : PreservesLimitsOfShape WalkingCospan (𝒯) := by
    dsimp only [Stacks.AlgebraicGeometry.BigFppfOver.toScheme]
    infer_instance
  have hsq : IsPullback ((𝒯).map (pullback.fst f g)) ((𝒯).map (pullback.snd f g))
      ((𝒯).map f) ((𝒯).map g) := (IsPullback.of_hasPullback f g).map (𝒯)
  have hg : _root_.AlgebraicGeometry.IsProper ((𝒯).map g) := by
    have h₁ := Stacks.AlgebraicGeometry.C1590Private.isProper_hilbertQuotScheme.{u} n P
    let e : ⊤_ (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase) ≅
        Over.mk (𝟙 (B.obj B.contains_integerBase)) := terminalIsoIsTerminal Over.mkIdTerminal
    have heq : (𝒯).map g ≫ (𝒯).map e.hom =
        terminal.from (Stacks.AlgebraicGeometry.C1590Private.hilbertQuotScheme.{u} n P) ≫ specULiftZIsTerminal.from _ :=
      specULiftZIsTerminal.hom_ext _ _
    have : IsIso (specULiftZIsTerminal.from (⊤_ Scheme.{u})) :=
      ⟨⟨terminal.from _, terminal.hom_ext _ _, specULiftZIsTerminal.hom_ext _ _⟩⟩
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @_root_.AlgebraicGeometry.IsProper)
      _ ((𝒯).map e.hom), heq]
    exact (MorphismProperty.cancel_right_of_respectsIso
      (P := @_root_.AlgebraicGeometry.IsProper) _ _).mpr h₁
  have hfst : _root_.AlgebraicGeometry.IsProper ((𝒯).map (pullback.fst f g)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @_root_.AlgebraicGeometry.IsProper) hsq.flip hg
  let φ := (𝒯).map (prodIsoPullback U H).hom ≫ (𝒯).map (pullback.fst f g)
  have hφ : _root_.AlgebraicGeometry.IsProper φ := inferInstance
  have hcomp : CompactSpace ((𝒯).obj (U ⨯ H)) := QuasiCompact.compactSpace_of_compactSpace φ
  have hln : _root_.AlgebraicGeometry.IsLocallyNoetherian ((𝒯).obj (U ⨯ H)) :=
    LocallyOfFiniteType.isLocallyNoetherian φ
  exact {}

/-- The open subfunctor `Hilb^P` of the model of `Hilb_{ℙⁿ_U/U}` is represented by
`U ×_ℤ Hilb^P_{ℙⁿ_ℤ/ℤ}`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.hilbertModelSubfunctorReprIso (P : Polynomial ℚ) :
    yoneda.obj (U ⨯ Stacks.AlgebraicGeometry.C1590Private.hilbertQuotSite B n P) ≅
      (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P).toFunctor :=
  (((Functor.FullyFaithful.ofFullyFaithful uliftFunctor.{u + 1, u}).whiskeringRight
    (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)ᵒᵖ).preimageIso
      (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctorIso n U P ≪≫
        Stacks.AlgebraicGeometry.C1590Private.hilbertSubfunctorReprIso P)).symm

include hπ hclosed in
/-- **`Isom_U(Z, X)` is quasi-compact over a Noetherian affine `U` once the graphs of its
field-valued points have Hilbert polynomials in a finite set.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isQuasiCompact_isomSubfunctor_of_hilbertBound
    (hU : _root_.AlgebraicGeometry.IsAffine ((𝒯).obj U))
    (hUn : _root_.AlgebraicGeometry.IsNoetherian ((𝒯).obj U))
    (hxproper : Stacks.AlgebraicGeometry.Space.IsProper B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.map q₂))
    (S : Finset (Polynomial ℚ))
    (hS : ∀ p : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.Space.isomSubfunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.obj Z₁) (yoneda.obj Z₂)
          (yoneda.obj U) (yoneda.map q₁) (yoneda.map q₂)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₁)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₂)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase U)).toFunctor,
      ∃ P ∈ S, ((Stacks.AlgebraicGeometry.Space.isomSubfunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.obj Z₁)
          (yoneda.obj Z₂) (yoneda.obj U) (yoneda.map q₁) (yoneda.map q₂)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₁)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₂)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase U)).ι ≫
            Stacks.AlgebraicGeometry.Space.graphHilbertModelMap q₁ q₂ n π hπ hclosed hsep hfp hflat hproper).app _ p.value ∈
        (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P).obj _) :
    Stacks.AlgebraicGeometry.Space.IsQuasiCompact B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      ((Stacks.AlgebraicGeometry.Space.isomSubfunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.obj Z₁) (yoneda.obj Z₂)
          (yoneda.obj U) (yoneda.map q₁) (yoneda.map q₂)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₁)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₂)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase U)).ι ≫
        Stacks.AlgebraicGeometry.Space.relativeHomProjection B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.obj Z₁) (yoneda.obj Z₂)
          (yoneda.obj U) (yoneda.map q₁) (yoneda.map q₂)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₁)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₂)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase U)) := by
  classical
  set I := Stacks.AlgebraicGeometry.Space.isomSubfunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (yoneda.obj Z₁) (yoneda.obj Z₂)
    (yoneda.obj U) (yoneda.map q₁) (yoneda.map q₂)
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₁)
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z₂)
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase U)
  set r := Stacks.AlgebraicGeometry.Space.graphHilbertModelMap q₁ q₂ n π hπ hclosed hsep hfp hflat hproper
  have hr := Stacks.AlgebraicGeometry.Space.isImmersion_graphHilbertModelMap q₁ q₂ n π hπ hclosed hsep hfp hflat hproper
  have hMor := Stacks.AlgebraicGeometry.isAlgebraicSpace_of_relativelyRepresentable B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    r hr.1 (Stacks.AlgebraicGeometry.C1590Private.isAlgebraicSpace_projectiveSpaceHilbertModel n U)
  have hIopen := Stacks.AlgebraicGeometry.Space.isOpenSubspace_isomSubfunctor B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ _ _ _ _
    _ _ _ hfp hflat hproper hxproper hMor
  set ρ := I.ι ≫ r
  have hρ : Stacks.AlgebraicGeometry.Space.IsImmersion B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase ρ :=
    Stacks.AlgebraicGeometry.Space.isImmersion_comp B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ _
      (Stacks.AlgebraicGeometry.Space.isImmersion_of_isOpenImmersion B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase hIopen.2) hr
  -- the charts: base changes of `ρ` to the representing objects of the `Hilb^P`, `P ∈ S`
  let V : S → Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase := fun P =>
    U ⨯ Stacks.AlgebraicGeometry.C1590Private.hilbertQuotSite B n P.val
  let eV : ∀ P : S, yoneda.obj (V P) ≅ (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P.val).toFunctor :=
    fun P => Stacks.AlgebraicGeometry.Space.hilbertModelSubfunctorReprIso n P.val
  let a : ∀ P : S, yoneda.obj (V P) ⟶ (Stacks.AlgebraicGeometry.C1590Private.projectiveSpaceHilbertModel n U).presheaf :=
    fun P => (eV P).hom ≫ (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P.val).ι
  let W : S → Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase := fun P => hρ.1.pullback (a P)
  let fW : ∀ P : S, yoneda.obj (W P) ⟶ I.toFunctor := fun P => hρ.1.fst (a P)
  have hWqc : ∀ P : S, Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (yoneda.obj (W P)) := fun P => by
    have := Stacks.AlgebraicGeometry.Space.isNoetherian_hilbertQuotSite_prod n hUn P.val
    have himm : AlgebraicGeometry.IsImmersion ((𝒯).map (hρ.1.snd (a P))) :=
      hρ.2 (a P) _ _ (hρ.1.isPullback (a P))
    exact Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_yoneda_of_compactSpace B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (W P)
      (isCompact_univ_iff.mp <| ((𝒯).map (hρ.1.snd (a P))).isEmbedding.isCompact_iff.mpr
        (TopologicalSpace.NoetherianSpace.isCompact _))
  have hsurj : Stacks.AlgebraicGeometry.Space.IsJointlySurjective B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (fun P : S => yoneda.obj (W P)) fW := by
    rw [Stacks.AlgebraicGeometry.Space.isJointlySurjective_iff]
    intro y
    obtain ⟨p, rfl⟩ := Quot.exists_rep y
    obtain ⟨P, hP, hmem⟩ := hS p
    lift P to S using hP
    -- `p` read as a point of the subfunctor `Hilb^P`, carried to `V P` by `eV P`; working with
    -- points and `pointsMap` keeps every comparison syntactic
    have ha : (eV P).inv ≫ a P = (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P).ι :=
      Iso.inv_hom_id_assoc _ _
    obtain ⟨w, hw, -⟩ := Stacks.AlgebraicGeometry.Space.exists_points_of_isPullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (hρ.1.isPullback (a P)) (p.class B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _)
      (Stacks.AlgebraicGeometry.Space.pointsMap B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ (eV P).inv
        (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.«class» B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
          (Stacks.AlgebraicGeometry.C1590Private.hilbertModelSubfunctor n U P).toFunctor
          ⟨p.carrier, p.contained, p.toBase, ⟨_, hmem⟩⟩))
      (by
        rw [← Stacks.AlgebraicGeometry.Space.pointsMap_comp_apply, Stacks.AlgebraicGeometry.Space.pointsMap_class, Stacks.AlgebraicGeometry.Space.pointsMap_class, ha]
        congr 1)
    exact ⟨P, w, hw⟩
  have hIqc := Stacks.AlgebraicGeometry.Space.isQuasiCompactSpace_of_finite_jointly_surjective B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase (fun P => Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (W P)) hIopen.1 fW hsurj hWqc
  exact Stacks.AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    B.contains_terminal (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase U)
    (Stacks.AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_obj B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      B.contains_terminal U inferInstance) hIqc _

end

end AlgebraicGeometry.Space

end
