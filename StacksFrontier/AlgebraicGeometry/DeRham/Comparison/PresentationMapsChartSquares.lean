module

public import StacksFrontier.AlgebraicGeometry.DeRham.Comparison.Existence
public import StacksFrontier.AlgebraicGeometry.DeRham.Comparison.PresentationMapsCharts
public import StacksFrontier.AlgebraicGeometry.Pushout.SquareSections

/-!
# The maps of Remark 0FL9 on charts over charts of a base change square

Let `b ≫ f = f' ≫ a` be a commutative square of locally quasi-finite syntomic morphisms inducing
an open immersion `Y' ⟶ X' ×_X Y`. Around every point of `Y'` over a presented chart `(U, V)`
of `f` there is a presented chart `(U', V')` of `f'` lying over `(U, V)` on which `Γ(Y', V')` is
a localization of the pushout `Γ(X', U') ⊗_{Γ(X, U)} Γ(Y, V)`; on it the maps of Remark 0FL9
with values in `det(NL)` are compatible with the base change map `detNLSquareMap` of
determinants (Stacks, proof of Lemma 0H9H).

## Main results

* `AlgebraicGeometry.Scheme.Hom.chartOver_of_isPushout_isLocalizationAway`: the ring-level
  input, on a chart which is a localization of a pushout.
* `AlgebraicGeometry.Scheme.Hom.exists_chartOver_presentationDetNLMap`.

## References

* [Stacks Project, Tag 0H9H](https://stacks.math.columbia.edu/tag/0H9H)
* [Stacks Project, Tag 0H9F](https://stacks.math.columbia.edu/tag/0H9F)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open scoped _root_.TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Hom
open scoped _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Hom

variable {X Y X' Y' : AlgebraicGeometry.Scheme.{u}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {a : X' ⟶ X} {b : Y' ⟶ Y}
  (w : b ≫ f = f' ≫ a)

variable (hf : Syntomic f) (hf' : Syntomic f') [AlgebraicGeometry.LocallyQuasiFinite f']

/-- Sections of a composite `j ≫ p = q` on opens `U`, `Z`, `V` factor through the sections of
`p` and `j`. -/
private theorem appLE_apply_appLE_of_comp_eq {A B C : AlgebraicGeometry.Scheme.{u}} {j : A ⟶ B} {p : B ⟶ C}
    {q : A ⟶ C} (h : j ≫ p = q) {U : C.Opens} {Z : B.Opens} {V : A.Opens} (hZ : Z ≤ p ⁻¹ᵁ U)
    (hjZ : V ≤ j ⁻¹ᵁ Z) (e : V ≤ q ⁻¹ᵁ U) (x : Γ(C, U)) :
    q.appLE U V e x = j.appLE Z V hjZ (p.appLE U Z hZ x) := by
  subst h
  rw [← CommRingCat.comp_apply, AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE]

/-- The ring-level input of `exists_chartOver_presentationDetNLMap`: a chart `(U', V')` of `f'`
whose ring is a localization `Γ(Z)[1/g]` of the pushout `Γ(Z) = Γ(X', U') ⊗_{Γ(X, U)} Γ(Y, V)`
lies over `(U, V)` in a good square, is presented when `(U, V)` is, and carries the
compatibility of the maps of Remark 0FL9 with `detNLSquareMap`. -/
theorem chartOver_of_isPushout_isLocalizationAway [AlgebraicGeometry.IsOpenImmersion (pullback.lift b f' w)]
    (c : (chartIndex f).ι) (hc : (ChartPresented f c)) (U' : X'.affineOpens)
    (hU : U'.val ≤ a ⁻¹ᵁ c.val.1.val) (Z : (Limits.pullback f a).Opens) (hZV : Z ≤
        pullback.fst f a ⁻¹ᵁ c.val.2.val)
    (hZU : Z ≤ pullback.snd f a ⁻¹ᵁ U'.val)
    (hpush : CategoryTheory.IsPushout (f.appLE c.val.1.val c.val.2.val c.property)
        (a.appLE c.val.1.val U'.val hU)
      ((pullback.fst f a).appLE c.val.2.val Z hZV) ((pullback.snd f a).appLE U'.val Z hZU))
    (g : Γ(Limits.pullback f a, Z)) (V' : Y'.affineOpens) (hjZ : V'.val ≤ pullback.lift b f' w ⁻¹ᵁ Z)
    (e' : V'.val ≤ f' ⁻¹ᵁ U'.val) (hV : V'.val ≤ b ⁻¹ᵁ c.val.2.val)
    (hloc : letI := ((pullback.lift b f' w).appLE Z V'.val hjZ).hom.toAlgebra
      IsLocalization.Away g Γ(Y', V'.val)) :
    ∃ hsq : (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.IsGoodChartSquare f) w c.property e' hU hV, (ChartPresented f' ⟨(U', V'), e'⟩) ∧
      letI := (chartAlgebra f c.property)
      letI := (chartAlgebra f' e')
      letI := (chartAlgebra a hU)
      letI := (chartAlgebra b hV)
      letI := squareAlgebra f' a hU e'
      haveI := isScalarTower_squareAlgebra_left hU e'
      haveI := (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_squareAlgebra_right f) w c.property hU hV e'
      haveI := (syntomic_chartAlgebra f hf c.val.1 c.val.2 c.property)
      haveI := (syntomic_chartAlgebra f' hf' U' V' e')
      ∀ {n n' : ℕ} (P : Algebra.Presentation Γ(X, c.val.1.val) Γ(Y, c.val.2.val) (Fin n) (Fin n))
        [(Algebra.Presentation.IsRelativeGlobalCompleteIntersection P)]
        (P' : Algebra.Presentation Γ(X', U'.val) Γ(Y', V'.val) (Fin n') (Fin n'))
        [(Algebra.Presentation.IsRelativeGlobalCompleteIntersection P')] (p : ℕ)
        (η : ⋀[Γ(Y, c.val.2.val)]^p Ω[Γ(Y, c.val.2.val)⁄ℤ]),
        Stacks.DeRham.presentationDetNLMap P' p (ExteriorAlgebra.powMapₛₗ p
            (algebraMap Γ(Y, c.val.2.val) Γ(Y', V'.val)) (Stacks.DeRham.kaehlerMapₛₗ _ _) η) =
          TensorProduct.map (ExteriorAlgebra.powMapₛₗ p
              (algebraMap Γ(Y, c.val.2.val) Γ(Y', V'.val))
              (Stacks.DeRham.formsBaseChangeMapₛₗ Γ(X, c.val.1.val) Γ(Y, c.val.2.val) Γ(X', U'.val)
                Γ(Y', V'.val)))
            (detNLSquareMap w hf hf' c ⟨(U', V'), e'⟩ hU hV hsq)
            (Stacks.DeRham.presentationDetNLMap P p η) := by
  let := (chartAlgebra f c.property)
  let := (chartAlgebra f' e')
  let := (chartAlgebra a hU)
  let := (chartAlgebra b hV)
  let := squareAlgebra f' a hU e'
  have := isScalarTower_squareAlgebra_left hU e'
  have := (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_squareAlgebra_right f) w c.property hU hV e'
  have := (syntomic_chartAlgebra f hf c.val.1 c.val.2 c.property)
  have := (syntomic_chartAlgebra f' hf' U' V' e')
  have := (quasiFinite_chartAlgebra f' inferInstance U' V' e')
  let : Algebra Γ(X', U'.val) Γ(Limits.pullback f a, Z) :=
    ((pullback.snd f a).appLE U'.val Z hZU).hom.toAlgebra
  let : Algebra Γ(Y, c.val.2.val) Γ(Limits.pullback f a, Z) :=
    ((pullback.fst f a).appLE c.val.2.val Z hZV).hom.toAlgebra
  let : Algebra Γ(X, c.val.1.val) Γ(Limits.pullback f a, Z) :=
    (f.appLE c.val.1.val c.val.2.val c.property ≫
        (pullback.fst f a).appLE c.val.2.val Z hZV).hom.toAlgebra
  have : IsScalarTower Γ(X, c.val.1.val) Γ(Y, c.val.2.val) Γ(Limits.pullback f a, Z) :=
    .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Γ(X, c.val.1.val) Γ(X', U'.val) Γ(Limits.pullback f a, Z) :=
    .of_algebraMap_eq fun x => (congrArg (fun φ : Γ(X, c.val.1.val) ⟶ Γ(Limits.pullback f a, Z) => φ x)
      hpush.w).trans (CommRingCat.comp_apply _ _ x)
  have : Algebra.IsPushout Γ(X, c.val.1.val) Γ(Y, c.val.2.val) Γ(X', U'.val) Γ(Limits.pullback f a, Z) :=
    CommRingCat.isPushout_iff_isPushout.mp hpush
  let : Algebra Γ(Limits.pullback f a, Z) Γ(Y', V'.val) :=
    ((pullback.lift b f' w).appLE Z V'.val hjZ).hom.toAlgebra
  have : IsScalarTower Γ(X', U'.val) Γ(Limits.pullback f a, Z) Γ(Y', V'.val) :=
    .of_algebraMap_eq fun x =>
      appLE_apply_appLE_of_comp_eq (pullback.lift_snd b f' w) _ _ _ x
  have : IsScalarTower Γ(Y, c.val.2.val) Γ(Limits.pullback f a, Z) Γ(Y', V'.val) :=
    .of_algebraMap_eq fun x =>
      appLE_apply_appLE_of_comp_eq (pullback.lift_fst b f' w) _ _ _ x
  have := hloc
  obtain ⟨n, P₀, hP₀⟩ := hc
  have hsq : (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.IsGoodChartSquare f) w c.property e' hU hV :=
    Stacks.DeRham.isGoodSquare_of_isPushout_of_isLocalizationAway
      (C := Γ(Limits.pullback f a, Z)) g P₀
  refine ⟨hsq, ⟨1 + n, Stacks.DeRham.localizationPresentation Γ(Y', V'.val) g
    (Stacks.DeRham.pushoutPresentation Γ(X', U'.val) Γ(Limits.pullback f a, Z) P₀), inferInstance⟩, ?_⟩
  intro n₁ n₂ P _ P' _ p η
  exact Stacks.DeRham.presentationDetNLMap_naturality_of_isPushout_of_isLocalizationAway
    (C := Γ(Limits.pullback f a, Z)) g P hsq P' p η

/-- **Charts over a presented chart along a base change square, and the maps of Remark 0FL9 on
them.** Let `b ≫ f = f' ≫ a` be a commutative square of syntomic morphisms, `f'` locally
quasi-finite, inducing an open immersion of `Y'` into `X' ×_X Y`. For every presented chart
`(U, V)` of `f`, every point `y'` of `Y'` over `V` and every open neighbourhood `W` of `y'` there
is a presented chart `(U', V')` of `f'` lying over `(U, V)` (a good square of charts) with
`y' ∈ V' ⊆ W` on which the maps of Remark 0FL9 with values in `det(NL)`, for any presentations,
commute with the maps on forms and the base change map `detNLSquareMap` of determinants. -/
theorem exists_chartOver_presentationDetNLMap [AlgebraicGeometry.IsOpenImmersion (pullback.lift b f' w)]
    (c : (chartIndex f).ι) (hc : (ChartPresented f c)) {y' : Y'} (hy : y' ∈ b ⁻¹ᵁ c.val.2.val)
    {W : Y'.Opens} (hyW : y' ∈ W) :
    ∃ (c' : (chartIndex f').ι) (hU : c'.val.1.val ≤ a ⁻¹ᵁ c.val.1.val) (hV : c'.val.2.val ≤
        b ⁻¹ᵁ c.val.2.val)
      (hsq : (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.IsGoodChartSquare f) w c.property c'.property hU hV),
      y' ∈ c'.val.2.val ∧ c'.val.2.val ≤ W ∧ (ChartPresented f' c') ∧
      letI := (chartAlgebra f c.property)
      letI := (chartAlgebra f' c'.property)
      letI := (chartAlgebra a hU)
      letI := (chartAlgebra b hV)
      letI := squareAlgebra f' a hU c'.property
      haveI := isScalarTower_squareAlgebra_left hU c'.property
      haveI := (_root_.Stacks.AlgebraicGeometry.Scheme.Hom.isScalarTower_squareAlgebra_right f) w c.property hU hV c'.property
      haveI := (syntomic_chartAlgebra f hf c.val.1 c.val.2 c.property)
      haveI := (syntomic_chartAlgebra f' hf' c'.val.1 c'.val.2 c'.property)
      ∀ {n n' : ℕ} (P : Algebra.Presentation Γ(X, c.val.1.val) Γ(Y, c.val.2.val) (Fin n) (Fin n))
        [(Algebra.Presentation.IsRelativeGlobalCompleteIntersection P)]
        (P' : Algebra.Presentation Γ(X', c'.val.1.val) Γ(Y', c'.val.2.val) (Fin n') (Fin n'))
        [(Algebra.Presentation.IsRelativeGlobalCompleteIntersection P')] (p : ℕ)
        (η : ⋀[Γ(Y, c.val.2.val)]^p Ω[Γ(Y, c.val.2.val)⁄ℤ]),
        Stacks.DeRham.presentationDetNLMap P' p (ExteriorAlgebra.powMapₛₗ p
            (algebraMap Γ(Y, c.val.2.val) Γ(Y', c'.val.2.val)) (Stacks.DeRham.kaehlerMapₛₗ _ _) η) =
          TensorProduct.map (ExteriorAlgebra.powMapₛₗ p
              (algebraMap Γ(Y, c.val.2.val) Γ(Y', c'.val.2.val))
              (Stacks.DeRham.formsBaseChangeMapₛₗ Γ(X, c.val.1.val) Γ(Y, c.val.2.val)
                  Γ(X', c'.val.1.val)
                Γ(Y', c'.val.2.val)))
            (detNLSquareMap w hf hf' c c' hU hV hsq)
            (Stacks.DeRham.presentationDetNLMap P p η) := by
  have h0 := exists_isPushout_isLocalizationAway w c.val.1 c.val.2 c.property hy hyW
  obtain ⟨U', hU, g, hZ, hpush, hgrange, hyg, hle⟩ := h0
  have hV'aff : AlgebraicGeometry.IsAffineOpen (pullback.lift b f' w ⁻¹ᵁ (Limits.pullback f a).basicOpen g) :=
    (hZ.basicOpen g).preimage_of_isOpenImmersion _ hgrange
  have e' : pullback.lift b f' w ⁻¹ᵁ (Limits.pullback f a).basicOpen g ≤ f' ⁻¹ᵁ U'.val :=
    hle.trans (inf_le_left.trans inf_le_right)
  have hV : pullback.lift b f' w ⁻¹ᵁ (Limits.pullback f a).basicOpen g ≤ b ⁻¹ᵁ c.val.2.val :=
    hle.trans inf_le_right
  have H := chartOver_of_isPushout_isLocalizationAway w hf hf' c hc U' hU _
    inf_le_left inf_le_right hpush g ⟨_, hV'aff⟩
    ((pullback.lift b f' w).preimage_mono ((Limits.pullback f a).basicOpen_le g)) e' hV
    ((IsAffineOpen.isLocalization_away_appLE_preimage_basicOpen (hZ := hZ) _ g hgrange))
  refine ⟨⟨(U', ⟨_, hV'aff⟩), e'⟩, hU, hV, H.1, hyg, hle.trans (inf_le_left.trans inf_le_left),
    H.2.1, ?_⟩
  exact H.2.2

end AlgebraicGeometry.Scheme.Hom

end
end Stacks
