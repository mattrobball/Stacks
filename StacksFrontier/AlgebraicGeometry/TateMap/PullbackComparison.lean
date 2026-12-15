module

public import StacksFrontier.AlgebraicGeometry.TateMap.PullbackCharts
public import StacksFrontier.AlgebraicGeometry.TateMap.DetNLSheaf
public import StacksFrontier.AlgebraicGeometry.ConormalAlgebra.AffineGenerators

/-!
# The pullback of `det(NL_{Y/X})` along a morphism of the category of Section 0FKB

Let `b/a : Y'/X' → Y/X` be a morphism of the category of Stacks, Section 0FKB, between locally
quasi-finite syntomic morphisms `f : Y ⟶ X` and `f' : Y' ⟶ X'`. The pullback `b^* det(NL_{Y/X})`
is canonically `det(NL_{Y'/X'})`: on affine charts `U, V, U', V'` on which the square is a chart
base change, the sections of the pullback over `V'` are `Γ(V') ⊗_{Γ(V)} det(NL_{Γ(V)/Γ(U)})`, which
the base change of the determinant identifies with `det(NL_{Γ(V')/Γ(U')})`.

## Main definitions

* `AlgebraicGeometry.TateMap.detNLPullbackIso`: the isomorphism
  `b^* det(NL_{Y/X}) ≅ det(NL_{Y'/X'})`.

## Main results

* `AlgebraicGeometry.TateMap.detNLPullbackIso_pullbackSection`: on every chart base change, the
  isomorphism sends the pullback of a section to the base change of the section.

## References

* [Stacks Project, Section 0FKB](https://stacks.math.columbia.edu/tag/0FKB)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace Stacks.TateMap

/-- The composition law of the base change of `det(NL)`, read on `1 ⊗ x`. -/
theorem detNLBaseChange_comp_one_tmul {A B A' B' A'' B'' : Type u} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [CommRing A''] [CommRing B''] [Algebra A B] [Algebra A A']
    [Algebra A' B'] [Algebra B B'] [Algebra A' A''] [Algebra B' B''] [Algebra A A'']
    [Algebra B B''] [Algebra A'' B''] [IsScalarTower A A' A''] [IsScalarTower B B' B'']
    [Algebra.Syntomic A B] [Algebra.Syntomic A' B'] [Algebra.Syntomic A'' B'']
    (D₁ : ChartBaseChange A B A' B') (D₂ : ChartBaseChange A' B' A'' B'')
    (D₃ : ChartBaseChange A B A'' B'') (x : detNL A B) :
    detNLBaseChange D₃ ((1 : B'') ⊗ₜ x) =
      detNLBaseChange D₂ ((1 : B'') ⊗ₜ detNLBaseChange D₁ ((1 : B') ⊗ₜ x)) := by
  rw [detNLBaseChange_comp D₁ D₂ D₃, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul]

end Stacks.TateMap

namespace AlgebraicGeometry.TateMap

open Stacks.TateMap (ChartBaseChange detNLBaseChange)

/-- `AlgebraicGeometry.TateMap.detNLChartEquiv_restrict` with the two principal opens given by
equations `U₀ = D(a)` and `V₀ = D(b)`. -/
private theorem _root_.Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv_restrict_of_eq' {X Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : Stacks.AlgebraicGeometry.TateMap.IsQuasiFiniteSyntomic f) (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V.val ≤ f ⁻¹ᵁ U.val) (U₀ : X.affineOpens) (V₀ : Y.affineOpens) (a : Γ(X, U.val))
    (b : Γ(Y, V.val)) (ha : U₀.val = X.basicOpen a) (hb : V₀.val =
        Y.basicOpen b) (hU₀ : U₀.val ≤ U.val)
    (hV₀ : V₀.val ≤ V.val) (hV₀U₀ : V₀.val ≤ f ⁻¹ᵁ U₀.val) :
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U V hVU).hom.toAlgebra
    letI : Algebra Γ(X, U₀.val) Γ(Y, V₀.val) := (f.appLE U₀ V₀ hV₀U₀).hom.toAlgebra
    letI : Algebra Γ(X, U.val) Γ(X, U₀.val) := (X.presheaf.map (homOfLE hU₀).op).hom.toAlgebra
    letI : Algebra Γ(Y, V.val) Γ(Y, V₀.val) := (Y.presheaf.map (homOfLE hV₀).op).hom.toAlgebra
    haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
    haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U₀ V₀ hV₀U₀
    ∀ (D : ChartBaseChange Γ(X, U.val) Γ(Y, V.val) Γ(X, U₀.val)
        Γ(Y, V₀.val)) (t : Γ(Stacks.AlgebraicGeometry.TateMap.detNL f hf, V.val)),
      Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f hf U₀ V₀ hV₀U₀ ((Stacks.AlgebraicGeometry.TateMap.detNL f hf).presheaf.map (homOfLE hV₀).op t) =
        detNLBaseChange D ((1 : Γ(Y, V₀.val)) ⊗ₜ Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f hf U V hVU t) := by
  obtain ⟨U₀, hU₀'⟩ := U₀
  obtain ⟨V₀, hV₀'⟩ := V₀
  simp only at ha hb
  subst ha hb
  exact Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv_restrict f hf U V hVU a b hV₀U₀

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {f' : Y' ⟶ X'}

variable (hf : Stacks.AlgebraicGeometry.TateMap.IsQuasiFiniteSyntomic f) (hf' : Stacks.AlgebraicGeometry.TateMap.IsQuasiFiniteSyntomic f')
  (sq : Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare f f')

/-- **The comparison on a chart base change.** For affine charts `U, V, U', V'` on which the square
is a chart base change `D`, the sections over `V'` of the pullback of `det(NL_{Y/X})` are
`Γ(V') ⊗_{Γ(V)} det(NL_{Γ(V)/Γ(U)})`, identified by `D` with `det(NL_{Γ(V')/Γ(U')})`. -/
def _root_.Stacks.AlgebraicGeometry.TateMap.detNLPullbackChartEquiv (U : X.affineOpens) (V : Y.affineOpens) (U' : X'.affineOpens)
    (V' : Y'.affineOpens) (hVU : V.val ≤ f ⁻¹ᵁ U.val) (hU'U : U'.val ≤ sq.base ⁻¹ᵁ U.val)
    (hV'U' : V'.val ≤ f' ⁻¹ᵁ U'.val) (hV'V : V'.val ≤ sq.cover ⁻¹ᵁ V.val) :
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    letI : Algebra Γ(X, U.val) Γ(X', U'.val) := (sq.base.appLE U.val U'.val hU'U).hom.toAlgebra
    letI : Algebra Γ(X', U'.val) Γ(Y', V'.val) := (f'.appLE U'.val V'.val hV'U').hom.toAlgebra
    letI : Algebra Γ(Y, V.val) Γ(Y', V'.val) := (sq.cover.appLE V.val V'.val hV'V).hom.toAlgebra
    haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
    haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf'.2 U' V' hV'U'
    ChartBaseChange Γ(X, U.val) Γ(Y, V.val) Γ(X', U'.val) Γ(Y', V'.val) →
      (Γ((Scheme.Modules.pullback sq.cover).obj (Stacks.AlgebraicGeometry.TateMap.detNL f hf), V'.val) ≃ₗ[Γ(Y', V'.val)]
        Γ(Stacks.AlgebraicGeometry.TateMap.detNL f' hf', V'.val)) := fun D ↦
  letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
  letI : Algebra Γ(X, U.val) Γ(X', U'.val) := (sq.base.appLE U.val U'.val hU'U).hom.toAlgebra
  letI : Algebra Γ(X', U'.val) Γ(Y', V'.val) := (f'.appLE U'.val V'.val hV'U').hom.toAlgebra
  letI : Algebra Γ(Y, V.val) Γ(Y', V'.val) := (sq.cover.appLE V.val V'.val hV'V).hom.toAlgebra
  haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
  haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf'.2 U' V' hV'U'
  haveI := Stacks.AlgebraicGeometry.TateMap.isQuasicoherent_detNL f hf
  (Stacks.AlgebraicGeometry.TateMap.pullbackSectionsTensorEquiv sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) V V' hV'V).symm ≪≫ₗ
    (Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f hf U V hVU).baseChange Γ(Y, V.val) Γ(Y', V'.val) ≪≫ₗ
    detNLBaseChange D ≪≫ₗ (Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f' hf' U' V' hV'U').symm

/-- The comparison on a chart base change sends the pullback of a section `s` to the base change
of `s`. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.detNLPullbackChartEquiv_pullbackSection (U : X.affineOpens) (V : Y.affineOpens)
    (U' : X'.affineOpens) (V' : Y'.affineOpens) (hVU : V.val ≤ f ⁻¹ᵁ U.val)
    (hU'U : U'.val ≤ sq.base ⁻¹ᵁ U.val) (hV'U' : V'.val ≤ f' ⁻¹ᵁ U'.val)
    (hV'V : V'.val ≤ sq.cover ⁻¹ᵁ V.val) :
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    letI : Algebra Γ(X, U.val) Γ(X', U'.val) := (sq.base.appLE U.val U'.val hU'U).hom.toAlgebra
    letI : Algebra Γ(X', U'.val) Γ(Y', V'.val) := (f'.appLE U'.val V'.val hV'U').hom.toAlgebra
    letI : Algebra Γ(Y, V.val) Γ(Y', V'.val) := (sq.cover.appLE V.val V'.val hV'V).hom.toAlgebra
    haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
    haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf'.2 U' V' hV'U'
    ∀ (D : ChartBaseChange Γ(X, U.val) Γ(Y, V.val) Γ(X', U'.val) Γ(Y', V'.val))
      (s : Γ(Stacks.AlgebraicGeometry.TateMap.detNL f hf, V.val)),
      Stacks.AlgebraicGeometry.TateMap.detNLPullbackChartEquiv hf hf' sq U V U' V' hVU hU'U hV'U' hV'V D
          (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) V.val V'.val hV'V s) =
        (Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f' hf' U' V' hV'U').symm
          (detNLBaseChange D ((1 : Γ(Y', V'.val)) ⊗ₜ Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f hf U V hVU s)) := by
  intro D s
  let : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
  let : Algebra Γ(X, U.val) Γ(X', U'.val) := (sq.base.appLE U.val U'.val hU'U).hom.toAlgebra
  let : Algebra Γ(X', U'.val) Γ(Y', V'.val) := (f'.appLE U'.val V'.val hV'U').hom.toAlgebra
  let : Algebra Γ(Y, V.val) Γ(Y', V'.val) := (sq.cover.appLE V.val V'.val hV'V).hom.toAlgebra
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf'.2 U' V' hV'U'
  have := Stacks.AlgebraicGeometry.TateMap.isQuasicoherent_detNL f hf
  have h := (LinearEquiv.symm_apply_eq _).mpr
    (Stacks.AlgebraicGeometry.TateMap.pullbackSectionsTensorEquiv_one_tmul sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) V V' hV'V s).symm
  change (Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f' hf' U' V' hV'U').symm (detNLBaseChange D
    (LinearEquiv.baseChange Γ(Y, V.val) Γ(Y', V'.val) _ _ (Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f hf U V hVU)
      ((Stacks.AlgebraicGeometry.TateMap.pullbackSectionsTensorEquiv sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) V V' hV'V).symm
        (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) V.val V'.val hV'V s)))) = _
  rw [h, LinearEquiv.baseChange_tmul]

namespace OpenBaseChangeSquare.Chart

variable {sq}

/-- The comparison `AlgebraicGeometry.TateMap.detNLPullbackChartEquiv` on a chart base change. -/
abbrev _root_.Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.Chart.equiv (k : sq.Chart) :
    Γ((Scheme.Modules.pullback sq.cover).obj (Stacks.AlgebraicGeometry.TateMap.detNL f hf), k.V'.val) ≃ₗ[Γ(Y', k.V'.val)]
      Γ(Stacks.AlgebraicGeometry.TateMap.detNL f' hf', k.V'.val) :=
  Stacks.AlgebraicGeometry.TateMap.detNLPullbackChartEquiv hf hf' sq k.U k.V k.U' k.V' k.hVU k.hU'U k.hV'U' k.hV'V k.D

/-- **The comparisons on two chart base changes agree on pullbacks of sections**, when the second
is a principal-open refinement of the first. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.Chart.equiv_restrict_pullbackSection (k m : sq.Chart) (a : Γ(X, k.U.val)) (b : Γ(Y, k.V.val))
    (a' : Γ(X', k.U'.val)) (b' : Γ(Y', k.V'.val)) (ha : m.U.val = X.basicOpen a)
    (hb : m.V.val = Y.basicOpen b) (ha' : m.U'.val = X'.basicOpen a')
    (hb' : m.V'.val = Y'.basicOpen b') (hle : m.V'.val ≤ k.V'.val) (x : Γ(Stacks.AlgebraicGeometry.TateMap.detNL f hf, k.V.val)) :
    m.equiv hf hf' (((Scheme.Modules.pullback sq.cover).obj (Stacks.AlgebraicGeometry.TateMap.detNL f hf)).presheaf.map
        (homOfLE hle).op (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) k.V.val k.V'.val
          k.hV'V x)) =
      (Stacks.AlgebraicGeometry.TateMap.detNL f' hf').presheaf.map (homOfLE hle).op
        (k.equiv hf hf' (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) k.V.val k.V'.val
          k.hV'V x)) := by
  have hU : m.U.val ≤ k.U.val := ha ▸ X.basicOpen_le a
  have hV : m.V.val ≤ k.V.val := hb ▸ Y.basicOpen_le b
  have hU' : m.U'.val ≤ k.U'.val := ha' ▸ X'.basicOpen_le a'
  have hV' : m.V'.val ≤ k.V'.val := hb' ▸ Y'.basicOpen_le b'
  let : Algebra Γ(X, k.U.val) Γ(Y, k.V.val) := (f.appLE k.U.val k.V.val k.hVU).hom.toAlgebra
  let : Algebra Γ(X, k.U.val) Γ(X',
      k.U'.val) := (sq.base.appLE k.U.val k.U'.val k.hU'U).hom.toAlgebra
  let : Algebra Γ(X', k.U'.val) Γ(Y',
      k.V'.val) := (f'.appLE k.U'.val k.V'.val k.hV'U').hom.toAlgebra
  let : Algebra Γ(Y, k.V.val) Γ(Y',
      k.V'.val) := (sq.cover.appLE k.V.val k.V'.val k.hV'V).hom.toAlgebra
  let : Algebra Γ(X, m.U.val) Γ(Y, m.V.val) := (f.appLE m.U.val m.V.val m.hVU).hom.toAlgebra
  let : Algebra Γ(X, m.U.val) Γ(X',
      m.U'.val) := (sq.base.appLE m.U.val m.U'.val m.hU'U).hom.toAlgebra
  let : Algebra Γ(X', m.U'.val) Γ(Y',
      m.V'.val) := (f'.appLE m.U'.val m.V'.val m.hV'U').hom.toAlgebra
  let : Algebra Γ(Y, m.V.val) Γ(Y',
      m.V'.val) := (sq.cover.appLE m.V.val m.V'.val m.hV'V).hom.toAlgebra
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 k.U k.V k.hVU
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf'.2 k.U' k.V' k.hV'U'
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 m.U m.V m.hVU
  have := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf'.2 m.U' m.V' m.hV'U'
  let : Algebra Γ(X, k.U.val) Γ(X, m.U.val) := (X.presheaf.map (homOfLE hU).op).hom.toAlgebra
  let : Algebra Γ(Y, k.V.val) Γ(Y, m.V.val) := (Y.presheaf.map (homOfLE hV).op).hom.toAlgebra
  let : Algebra Γ(X', k.U'.val) Γ(X', m.U'.val) := (X'.presheaf.map (homOfLE hU').op).hom.toAlgebra
  let : Algebra Γ(Y', k.V'.val) Γ(Y', m.V'.val) := (Y'.presheaf.map (homOfLE hV').op).hom.toAlgebra
  let : Algebra Γ(X, k.U.val) Γ(X', m.U'.val) :=
    (sq.base.appLE k.U.val m.U'.val (hU'.trans k.hU'U)).hom.toAlgebra
  let : Algebra Γ(Y, k.V.val) Γ(Y', m.V'.val) :=
    (sq.cover.appLE k.V.val m.V'.val (hV'.trans k.hV'V)).hom.toAlgebra
  have : IsScalarTower Γ(X, k.U.val) Γ(X', k.U'.val) Γ(X', m.U'.val) :=
    Stacks.AlgebraicGeometry.TateMap.isScalarTower_appLE_restrict sq.base k.hU'U hU'
  have : IsScalarTower Γ(Y, k.V.val) Γ(Y', k.V'.val) Γ(Y', m.V'.val) :=
    Stacks.AlgebraicGeometry.TateMap.isScalarTower_appLE_restrict sq.cover k.hV'V hV'
  have : IsScalarTower Γ(X, k.U.val) Γ(X, m.U.val) Γ(X', m.U'.val) :=
    Stacks.AlgebraicGeometry.TateMap.isScalarTower_restrict_appLE sq.base hU m.hU'U
  have : IsScalarTower Γ(Y, k.V.val) Γ(Y, m.V.val) Γ(Y', m.V'.val) :=
    Stacks.AlgebraicGeometry.TateMap.isScalarTower_restrict_appLE sq.cover hV m.hV'V
  let E := Stacks.AlgebraicGeometry.TateMap.chartBaseChangeBasicOpen f k.U k.V k.hVU m.U.val m.V.val a b ha hb hU hV m.hVU
  let E' := Stacks.AlgebraicGeometry.TateMap.chartBaseChangeBasicOpen f' k.U' k.V' k.hV'U' m.U'.val m.V'.val a' b' ha' hb' hU' hV'
    m.hV'U'
  let D₃ := E'.comp k.D
  have h₁ : ((Scheme.Modules.pullback sq.cover).obj (Stacks.AlgebraicGeometry.TateMap.detNL f hf)).presheaf.map (homOfLE hle).op
      (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) k.V.val k.V'.val k.hV'V x) =
      Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) m.V.val m.V'.val m.hV'V
        ((Stacks.AlgebraicGeometry.TateMap.detNL f hf).presheaf.map (homOfLE hV).op x) :=
    (Stacks.Conormal.pullbackSection_restrict_target sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) k.V.val k.V'.val m.V'.val
      k.hV'V hle x).trans
      (Stacks.Conormal.pullbackSection_restrict_source sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) k.V.val m.V.val hV
        m.V'.val m.hV'V x)
  have hm := Stacks.AlgebraicGeometry.TateMap.detNLPullbackChartEquiv_pullbackSection hf hf' sq m.U m.V m.U' m.V' m.hVU m.hU'U
    m.hV'U' m.hV'V m.D ((Stacks.AlgebraicGeometry.TateMap.detNL f hf).presheaf.map (homOfLE hV).op x)
  have hk := Stacks.AlgebraicGeometry.TateMap.detNLPullbackChartEquiv_pullbackSection hf hf' sq k.U k.V k.U' k.V' k.hVU k.hU'U
    k.hV'U' k.hV'V k.D x
  have hE := Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv_restrict_of_eq' f hf k.U k.V k.hVU m.U m.V a b ha hb hU hV m.hVU E x
  have hE' := Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv_restrict_of_eq' f' hf' k.U' k.V' k.hV'U' m.U' m.V' a' b' ha' hb' hU'
    hV' m.hV'U' E'
  have c₁ := Stacks.TateMap.detNLBaseChange_comp_one_tmul E m.D D₃
    (Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f hf k.U k.V k.hVU x)
  have c₂ := Stacks.TateMap.detNLBaseChange_comp_one_tmul k.D E' D₃
    (Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f hf k.U k.V k.hVU x)
  rw [h₁, Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.Chart.equiv, hm, Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.Chart.equiv, hk, LinearEquiv.symm_apply_eq, hE', LinearEquiv.apply_symm_apply, hE,
    ← c₁, c₂]

/-- **The comparisons on two chart base changes agree**, when the second is a principal-open
refinement of the first. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.Chart.equiv_restrict (k m : sq.Chart) (a : Γ(X, k.U.val)) (b : Γ(Y, k.V.val))
    (a' : Γ(X', k.U'.val)) (b' : Γ(Y', k.V'.val)) (ha : m.U.val = X.basicOpen a)
    (hb : m.V.val = Y.basicOpen b) (ha' : m.U'.val = X'.basicOpen a')
    (hb' : m.V'.val = Y'.basicOpen b') (hle : m.V'.val ≤ k.V'.val)
    (s : Γ((Scheme.Modules.pullback sq.cover).obj (Stacks.AlgebraicGeometry.TateMap.detNL f hf), k.V'.val)) :
    m.equiv hf hf' (((Scheme.Modules.pullback sq.cover).obj (Stacks.AlgebraicGeometry.TateMap.detNL f hf)).presheaf.map
        (homOfLE hle).op s) =
      (Stacks.AlgebraicGeometry.TateMap.detNL f' hf').presheaf.map (homOfLE hle).op (k.equiv hf hf' s) := by
  have := Stacks.AlgebraicGeometry.TateMap.isQuasicoherent_detNL f hf
  let : Algebra Γ(Y, k.V.val) Γ(Y',
      k.V'.val) := (sq.cover.appLE k.V.val k.V'.val k.hV'V).hom.toAlgebra
  obtain ⟨z, rfl⟩ :=
    (Stacks.AlgebraicGeometry.TateMap.pullbackSectionsTensorEquiv sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) k.V k.V' k.hV'V).surjective s
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add] at hz hw ⊢; rw [hz, hw]
  | tmul t x =>
    rw [Stacks.AlgebraicGeometry.TateMap.pullbackSectionsTensorEquiv_tmul]
    have hM := ((Scheme.Modules.pullback sq.cover).obj (Stacks.AlgebraicGeometry.TateMap.detNL f hf)).val.map_smul
      (homOfLE hle).op t (Stacks.AlgebraicGeometry.pullbackSectionHom sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) k.V.val k.V'.val k.hV'V x)
    have hN := (Stacks.AlgebraicGeometry.TateMap.detNL f' hf').val.map_smul (homOfLE hle).op t
      (k.equiv hf hf' (Stacks.AlgebraicGeometry.pullbackSectionHom sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) k.V.val k.V'.val k.hV'V x))
    have e₁ := (m.equiv hf hf').map_smul (Y'.presheaf.map (homOfLE hle).op t)
      (((Scheme.Modules.pullback sq.cover).obj (Stacks.AlgebraicGeometry.TateMap.detNL f hf)).presheaf.map (homOfLE hle).op
        (Stacks.AlgebraicGeometry.pullbackSectionHom sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) k.V.val k.V'.val k.hV'V x))
    have e₂ := (k.equiv hf hf').map_smul t
      (Stacks.AlgebraicGeometry.pullbackSectionHom sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) k.V.val k.V'.val k.hV'V x)
    have hc := Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.Chart.equiv_restrict_pullbackSection hf hf' k m a b a' b' ha hb ha' hb' hle x
    exact (congrArg (m.equiv hf hf') hM).trans (e₁.trans
      ((congrArg (Y'.presheaf.map (homOfLE hle).op t • ·) hc).trans
        (hN.symm.trans (congrArg ((Stacks.AlgebraicGeometry.TateMap.detNL f' hf').presheaf.map (homOfLE hle).op) e₂.symm))))

end OpenBaseChangeSquare.Chart

/-- The isomorphism `b^* det(NL_{Y/X}) ≅ det(NL_{Y'/X'})` exists, with the chart comparisons as
its sections over the charts. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.exists_detNLPullbackIso :
    ∃ c : (Scheme.Modules.pullback sq.cover).obj (Stacks.AlgebraicGeometry.TateMap.detNL f hf) ≅ Stacks.AlgebraicGeometry.TateMap.detNL f' hf',
      ∀ (k : sq.Chart) (s : Γ((Scheme.Modules.pullback sq.cover).obj (Stacks.AlgebraicGeometry.TateMap.detNL f hf), k.V'.val)),
        c.hom.app k.V'.val s = k.equiv hf hf' s :=
  sq.exists_iso_of_chart (fun k ↦ k.equiv hf hf') (Stacks.AlgebraicGeometry.TateMap.OpenBaseChangeSquare.Chart.equiv_restrict hf hf')

/-- **The pullback of `det(NL_{Y/X})` along a morphism `b/a : Y'/X' → Y/X` of the category of
Section 0FKB is `det(NL_{Y'/X'})`**: on charts on which the square is a chart base change, it is
the base change of the determinant of the naive cotangent complex. -/
def _root_.Stacks.AlgebraicGeometry.TateMap.detNLPullbackIso : (Scheme.Modules.pullback sq.cover).obj (Stacks.AlgebraicGeometry.TateMap.detNL f hf) ≅ Stacks.AlgebraicGeometry.TateMap.detNL f' hf' :=
  (Stacks.AlgebraicGeometry.TateMap.exists_detNLPullbackIso hf hf' sq).choose

/-- **The pullback comparison of `det(NL)` on a chart base change**: it sends the pullback of a
section `s` over `V` to the base change of `s` along the chart base change. -/
theorem _root_.Stacks.AlgebraicGeometry.TateMap.detNLPullbackIso_pullbackSection (U : X.affineOpens) (V : Y.affineOpens)
    (U' : X'.affineOpens) (V' : Y'.affineOpens) (hVU : V.val ≤ f ⁻¹ᵁ U.val)
    (hU'U : U'.val ≤ sq.base ⁻¹ᵁ U.val) (hV'U' : V'.val ≤ f' ⁻¹ᵁ U'.val)
    (hV'V : V'.val ≤ sq.cover ⁻¹ᵁ V.val) :
    letI : Algebra Γ(X, U.val) Γ(Y, V.val) := (f.appLE U.val V.val hVU).hom.toAlgebra
    letI : Algebra Γ(X, U.val) Γ(X', U'.val) := (sq.base.appLE U.val U'.val hU'U).hom.toAlgebra
    letI : Algebra Γ(X', U'.val) Γ(Y', V'.val) := (f'.appLE U'.val V'.val hV'U').hom.toAlgebra
    letI : Algebra Γ(Y, V.val) Γ(Y', V'.val) := (sq.cover.appLE V.val V'.val hV'V).hom.toAlgebra
    haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf.2 U V hVU
    haveI := Stacks.AlgebraicGeometry.algebra_syntomic_appLE hf'.2 U' V' hV'U'
    ∀ (D : ChartBaseChange Γ(X, U.val) Γ(Y, V.val) Γ(X', U'.val) Γ(Y', V'.val))
      (s : Γ(Stacks.AlgebraicGeometry.TateMap.detNL f hf, V.val)),
      (Stacks.AlgebraicGeometry.TateMap.detNLPullbackIso hf hf' sq).hom.app V'.val
          (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection sq.cover (Stacks.AlgebraicGeometry.TateMap.detNL f hf) V.val V'.val hV'V s) =
        (Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f' hf' U' V' hV'U').symm
          (detNLBaseChange D ((1 : Γ(Y', V'.val)) ⊗ₜ Stacks.AlgebraicGeometry.TateMap.detNLChartEquiv f hf U V hVU s)) := fun D s ↦
  ((Stacks.AlgebraicGeometry.TateMap.exists_detNLPullbackIso hf hf' sq).choose_spec
    ⟨U, V, U', V', hVU, hU'U, hV'U', hV'V, D⟩ _).trans
    (Stacks.AlgebraicGeometry.TateMap.detNLPullbackChartEquiv_pullbackSection hf hf' sq U V U' V' hVU hU'U hV'U' hV'V D s)

end AlgebraicGeometry.TateMap
