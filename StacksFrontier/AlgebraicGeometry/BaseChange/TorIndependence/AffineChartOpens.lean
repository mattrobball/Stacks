module

public import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.AffineChart
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import StacksCore.Tactic.StacksAttribute

/-!
# Further results

Results complementing `StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.AffineChart`.
-/

namespace Stacks
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

namespace BaseChangeChart

variable {X X' S S' : AlgebraicGeometry.Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'}
  {g' : X' ⟶ X}

end BaseChangeChart

/-- **The `U'` of the chart on given affine opens contains every point over them.** A point `x'`
of `X'` with `g' x' ∈ U` and `f' x' ∈ V'` lies in the `U' = V' ×_V U` of
`BaseChangeChart.ofAffineOpens`, because `x'` corresponds to a point of `U ×_V V'` under the
cartesian square. -/
public theorem BaseChangeChart.exists_incU'_ofAffineOpens_eq {X X' S S' : AlgebraicGeometry.Scheme.{u}}
    {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
    (U : X.Opens) (V : S.Opens) (V' : S'.Opens)
    (hU : AlgebraicGeometry.IsAffineOpen U) (hV : AlgebraicGeometry.IsAffineOpen V) (hV' : AlgebraicGeometry.IsAffineOpen V')
    (hUV : U ≤ f ⁻¹ᵁ V) (hV'V : V' ≤ g ⁻¹ᵁ V) (x' : X') (hxU : g' x' ∈ U)
    (hs'V' : f' x' ∈ V') :
    ∃ y : AlgebraicGeometry.Spec (BaseChangeChart.ofAffineOpens sq U V V' hU hV hV' hUV hV'V).A',
      (BaseChangeChart.ofAffineOpens sq U V V' hU hV hV' hUV hV'V).incU' y = x' := by
  let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  let _ : Algebra Γ(S, V) Γ(S', V') := (g.appLE V V' hV'V).hom.toAlgebra
  let incU : AlgebraicGeometry.Spec (CommRingCat.of Γ(X, U)) ⟶ X := hU.fromSpec
  let incV : AlgebraicGeometry.Spec (CommRingCat.of Γ(S, V)) ⟶ S := hV.fromSpec
  let incV' : AlgebraicGeometry.Spec (CommRingCat.of Γ(S', V')) ⟶ S' := hV'.fromSpec
  let e := AlgebraicGeometry.pullbackSpecIso (Γ(S, V) : Type u)
    (Γ(X, U) : Type u) (Γ(S', V') : Type u)
  have hwU : AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(X, U))) ≫ incV =
      incU ≫ f :=
    AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV
  have hwV' : AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(S', V'))) ≫ incV =
      incV' ≫ g :=
    AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec g hV hV' hV'V
  let q := pullback.map
    (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(X, U))))
    (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(S', V')))) f g
    incU incV' incV hwU hwV'
  let ch := BaseChangeChart.ofAffineOpens sq U V V' hU hV hV' hUV hV'V
  have : AlgebraicGeometry.IsOpenImmersion ch.incU := ch.isOpenImmersion_incU
  have : AlgebraicGeometry.IsOpenImmersion ch.incV' := ch.isOpenImmersion_incV'
  have hz : ∀ {Y : AlgebraicGeometry.Scheme.{u}} {W : Y.Opens} (hW : AlgebraicGeometry.IsAffineOpen W) {p : pullback f g ⟶ Y}
      {a : X' ⟶ Y}, sq.isoPullback.hom ≫ p = a → a x' ∈ W →
      p (sq.isoPullback.hom x') ∈ Set.range hW.fromSpec := fun hW _ _ h hx => by
    rwa [← AlgebraicGeometry.Scheme.Hom.comp_apply, h, ← AlgebraicGeometry.Scheme.Hom.coe_opensRange, hW.opensRange_fromSpec]
  obtain ⟨w, hw⟩ : sq.isoPullback.hom x' ∈ Set.range q := by
    rw [AlgebraicGeometry.Scheme.Pullback.range_map _ _ f g incU incV' incV hwU hwV']
    exact ⟨hz hU sq.isoPullback_hom_fst hxU, hz hV' sq.isoPullback_hom_snd hs'V'⟩
  refine ⟨e.hom w, ?_⟩
  change sq.isoPullback.inv (q (e.inv (e.hom w))) = x'
  simp [hw]

end AlgebraicGeometry

end
end Stacks
