module

public import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.NormalizationOverField
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeNormal
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# A finite compactification of a finite cover of an open subscheme

Let `Y` be a scheme of finite type over a field `k`, `j : O ⟶ Y` a quasi-compact open immersion and
`f : T ⟶ O` a finite morphism with `T` reduced. The relative normalization `π : Yb ⟶ Y` of `Y` in
`T` is finite (Tag 0BXS), `T` is an open dense subscheme of `Yb` (Zariski's main theorem, in
Mathlib's form `Scheme.Hom.toNormalization`), and the square

```
T --j'--> Yb
|         |
f         π
v         v
O --j---> Y
```

is cartesian: the image of `T` is open and closed in `π⁻¹(O)` (closed because `f` is finite and
`π⁻¹(O) ⟶ O` separated) and dense in it. If `T` is normal so is `Yb`.

## Main results

* `AlgebraicGeometry.exists_isPullback_isFinite_relativeNormalization`.
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- **The finite compactification of a finite cover of an open subscheme.** Let `Y` be locally of
finite type over a field `k`, `j : O ⟶ Y` a quasi-compact open immersion and `f : T ⟶ O` a finite
morphism with `T` reduced. Then there are a finite `π : Yb ⟶ Y` and a dominant open immersion
`j' : T ⟶ Yb` with `T = O ×_Y Yb`, and `Yb` is normal if `T` is. -/
theorem exists_isPullback_isFinite_relativeNormalization (k : Type u) [Field k]
    {Y O T : AlgebraicGeometry.Scheme.{u}} (pY : Y ⟶ AlgebraicGeometry.Spec (.of k)) [AlgebraicGeometry.LocallyOfFiniteType pY]
    (j : O ⟶ Y) [AlgebraicGeometry.IsOpenImmersion j] [AlgebraicGeometry.QuasiCompact j] (f : T ⟶ O) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.IsReduced T] :
    ∃ (Yb : AlgebraicGeometry.Scheme.{u}) (π : Yb ⟶ Y) (j' : T ⟶ Yb), AlgebraicGeometry.IsFinite π ∧ AlgebraicGeometry.IsOpenImmersion j' ∧
      IsPullback j' f π j ∧ AlgebraicGeometry.IsDominant j' ∧ (IsNormal T → IsNormal Yb) := by
  set g := f ≫ j
  have : AlgebraicGeometry.LocallyOfFiniteType (g ≫ pY) := inferInstance
  have hfin : AlgebraicGeometry.IsFinite g.fromNormalization :=
    isFinite_fromNormalization_of_locallyOfFiniteType_over_field k pY (g ≫ pY) g rfl
  have : AlgebraicGeometry.IsOpenImmersion g.toNormalization := inferInstance
  refine ⟨g.normalization, g.fromNormalization, g.toNormalization, hfin, inferInstance, ?_,
    inferInstance, fun hT => ?_⟩
  · have hw : g.toNormalization ≫ g.fromNormalization = f ≫ j :=
      g.toNormalization_fromNormalization
    refine (AlgebraicGeometry.IsOpenImmersion.isPullback f g.toNormalization j g.fromNormalization hw ?_).flip
    set π := g.fromNormalization
    set j' := g.toNormalization
    set P := π ⁻¹ᵁ j.opensRange
    have hsub : j'.opensRange ≤ P := by
      rintro _ ⟨t, rfl⟩
      change π.base (j'.base t) ∈ Set.range j.base
      rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, hw, AlgebraicGeometry.Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    let l : T ⟶ P := AlgebraicGeometry.IsOpenImmersion.lift P.ι j' (by rw [P.range_ι]; exact hsub)
    have hl : l ≫ P.ι = j' := AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
    let m : (P : AlgebraicGeometry.Scheme.{u}) ⟶ O := (π ∣_ j.opensRange) ≫ j.isoOpensRange.inv
    have hm : l ≫ m = f := by
      rw [← cancel_mono j]
      simp only [m, Category.assoc, AlgebraicGeometry.Scheme.Hom.isoOpensRange_inv_comp]
      rw [AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc, hl, hw]
    have : AlgebraicGeometry.IsSeparated m := inferInstance
    have : AlgebraicGeometry.UniversallyClosed (l ≫ m) := by rw [hm]; infer_instance
    have : AlgebraicGeometry.UniversallyClosed l := AlgebraicGeometry.UniversallyClosed.of_comp_of_isSeparated l m
    have hcl : IsClosed (Set.range l.base) := l.isClosedMap.isClosed_range
    have hden : Dense (Set.range l.base) := by
      have hd : DenseRange j'.base := j'.denseRange
      refine Dense.mono ?_ (hd.preimage P.ι.isOpenEmbedding.isOpenMap)
      rintro ⟨y, hy⟩ ⟨t, ht⟩
      refine ⟨t, P.ι.isOpenEmbedding.injective ?_⟩
      rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, hl]
      exact ht
    have huniv : Set.range l.base = Set.univ := by
      rw [← hcl.closure_eq]; exact hden.closure_eq
    apply le_antisymm _ hsub
    intro y hy
    obtain ⟨t, ht⟩ : (⟨y, hy⟩ : P) ∈ Set.range l.base := huniv ▸ Set.mem_univ _
    refine ⟨t, ?_⟩
    rw [← hl, AlgebraicGeometry.Scheme.Hom.comp_apply, ht]
    rfl
  · have := hT
    have : AlgebraicGeometry.IsLocallyNoetherian T := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian (g ≫ pY)
    refine isNormal_normalization g (fun V hV => ?_)
    have : CompactSpace V := isCompact_iff_compactSpace.mp hV
    have : AlgebraicGeometry.IsNoetherian V := AlgebraicGeometry.IsNoetherian.mk
    exact AlgebraicGeometry.finite_irreducibleComponents_of_isNoetherian

end AlgebraicGeometry

end
end Stacks
