module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.UniversalHomeomorphism
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Reduction
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalProperty
public import StacksFrontier.AlgebraicGeometry.NormalizationBirational.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Normalization
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Basic

/-!
# Normalization of a scheme locally of finite type over a field

Let `k` be a field and let `X` be locally of finite type over `k`. The normalization morphism
`ν : X^ν → X` is finite and dominant, `X^ν` is a disjoint union of normal irreducible schemes
each again locally of finite type over `k`, and `ν` factors through the reduction of `X` as the
normalization of that reduction. If `X` is reduced then `ν` is birational, and if `X` is a
variety then so is `X^ν`. Properness of `X` over `k` passes to `X^ν`, and the relative
normalization of `X` in a reduced scheme locally of finite type over `k` is finite.

## Main results

* `AlgebraicGeometry.exists_iso_normalizationSchemeOverField_coproduct_normal_irreducible`
  decomposes the normalization into normal irreducible pieces locally of finite type over `k`.
* `AlgebraicGeometry.isVariety_normalizationOverField`: the normalization of a variety is a
  variety.
* `AlgebraicGeometry.isProper_normalizationOverField_comp`: the normalization of a proper scheme
  over `k` is proper over `k`. This is the properness half of [Stacks, Tag 0GK4]; the tag is
  carried by `AlgebraicGeometry.isProper_and_isProjective_normalizationOverField`, which also has
  the projectivity assertion.
* `AlgebraicGeometry.isFinite_fromNormalization_of_locallyOfFiniteType_over_field`: the
  relative normalization of `X` in a reduced `Y`, both locally of finite type over `k`, is
  finite.

## Implementation notes

A locally algebraic `k`-scheme is represented by its structure morphism to `Spec k` together
with a `LocallyOfFiniteType` instance; `AlgebraicGeometry.normalizationOverField` is the
normalization morphism formed from the resulting finiteness of irreducible components. A disjoint
union is a coproduct together with an isomorphism, and each summand carries the structure
morphism induced by its coproduct inclusion.

Finiteness and dominance of the normalization morphism, its birationality over a reduced scheme,
and its factorization through the reduction are already available over weaker hypotheses as
`AlgebraicGeometry.isFinite_normalizationOverField`,
`AlgebraicGeometry.isDominant_normalizationOverField`,
`AlgebraicGeometry.Scheme.isBirational_normalization` and
`AlgebraicGeometry.Scheme.exists_normalizationScheme_iso_reduction`; the corresponding
assertions of the source are recorded against those declarations rather than restated here. The
source states finiteness and birationality twice, once in general and once for a variety; after
this identification both readings are carried by the same two declarations.

## References

* [Stacks Project, Tag 0BXR](https://stacks.math.columbia.edu/tag/0BXR)
* [Stacks Project, Tag 0BXS](https://stacks.math.columbia.edu/tag/0BXS)
* [Stacks Project, Tag 0GK4](https://stacks.math.columbia.edu/tag/0GK4)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

add_to_stacks 0BXR "finite_normal_components" AlgebraicGeometry.isFinite_normalizationOverField
add_to_stacks 0BXR "finite_normal_components" AlgebraicGeometry.isDominant_normalizationOverField
add_to_stacks 0BXR "birational_reduced" AlgebraicGeometry.Scheme.isBirational_normalization
add_to_stacks 0BXR "normalization_of_reduction"
  AlgebraicGeometry.Scheme.exists_normalizationScheme_iso_reduction

/-- **Stacks Project, Tag 0BXR.** The normalization of a scheme locally of finite type over a
field is a coproduct of normal irreducible schemes, each locally of finite type over the field
via its induced structure morphism. -/
@[stacks 0BXR "finite_normal_components"]
public theorem exists_iso_normalizationSchemeOverField_coproduct_normal_irreducible
    (k : Type u) [Field k] {X : AlgebraicGeometry.Scheme.{u}} (p : X ⟶ AlgebraicGeometry.Spec (.of k)) [AlgebraicGeometry.LocallyOfFiniteType p] :
    ∃ (I : Type u) (Z : I → AlgebraicGeometry.Scheme.{u})
      (_ : ∀ i, IrreducibleSpace (Z i)) (_ : ∀ i, IsNormal (Z i))
      (e : normalizationSchemeOverField k p ≅ ∐ Z),
      ∀ i, AlgebraicGeometry.LocallyOfFiniteType (Sigma.ι Z i ≫ e.inv ≫ normalizationOverField k p ≫ p) := by
  let : AlgebraicGeometry.IsFinite (normalizationOverField k p) := isFinite_normalizationOverField k p
  have hnorm : IsNormal (normalizationSchemeOverField k p) :=
    Scheme.isNormal_normalizationScheme X
      (finite_irreducibleComponents_of_locallyOfFiniteType k p)
  have hfin : ∀ U : (normalizationSchemeOverField k p).Opens,
      IsCompact (U : Set (normalizationSchemeOverField k p)) →
      (irreducibleComponents U).Finite :=
    finite_irreducibleComponents_of_locallyOfFiniteType k (normalizationOverField k p ≫ p)
  obtain ⟨I, Z, hNormal, hIntegral, ⟨e⟩⟩ := (isNormal_iff_exists_iso_coproduct hfin).mp hnorm
  exact ⟨I, Z, fun i ↦ have := hIntegral i; inferInstance, hNormal, e, fun _ ↦ inferInstance⟩

/-- **Stacks Project, Tag 0BXR.** The normalization of a variety is a variety over the same
field. -/
@[stacks 0BXR "normalization_of_variety"]
public instance isVariety_normalizationOverField (k : Type u) [Field k] {X : AlgebraicGeometry.Scheme.{u}}
    (p : X ⟶ AlgebraicGeometry.Spec (.of k)) [IsVariety k p] :
    IsVariety k (normalizationOverField k p ≫ p) := by
  let hX := finite_irreducibleComponents_of_locallyOfFiniteType k p
  have hbir : IsBirational (normalizationOverField k p) :=
    Scheme.isBirational_normalization X hX
  let : AlgebraicGeometry.IsFinite (normalizationOverField k p) := isFinite_normalizationOverField k p
  let : AlgebraicGeometry.IsReduced (normalizationSchemeOverField k p) := Scheme.isReduced_normalizationScheme X hX
  let : IrreducibleSpace X :=
    ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced X).mp inferInstance).1
  have : IrreducibleSpace (normalizationSchemeOverField k p) := by
    obtain ⟨η, hη, _⟩ := hbir.bijOn.2.2 (by simp [genericPoints_eq_singleton] :
      genericPoint X ∈ genericPoints X)
    have hsingle : genericPoints (normalizationSchemeOverField k p) = {η} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨hη, fun z hz => hbir.bijOn.2.1 hz hη ?_⟩
      have hz' : normalizationOverField k p z = genericPoint X := by
        simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using hbir.bijOn.1 hz
      have hη' : normalizationOverField k p η = genericPoint X := by
        simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using hbir.bijOn.1 hη
      exact hz'.trans hη'.symm
    refine (irreducibleSpace_def _).mpr ?_
    change IsIrreducible (Set.univ : Set (normalizationSchemeOverField k p))
    rw [← genericPoints.closure (α := normalizationSchemeOverField k p), hsingle]
    exact isIrreducible_singleton.closure
  let : AlgebraicGeometry.IsIntegral (normalizationSchemeOverField k p) :=
    AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced _
  exact {}

/-- The normalization of a proper scheme over a field is proper over that field.

This is the first of the two assertions of [Stacks, Tag 0GK4]. The tag itself is carried by
`AlgebraicGeometry.isProper_and_isProjective_normalizationOverField`, which states both
assertions. -/
public theorem isProper_normalizationOverField_comp (k : Type u) [Field k] {X : AlgebraicGeometry.Scheme.{u}}
    (p : X ⟶ AlgebraicGeometry.Spec (.of k)) [AlgebraicGeometry.IsProper p] :
    AlgebraicGeometry.IsProper (normalizationOverField k p ≫ p) := by
  let : AlgebraicGeometry.LocallyOfFiniteType p := AlgebraicGeometry.IsProper.toLocallyOfFiniteType
  let := isFinite_normalizationOverField k p
  infer_instance

/-- **Stacks Project, Tag 0BXS.** The relative normalization of a scheme locally of finite type
over a field in a reduced scheme locally of finite type over the same field is finite, as soon as
the morphism between them is quasi-compact. -/
@[stacks 0BXS]
public theorem isFinite_fromNormalization_of_locallyOfFiniteType_over_field
    (k : Type u) [Field k] {X Y : AlgebraicGeometry.Scheme.{u}}
    (pX : X ⟶ AlgebraicGeometry.Spec (.of k)) (pY : Y ⟶ AlgebraicGeometry.Spec (.of k))
    (f : Y ⟶ X) (hf : f ≫ pX = pY)
    [AlgebraicGeometry.LocallyOfFiniteType pX] [AlgebraicGeometry.LocallyOfFiniteType pY]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced Y] :
    letI : AlgebraicGeometry.IsLocallyNoetherian Y := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian pY
    letI : AlgebraicGeometry.QuasiSeparated f := AlgebraicGeometry.QuasiSeparated.of_comp f (terminal.from X)
    AlgebraicGeometry.IsFinite f.fromNormalization := by
  subst pY
  let : AlgebraicGeometry.IsLocallyNoetherian Y := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian (f ≫ pX)
  let : AlgebraicGeometry.QuasiSeparated f := AlgebraicGeometry.QuasiSeparated.of_comp f (terminal.from X)
  apply isFinite_fromNormalization f (isNagataScheme_of_locallyOfFiniteType_over_field k pX)
  · intro U hU
    let : CompactSpace U := isCompact_iff_compactSpace.mp hU
    let : AlgebraicGeometry.IsNoetherian U := AlgebraicGeometry.IsNoetherian.mk
    exact AlgebraicGeometry.finite_irreducibleComponents_of_isNoetherian
  · intro x
    let := (f.residueFieldMap x.val).hom.toAlgebra
    rw [IntermediateField.fg_top_iff]
    apply RingHom.EssFiniteType.of_comp (pX.residueFieldMap (f x.val)).hom
    rw [← CommRingCat.hom_comp, ← AlgebraicGeometry.Scheme.residueFieldMap_comp]
    exact (AlgebraicGeometry.LocallyOfFiniteType.stalkMap (f ≫ pX) x.val).residueFieldMap

end AlgebraicGeometry

end
end Stacks
