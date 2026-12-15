module

public import StacksFrontier.AlgebraicGeometry.Chow.CoherentCycle.Multiplicity
public import StacksFrontier.AlgebraicGeometry.CoherentDevissageGlue.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Components
import StacksCore.Tactic.EgaSgaAttribute

/-!
# Reducing positivity of an intersection number to its top-dimensional components

[Stacks, Tag 0BES], `AlgebraicGeometry.intersectionNumber_eq_sum_topDimComponents`, writes the
intersection number of a closed subscheme `Z ⊂ X` of dimension `d` as the length-weighted sum

`(𝓛_1 ⋯ 𝓛_d · Z) = ∑_W m_W (𝓛_1 ⋯ 𝓛_d · W)`

over the top-dimensional integral components `W` of `Z`. There is at least one such component and
each weight `m_W` is positive, so the sum is positive as soon as every summand is; this is the
reduction used in the induction of [Stacks, Tag 0BEV].

## Main results

* `AlgebraicGeometry.nonempty_topDimIntegralSubscheme`: a module whose support is closed and of
  finite dimension `d` has a top-dimensional integral component.
* `AlgebraicGeometry.sheafMultiplicity_genericPt_pos`: the multiplicity of a coherent module at
  the generic point of a top-dimensional component of its support is positive.
* `AlgebraicGeometry.intersectionNumber_pos_of_pos_topDimComponents`: the reduction of
  positivity of `(𝓛_1 ⋯ 𝓛_d · Z)` to positivity of the `(𝓛_1 ⋯ 𝓛_d · W)`.

## References

* [Stacks Project, Tag 0BES](https://stacks.math.columbia.edu/tag/0BES)
* [Stacks Project, Tag 0BEV](https://stacks.math.columbia.edu/tag/0BEV)
* [Stacks Project, Tag 02QX](https://stacks.math.columbia.edu/tag/02QX)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.TopologicalSpace

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-! ### A top-dimensional component exists -/

/-- A module whose support is closed and has finite Krull dimension `d` has a top-dimensional
integral component. -/
public theorem nonempty_topDimIntegralSubscheme {X : AlgebraicGeometry.Scheme.{u}} (F : X.Modules)
    (hclosed : IsClosed (SheafOfModules.supp F)) {d : ℕ}
    (hdim : topologicalKrullDim (SheafOfModules.supp F) = (d : WithBot ℕ∞)) :
    Nonempty (TopDimIntegralSubscheme F) := by
  set S := SheafOfModules.supp F with hS
  have : FiniteDimensionalOrder (IrreducibleCloseds S) :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr (by
      refine ⟨?_, ?_⟩ <;> rw [show Order.krullDim (IrreducibleCloseds S) =
        topologicalKrullDim S from rfl, hdim]
      · simp
      · exact ne_of_lt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top d)))
  set C := (LTSeries.longestOf (IrreducibleCloseds S)).last with hC
  have hCdim : topologicalKrullDim (C : Set S) = (d : WithBot ℕ∞) :=
    (topologicalKrullDim_irreducibleCloseds C).trans
      (LTSeries.height_last_longestOf.trans hdim)
  set D : IrreducibleCloseds X := IrreducibleCloseds.map Subtype.val continuous_subtypeVal C
    with hDdef
  have hD : (D : Set X) = Subtype.val '' (C : Set S) :=
    (hclosed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp C.isClosed).closure_eq
  set I := AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal (⟨(D : Set X), D.isClosed⟩ : Closeds X) with hI
  have hsupp : (I.support : Set X) = (D : Set X) :=
    AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hirr : IrreducibleSpace I.support :=
    Subtype.irreducibleSpace (hsupp.symm ▸ D.isIrreducible)
  have : AlgebraicGeometry.IsReduced I.subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  have : IrreducibleSpace I.subscheme :=
    (I.subschemeι.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (I.range_subschemeι))).irreducibleSpace_iff.mpr hirr
  have : AlgebraicGeometry.IsIntegral I.subscheme := AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced _
  have hCsub : (D : Set X) ⊆ S := by
    rw [hD]
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  refine ⟨⟨I, inferInstance, by rw [hsupp]; exact hCsub, ?_⟩⟩
  rw [← topologicalKrullDim_support_eq, hsupp, hD, hdim]
  exact ((Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ S)).homeomorphImage
    (C : Set S)).isHomeomorph.topologicalKrullDim_eq _ ▸ hCdim

/-! ### The multiplicity at a top-dimensional component is positive -/

/-- The generic point of a top-dimensional integral component of `Supp ℱ` lies in the support of
that component. -/
public theorem genericPt_mem_support {X : AlgebraicGeometry.Scheme.{u}} {F : X.Modules}
    (W : TopDimIntegralSubscheme F) : W.genericPt ∈ (W.val.support : Set X) := by
  have := W.property.1
  rw [← W.val.range_subschemeι]
  exact ⟨_, rfl⟩

/-- The multiplicity of a coherent module at the generic point of a top-dimensional component of
its support is positive. -/
@[ega "IV 3.1.4" "partial"]
public theorem sheafMultiplicity_genericPt_pos (k : Type u) [Field k] {X : AlgebraicGeometry.Scheme.{u}}
    (f : X ⟶ AlgebraicGeometry.Spec (.of k)) [AlgebraicGeometry.LocallyOfFiniteType f] (F : X.Modules) [(Root.SheafOfModules.IsCoherent F)]
    (W : TopDimIntegralSubscheme F) : 0 < Stacks.Chow.sheafMultiplicity F W.genericPt := by
  have : AlgebraicGeometry.IsLocallyNoetherian X := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  have := W.property.1
  have hmem : W.genericPt ∈ SheafOfModules.supp F :=
    W.property.2.1 (genericPt_mem_support W)
  have himg : (Subtype.val : SheafOfModules.supp F → X) ''
      ((Subtype.val : SheafOfModules.supp F → X) ⁻¹' (W.val.support : Set X)) =
      (W.val.support : Set X) := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    exact Set.inter_eq_left.mpr W.property.2.1
  refine Stacks.Chow.sheafMultiplicity_pos_of_mem_supp F
    (Stacks.Chow.isFiniteLength_stalk_of_isGenericPoint_component_supp F
      ⟨_, mem_irreducibleComponents_preimage_support k f F W⟩ W.genericPt ?_) hmem
  rw [himg]
  exact Stacks.AlgebraicGeometry.CoherentDevissageGlue.isGenericPoint_subschemeι_genericPoint W.val

/-! ### Positivity of a weighted sum -/

/-- A finite sum of positive terms with positive integer weights over a nonempty index type is
positive. -/
public theorem finsum_pos_of_pos_of_pos {α : Type*} [Finite α] [Nonempty α]
    (m c : α → ℤ) (hm : ∀ a, 0 < m a) (hc : ∀ a, 0 < c a) : 0 < ∑ᶠ a, m a * c a := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_pos (fun a _ => mul_pos (hm a) (hc a)) Finset.univ_nonempty

/-! ### The reduction -/

/-- **Positivity of an intersection number from positivity on the top-dimensional components.**
Let `X` be proper over a field `k` and `Z ⊆ X` a closed subscheme of dimension `d`. If
`(𝓛_1 ⋯ 𝓛_d · W) > 0` for every top-dimensional integral component `W` of `Z`, then
`(𝓛_1 ⋯ 𝓛_d · Z) > 0`. -/
public theorem intersectionNumber_pos_of_pos_topDimComponents (k : Type u) [Field k]
    {X Z : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ AlgebraicGeometry.Spec (.of k)) [AlgebraicGeometry.IsProper f] (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim Z = (d : WithBot ℕ∞)) (L : Fin d → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property (L j)]
    (hpos : ∀ W : TopDimIntegralSubscheme
        ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z)),
        0 < intersectionNumber k f W.val.subschemeι d
          (topologicalKrullDim_subscheme_le_of_topDimIntegralSubscheme i hd W) L) :
    0 < intersectionNumber k f i d hd.le L := by
  have : AlgebraicGeometry.IsLocallyNoetherian X := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have hZcoh : (Root.SheafOfModules.IsCoherent (Stacks.Ample.unitModule Z)) :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (i ≫ f)
  have hFcoh : (Root.SheafOfModules.IsCoherent ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z))) :=
    isCoherent_pushforward_of_isClosedImmersion i (Stacks.Ample.unitModule Z)
  have : Finite (TopDimIntegralSubscheme
      ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z))) :=
    finite_topDimIntegralSubscheme k f _
  have hdimF : topologicalKrullDim (SheafOfModules.supp
      ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z))) =
      (d : WithBot ℕ∞) := by
    rw [Stacks.Chow.supp_pushforwardStructureSheaf i, topologicalKrullDim_range_eq i, hd]
  have : ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z)).IsFiniteType :=
    Stacks.Chow.isFiniteType_of_isCoherent _
  have : Nonempty (TopDimIntegralSubscheme
      ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj (Stacks.Ample.unitModule Z))) :=
    nonempty_topDimIntegralSubscheme _
      (SheafOfModules.isClosed_supp _) hdimF
  rw [intersectionNumber_eq_sum_topDimComponents k f i d hd L]
  exact finsum_pos_of_pos_of_pos _ _
    (fun W => sheafMultiplicity_genericPt_pos k f _ W) hpos

end AlgebraicGeometry

end
end Stacks
