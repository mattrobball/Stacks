module

public import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType
public import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.CoherentKernels.FiniteSupportVanishing
public import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.DiagonalSurjection
public import StacksFrontier.AlgebraicGeometry.Modules.FiniteTypeQuotient

/-!
# The kernel of a coherence-preserving exact functor is coherent

Let `k` be a field and let `X` and `Y` be schemes of finite type over `k` with `X` separated. A
quasi-coherent kernel `𝒦` on `X ×_k Y` satisfying the two conditions of [Stacks, Tag 0FZH] is
coherent as soon as `F_𝒦(𝒪_X)` is: by [Stacks, Tag 0FZJ] it is a quotient of
`𝒪_X ⊠ F_𝒦(𝒪_X)`, which is coherent on the Noetherian scheme `X ×_k Y`. This is the coherence
step of the proof of [Stacks, Tag 0FZN].

## Main results

* `AlgebraicGeometry.CoherentKernels.isCoherent_of_integralTransformExactKernel`.

## References

* [Stacks Project, Tag 0FZN](https://stacks.math.columbia.edu/tag/0FZN)
* [Stacks Project, Tag 0FZJ](https://stacks.math.columbia.edu/tag/0FZJ)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.CoherentKernels
open scoped _root_.AlgebraicGeometry

variable (k : Type u) [Field k] (X Y : Over (AlgebraicGeometry.Spec (.of k)))

/-- **The kernel of [Stacks, Tag 0FZH] is coherent when its integral transform sends `𝒪_X` to a
coherent module.** It is a quotient of `𝒪_X ⊠ F_𝒦(𝒪_X)` by [Stacks, Tag 0FZJ], and that external
tensor product of coherent modules is coherent on the locally Noetherian scheme `X ×_k Y`. -/
theorem isCoherent_of_integralTransformExactKernel
    [AlgebraicGeometry.LocallyOfFiniteType X.hom] [AlgebraicGeometry.QuasiCompact X.hom] [AlgebraicGeometry.IsSeparated X.hom]
    [AlgebraicGeometry.LocallyOfFiniteType Y.hom]
    (K : (SheafOfModules.isQuasicoherent (Limits.pullback X.hom Y.hom).ringCatSheaf).FullSubcategory)
    (hK : integralTransformExactKernel k X Y K)
    (hO : letI : CompactSpace X.left := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace X.hom
      (Root.SheafOfModules.IsCoherent ((quasicoherentIntegralTransform k X Y K).obj
        ⟨SheafOfModules.unit X.left.ringCatSheaf,
          Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit
            X.left⟩).obj)) :
    (Root.SheafOfModules.IsCoherent K.obj) := by
  let : CompactSpace X.left := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsLocallyNoetherian X.left := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : AlgebraicGeometry.IsLocallyNoetherian (Limits.pullback X.hom Y.hom) :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian (pullback.fst X.hom Y.hom ≫ X.hom)
  obtain ⟨e, he⟩ := exists_epi_externalTensorProduct_unit k X Y K hK
  have hO' : (Root.SheafOfModules.IsCoherent (SheafOfModules.unit X.left.ringCatSheaf)) :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  have h₁ : (Root.SheafOfModules.IsCoherent ((AlgebraicGeometry.Scheme.Modules.pullback (pullback.fst X.hom Y.hom)).obj
      (SheafOfModules.unit X.left.ringCatSheaf))) :=
    isCoherent_pullback _ _
  have h₂ : (Root.SheafOfModules.IsCoherent ((AlgebraicGeometry.Scheme.Modules.pullback (pullback.snd X.hom Y.hom)).obj
      ((quasicoherentIntegralTransform k X Y K).obj
        ⟨SheafOfModules.unit X.left.ringCatSheaf,
          Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit
            X.left⟩).obj)) :=
    @isCoherent_pullback _ _ _ _ _ hO
  have hE := @AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent
    (Limits.pullback X.hom Y.hom).toRingedSpace _ _ h₁ h₂
  have : K.obj.IsQuasicoherent := K.property
  have : (externalTensorProduct X.hom Y.hom (SheafOfModules.unit X.left.ringCatSheaf)
      ((quasicoherentIntegralTransform k X Y K).obj
        ⟨SheafOfModules.unit X.left.ringCatSheaf,
          Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit
            X.left⟩).obj).IsFiniteType := hE.isFiniteType
  have : K.obj.IsFiniteType := Scheme.Modules.isFiniteType_of_epi e
  exact Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_isQuasicoherent_of_isFiniteType
    K.obj

end AlgebraicGeometry.CoherentKernels

end
end Stacks
