module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPresentations
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BoxProductLeftOperator
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.OperatorOrderPullbackOpenImmersion
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.OperatorTransportIso

/-!
# The box product of the identity with a differential operator, and of two operators

Let `a : X ⟶ S` and `b : Y ⟶ S` be morphisms of schemes. Interchanging the two factors of the
fibre product identifies `F ⊠ G = pr₁^*F ⊗ pr₂^*G` on `X ×_S Y` with the inverse image of
`G ⊠ F = pr₁^*G ⊗ pr₂^*F` on `Y ×_S X` along the symmetry isomorphism, the braiding of the tensor
product of sheaves of modules supplying the interchange of the two tensor factors. So the box
product `1 ⊠ E` of the identity of a quasi-coherent `𝒪_X`-module `F` with a differential operator
`E : G ⟶ G'` of order at most `l` on `Y/S` is the box product `E ⊠ 1` on `Y ×_S X`, read through
that identification: a differential operator of order at most `l` on `X ×_S Y / S`. Composing it
with `D ⊠ 1` gives the box product `D ⊠ E` of two finite-order differential operators, a morphism
of the category of finite-order differential operators on `X ×_S Y / S`.

## Main definitions

* `AlgebraicGeometry.pullbackSwapMor`: the symmetry `X ×_S Y ⟶ Y ×_S X` of a fibre product,
  written as the morphism induced by the two projections in the other order.
* `AlgebraicGeometry.externalTensorProductSwapIso`: the identification of `F ⊠ G` on `X ×_S Y`
  with the inverse image of `G ⊠ F` along the symmetry.
* `AlgebraicGeometry.boxOpRight`: the operator `1 ⊠ E`, as a global operator on local sections.
* `AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory.boxHomRight`: `1 ⊠ E` as a morphism
  of the category of finite-order differential operators on `X ×_S Y / S`.
* `AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory.boxHom`: the box product `D ⊠ E` of
  two morphisms of the categories of finite-order differential operators on `X/S` and on `Y/S`,
  as the composite `(1 ⊠ E) ∘ (D ⊠ 1)`.

## Main results

* `Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap_app_toTensorSheafSection`: the
  braiding of the tensor product of two sheaves of modules on a ringed space interchanges the two
  factors of a pure tensor.
* `AlgebraicGeometry.isGlobalDiffOpOfOrder_boxOpRight`: `1 ⊠ E` is a differential operator of
  order at most `l` on `X ×_S Y / S`.

## Implementation notes

The symmetry is written as `pullback.lift (pullback.snd a b) (pullback.fst a b)` rather than as
`CategoryTheory.Limits.pullbackSymmetry`, so that
`Stacks.Tag01VSPullbackTensor.pullbackLift_externalTensorProductIso` applies to it without a
rewrite; that it is an isomorphism is read off from `pullbackSymmetry`.

The transport of the operator is three conjugations and nothing else: the differential operators
of order at most `l` on `Y ×_S X / S` are those on `X ×_S Y / S` between the restrictions along
the symmetry (`AlgebraicGeometry.globalDiffOpEquivOfIso`), those are the operators between the
inverse images (`AlgebraicGeometry.globalDiffOpEquivRestrictPullback`), and conjugating by
`externalTensorProductSwapIso` moves them to operators between the box products in the original
order (`AlgebraicGeometry.globalDiffOpEquivGlobalOpCongr`). None of these changes the order, and
the composite `X ×_S Y ⟶ Y ×_S X ⟶ S` of the symmetry with the structure morphism is the
structure morphism of `X ×_S Y`, which is what makes the orders match up.

The order of a morphism of `AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory` is
quantified existentially, so `boxHomRight` names an order bound for its argument.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct MonoidalCategory
open Stacks.SheafOfModules.TensorStalkRingedSpace
open Stacks.Tag01VSPullbackTensor

universe u

namespace Stacks.SheafOfModules.TensorPresentations

-- Mathlib's symmetric monoidal structure on presheaves of `𝒪_X`-modules is keyed on
-- `𝒪_X ⋙ forget₂ CommRingCat RingCat`, while `F.val` lives in
-- `PresheafOfModules (structureSheafRing X).obj`; a goal is keyed into the typeclass
-- discrimination tree with only `@[reducible]` definitions unfolded, and `structureSheafRing`
-- is `@[instance_reducible]`, so it is not retrieved at this spelling and the tensor product of
-- the structure that is is not `presheafTensor`.  These two declarations are that same
-- structure at the index `F.val` carries; they are declared, non-instance, next door.

/-- **The braiding of a tensor product of sheaves of modules on a pure tensor.** The isomorphism
`F ⊗ G ≅ G ⊗ F` of [Stacks, Tag 01CA] carries the section coming from `m ⊗ n` to the section
coming from `n ⊗ m`. -/
theorem tensorSheafSwap_app_toTensorSheafSection (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F G : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) (m : F.val.obj (op U)) (n : G.val.obj (op U)) :
    ((tensorSheafSwap X F G).hom.val.app (op U)).hom
        (toTensorSheafSection X F G (op U) (m ⊗ₜ[X.presheaf.obj (op U)] n))
      = toTensorSheafSection X G F (op U) (n ⊗ₜ[X.presheaf.obj (op U)] m) := by
  let : MonoidalCategory (PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat)) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
  let : SymmetricCategory (PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat)) :=
    PresheafOfModulesOfCommRing.symmetricCategory (R := X.presheaf)
  exact Stacks.SheafOfModules.Tensor.unit_naturality_apply (β_ F.val G.val).hom (op U)
    (m ⊗ₜ[X.presheaf.obj (op U)] n)

end Stacks.SheafOfModules.TensorPresentations

namespace AlgebraicGeometry

section Swap

variable {X Y S : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)

/-- **The symmetry of a fibre product.** The morphism `X ×_S Y ⟶ Y ×_S X` induced by the second
and the first projection. -/
abbrev _root_.Stacks.AlgebraicGeometry.pullbackSwapMor : pullback a b ⟶ pullback b a :=
  pullback.lift (pullback.snd a b) (pullback.fst a b) pullback.condition.symm

/-- The symmetry of a fibre product is the canonical commutativity isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.pullbackSwapMor_eq : Stacks.AlgebraicGeometry.pullbackSwapMor a b = (pullbackSymmetry a b).hom := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, pullbackSymmetry_hom_comp_fst]
  · rw [pullback.lift_snd, pullbackSymmetry_hom_comp_snd]

/-- The symmetry of a fibre product is an isomorphism. -/
instance _root_.Stacks.AlgebraicGeometry.isIso_pullbackSwapMor : IsIso (Stacks.AlgebraicGeometry.pullbackSwapMor a b) :=
  Stacks.AlgebraicGeometry.pullbackSwapMor_eq a b ▸ inferInstance

/-- The symmetry of a fibre product followed by the structure morphism of `Y ×_S X` is the
structure morphism of `X ×_S Y`. -/
theorem _root_.Stacks.AlgebraicGeometry.pullbackSwapMor_comp :
    pullback.fst a b ≫ a = Stacks.AlgebraicGeometry.pullbackSwapMor a b ≫ (pullback.fst b a ≫ b) := by
  rw [← Category.assoc, pullback.lift_fst, pullback.condition]

/-- **The box product across the symmetry of a fibre product.** The box product `F ⊠ G` on
`X ×_S Y` is the inverse image along the symmetry of the box product `G ⊠ F` on `Y ×_S X`: the
braiding of the tensor product interchanges the two tensor factors, and the inverse image of a
box product along a pair of morphisms is the tensor product of the two inverse images. -/
def _root_.Stacks.AlgebraicGeometry.externalTensorProductSwapIso (F : X.Modules) (G : Y.Modules) :
    Stacks.AlgebraicGeometry.externalTensorProduct a b F G ≅
      (Scheme.Modules.pullback (Stacks.AlgebraicGeometry.pullbackSwapMor a b)).obj (Stacks.AlgebraicGeometry.externalTensorProduct b a G F) :=
  Stacks.SheafOfModules.TensorPresentations.tensorSheafSwap (pullback a b).toRingedSpace
      ((Scheme.Modules.pullback (pullback.fst a b)).obj F)
      ((Scheme.Modules.pullback (pullback.snd a b)).obj G) ≪≫
    (pullbackLift_externalTensorProductIso b a (pullback.snd a b) (pullback.fst a b)
      pullback.condition.symm G F).symm

end Swap

section

variable {X Y S : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S) (F : X.Modules) (G G' : Y.Modules)
  [F.IsQuasicoherent] [G.IsQuasicoherent] [G'.IsQuasicoherent] (l : ℕ)
  (E : Stacks.DiffOp.GlobalOp G G')
  (hE : Stacks.DiffOp.IsGlobalDiffOpOfOrder (Stacks.AlgebraicGeometry.Scheme.Hom.relativeStructureSheafMap b) l E)

/-- The box product `1 ⊠ E` of the identity with a differential operator, together with its order
bound read relative to the symmetry composed with the structure morphism of `Y ×_S X`. -/
def _root_.Stacks.AlgebraicGeometry.boxOpRightAux :
    {T : Stacks.DiffOp.GlobalOp (Stacks.AlgebraicGeometry.externalTensorProduct a b F G) (Stacks.AlgebraicGeometry.externalTensorProduct a b F G') //
      Stacks.DiffOp.IsGlobalDiffOpOfOrder
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeStructureSheafMap (Stacks.AlgebraicGeometry.pullbackSwapMor a b ≫ (pullback.fst b a ≫ b))) l T} :=
  Stacks.AlgebraicGeometry.globalDiffOpEquivGlobalOpCongr _ l (Stacks.AlgebraicGeometry.externalTensorProductSwapIso a b F G).symm
      (Stacks.AlgebraicGeometry.externalTensorProductSwapIso a b F G').symm
    (Stacks.AlgebraicGeometry.globalDiffOpEquivRestrictPullback (Stacks.AlgebraicGeometry.pullbackSwapMor a b) (pullback.fst b a ≫ b)
        (Stacks.AlgebraicGeometry.externalTensorProduct b a G F) (Stacks.AlgebraicGeometry.externalTensorProduct b a G' F) l
      (Stacks.AlgebraicGeometry.globalDiffOpEquivOfIso (Stacks.AlgebraicGeometry.pullbackSwapMor a b) (pullback.fst b a ≫ b)
          (Stacks.AlgebraicGeometry.externalTensorProduct b a G F) (Stacks.AlgebraicGeometry.externalTensorProduct b a G' F) l
        ⟨Stacks.AlgebraicGeometry.boxOpLeft b a G G' F l E hE,
          Stacks.AlgebraicGeometry.isGlobalDiffOpOfOrder_boxOpLeft_base b a G G' F l E hE⟩))

/-- **The box product `1 ⊠ E` of the identity with a differential operator.** For a differential
operator `E : G ⟶ G'` of order at most `l` on `Y/S` and a quasi-coherent `𝒪_X`-module `F`, the box
product `E ⊠ 1 : G ⊠ F ⟶ G' ⊠ F` on `Y ×_S X`, read through the identification of `F ⊠ G` with the
inverse image of `G ⊠ F` along the symmetry of the fibre product. -/
def _root_.Stacks.AlgebraicGeometry.boxOpRight :
    Stacks.DiffOp.GlobalOp (Stacks.AlgebraicGeometry.externalTensorProduct a b F G) (Stacks.AlgebraicGeometry.externalTensorProduct a b F G') :=
  (Stacks.AlgebraicGeometry.boxOpRightAux a b F G G' l E hE).val

/-- **`1 ⊠ E` is a differential operator of order at most `l` on `X ×_S Y / S`.** -/
theorem _root_.Stacks.AlgebraicGeometry.isGlobalDiffOpOfOrder_boxOpRight :
    Stacks.DiffOp.IsGlobalDiffOpOfOrder (Stacks.AlgebraicGeometry.Scheme.Hom.relativeStructureSheafMap (pullback.fst a b ≫ a)) l
      (Stacks.AlgebraicGeometry.boxOpRight a b F G G' l E hE) :=
  (Iff.of_eq (congrArg (fun m ↦ Stacks.DiffOp.IsGlobalDiffOpOfOrder
      (Stacks.AlgebraicGeometry.Scheme.Hom.relativeStructureSheafMap m) l (Stacks.AlgebraicGeometry.boxOpRight a b F G G' l E hE))
    (Stacks.AlgebraicGeometry.pullbackSwapMor_comp a b))).2 (Stacks.AlgebraicGeometry.boxOpRightAux a b F G G' l E hE).property

end

namespace FiniteOrderDifferentialOperatorCategory

variable {X Y S : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S}

/-- **The box product of the identity with a finite-order differential operator.** For an object
`F` of the category of finite-order differential operators on `X/S` and a morphism `E : G ⟶ G'` of
the category on `Y/S`, the operator `1 ⊠ E : F ⊠ G ⟶ F ⊠ G'` of the category of finite-order
differential operators on `X ×_S Y / S`. -/
def _root_.Stacks.AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory.boxHomRight (F : Stacks.AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory a)
    {G G' : Stacks.AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory b} (E : G ⟶ G') :
    Stacks.AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory.boxProductObj F G ⟶ Stacks.AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory.boxProductObj F G' :=
  ⟨Stacks.AlgebraicGeometry.boxOpRight a b F.module G.module G'.module E.property.choose E.val E.property.choose_spec,
    E.property.choose, Stacks.AlgebraicGeometry.isGlobalDiffOpOfOrder_boxOpRight a b F.module G.module G'.module
      E.property.choose E.val E.property.choose_spec⟩

/-- **The box product `D ⊠ E` of two finite-order differential operators.** For morphisms
`D : F ⟶ F'` of the category of finite-order differential operators on `X/S` and `E : G ⟶ G'` of
the category on `Y/S`, the composite `(1 ⊠ E) ∘ (D ⊠ 1) : F ⊠ G ⟶ F' ⊠ G'` of the category of
finite-order differential operators on `X ×_S Y / S`. -/
@[stacks 0G46 "the assignment on morphisms of the box product of the remark: for `D : F ⟶ F'` \
on `X/S` and `E : G ⟶ G'` on `Y/S` the operator `D ⊠ E = (1 ⊠ E) ∘ (D ⊠ 1)`, a morphism \
`F ⊠ G ⟶ F' ⊠ G'` of the category of finite-order differential operators on `X ×_S Y / S`. \
The FUNCTOR of the remark is not constructed HERE: `map_id`, `map_comp` and the bilinearity on \
morphisms are proved in `BoxProductFunctor`, and the affine description \
`(M, N) ↦ M ⊗_R N`, `(D, D') ↦ D ⊗ D'` in `BoxProductAffineDescription`"]
def _root_.Stacks.AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory.boxHom {F F' : Stacks.AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory a}
    {G G' : Stacks.AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory b} (D : F ⟶ F') (E : G ⟶ G') :
    Stacks.AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory.boxProductObj F G ⟶ Stacks.AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory.boxProductObj F' G' :=
  Stacks.AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory.boxHomLeft G D ≫ Stacks.AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory.boxHomRight F' E

end FiniteOrderDifferentialOperatorCategory

end AlgebraicGeometry

end
