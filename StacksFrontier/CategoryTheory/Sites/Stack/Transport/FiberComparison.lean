module

public import StacksFrontier.CategoryTheory.Sites.Stack.Transport.PullbackComparison

/-!
# The fibrewise comparison, and its compatibilities

For an equivalence `e` of fibred categories over `𝒞`, this file reads
`CategoryTheory.BasedCategory.Equivalence.pullbackFiberFunctorIso` in the fibre, as an
isomorphism `pullbackFiberFunctorFiberIso` between the image under the forward functor of a
chosen pullback and the chosen pullback of the image, and proves that it is natural in the object
and compatible with iterated chosen pullbacks.

## Main definitions

* `CategoryTheory.BasedCategory.Equivalence.pullbackFiberFunctorFiberIso`, the comparison, in the
  fibre, of the image of a chosen pullback with the chosen pullback of the image.

## Main results

* `CategoryTheory.BasedCategory.Equivalence.pullbackFiberFunctorFiberIso_naturality`: the
  comparison is natural in the object.
* `CategoryTheory.BasedCategory.Equivalence.pullbackFiberFunctorFiberIso_comp`: the comparison is
  compatible with iterated chosen pullbacks.
-/

@[expose] public section

-- The declarations below relate `p` and `𝒴.p` through `BasedFunctor.comp`, whose instance
-- arguments are only found after unfolding the composite; each of them that needs this carries
-- `set_option backward.isDefEq.respectTransparency false in`.

namespace Stacks
set_option backward.isDefEq.respectTransparency false
namespace CategoryTheory
open scoped _root_.CategoryTheory

open _root_.CategoryTheory.Limits Opposite

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {𝒞 : Type u₁} [CategoryTheory.Category.{v₁} 𝒞]

namespace BasedCategory.Equivalence
open scoped _root_.CategoryTheory.BasedCategory

variable {𝒳 : CategoryTheory.BasedCategory.{v₂, u₂} 𝒞} {𝒴 : CategoryTheory.BasedCategory.{v₃, u₃} 𝒞}
  (e : BasedCategory.Equivalence 𝒳 𝒴)

-- Every declaration below is a statement about `e`, but several mention it only in their proofs.
include e

variable [𝒳.p.IsFibered] [𝒴.p.IsFibered]

open _root_.CategoryTheory.Functor

/-- `pullbackFiberFunctorIso` read in the fibre of `𝒴` over `V`: the isomorphism between the image
under `e.functor` of the chosen pullback of `x` along `f` and the chosen pullback of
`e.fiberMap x` along `f` taken in `𝒴`. -/
noncomputable def pullbackFiberFunctorFiberIso {U : 𝒞} (x : 𝒳.p.Fiber U) {V : 𝒞} (f : V ⟶ U) :
    (e.fiberMapFunctor V).obj (Functor.pullbackFiber 𝒳.p x f) ≅ Functor.pullbackFiber 𝒴.p (e.fiberMap x) f :=
  Functor.Fiber.isoMk (e.pullbackFiberFunctorIso x f) inferInstance

/-- The underlying morphism of `𝒴` of the forward direction of
`CategoryTheory.BasedCategory.Equivalence.pullbackFiberFunctorFiberIso` is the forward direction of
`CategoryTheory.BasedCategory.Equivalence.pullbackFiberFunctorIso`. -/
@[simp]
lemma fiberInclusion_map_pullbackFiberFunctorFiberIso_hom {U : 𝒞} (x : 𝒳.p.Fiber U) {V : 𝒞}
    (f : V ⟶ U) :
    Fiber.fiberInclusion.map (e.pullbackFiberFunctorFiberIso x f).hom =
      (e.pullbackFiberFunctorIso x f).hom := rfl

/-- The underlying morphism of `𝒴` of the inverse direction of
`CategoryTheory.BasedCategory.Equivalence.pullbackFiberFunctorFiberIso` is the inverse direction of
`CategoryTheory.BasedCategory.Equivalence.pullbackFiberFunctorIso`. -/
@[simp]
lemma fiberInclusion_map_pullbackFiberFunctorFiberIso_inv {U : 𝒞} (x : 𝒳.p.Fiber U) {V : 𝒞}
    (f : V ⟶ U) :
    Fiber.fiberInclusion.map (e.pullbackFiberFunctorFiberIso x f).inv =
      (e.pullbackFiberFunctorIso x f).inv := rfl

/-- The fibrewise comparison is natural: the base change of a morphism of a fibre of `𝒳` agrees
with the base change of its image in `𝒴`. -/
@[reassoc]
lemma pullbackFiberFunctorFiberIso_naturality {U : 𝒞} {x y : 𝒳.p.Fiber U} (φ : x ⟶ y) {V : 𝒞}
    (f : V ⟶ U) :
    (e.fiberMapFunctor V).map (Functor.pullbackFiberHom φ f) ≫ (e.pullbackFiberFunctorFiberIso y f).hom =
      (e.pullbackFiberFunctorFiberIso x f).hom ≫
        Functor.pullbackFiberHom ((e.fiberMapFunctor U).map φ) f := by
  refine Functor.fiber_hom_ext_of_cartesian f (IsPreFibered.pullbackMap (e.fiberMap y).property f)
    (IsPreFibered.pullbackMap.IsCartesian _ _) _ _ ?_
  simp only [map_comp, CategoryTheory.Category.assoc, fiberInclusion_map_fiberMapFunctor_map,
    fiberInclusion_map_pullbackFiberFunctorFiberIso_hom, pullbackFiberFunctorIso_hom_fac,
    Functor.pullbackFiberHom_fac, pullbackFiberFunctorIso_hom_fac_assoc]
  rw [← map_comp, ← map_comp, Functor.pullbackFiberHom_fac]

/-- The fibrewise comparison is compatible with iterated chosen pullbacks: comparing the chosen
pullback of a chosen pullback and then contracting agrees with contracting in `𝒳` and then
comparing. -/
@[reassoc]
lemma pullbackFiberFunctorFiberIso_comp {U : 𝒞} (x : 𝒳.p.Fiber U) {V Z : 𝒞} (f : V ⟶ U)
    (γ : Z ⟶ V) :
    (e.fiberMapFunctor Z).map (Functor.pullbackFiberCompIso x f γ).hom ≫
        (e.pullbackFiberFunctorFiberIso x (γ ≫ f)).hom =
      (e.pullbackFiberFunctorFiberIso (Functor.pullbackFiber 𝒳.p x f) γ).hom ≫
        Functor.pullbackFiberHom (e.pullbackFiberFunctorFiberIso x f).hom γ ≫
        (Functor.pullbackFiberCompIso (e.fiberMap x) f γ).hom := by
  refine Functor.fiber_hom_ext_of_cartesian (γ ≫
      f) (IsPreFibered.pullbackMap (e.fiberMap x).property (γ ≫ f))
    (IsPreFibered.pullbackMap.IsCartesian _ _) _ _ ?_
  simp only [map_comp, CategoryTheory.Category.assoc, fiberInclusion_map_fiberMapFunctor_map,
    fiberInclusion_map_pullbackFiberFunctorFiberIso_hom, pullbackFiberFunctorIso_hom_fac,
    Functor.pullbackFiberCompIso_hom_fac, Functor.pullbackFiberHom_fac_assoc,
    pullbackFiberFunctorIso_hom_fac_assoc]
  rw [← map_comp, ← map_comp, Functor.pullbackFiberCompIso_hom_fac]

/-- The compatibility of the fibrewise comparison with iterated chosen pullbacks, stated with the
two contractions inverted. -/
@[reassoc]
lemma pullbackFiberFunctorFiberIso_comp_inv {U : 𝒞} (x : 𝒳.p.Fiber U) {V Z : 𝒞} (f : V ⟶ U)
    (γ : Z ⟶ V) :
    (e.pullbackFiberFunctorFiberIso x (γ ≫ f)).inv ≫
        (e.fiberMapFunctor Z).map (Functor.pullbackFiberCompIso x f γ).inv ≫
        (e.pullbackFiberFunctorFiberIso (Functor.pullbackFiber 𝒳.p x f) γ).hom =
      (Functor.pullbackFiberCompIso (e.fiberMap x) f γ).inv ≫
        Functor.pullbackFiberHom (e.pullbackFiberFunctorFiberIso x f).inv γ := by
  have h := e.pullbackFiberFunctorFiberIso_comp x f γ
  rw [← CategoryTheory.cancel_epi (e.pullbackFiberFunctorFiberIso x (γ ≫ f)).hom, CategoryTheory.Iso.hom_inv_id_assoc,
    ← CategoryTheory.cancel_epi ((e.fiberMapFunctor Z).map (Functor.pullbackFiberCompIso x f γ).hom),
    ← map_comp_assoc, CategoryTheory.Iso.hom_inv_id, map_id, CategoryTheory.Category.id_comp, reassoc_of% h]
  simp only [CategoryTheory.Iso.hom_inv_id_assoc, Functor.pullbackFiberHom_hom_inv_id]
  exact (CategoryTheory.Category.comp_id _).symm

end BasedCategory.Equivalence

end CategoryTheory
end Stacks
