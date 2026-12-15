module

public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.CurryingAnyModuleUniverse
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.TensorHomAdjunction
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.EssentiallySmallInternalHom

/-!
# The tensor–Hom adjunction for the internal Hom on an essentially small ringed site

Let `X` be a ringed site whose underlying category is essentially `w`-small, `w` being the
universe of the structure sheaf and of the modules.
`AlgebraicGeometry.RingedSite.internalHomSheafSmall` is the internal Hom of Stacks 03EM in the
module universe `w`. This file proves Stacks 03EO for it:
tensoring on the right by `L` is left adjoint to internal Hom out of `L`,

`Hom(Z ⊗_O L, K) = Hom(Z, Hom_O(L, K))`.

The existing sheaf and presheaf clauses of Stacks 03EO
(`Stacks.SheafOfModules.InternalHom.sheafTensorHomAdjunction`,
`Stacks.PresheafOfModules.InternalHom.presheafTensorHomAdjunction`) need structure sheaf and
modules in the universe `max u v` of the site, so they do not apply on the small étale site of a
scheme or an algebraic space, where the site universes are `{u + 1, u}` and modules live in `u`.

## Main definitions

* `AlgebraicGeometry.RingedSite.internalHomSheafSmallTensorHomEquiv`: the currying bijection
  `Hom(Z ⊗ L, K) ≃ Hom(Z, Hom(L, K))`, with the presheaf tensor product on the left.
* `AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction`: the adjunction
  `(sheafTensor X.O).flip.obj L ⊣ internalHomSheafSmallFunctor X L`.
* `AlgebraicGeometry.RingedSite.internalHomSheafSmallBifunctor`: the small internal Hom as a
  bifunctor `Modᵒᵖ ⥤ Mod ⥤ Mod`, whose value at `op L` is `internalHomSheafSmallFunctor X L`.

## Main results

* `AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction_counit_app_val_app`: the counit is
  evaluation on sheafified pure tensors.
* `AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction_homEquiv_app`: the
  hom-equivalence is currying on sections.

## Implementation notes

The currying maps are those of the presheaf clause of Stacks 03EO in the namespace
`Stacks.PresheafOfModules.InternalHom.AnyUniverse` (`AnyUniverse.curryGlobalMap`,
`AnyUniverse.evalAtIdLinear`, ...), which are stated in an arbitrary module universe; only the
final step, a morphism into the internal Hom presheaf, needs the universe `max u v`. Here that step
is replaced by a morphism into the descended internal Hom, conjugating by `Shrink.linearEquiv`
sectionwise (`internalHomSheafSmallSectionEquiv`).

## References

* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite MonoidalCategory
open Stacks.PresheafOfModules.InternalHom

universe u v w

namespace Stacks.PresheafOfModules.InternalHom


variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w})

/-- Global currying is natural in the target. -/
theorem curryGlobalMap_comp (F G H H' : _root_.PresheafOfModules.{w} (Oforget O))
    (b : F ⊗ G ⟶ H) (h : H ⟶ H') (U : C) (x : F.obj (op U)) :
    AnyUniverse.curryGlobalMap O F G H' (b ≫ h) U x =
      AnyUniverse.curryGlobalMap O F G H b U x ≫ (restrFun O U).map h :=
  rfl

end Stacks.PresheafOfModules.InternalHom

namespace AlgebraicGeometry.RingedSite

variable (X : Stacks.AlgebraicGeometry.RingedSite.{u, v, w}) [EssentiallySmall.{w} X.C]

section Currying

variable (Z L K : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))

/-- A section of `internalHomSheafSmall X L K` over `U`, read as a section of the internal Hom
presheaf, that is, as a morphism `L|_U ⟶ K|_U`: the `O(U)`-linear equivalence `Shrink.linearEquiv`
undoing the descent to the module universe. -/
def _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv (U : X.C) :
    (Stacks.AlgebraicGeometry.RingedSite.valOf X (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K)).obj (op U) ≃ₗ[X.O.obj.obj (op U)]
      (Stacks.internalHom X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K)).obj (op U) :=
  haveI : Small.{w} ((Stacks.internalHom X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K)).obj (op U)) :=
    Stacks.AlgebraicGeometry.RingedSite.small_internalHomSheaf_obj X L K (op U)
  Shrink.linearEquiv.{w} (X.O.obj.obj (op U))
    ((Stacks.internalHom X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K)).obj (op U))

/-- `internalHomSheafSmallSectionEquiv` commutes with restriction. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv_restrict {U U' : X.C} (k : U' ⟶ U)
    (s : (Stacks.AlgebraicGeometry.RingedSite.valOf X (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K)).obj (op U)) :
    Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K U'
        ((Stacks.AlgebraicGeometry.RingedSite.valOf X (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K)).restrictₛₗ k.op s) =
      Stacks.homRestr X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K) k (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K U s) := by
  have := Stacks.AlgebraicGeometry.RingedSite.small_internalHomSheaf_obj X L K
  exact Stacks.shrinkPresheaf_map_apply.{w, max u v} (Stacks.AlgebraicGeometry.RingedSite.internalHomSheaf X L K).val.presheaf k.op s

/-- Currying into the small internal Hom, on sections over `U`: `x ↦ (y ↦ b (x|_· ⊗ y))`. -/
def _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurryApp (b : Stacks.AlgebraicGeometry.RingedSite.valOf X Z ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L ⟶ Stacks.AlgebraicGeometry.RingedSite.valOf X K) (U : X.C) :
    (Stacks.AlgebraicGeometry.RingedSite.valOf X Z).obj (op U) →ₗ[X.O.obj.obj (op U)]
      (Stacks.AlgebraicGeometry.RingedSite.valOf X (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K)).obj (op U) :=
  (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K U).symm.toLinearMap ∘ₗ
    AnyUniverse.curryGlobalMap X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X Z) (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K) b U

/-- `internalHomSheafSmallCurryApp` commutes with restriction. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurryApp_restrict (b : Stacks.AlgebraicGeometry.RingedSite.valOf X Z ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L ⟶ Stacks.AlgebraicGeometry.RingedSite.valOf X K) {U U' : X.C}
    (k : U' ⟶ U) (x : (Stacks.AlgebraicGeometry.RingedSite.valOf X Z).obj (op U)) :
    Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurryApp X Z L K b U' ((Stacks.AlgebraicGeometry.RingedSite.valOf X Z).restrictₛₗ k.op x) =
      (Stacks.AlgebraicGeometry.RingedSite.valOf X (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K)).restrictₛₗ k.op
        (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurryApp X Z L K b U x) := by
  apply (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K U').injective
  rw [Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv_restrict]
  simp only [Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurryApp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearEquiv.apply_symm_apply]
  exact AnyUniverse.curryGlobalMap_restrict X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X Z) (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K) b k x

/-- **Currying**: a morphism `Z ⊗ L ⟶ K` of presheaves of modules becomes a morphism
`Z ⟶ Hom(L, K)` into the small internal Hom. -/
def _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry (b : Stacks.AlgebraicGeometry.RingedSite.valOf X Z ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L ⟶ Stacks.AlgebraicGeometry.RingedSite.valOf X K) :
    Z ⟶ Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K :=
  ⟨PresheafOfModules.Hom.mk
    (fun U ↦ AnyUniverse.ofGlobalHom X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X Z) (Stacks.AlgebraicGeometry.RingedSite.valOf X (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K)) U
      (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurryApp X Z L K b U.unop))
    (fun {U V} f ↦ by
      ext x
      exact Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurryApp_restrict X Z L K b f.unop x)⟩

/-- A morphism into the small internal Hom, on sections over `W`, as an `O(W)`-linear map. -/
def _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear (a : Z ⟶ Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K) (W : X.C) :
    (Stacks.AlgebraicGeometry.RingedSite.valOf X Z).obj (op W) →ₗ[X.O.obj.obj (op W)]
      (Stacks.AlgebraicGeometry.RingedSite.valOf X (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K)).obj (op W) :=
  (a.val.app (op W)).hom

/-- Uncurrying, on sections over `W`: `x ⊗ y ↦ a(x)(y)`, the value of `a(x) : L|_W ⟶ K|_W` at the
identity of the slice. -/
def _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp (a : Z ⟶ Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K) (W : X.C) :
    TensorProduct (X.O.obj.obj (op W)) ((Stacks.AlgebraicGeometry.RingedSite.valOf X Z).obj (op W)) ((Stacks.AlgebraicGeometry.RingedSite.valOf X L).obj (op W))
      →ₗ[X.O.obj.obj (op W)] (Stacks.AlgebraicGeometry.RingedSite.valOf X K).obj (op W) :=
  TensorProduct.lift ((AnyUniverse.evalAtIdLinear X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K) W).comp
    ((Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K W).toLinearMap.comp
      (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear X Z L K a W)))

/-- `internalHomSheafSmallUncurryApp` on a pure tensor. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp_tmul (a : Z ⟶ Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K) (W : X.C)
    (x : (Stacks.AlgebraicGeometry.RingedSite.valOf X Z).obj (op W)) (y : (Stacks.AlgebraicGeometry.RingedSite.valOf X L).obj (op W)) :
    Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp X Z L K a W (x ⊗ₜ y) =
      AnyUniverse.sectionOfRestr X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X K) W (𝟙 W)
        (((Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K W
          (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear X Z L K a W x)).app (op (Over.mk (𝟙 W)))).hom
          (AnyUniverse.restrSection X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) W (𝟙 W) y)) := rfl

/-- Naturality of a morphism into the small internal Hom, read in the internal Hom presheaf. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear_restrict (a : Z ⟶ Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K)
    {S S' : X.C} (k : S' ⟶ S) (x : (Stacks.AlgebraicGeometry.RingedSite.valOf X Z).obj (op S)) :
    Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K S'
        (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear X Z L K a S' ((Stacks.AlgebraicGeometry.RingedSite.valOf X Z).restrictₛₗ k.op x)) =
      Stacks.homRestr X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K) k
        (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K S
          (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear X Z L K a S x)) :=
  (congrArg (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K S')
    (PresheafOfModules.naturality_apply a.val k.op x)).trans
    (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv_restrict X L K k _)

/-- `internalHomSheafSmallUncurryApp` on a restricted section tensored with `y`, read at the slice
`k`. -/
private theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp_restrict_tmul (a : Z ⟶ Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K)
    {S S' : X.C} (k : S' ⟶ S) (x : (Stacks.AlgebraicGeometry.RingedSite.valOf X Z).obj (op S)) (y : (Stacks.AlgebraicGeometry.RingedSite.valOf X L).obj (op S')) :
    Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp X Z L K a S' ((Stacks.AlgebraicGeometry.RingedSite.valOf X Z).restrictₛₗ k.op x ⊗ₜ y) =
      AnyUniverse.sectionOfRestr X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X K) S k
        (((Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K S
          (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear X Z L K a S x)).app (op (Over.mk k))).hom
            (AnyUniverse.restrSection X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) S k y)) := by
  have hb := Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear_restrict X Z L K a k x
  have hr := AnyUniverse.homRestr_section X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K) k
    (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K S (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear X Z L K a S x))
    (𝟙 S') y
  rw [Category.id_comp] at hr
  rw [Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp_tmul, hb]
  exact hr

/-- `internalHomSheafSmallUncurryApp` commutes with restriction. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp_restrict (a : Z ⟶ Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K) {S S' : X.C}
    (k : S' ⟶ S) (x : (Stacks.AlgebraicGeometry.RingedSite.valOf X Z).obj (op S)) (y : (Stacks.AlgebraicGeometry.RingedSite.valOf X L).obj (op S)) :
    Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp X Z L K a S'
        ((Stacks.AlgebraicGeometry.RingedSite.valOf X Z).restrictₛₗ k.op x ⊗ₜ (Stacks.AlgebraicGeometry.RingedSite.valOf X L).restrictₛₗ k.op y) =
      (Stacks.AlgebraicGeometry.RingedSite.valOf X K).restrictₛₗ k.op (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp X Z L K a S (x ⊗ₜ y)) := by
  have hα := AnyUniverse.restrMorphism_nat X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K)
    (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K S (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear X Z L K a S x))
    (𝟙 S) k y
  rw [Category.comp_id] at hα
  rw [Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp_restrict_tmul, Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp_tmul]
  exact hα

/-- **Uncurrying**, inverse to `internalHomSheafSmallCurry`. -/
def _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurry (a : Z ⟶ Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K) :
    Stacks.AlgebraicGeometry.RingedSite.valOf X Z ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L ⟶ Stacks.AlgebraicGeometry.RingedSite.valOf X K :=
  PresheafOfModules.Hom.mk
    (fun W ↦ AnyUniverse.ofGlobalTensorHom X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X Z) (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K) W
      (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp X Z L K a W.unop))
    (fun {W W'} f ↦ by
      refine AnyUniverse.globalTensor_hom_ext X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X Z) (Stacks.AlgebraicGeometry.RingedSite.valOf X L) ?_
      intro x y
      exact Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp_restrict X Z L K a f.unop x y)

/-- The sections of a curried morphism, read in the internal Hom presheaf, are those of
`Stacks.PresheafOfModules.InternalHom.AnyUniverse.curryGlobalMap`. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv_curry
    (b : Stacks.AlgebraicGeometry.RingedSite.valOf X Z ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L ⟶ Stacks.AlgebraicGeometry.RingedSite.valOf X K) (U : X.C) (x : (Stacks.AlgebraicGeometry.RingedSite.valOf X Z).obj (op U)) :
    Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K U
        (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear X Z L K (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry X Z L K b) U x) =
      AnyUniverse.curryGlobalMap X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X Z) (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K) b U x :=
  (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K U).apply_symm_apply _

/-- Uncurrying undoes currying. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurry_curry (b : Stacks.AlgebraicGeometry.RingedSite.valOf X Z ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L ⟶ Stacks.AlgebraicGeometry.RingedSite.valOf X K) :
    Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurry X Z L K (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry X Z L K b) = b := by
  apply PresheafOfModules.hom_ext
  intro W
  refine AnyUniverse.globalTensor_hom_ext X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X Z) (Stacks.AlgebraicGeometry.RingedSite.valOf X L) ?_
  intro x y
  change Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp X Z L K (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry X Z L K b) W.unop
      (x ⊗ₜ y) =
    AnyUniverse.globalTensorHom X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X Z) (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K) b W.unop (x ⊗ₜ y)
  rw [Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp_tmul, Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv_curry,
    AnyUniverse.curryGlobalMap_apply, op_id, AnyUniverse.restrictₛₗ_id]

/-- Currying an uncurried morphism recovers its values on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry_uncurry_app (a : Z ⟶ Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K) (S : X.C)
    (x : (Stacks.AlgebraicGeometry.RingedSite.valOf X Z).obj (op S)) {T : X.C} (q : T ⟶ S) (y : (Stacks.AlgebraicGeometry.RingedSite.valOf X L).obj (op T)) :
    AnyUniverse.sectionOfRestr X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X K) S q
        (((Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K S (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear X Z L K
          (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry X Z L K (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurry X Z L K a)) S x)).app
            (op (Over.mk q))).hom
            (AnyUniverse.restrSection X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) S q y)) =
      AnyUniverse.sectionOfRestr X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X K) S q
        (((Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K S
          (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear X Z L K a S x)).app (op (Over.mk q))).hom
            (AnyUniverse.restrSection X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) S q y)) := by
  rw [Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv_curry, AnyUniverse.curryGlobalMap_apply]
  exact Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurryApp_restrict_tmul X Z L K a q x y

/-- Currying undoes uncurrying. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry_uncurry (a : Z ⟶ Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K) :
    Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry X Z L K (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurry X Z L K a) = a := by
  ext U x
  apply (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K U.unop).injective
  refine PresheafOfModules.hom_ext fun W ↦ ?_
  ext y
  exact Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry_uncurry_app X Z L K a U.unop x W.unop.hom y

/-- **The tensor–Hom correspondence for the small internal Hom**:
`Hom(Z ⊗ L, K) ≃ Hom(Z, Hom(L, K))`, with `Z ⊗ L` the presheaf tensor product. -/
def _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallTensorHomEquiv :
    (Stacks.AlgebraicGeometry.RingedSite.valOf X Z ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L ⟶ Stacks.AlgebraicGeometry.RingedSite.valOf X K) ≃ (Z ⟶ Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K) where
  toFun := Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry X Z L K
  invFun := Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurry X Z L K
  left_inv := Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurry_curry X Z L K
  right_inv := Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry_uncurry X Z L K

/-- The functoriality of `internalHomSheafSmallFunctor` in the second variable is postcomposition,
read in the internal Hom presheaf. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv_map
    {K' : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)} (h : K ⟶ K') (U : X.C)
    (s : (Stacks.AlgebraicGeometry.RingedSite.valOf X (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K)).obj (op U)) :
    Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K' U
        ((((Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallFunctor X L).map h).val.app (op U)).hom s) =
      Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K U s ≫ (Stacks.restrFun X.O.obj U).map (Stacks.AlgebraicGeometry.RingedSite.homOf X h) := by
  apply (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K' U).symm.injective
  refine (LinearEquiv.symm_apply_apply _ _).trans ?_
  exact congrArg ULift.down (congrArg (fun φ ↦ (φ.val.app (op U)).hom (ULift.up s))
    (Stacks.AlgebraicGeometry.RingedSite.moduleULift_map_internalHomSheafSmallFunctor_map X L h))

/-- Currying is natural in the target. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry_comp (b : Stacks.AlgebraicGeometry.RingedSite.valOf X Z ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L ⟶ Stacks.AlgebraicGeometry.RingedSite.valOf X K)
    {K' : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)} (h : K ⟶ K') :
    Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry X Z L K' (b ≫ Stacks.AlgebraicGeometry.RingedSite.homOf X h) =
      Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry X Z L K b ≫ (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallFunctor X L).map h := by
  ext U x
  apply (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K' U.unop).injective
  refine (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv_curry X Z L K' (b ≫ Stacks.AlgebraicGeometry.RingedSite.homOf X h) U.unop x).trans ?_
  refine Eq.trans ?_ (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv_map X L K h U.unop _).symm
  refine (curryGlobalMap_comp X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X Z) (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K) (Stacks.AlgebraicGeometry.RingedSite.valOf X K') b
    (Stacks.AlgebraicGeometry.RingedSite.homOf X h) U.unop x).trans ?_
  exact congrArg (· ≫ (Stacks.restrFun X.O.obj U.unop).map (Stacks.AlgebraicGeometry.RingedSite.homOf X h))
    (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv_curry X Z L K b U.unop x).symm

/-- Uncurrying is natural in the first tensor factor. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurry_comp
    {Z' : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)} (f : Z' ⟶ Z)
    (a : Z ⟶ Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K) :
    Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurry X Z' L K (f ≫ a) =
      (Stacks.AlgebraicGeometry.RingedSite.homOf X f ▷ Stacks.AlgebraicGeometry.RingedSite.valOf X L) ≫ Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurry X Z L K a := by
  apply PresheafOfModules.hom_ext
  intro W
  refine AnyUniverse.globalTensor_hom_ext X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X Z') (Stacks.AlgebraicGeometry.RingedSite.valOf X L) ?_
  intro x y
  rfl

end Currying

section Adjunction

variable [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- **Stacks 03EO for the small internal Hom.** On an essentially `w`-small ringed site, tensoring
on the right by `L` is left adjoint to `internalHomSheafSmallFunctor X L`, the internal Hom out of
`L` in the module universe `w`. The hom-equivalence is the sheafification adjunction followed by
`internalHomSheafSmallTensorHomEquiv`. -/
def _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction
    (L : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) :
    (Stacks.SheafOfModules.Tensor.sheafTensor X.O).flip.obj L ⊣ Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallFunctor X L :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Z K ↦
        ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv
          ((Stacks.AlgebraicGeometry.RingedSite.valOf X Z ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L : PresheafOfModules (Stacks.Oforget X.O.obj))) K).trans
          (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallTensorHomEquiv X Z L K)
      homEquiv_naturality_left_symm := by
        intro Z₁ Z₂ K f g
        exact (congrArg ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv
            ((Stacks.AlgebraicGeometry.RingedSite.valOf X Z₁ ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L : PresheafOfModules (Stacks.Oforget X.O.obj))) K).symm
            (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurry_comp X Z₂ L K f g)).trans
          ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv_naturality_left_symm
            (Stacks.AlgebraicGeometry.RingedSite.homOf X f ▷ Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurry X Z₂ L K g))
      homEquiv_naturality_right := by
        intro Z K K' b h
        exact (congrArg (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry X Z L K')
            ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv_naturality_right
              b h)).trans (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry_comp X Z L K _ h) }

/-- **The counit on sheafified pure tensors** is evaluation: `φ ⊗ l ↦ φ(l)`, the value at the
identity of the slice of the morphism `L|_U ⟶ K|_U` underlying `φ`. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction_counit_app_val_app
    (L K : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) (U : X.C)
    (φ : (Stacks.AlgebraicGeometry.RingedSite.valOf X (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K)).obj (op U)) (l : (Stacks.AlgebraicGeometry.RingedSite.valOf X L).obj (op U)) :
    (((Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction X L).counit.app K).val.app (op U)).hom
        ((((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.O).unit.app
          ((Stacks.AlgebraicGeometry.RingedSite.valOf X (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K) ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L :
            PresheafOfModules (Stacks.Oforget X.O.obj)))).app (op U)).hom (φ ⊗ₜ l)) =
      AnyUniverse.sectionOfRestr X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X K) U (𝟙 U)
        (((Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K U φ).app (op (Over.mk (𝟙 U)))).hom
          (AnyUniverse.restrSection X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) U (𝟙 U) l)) := by
  have h := ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv_unit
    (f := ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv
      ((Stacks.AlgebraicGeometry.RingedSite.valOf X (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K) ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L : PresheafOfModules (Stacks.Oforget X.O.obj)))
        K).symm
          (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallUncurry X (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmall X L K) L K (𝟙 _)))).symm.trans
    (Equiv.apply_symm_apply _ _)
  exact congrArg (fun c ↦ (c.app (op U)).hom (φ ⊗ₜ l)) h

/-- **The hom-equivalence on sections** is currying: `g` goes to `z ↦ (y ↦ g(z|_T ⊗ y))`. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction_homEquiv_app
    (Z L K : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))
    (g : ((Stacks.SheafOfModules.Tensor.sheafTensor X.O).flip.obj L).obj Z ⟶ K)
    (U : X.C) (z : (Stacks.AlgebraicGeometry.RingedSite.valOf X Z).obj (op U)) {T : X.C} (q : T ⟶ U) (y : (Stacks.AlgebraicGeometry.RingedSite.valOf X L).obj (op T)) :
    AnyUniverse.sectionOfRestr X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X K) U q
        (((Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K U (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear X Z L K
          ((Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction X L).homEquiv Z K g) U z)).app (op (Over.mk q))).hom
            (AnyUniverse.restrSection X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) U q y)) =
      (g.val.app (op T)).hom
        ((((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.O).unit.app
          ((Stacks.AlgebraicGeometry.RingedSite.valOf X Z ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L : PresheafOfModules (Stacks.Oforget X.O.obj)))).app (op T)).hom
            ((Stacks.AlgebraicGeometry.RingedSite.valOf X Z).restrictₛₗ q.op z ⊗ₜ y)) := by
  have h0 : (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction X L).homEquiv Z K g =
      Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallCurry X Z L K
      ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv
        ((Stacks.AlgebraicGeometry.RingedSite.valOf X Z ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L : PresheafOfModules (Stacks.Oforget X.O.obj))) K g) := by
    unfold Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction
    rw [Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  have h1 := (Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv_unit
    (X := (Stacks.AlgebraicGeometry.RingedSite.valOf X Z ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L : PresheafOfModules (Stacks.Oforget X.O.obj))) (Y := K) (f := g)
  refine (congrArg (fun α ↦ AnyUniverse.sectionOfRestr X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X K) U q
    (((Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv X L K U
      (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallApplyLinear X Z L K α U z)).app
      (op (Over.mk q))).hom (AnyUniverse.restrSection X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) U q y))) h0).trans ?_
  refine (congrArg (fun α ↦ AnyUniverse.sectionOfRestr X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X K) U q
    ((α.app (op (Over.mk q))).hom (AnyUniverse.restrSection X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X L) U q y)))
      (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallSectionEquiv_curry X Z L K
        ((Stacks.SheafOfModules.Tensor.sheafificationAdjunction X.O).homEquiv
          ((Stacks.AlgebraicGeometry.RingedSite.valOf X Z ⊗ Stacks.AlgebraicGeometry.RingedSite.valOf X L : PresheafOfModules (Stacks.Oforget X.O.obj))) K g) U z)).trans ?_
  refine (AnyUniverse.curryGlobalMap_apply X.O.obj (Stacks.AlgebraicGeometry.RingedSite.valOf X Z) (Stacks.AlgebraicGeometry.RingedSite.valOf X L) (Stacks.AlgebraicGeometry.RingedSite.valOf X K) _ U z q
    y).trans ?_
  exact congrArg (fun c ↦ (c.app (op T)).hom ((Stacks.AlgebraicGeometry.RingedSite.valOf X Z).restrictₛₗ q.op z ⊗ₜ y)) h1

/-- **The small internal Hom as a bifunctor**, contravariant in the source: its value at `L` is
`internalHomSheafSmallFunctor X L`, and its action on morphisms is the conjugate, under the
adjunctions `internalHomSheafSmallAdjunction`, of the action of the tensor product. -/
def _root_.Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallBifunctor :
    (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))ᵒᵖ ⥤
      SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O) ⥤
        SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O) where
  obj L := Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallFunctor X L.unop
  map {L L'} f := conjugateEquiv (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction X L.unop)
    (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction X L'.unop)
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w} X.O).flip.map f.unop)
  map_id L := (congrArg (conjugateEquiv (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction X L.unop)
      (Stacks.AlgebraicGeometry.RingedSite.internalHomSheafSmallAdjunction X L.unop))
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w} X.O).flip.map_id L.unop)).trans
    (conjugateEquiv_id _)
  map_comp f g := (congrArg (conjugateEquiv _ _)
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w} X.O).flip.map_comp
        g.unop f.unop)).trans
    (conjugateEquiv_comp _ _ _ _ _).symm

end Adjunction

end AlgebraicGeometry.RingedSite

end
