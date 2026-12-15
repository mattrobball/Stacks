module

public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleEquiUniverseModel
public import StacksFrontier.CategoryTheory.Sites.Modules.GlobalSmulFunctoriality
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import StacksFrontier.Algebra.Homology.StrictlyPerfectApproximationLocal
public import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# Linear structures across the equi-universe model of the small étale site

Let `X` be an algebraic space and `Y` the equi-universe model of its small étale ringed site
(`AlgebraicGeometry.Space.smallEtaleModelRingedSite`), with the equivalence
`e : Mod(𝒪_X) ≌ Mod(𝒪_Y)` (`AlgebraicGeometry.Space.modulesEquivModelModules`).  A ring map
`θ : A →+* Γ(X, 𝒪_X)` induces one into `Γ(Y, 𝒪_Y)` (restriction of compatible families along the
model equivalence), hence `A`-linear structures on both module categories; this file shows that
`e` is `A`-linear and carries the structure sheaf to the structure sheaf, and records the
additivity and total-complex instances of the tensor product on `Y`.

## Main definitions

* `AlgebraicGeometry.Space.modelGlobalSectionRingHom`: `Γ(X, 𝒪_X) →+* Γ(Y, 𝒪_Y)`.
* `AlgebraicGeometry.Space.modulesEquivModelModulesUnitIso`: `e(𝒪_X) ≅ 𝒪_Y`.

## Main results

* `AlgebraicGeometry.Space.modulesEquivModelModules_map_globalSmul`: `e` carries multiplication by
  a global section to multiplication by its restriction.
* `AlgebraicGeometry.Space.modulesEquivModelModules_functor_linear`: `e` is `A`-linear.
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_functor_isContinuous

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Stacks.Cohomology.SiteModules
open scoped IsMulCommutative

universe u

namespace Stacks.SheafOfModules

universe w u₁ v₁ u₂ v₂

/-- A sheaf of rings with commutative sections stays so after reindexing along an equivalence of
sites. -/
instance isMulCommutative_reindexRing {C : Type u₁} [Category.{v₁} C] {C' : Type u₂}
    [Category.{v₂} C'] {J : GrothendieckTopology C} (J' : GrothendieckTopology C') (e : C' ≌ C)
    [e.functor.IsContinuous J' J] (R : Sheaf J RingCat.{w}) [∀ X, IsMulCommutative (R.obj.obj X)]
    (X : C'ᵒᵖ) : IsMulCommutative ((reindexRing J' e R).obj.obj X) :=
  inferInstanceAs (IsMulCommutative (R.obj.obj (op (e.functor.obj X.unop))))

end Stacks.SheafOfModules

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS F)

/-- **Global sections of `𝒪_X` restrict to global sections of the model ring.** -/
def _root_.Stacks.AlgebraicGeometry.Space.modelGlobalSectionRingHom :
    GlobalSectionRing
        (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O) →+*
      GlobalSectionRing
        (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS F hF).O) where
  toFun s := ⟨fun V => s.val (op ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS F).functor.obj V.unop)),
    fun {_ _} f => s.property ((Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS F).functor.map f.unop).op⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **The model equivalence carries multiplication by a global section to multiplication by its
restriction.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulesEquivModelModules_map_globalSmul
    (s : GlobalSectionRing
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O))
    (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS F hF) :
    (Stacks.AlgebraicGeometry.Space.modulesEquivModelModules B S hS F hF).functor.map (globalSmul _ s M) =
      globalSmul _ (Stacks.AlgebraicGeometry.Space.modelGlobalSectionRingHom B S hS F hF s)
        ((Stacks.AlgebraicGeometry.Space.modulesEquivModelModules B S hS F hF).functor.obj M) := by
  ext U x
  rfl

variable {A : Type*} [CommRing A]
  (θ : A →+* GlobalSectionRing
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O))

/-- **The model equivalence is `A`-linear**, for the linear structures induced by `θ` and by its
restriction to the model. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulesEquivModelModules_functor_linear :
    letI := Stacks.SheafOfModules.linearOver
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O) θ
    letI := Stacks.SheafOfModules.linearOver
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS F hF).O)
      ((Stacks.AlgebraicGeometry.Space.modelGlobalSectionRingHom B S hS F hF).comp θ)
    (Stacks.AlgebraicGeometry.Space.modulesEquivModelModules B S hS F hF).functor.Linear A :=
  Stacks.SheafOfModules.linear_of_map_globalSmul _ _ _ fun a M =>
    Stacks.AlgebraicGeometry.Space.modulesEquivModelModules_map_globalSmul B S hS F hF (θ a) M

/-- The model equivalence is additive. -/
instance _root_.Stacks.AlgebraicGeometry.Space.modulesEquivModelModules_functor_additive :
    (Stacks.AlgebraicGeometry.Space.modulesEquivModelModules B S hS F hF).functor.Additive where
  map_add := by intros; ext; rfl

/-- **The model equivalence carries the structure sheaf to the structure sheaf.** -/
def _root_.Stacks.AlgebraicGeometry.Space.modulesEquivModelModulesUnitIso :
    (Stacks.AlgebraicGeometry.Space.modulesEquivModelModules B S hS F hF).functor.obj
        (SheafOfModules.unit
          (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O)) ≅
      SheafOfModules.unit
        (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS F hF).O) :=
  haveI := Stacks.SheafOfModules.isIso_unitToPushforwardObjUnit
    (Fun := (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS F).functor)
    (𝟙 (Stacks.SheafOfModules.reindexRing (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS F)
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS F)
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O)))
  (asIso (SheafOfModules.unitToPushforwardObjUnit.{u}
    (F := (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS F).functor)
    (𝟙 (Stacks.SheafOfModules.reindexRing (Stacks.AlgebraicGeometry.Space.smallEtaleModelTopology B S hS F)
      (Stacks.AlgebraicGeometry.Space.smallEtaleModelEquivalence B S hS F)
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS F hF).O))))).symm

/-- Modules on the model have colimits indexed by small types. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modelModules_hasColimitsOfSize :
    HasColimitsOfSize.{0, 0} (SheafOfModules.{u}
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleModelRingedSite B S hS F hF).O)) :=
  hasColimitsOfSizeShrink.{0, 0, u, u} _

end AlgebraicGeometry.Space

end
