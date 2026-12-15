module

public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.BaseRingedSite
public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModulePullbackToSmallZariski
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedToposModulesPullbackToposGeneral
public import StacksFrontier.CategoryTheory.Sites.MorphismOfSites.TopologicalComparison
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSiteHomGeneralPushforwardSections
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSiteHomGeneralPushforwardUnderlying
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorIsoTransposeCharacterization
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparison

/-!
# The Zariski morphism of ringed topoi of a morphism of schemes

A morphism of schemes `g : X ⟶ Y` is a morphism of ringed sites
`(X_Zar, 𝒪_X) ⟶ (Y_Zar, 𝒪_Y)`: the functor is `V ↦ g⁻¹V`, a morphism of sites by Stacks 00X2,
and the structure map is `g^♯`. This file records it in the four-field form of the modules
development (`Stacks.Sheaves.RingedToposModules.RingedToposHom`), so that Stacks 03D6, 03D7 and
03EL of that development apply to it, and identifies its pushforward and pullback of modules with
the ringed-space ones.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.zariskiRingedToposModulesHom`: the four-field morphism of ringed
  topoi of the morphism of ringed sites `AlgebraicGeometry.Scheme.Hom.zariskiRingedSiteHom`.
* `AlgebraicGeometry.Scheme.Hom.zariskiPushforwardModulesIso`: its pushforward of modules is the
  ringed-space pushforward (the identity on sections,
  `zariskiPushforwardModulesIso_hom_app_val_app`).
* `AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIso`: its pullback of modules is the
  ringed-space pullback, by uniqueness of left adjoints.

## Main results

* `AlgebraicGeometry.Scheme.Hom.zariskiPushforwardModulesIso_transpose` and
  `zariskiPullbackAdjunction_transpose_val_app`: the four-field transpose of a morphism out of a
  pullback is the ringed-space transpose of the morphism precomposed with the comparison of the
  pullbacks.
* `AlgebraicGeometry.Scheme.Hom.zariskiPullbackModulesIso_inv_app_unit`: the comparison of the
  pullbacks carries the ringed-space unit image of a section to its four-field unit image.

## References

* [Stacks Project, Tag 00X2](https://stacks.math.columbia.edu/tag/00X2)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.TopologicalSpace MonoidalCategory
open scoped _root_.TensorProduct
open Stacks.Sheaves.RingedToposModules

universe u

namespace AlgebraicGeometry.Scheme.Hom
open scoped _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Hom

variable {X Y : AlgebraicGeometry.Scheme.{u}} (g : X ⟶ Y)

/-- The morphism of ringed topoi `(Sh(X_Zar), 𝒪_X) ⟶ (Sh(Y_Zar), 𝒪_Y)` of a morphism of schemes,
in the four-field form over which the modules development builds Stacks 03D6 and 03EL. -/
abbrev zariskiRingedToposModulesHom :
    Stacks.Sheaves.RingedToposModules.RingedToposHom (zariskiRingedSite X).toRingedTopos
      (zariskiRingedSite Y).toRingedTopos :=
  (zariskiRingedSiteHom g).toRingedToposHom.toRingedToposModulesHom

/-- The pushforward of modules along the Zariski morphism of ringed topoi of `g` is the
ringed-space pushforward. -/
def zariskiPushforwardModulesIso :
    pushforwardModules.{u, u, u, u, u, u} (Hom.zariskiRingedToposModulesHom g) ≅
      Stacks.RingedSpace.pushforwardFunctor g.toLRSHom.toShHom :=
  (zariskiRingedSiteHom g).pushforwardModulesToposIsoGeneral

/-- The pullback of modules along the Zariski morphism of ringed topoi of `g` is the ringed-space
pullback. -/
def zariskiPullbackModulesIso :
    (Hom.zariskiRingedToposModulesHom g).pullbackModules ≅
      Stacks.RingedSpace.pullbackFunctor g.toLRSHom.toShHom :=
  Adjunction.leftAdjointUniq
    ((pullbackAdjPushforwardModules (Hom.zariskiRingedToposModulesHom g)).ofNatIsoRight
      (Hom.zariskiPushforwardModulesIso g))
    (Stacks.RingedSpace.pullbackAdjunction g.toLRSHom.toShHom)

/-- The transpose of a morphism out of the four-field pullback, read through the two
identifications, is the transpose for the ringed-space adjunction. -/
theorem zariskiPushforwardModulesIso_transpose (M : Y.Modules)
    (N : X.Modules) (k : (Hom.zariskiRingedToposModulesHom g).pullbackModules.obj M ⟶ N) :
    (pullbackAdjPushforwardModules (Hom.zariskiRingedToposModulesHom g)).unit.app M ≫
        (pushforwardModules (Hom.zariskiRingedToposModulesHom g)).map k ≫
          (Hom.zariskiPushforwardModulesIso g).hom.app N =
      ((Stacks.RingedSpace.pullbackAdjunction g.toLRSHom.toShHom).homEquiv M N)
        ((Hom.zariskiPullbackModulesIso g).inv.app M ≫ k) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (Hom.zariskiPushforwardModulesIso g).hom.app N)
    ((pullbackAdjPushforwardModules (Hom.zariskiRingedToposModulesHom g)).homEquiv_unit M N k).symm).trans
      ?_
  exact Stacks.SheafOfModules.homEquiv_comp_hom_app_eq_homEquiv_leftAdjointUniq_inv
    (pullbackAdjPushforwardModules (Hom.zariskiRingedToposModulesHom g)) (Hom.zariskiPushforwardModulesIso g)
    (Stacks.RingedSpace.pullbackAdjunction g.toLRSHom.toShHom) M N k

/-- The identification of the two pushforwards is the identity on sections. -/
theorem zariskiPushforwardModulesIso_hom_app_val_app (N : X.Modules) (V : Y.Opensᵒᵖ)
    (z : ((pushforwardModules (Hom.zariskiRingedToposModulesHom g)).obj N).val.obj V) :
    ((Hom.zariskiPushforwardModulesIso g).hom.app N).val.app V z =
      (show N.val.obj ((Opens.map g.base).op.obj V) from z) :=
  (zariskiRingedSiteHom g).pushforwardModulesToposIsoGeneral_hom_app_val_app N V z

/-- The unit of the four-field adjunction, carried to the ringed-space pushforward, is the
ringed-space unit followed by the comparison of the two pullbacks. -/
theorem zariskiPullbackAdjunction_unit_app_comp (M : Y.Modules) :
    (pullbackAdjPushforwardModules (Hom.zariskiRingedToposModulesHom g)).unit.app M ≫
        (Hom.zariskiPushforwardModulesIso g).hom.app
          ((Hom.zariskiRingedToposModulesHom g).pullbackModules.obj M) =
      (Stacks.RingedSpace.pullbackAdjunction g.toLRSHom.toShHom).unit.app M ≫
        (Stacks.RingedSpace.pushforwardFunctor g.toLRSHom.toShHom).map
          ((Hom.zariskiPullbackModulesIso g).inv.app M) :=
  Stacks.SheafOfModules.unit_app_comp_hom_app_eq_unit_app_comp_map_leftAdjointUniq_inv
    (pullbackAdjPushforwardModules (Hom.zariskiRingedToposModulesHom g)) (Hom.zariskiPushforwardModulesIso g)
    (Stacks.RingedSpace.pullbackAdjunction g.toLRSHom.toShHom) M

/-- Morphisms into the four-field pushforward agree on sections with their composite with the
identification of the two pushforwards. -/
private theorem val_app_eq_of_comp_pushforwardModulesIso_hom_app {N : X.Modules} {P : Y.Modules}
    (f : P ⟶ (pushforwardModules (Hom.zariskiRingedToposModulesHom g)).obj N)
    (ψ : P ⟶ (Stacks.RingedSpace.pushforwardFunctor g.toLRSHom.toShHom).obj N)
    (h : f ≫ (Hom.zariskiPushforwardModulesIso g).hom.app N = ψ) (V : Y.Opensᵒᵖ) (x : P.val.obj V) :
    f.val.app V x = ψ.val.app V x := by
  exact ((Hom.zariskiPushforwardModulesIso_hom_app_val_app g N V (f.val.app V x))).symm.trans
    (congrArg (fun φ => φ.val.app V x) h)

/-- **The comparison of the two pullbacks carries the ringed-space unit image of a section to
its four-field unit image.** -/
theorem zariskiPullbackModulesIso_inv_app_unit (M : Y.Modules) (V : Y.Opensᵒᵖ) (x : M.val.obj V) :
    ((Hom.zariskiPullbackModulesIso g).inv.app M).val.app ((Opens.map g.base).op.obj V)
        (((Stacks.RingedSpace.pullbackAdjunction g.toLRSHom.toShHom).unit.app M).val.app V x) =
      ((pullbackAdjPushforwardModules (Hom.zariskiRingedToposModulesHom g)).unit.app M).val.app V x := by
  exact ((Hom.val_app_eq_of_comp_pushforwardModulesIso_hom_app g _ _
    ((Hom.zariskiPullbackAdjunction_unit_app_comp g M)) V x)).symm

/-- **The four-field transpose of a morphism out of a pullback, on sections**, is the
ringed-space transpose of the morphism precomposed with the comparison of the two pullbacks. -/
theorem zariskiPullbackAdjunction_transpose_val_app (M : Y.Modules) (N : X.Modules)
    (k : (Hom.zariskiRingedToposModulesHom g).pullbackModules.obj M ⟶ N) (V : Y.Opensᵒᵖ)
    (z : M.val.obj V) :
    ((pullbackAdjPushforwardModules (Hom.zariskiRingedToposModulesHom g)).unit.app M ≫
        (pushforwardModules (Hom.zariskiRingedToposModulesHom g)).map k).val.app V z =
      (((Stacks.RingedSpace.pullbackAdjunction g.toLRSHom.toShHom).homEquiv M N)
        ((Hom.zariskiPullbackModulesIso g).inv.app M ≫ k)).val.app V z := by
  refine (Hom.val_app_eq_of_comp_pushforwardModulesIso_hom_app g _ _) ?_ V z
  exact (Hom.zariskiPushforwardModulesIso_transpose g M N k)

end AlgebraicGeometry.Scheme.Hom

end
end Stacks
