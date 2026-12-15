module

public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleDerivedPushforward
public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleLocalBijectivity
public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleModuleInjectives
public import
  StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence
public import
  StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleRestrictModuleVanishing
public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleRestrictPushforward
public import StacksFrontier.AlgebraicGeometry.CohomologyAffineReduction.Basic
public import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
public import StacksFrontier.CategoryTheory.Preadditive.Injective.Adjunction

/-!
# The derived degree-zero square of `ε_a`: the composite half

Let `a : X ⟶ Y` be a morphism of schemes of a big étale site, with underlying morphism `r`, and
let `𝓕` be a quasi-coherent `𝒪_X`-module. This file constructs an isomorphism

`R ⁿ (ε_* ∘ (ε_a)_*)(𝓕ᵃ) ≅ R ⁿ r_* 𝓕`,

where `ε_* = AlgebraicGeometry.SmallEtale.restrictModule` is restriction to the small Zariski
site, taken here inside the derived functor.

## Main definitions

* `AlgebraicGeometry.SmallEtale.preservesInjectiveObjects_restrictModule`: `ε_*` preserves
  injective objects.
* `Stacks.RightDerivedSpelling.rightDerivedIsoOfNatIsoOfAdditive`:
  `CategoryTheory.Functor.rightDerivedIsoOfNatIso` with the additivity of its two functors as
  explicit arguments.

## Main results

* `AlgebraicGeometry.SmallEtale.rightDerivedCompRestrictModuleIso`:
  `R ⁿ (ε_{X*} ⋙ r_*)(𝓕ᵃ) ≅ R ⁿ r_* 𝓕`.
* `AlgebraicGeometry.SmallEtale.rightDerivedPushforwardRestrictModuleIso`: the same read on the
  other composite of the degree-zero square, `R ⁿ (ε_{Y*} ∘ (ε_a)_*)(𝓕ᵃ) ≅ R ⁿ r_* 𝓕`.

## References

* [Stacks Project, Tag 071N](https://stacks.math.columbia.edu/tag/071N)
* [Stacks Project, Tag 070S](https://stacks.math.columbia.edu/tag/070S)
* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
* [Stacks Project, Tag 0734](https://stacks.math.columbia.edu/tag/0734)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace Stacks.RightDerivedSpelling

variable {A E : Type*} [Category* A] [Category* E] [Abelian A] [Abelian E]
  [HasInjectiveResolutions A]

/-- `CategoryTheory.Functor.rightDerivedIsoOfNatIso` with the additivity of its two functors
taken as explicit arguments rather than found by instance search. -/
public def rightDerivedIsoOfNatIsoOfAdditive {F G : A ⥤ E} (hF : F.Additive) (hG : G.Additive)
    (e : F ≅ G) (n : ℕ) :
    F.rightDerived n ≅ G.rightDerived n :=
  letI := hF
  letI := hG
  CategoryTheory.Functor.rightDerivedIsoOfNatIso e n

end Stacks.RightDerivedSpelling

namespace AlgebraicGeometry.SmallEtale

section Injectives

variable (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The associated-module functor `ε^*` is additive. -/
public instance _root_.Stacks.AlgebraicGeometry.SmallEtale.additive_associatedModule : (Stacks.AlgebraicGeometry.SmallEtale.associatedModule B S hS).Additive :=
  (Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction B S hS).left_adjoint_additive

/-- `ε_*` is left exact. -/
public instance _root_.Stacks.AlgebraicGeometry.SmallEtale.preservesFiniteLimits_restrictModule :
    PreservesFiniteLimits (Stacks.AlgebraicGeometry.SmallEtale.restrictModule B S hS) :=
  have := (Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction B S hS).rightAdjoint_preservesLimits
  inferInstance

/-- `ε_*` preserves injective objects. -/
public instance _root_.Stacks.AlgebraicGeometry.SmallEtale.preservesInjectiveObjects_restrictModule :
    (Stacks.AlgebraicGeometry.SmallEtale.restrictModule B S hS).PreservesInjectiveObjects :=
  Stacks.preservesInjectiveObjects_of_isExact _ (Stacks.AlgebraicGeometry.SmallEtale.associatedModule B S hS)
    (Stacks.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction B S hS)
    ⟨Stacks.AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModule B S hS, inferInstance⟩

end Injectives

variable (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) {X Y : B.Scheme} (a : X ⟶ Y)

/-- The direct image along `ε_a` is additive. -/
public instance _root_.Stacks.AlgebraicGeometry.SmallEtale.additive_pushforward_smallEtaleStructureMapRing :
    (SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a)).Additive :=
  Stacks.SheafOfModules.pushforward_additive _

/-- The direct image along `r` is additive. -/
public instance _root_.Stacks.AlgebraicGeometry.SmallEtale.additive_pushforward_toRingCatSheafHom :
    (SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a).toRingCatSheafHom).Additive :=
  Stacks.SheafOfModules.pushforward_additive _

/-- The right-hand composite of the degree-zero square is additive. -/
public instance _root_.Stacks.AlgebraicGeometry.SmallEtale.additive_restrictModule_comp_pushforward :
    (Stacks.AlgebraicGeometry.SmallEtale.restrictModule B X.obj X.property ⋙
      SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a).toRingCatSheafHom).Additive where
  map_add := by intros; rfl

/-- The left-hand composite of the degree-zero square is additive. -/
public instance _root_.Stacks.AlgebraicGeometry.SmallEtale.additive_pushforward_comp_restrictModule :
    (SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a) ⋙
      Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).Additive where
  map_add := by intros; rfl

/-- The derived functor of `ε_{X*}` followed by `r_*` at an associated module: for `𝓕` a
quasi-coherent `𝒪_X`-module,

`R ⁿ (ε_{X*} ⋙ r_*)(𝓕ᵃ) ≅ R ⁿ r_* 𝓕`. -/
public def _root_.Stacks.AlgebraicGeometry.SmallEtale.rightDerivedCompRestrictModuleIso (n : ℕ) (𝓕 : (X.obj).Modules)
    (h𝓕 : SheafOfModules.IsQuasicoherent (R := (X.obj).ringCatSheaf) 𝓕) :
    (((Stacks.AlgebraicGeometry.SmallEtale.restrictModule B X.obj X.property ⋙
        Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).rightDerived n).obj
          ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule B X.obj X.property).obj 𝓕)) ≅
      ((Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).rightDerived n).obj 𝓕 :=
  Stacks.RightDerivedComp.objIso (Stacks.AlgebraicGeometry.SmallEtale.restrictModule B X.obj X.property)
      (injectiveResolution ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule B X.obj X.property).obj 𝓕))
      (Stacks.AlgebraicGeometry.SmallEtale.acyclic_restrictModule B X.obj X.property _
        (Stacks.AlgebraicGeometry.SmallEtale.isQuasicoherentOnSite_associatedModule_of_isQuasicoherent B X.obj X.property 𝓕 h𝓕))
      (Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)) n ≪≫
    ((Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).rightDerived n).mapIso
      (@asIso _ _ _ _ _ (Stacks.AlgebraicGeometry.SmallEtale.unitIsoOnQuasicoherent B X.obj X.property ⟨𝓕, h𝓕⟩)).symm

/-- The same identification read on the other composite of the degree-zero square, with the
restriction to the small Zariski site inside the derived functor:

`R ⁿ (ε_{Y*} ∘ (ε_a)_*)(𝓕ᵃ) ≅ R ⁿ r_* 𝓕`. -/
public def _root_.Stacks.AlgebraicGeometry.SmallEtale.rightDerivedPushforwardRestrictModuleIso (n : ℕ) (𝓕 : (X.obj).Modules)
    (h𝓕 : SheafOfModules.IsQuasicoherent (R := (X.obj).ringCatSheaf) 𝓕) :
    (((SheafOfModules.pushforward.{u} (Stacks.AlgebraicGeometry.SmallEtale.smallEtaleStructureMapRing B a) ⋙
        Stacks.AlgebraicGeometry.SmallEtale.restrictModule B Y.obj Y.property).rightDerived n).obj
          ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule B X.obj X.property).obj 𝓕)) ≅
      ((Scheme.Modules.pushforward (Stacks.AlgebraicGeometry.SmallEtale.schemeHom B a)).rightDerived n).obj 𝓕 :=
  ((Stacks.RightDerivedSpelling.rightDerivedIsoOfNatIsoOfAdditive ⟨by intros; rfl⟩
      ⟨by intros; rfl⟩ (Stacks.AlgebraicGeometry.SmallEtale.restrictModulePushforwardIso B a) n).app
      ((Stacks.AlgebraicGeometry.SmallEtale.associatedModule B X.obj X.property).obj 𝓕)) ≪≫
    Stacks.AlgebraicGeometry.SmallEtale.rightDerivedCompRestrictModuleIso B a n 𝓕 h𝓕

end AlgebraicGeometry.SmallEtale

end
