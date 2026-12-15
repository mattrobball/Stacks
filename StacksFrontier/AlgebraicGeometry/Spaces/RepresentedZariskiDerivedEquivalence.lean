module

public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedZariskiModuleAdjunction
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedCategory
public import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentPushforwardAdjoint
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.DerivedAdjunctionOfToposHom
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.PullbackInvertsQuasiIsoOfToposHom

/-!
# `ε^* : D_QCoh(𝒪_{X_0}) ⥤ D_QCoh(𝒪_X)` is an equivalence for a representable algebraic space

Let `X = yoneda.obj U` be the algebraic space represented by an object `U` of the big fppf site
over `S`, with underlying scheme `X_0`, and let `ε : (X_étale, 𝒪_X) ⟶ (X_{0,Zar}, 𝒪_{X_0})` be
`representedZariskiRingedToposHomRepresentedZariskiRingedToposHom`. This file proves the statement
of Stacks 071Q for `X`: the derived pullback `Lε^*`, which is computed degreewise because `ε^*` is
exact, restricts to an equivalence `D_QCoh(𝒪_{X_0}) ≌ D_QCoh(𝒪_X)` with quasi-inverse `Rε_*`.

For `E` in `D_QCoh(𝒪_X)`, represented by a K-injective complex `I`, the cohomology sheaves of
`Rε_* E = ε_* I` are `ε_* H^q(I)`
(`isIso_homologyComparison_representedZariskiModulePushforward_representedZariskiDirectImage`), so
`Rε_* E` has quasi-coherent cohomology, and the counit `ε^* Rε_* E ⟶ E` is the degreewise counit,
which is a quasi-isomorphism because the counit of `ε^* ⊣ ε_*` is invertible on quasi-coherent
modules. The unit is then invertible on `D_QCoh(𝒪_{X_0})` because `ε^*` is conservative there.

## Main results

* `AlgebraicGeometry.Space.isIso_representedZariskiDerivedPullbackComparison`: `Lε^*` is computed
  by degreewise pullback.
* `AlgebraicGeometry.Space.isIso_representedZariskiDerivedAdjunction_counit_app` and
  `AlgebraicGeometry.Space.isIso_representedZariskiDerivedAdjunction_unit_app`: the counit of
  `Lε^* ⊣ Rε_*` is invertible on `D_QCoh(𝒪_X)`, the unit on `D_QCoh(𝒪_{X_0})`.
* `AlgebraicGeometry.Space.representedZariskiQuasicoherentDerivedEquivalence`: the equivalence
  `D_QCoh(𝒪_{X_0}) ≌ D_QCoh(𝒪_X)`.
-/

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.additive_representedZariskiModulePushforward
attribute [local instance]
  Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_representedZariskiModulePushforward
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.DerivedPullbackOfToposHom
open Stacks.Cohomology.DerivedPushforward (pullbackAdjPushforwardMapHomotopy pushforwardMapHomotopy)
open Stacks.Cohomology.DerivedPushforward (derivedPushforward pushforwardOnHomotopy sourceQuasiIso)

universe u

open AlgebraicGeometry _root_.Stacks.AlgebraicGeometry.RingedToposHom Stacks.Cohomology.HypercohomologyEdge

namespace Stacks.Cohomology.DerivedPullbackOfToposHom

attribute [local instance 10000] HasDerivedCategory.standard

universe v₁ u₁ w₁ v₂ u₂ w₂

variable {X : AlgebraicGeometry.RingedSite.{u₁, v₁, w₁}} {Y : AlgebraicGeometry.RingedSite.{u₂, v₂, w₂}}
  [X.J.HasSheafCompose (forget RingCat.{w₁})] [Y.J.HasSheafCompose (forget RingCat.{w₂})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₂} RingCat.{w₂})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w₁})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w₂})]
  [HasSheafify X.J AddCommGrpCat.{w₁}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w₁}]
  [HasSheafify Y.J AddCommGrpCat.{w₂}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w₂}]
  [HasSheafify X.J (Type w₁)] [HasSheafify Y.J (Type w₂)]

attribute [local instance] pushforwardModules_preservesFiniteLimits
  pullbackModules_preservesFiniteColimits

omit [HasSheafify X.J (Type w₁)] [HasSheafify Y.J (Type w₂)] in
/-- The degreewise counit `f^* f_* I ⟶ I` of a morphism of ringed topoi becomes invertible in the
derived category when `f^*` is exact and, in every degree, the comparison
`H^n(f_* I) ⟶ f_* H^n(I)` and the counit at `H^n(I)` are isomorphisms. -/
theorem isIso_Qh_map_pullbackAdjPushforwardMapHomotopy_counit_app (f : AlgebraicGeometry.RingedToposHom X Y)
    (hf : PreservesFiniteLimits f.toModulesHom.pullbackModules)
    (I : CochainComplex
      (SheafOfModules.{w₁} ((Stacks.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))) ℤ)
    (h₁ : ∀ n, IsIso (HomologyComparison.homologyComparison (pushforwardModules f) I n))
    (h₂ : ∀ n, IsIso ((pullbackAdjPushforwardModules f).counit.app (I.homology n))) :
    IsIso (DerivedCategory.Qh.map ((pullbackAdjPushforwardMapHomotopy f).counit.app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) :=
  have := hf
  CategoryTheory.Adjunction.isIso_Qh_map_mapHomotopyCategory_counit_app_adjunctionCounitHomology
    (pullbackAdjPushforwardModules f) I
    (CategoryTheory.Adjunction.quasiIso_mapHomologicalComplex_counit_app_adjunctionCounitHomology
      (pullbackAdjPushforwardModules f) I h₁ h₂)

end Stacks.Cohomology.DerivedPullbackOfToposHom

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)

/-- The pullback `ε^*` of modules preserves finite limits. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_representedZariskiModulePullback :
    PreservesFiniteLimits
      (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U) :=
  ((exactFunctor_iff _).1
    (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullback_exact_representedZariskiPullbackExact B S hS U)).1

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_representedZariskiModulePullback

/-- The pullback `ε^*` of modules preserves finite colimits. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.preservesFiniteColimits_representedZariskiModulePullback :
    PreservesFiniteColimits
      (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U) :=
  ((exactFunctor_iff _).1
    (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullback_exact_representedZariskiPullbackExact B S hS U)).2

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.preservesFiniteColimits_representedZariskiModulePullback

/-- The pullback `ε^*` of modules is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.additive_representedZariskiModulePullback :
    (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U).Additive :=
  pullbackModules_additive
    (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U)

attribute [local instance] Stacks.AlgebraicGeometry.Space.additive_representedZariskiModulePullback

section

/-- Degreewise `ε^*` inverts quasi-isomorphisms, `ε^*` being exact. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.quasiIso_isInvertedBy_representedZariskiPullbackOnHomotopy :
    MorphismProperty.IsInvertedBy
      (quasiIsoTarget
        (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U))))
      (pullbackOnHomotopy (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U))
        (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)))
        (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U)) := by
  intro K L f hf
  obtain ⟨K₀, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  obtain ⟨L₀, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
  obtain ⟨f₀, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
  have hf' : QuasiIso f₀ := (HomotopyCategory.quotient_map_mem_quasiIso_iff f₀).1 hf
  have : QuasiIso ((Functor.mapHomologicalComplex
      (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U)
      (ComplexShape.up ℤ)).map f₀) := inferInstance
  have h₁ := (Functor.mapHomotopyCategoryFactors
    (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U)
    (ComplexShape.up ℤ)).hom.naturality f₀
  dsimp only [Functor.comp_map] at h₁
  change IsIso (DerivedCategory.Qh.map
    (((Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U).mapHomotopyCategory
      (ComplexShape.up ℤ)).map ((HomotopyCategory.quotient _ _).map f₀)))
  have h₂ : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
      ((Functor.mapHomologicalComplex
        (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U)
        (ComplexShape.up ℤ)).map f₀))) :=
    Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 this)
  rw [← IsIso.eq_comp_inv] at h₁
  rw [h₁, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The derived pullback along `ε` exists. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.hasLeftDerivedFunctor_representedZariskiPullbackOnHomotopy :
    Functor.HasLeftDerivedFunctor
      (pullbackOnHomotopy (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U))
        (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)))
        (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U))
      (quasiIsoTarget
        (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)))) :=
  Stacks.Cohomology.DerivedPullbackOfToposHom.hasLeftDerivedFunctor_pullbackOnHomotopy
    (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U))
    (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)))
    (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U)

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.hasLeftDerivedFunctor_representedZariskiPullbackOnHomotopy

/-- **`Lε^*` is computed by degreewise pullback**: the comparison of the derived pullback with
degreewise `ε^*` is an isomorphism, `ε^*` being exact. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_representedZariskiDerivedPullbackComparison :
    IsIso (derivedPullbackComparison (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U))
      (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)))
      (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U)) :=
  Functor.isIso_of_isLeftDerivedFunctor_of_inverts _ _
    (Stacks.AlgebraicGeometry.Space.quasiIso_isInvertedBy_representedZariskiPullbackOnHomotopy B S hS U)

attribute [local instance] Stacks.AlgebraicGeometry.Space.isIso_representedZariskiDerivedPullbackComparison

/-- The derived pullback `Lε^*`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullback :=
  derivedPullback (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U))
    (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)))
    (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U)

/-- **`Lε^*` is the functor `D(ε^*)` induced on derived categories by the exact functor `ε^*`.** -/
def _root_.Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullbackIso :
    Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullback B S hS U ≅
      Functor.mapDerivedCategory
        (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U) :=
  (Localization.whiskeringLeftFunctor' DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) _).preimageIso
    (@asIso _ _ _ _ (derivedPullbackComparison
      (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U))
      (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)))
      (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U))
      (Stacks.AlgebraicGeometry.Space.isIso_representedZariskiDerivedPullbackComparison B S hS U) ≪≫
      ((Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U)
        |>.mapDerivedCategoryFactorsh).symm)

/-- **The cohomology sheaves of `Lε^* K` are `ε^*` of those of `K`**, naturally in `K`. -/
def _root_.Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullbackHomologyIso (q : ℤ) :
    Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullback B S hS U ⋙ DerivedCategory.homologyFunctor _ q ≅
      DerivedCategory.homologyFunctor _ q ⋙
        Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U :=
  Functor.isoWhiskerRight (Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullbackIso B S hS U) _ ≪≫
    Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso
      (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U) q

end

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.hasLeftDerivedFunctor_representedZariskiPullbackOnHomotopy

attribute [local instance] Stacks.AlgebraicGeometry.Space.isIso_representedZariskiDerivedPullbackComparison

/-- The modules on the small étale ringed topos of a representable algebraic space are
Grothendieck abelian, at the spelling the derived direct image is formed over. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isGrothendieckAbelian_representedSpaceModules :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u}
      (Stacks.SheafOfModules.Tensor.ringSheaf.{u + 1, u, u}
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U)).O)) :=
  Stacks.AlgebraicGeometry.Space.isGrothendieckAbelian_ringedToposStructureRingSheaf B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U)

attribute [local instance] Stacks.AlgebraicGeometry.Space.isGrothendieckAbelian_representedSpaceModules

/-- The derived direct image `Rε_*`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPushforward :=
  derivedPushforward.{u, u, u, u + 1, u, u}
    (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U))
    (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)))
    (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U)

/-- **`Lε^* ⊣ Rε_*`**, Stacks 07A6 for `ε`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.representedZariskiDerivedAdjunction :
    Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullback B S hS U ⊣ Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPushforward B S hS U :=
  derivedAdjunction.{u, u + 1, u, u, u, u}
    (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U))
    (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)))
    (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U)

section

/-- The degreewise counit `ε^* ε_* I ⟶ I` becomes invertible in the derived category at a
K-injective complex with quasi-coherent cohomology. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_Qh_map_representedZariskiMapHomotopyCounit_app
    (I : CochainComplex (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpace U))) ℤ)
    (hI : I.IsKInjective) (hqc : ∀ q : ℤ, (Stacks.SheafOfModules.IsQuasicoherentOnSite (I.homology q))) :
    IsIso (DerivedCategory.Qh.map ((pullbackAdjPushforwardMapHomotopy
      (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U)).counit.app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) := by
  refine isIso_Qh_map_pullbackAdjPushforwardMapHomotopy_counit_app
    (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U)
    (Stacks.AlgebraicGeometry.Space.preservesFiniteLimits_representedZariskiModulePullback B S hS U) I ?_ ?_
  · intro q
    exact Stacks.AlgebraicGeometry.Space.isIso_homologyComparison_representedZariskiModulePushforward_representedZariskiDirectImage
      B S hS U I hI hqc q
  · intro q
    exact Stacks.AlgebraicGeometry.Space.isIso_representedZariskiModuleAdjunction_counit_app_representedZariskiModuleAdjunction
      B S hS U (I.homology q) (hqc q)

/-- The unit `ε_* I ⟶ Rε_* I` of the derived direct image is invertible at a K-injective
complex. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_representedZariskiDerivedPushforwardUnit_app_of_isKInjective
    (I : CochainComplex (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpace U))) ℤ)
    (hI : I.IsKInjective) :
    IsIso ((Functor.totalRightDerivedUnit
      (pushforwardOnHomotopy (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U))
        (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)))
        (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U))
      DerivedCategory.Qh (sourceQuasiIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U)))).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) :=
  Stacks.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective
    (pushforwardOnHomotopy (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U))
      (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)))
      (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U))
    DerivedCategory.Qh (Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPushforward B S hS U)
    (Functor.totalRightDerivedUnit _ _ _) I hI

/-- **The counit `Lε^* Rε_* E ⟶ E` is invertible at a K-injective complex with quasi-coherent
cohomology.**  By Stacks 0FPI it is the degreewise counit `ε^* ε_* I ⟶ I`, whose effect on
`H^q` is the counit of `ε^* ⊣ ε_*` at `H^q(I)` after the identification
`H^q(ε_* I) = ε_* H^q(I)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_representedZariskiDerivedAdjunction_counit_app_of_isKInjective
    (I : CochainComplex (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpace U))) ℤ)
    (hI : I.IsKInjective) (hqc : ∀ q : ℤ, (Stacks.SheafOfModules.IsQuasicoherentOnSite (I.homology q))) :
    IsIso ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedAdjunction B S hS U).counit.app
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) := by
  have hfac := derivedAdjunction_counit_fac
    (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U))
    (Y := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)))
    (Stacks.AlgebraicGeometry.Space.representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS U)
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)
  refine @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ ?_ ?_ hfac
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _
      (Stacks.AlgebraicGeometry.Space.isIso_representedZariskiDerivedPushforwardUnit_app_of_isKInjective B S hS U I hI)
  · refine IsIso.comp_isIso' ?_ ?_
    · exact NatIso.isIso_app_of_isIso _ _
    · exact Stacks.AlgebraicGeometry.Space.isIso_Qh_map_representedZariskiMapHomotopyCounit_app B S hS U I hI hqc

/-- A K-injective complex representing an object with quasi-coherent cohomology sheaves has
quasi-coherent cohomology sheaves. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_homology_of_iso
    (I : CochainComplex (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpace U))) ℤ)
    (E : DerivedCategory (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpace U))))
    (e : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I) ≅ E)
    (hE : ∀ q : ℤ, (Stacks.SheafOfModules.IsQuasicoherentOnSite ((DerivedCategory.homologyFunctor _ q).obj E))) (q : ℤ) :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite (I.homology q)) :=
  Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso
    (((HomotopyCategory.homologyFunctorFactors _ (ComplexShape.up ℤ) q).app I).symm ≪≫
      ((DerivedCategory.homologyFunctorFactorsh _ q).app _).symm ≪≫
      (DerivedCategory.homologyFunctor _ q).mapIso e).symm (hE q)

/-- **The counit `Lε^* Rε_* E ⟶ E` is invertible for every `E` with quasi-coherent cohomology
sheaves**: represent `E` by a K-injective complex. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_representedZariskiDerivedAdjunction_counit_app
    (E : DerivedCategory (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpace U))))
    (hE : ∀ q : ℤ, (Stacks.SheafOfModules.IsQuasicoherentOnSite ((DerivedCategory.homologyFunctor _ q).obj E))) :
    IsIso ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedAdjunction B S hS U).counit.app E) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := Stacks.Cohomology.UnboundedComplexes.exists_isKInjective_iso
    DerivedCategory.Qh E
  exact (NatTrans.isIso_app_iff_of_iso _ e).1
    (Stacks.AlgebraicGeometry.Space.isIso_representedZariskiDerivedAdjunction_counit_app_of_isKInjective B S hS U I hI
      (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_homology_of_iso B S hS U I E e hE))

/-- `ε^*` reflects isomorphisms between quasi-coherent `𝒪_{X_0}`-modules. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_of_isIso_representedZariskiModulePullback_map
    {F F' : (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U).Modules}
    (hF : F.IsQuasicoherent) (hF' : F'.IsQuasicoherent) (g : F ⟶ F')
    (hg : IsIso
      ((Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U).map g)) :
    IsIso g := by
  obtain ⟨g', hg'⟩ :=
    (Stacks.AlgebraicGeometry.Space.bijective_representedZariskiModulePullback_map_representedZariskiModuleAdjunction
      B S hS U hF' hF).2
      (inv ((Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U).map g))
  have hg'' : (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U).map g' =
      inv ((Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U).map g) := hg'
  refine ⟨g',
    (Stacks.AlgebraicGeometry.Space.bijective_representedZariskiModulePullback_map_representedZariskiModuleAdjunction
      B S hS U hF hF).1 ?_,
    (Stacks.AlgebraicGeometry.Space.bijective_representedZariskiModulePullback_map_representedZariskiModuleAdjunction
      B S hS U hF' hF').1 ?_⟩
  · have h₁ :=
      (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U).map_comp g g'
    rw [hg'', IsIso.hom_inv_id] at h₁
    exact h₁.trans
      ((Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U).map_id F).symm
  · have h₁ :=
      (Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U).map_comp g' g
    rw [hg'', IsIso.inv_hom_id] at h₁
    exact h₁.trans
      ((Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U).map_id F').symm

/-- **`Rε_*` carries `D_QCoh(𝒪_X)` into `D_QCoh(𝒪_{X_0})`**: at a K-injective complex `I` the
cohomology sheaves of `Rε_* I = ε_* I` are `ε_* H^q(I)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isQuasicoherent_homology_representedZariskiDerivedPushforward_obj_of_isKInjective
    (I : CochainComplex (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpace U))) ℤ)
    (hI : I.IsKInjective) (hqc : ∀ q : ℤ, (Stacks.SheafOfModules.IsQuasicoherentOnSite (I.homology q))) (q : ℤ) :
    ((DerivedCategory.homologyFunctor _ q).obj ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPushforward B S hS U).obj
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        I)))).IsQuasicoherent := by
  have hu := Stacks.AlgebraicGeometry.Space.isIso_representedZariskiDerivedPushforwardUnit_app_of_isKInjective B S hS U I hI
  have hθ :=
    Stacks.AlgebraicGeometry.Space.isIso_homologyComparison_representedZariskiModulePushforward_representedZariskiDirectImage
      B S hS U I hI hqc q
  exact ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent _)
    ((asIso (HomologyComparison.homologyComparison
        (Stacks.AlgebraicGeometry.Space.representedZariskiModulePushforwardRepresentedZariskiPullbackExact B S hS U) I q)).symm ≪≫
      ((HomotopyCategory.homologyFunctorFactors _ (ComplexShape.up ℤ) q).app _).symm ≪≫
      ((DerivedCategory.homologyFunctorFactorsh _ q).app _).symm ≪≫
      (DerivedCategory.homologyFunctor _ q).mapIso (@asIso _ _ _ _ _ hu))
    (Stacks.AlgebraicGeometry.Space.isQuasicoherent_representedZariskiModulePushforward_obj_representedZariskiModuleAdjunction
      B S hS U _ (hqc q))

/-- **`Rε_*` carries `D_QCoh(𝒪_X)` into `D_QCoh(𝒪_{X_0})`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isQuasicoherent_homology_representedZariskiDerivedPushforward_obj
    (E : DerivedCategory (SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.ringedToposStructureRingSheaf B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpace U))))
    (hE : ∀ q : ℤ, (Stacks.SheafOfModules.IsQuasicoherentOnSite ((DerivedCategory.homologyFunctor _ q).obj E))) (q : ℤ) :
    ((DerivedCategory.homologyFunctor _ q).obj
      ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPushforward B S hS U).obj E)).IsQuasicoherent := by
  obtain ⟨I, hI, ⟨e⟩⟩ := Stacks.Cohomology.UnboundedComplexes.exists_isKInjective_iso
    DerivedCategory.Qh E
  exact ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent _)
    ((DerivedCategory.homologyFunctor _ q).mapIso
      ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPushforward B S hS U).mapIso e))
    (Stacks.AlgebraicGeometry.Space.isQuasicoherent_homology_representedZariskiDerivedPushforward_obj_of_isKInjective B S hS U I hI
      (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_homology_of_iso B S hS U I E e hE) q)

/-- **`Lε^*` carries `D_QCoh(𝒪_{X_0})` into `D_QCoh(𝒪_X)`**: its cohomology sheaves are
`ε^* H^q`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_homology_representedZariskiDerivedPullback_obj
    (F : DerivedCategory (SheafOfModules.{u} ((Stacks.SheafOfModules.Tensor.ringSheaf
      (J := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)).J)
      (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)).O))))
    (hF : ∀ q : ℤ, ((DerivedCategory.homologyFunctor _ q).obj F).IsQuasicoherent) (q : ℤ) :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite ((DerivedCategory.homologyFunctor _ q).obj
      ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullback B S hS U).obj F))) :=
  Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullbackHomologyIso B S hS U q).app F).symm
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_representedZariskiModulePullback_obj_representedZariskiModuleAdjunction
      B S hS U _ (hF q))

/-- **The unit `F ⟶ Rε_* Lε^* F` is invertible for every `F` with quasi-coherent cohomology
sheaves**: by the triangle identity `Lε^*` of it is invertible, and `Lε^*` reflects
isomorphisms between objects of `D_QCoh`, `ε^*` being exact and fully faithful on
quasi-coherent modules. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_representedZariskiDerivedAdjunction_unit_app
    (F : DerivedCategory (SheafOfModules.{u} ((Stacks.SheafOfModules.Tensor.ringSheaf
      (J := (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)).J)
      (Stacks.AlgebraicGeometry.Scheme.zariskiRingedTopos (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U)).O))))
    (hF : ∀ q : ℤ, ((DerivedCategory.homologyFunctor _ q).obj F).IsQuasicoherent) :
    IsIso ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedAdjunction B S hS U).unit.app F) := by
  have hLF := Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_homology_representedZariskiDerivedPullback_obj B S hS U F hF
  have hc := Stacks.AlgebraicGeometry.Space.isIso_representedZariskiDerivedAdjunction_counit_app B S hS U _ hLF
  have ht := (Stacks.AlgebraicGeometry.Space.representedZariskiDerivedAdjunction B S hS U).left_triangle_components F
  have hm : IsIso ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullback B S hS U).map
      ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedAdjunction B S hS U).unit.app F)) := by
    have : IsIso ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullback B S hS U).map
        ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedAdjunction B S hS U).unit.app F) ≫
        (Stacks.AlgebraicGeometry.Space.representedZariskiDerivedAdjunction B S hS U).counit.app
          ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullback B S hS U).obj F)) := by
      rw [ht]; exact IsIso.id _
    exact IsIso.of_isIso_comp_right _
      ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedAdjunction B S hS U).counit.app
        ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullback B S hS U).obj F))
  refine (DerivedCategory.isIso_iff _ _).2 fun q => ?_
  have hq : IsIso ((Stacks.AlgebraicGeometry.Space.representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS U).map
      ((DerivedCategory.homologyFunctor _ q).map
        ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedAdjunction B S hS U).unit.app F))) :=
    (NatIso.isIso_map_iff (Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullbackHomologyIso B S hS U q) _).1
      (Functor.map_isIso (DerivedCategory.homologyFunctor _ q) _)
  exact Stacks.AlgebraicGeometry.Space.isIso_of_isIso_representedZariskiModulePullback_map B S hS U (hF q)
    (Stacks.AlgebraicGeometry.Space.isQuasicoherent_homology_representedZariskiDerivedPushforward_obj B S hS U _ hLF q) _ hq

/-- `Lε^* : D_QCoh(𝒪_{X_0}) ⥤ D_QCoh(𝒪_X)`. -/
def _root_.Stacks.AlgebraicGeometry.Space.representedZariskiQuasicoherentDerivedPullback :
    Stacks.Duality.quasiCoherentDerivedCategory
        (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U) ⥤
      Stacks.AlgebraicGeometry.Space.QuasicoherentDerivedCategory.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U).obj
        (Stacks.AlgebraicGeometry.Space.representedSpace U).property :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPullback B S hS U)
    (fun F => Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_homology_representedZariskiDerivedPullback_obj B S hS U F.obj
      F.property)

/-- `Rε_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_{X_0})`. -/
def _root_.Stacks.AlgebraicGeometry.Space.representedZariskiQuasicoherentDerivedPushforward :
    Stacks.AlgebraicGeometry.Space.QuasicoherentDerivedCategory.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U).obj
        (Stacks.AlgebraicGeometry.Space.representedSpace U).property ⥤
      Stacks.Duality.quasiCoherentDerivedCategory
        (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Stacks.AlgebraicGeometry.Space.representedZariskiDerivedPushforward B S hS U)
    (fun E => Stacks.AlgebraicGeometry.Space.isQuasicoherent_homology_representedZariskiDerivedPushforward_obj B S hS U E.obj
      E.property)

/-- **Stacks 071Q for a representable algebraic space**: `Lε^*` is an equivalence
`D_QCoh(𝒪_{X_0}) ≌ D_QCoh(𝒪_X)` with quasi-inverse `Rε_*`. -/
def _root_.Stacks.AlgebraicGeometry.Space.representedZariskiQuasicoherentDerivedEquivalence :
    Stacks.Duality.quasiCoherentDerivedCategory
        (Stacks.AlgebraicGeometry.Space.representedSchemeRepresentedZariskiRingedToposHom B S hS U) ≌
      Stacks.AlgebraicGeometry.Space.QuasicoherentDerivedCategory.{u, u} B S hS (Stacks.AlgebraicGeometry.Space.representedSpace U).obj
        (Stacks.AlgebraicGeometry.Space.representedSpace U).property :=
  CategoryTheory.Equivalence.mk (Stacks.AlgebraicGeometry.Space.representedZariskiQuasicoherentDerivedPullback B S hS U)
    (Stacks.AlgebraicGeometry.Space.representedZariskiQuasicoherentDerivedPushforward B S hS U)
    (NatIso.ofComponents
      (fun F => ObjectProperty.isoMk _ (@asIso _ _ _ _
        ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedAdjunction B S hS U).unit.app F.obj)
        (Stacks.AlgebraicGeometry.Space.isIso_representedZariskiDerivedAdjunction_unit_app B S hS U F.obj F.property)))
      (fun φ => ObjectProperty.hom_ext _
        ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedAdjunction B S hS U).unit.naturality φ.hom)))
    (NatIso.ofComponents
      (fun E => ObjectProperty.isoMk _ (@asIso _ _ _ _
        ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedAdjunction B S hS U).counit.app E.obj)
        (Stacks.AlgebraicGeometry.Space.isIso_representedZariskiDerivedAdjunction_counit_app B S hS U E.obj E.property)))
      (fun φ => ObjectProperty.hom_ext _
        ((Stacks.AlgebraicGeometry.Space.representedZariskiDerivedAdjunction B S hS U).counit.naturality φ.hom)))

end

end AlgebraicGeometry.Space
