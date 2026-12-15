/-
Copyright (c) 2026 Stacks Project Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotOverSpace.TwistingReading
public import StacksFrontier.AlgebraicGeometry.Quot.QuotHilbertPolynomialBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedTwistedCohomology
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedCohomologyAlongRingMap
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedTensor
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.QuasicoherentIdeal

/-!
# Hilbert polynomials with respect to the pullback of `𝒪(1)`, read on projective spaces

Let `F/X/B` be a Quot situation over `Spec ℤ` with a projective frame `X = B × ℙⁿ_ℤ`, and let
`𝓛` be the pullback of `𝒪_{ℙⁿ}(1)` to `X`.  For an object `(T, 𝒬)` of `Coh_{X/B}`, a point
`t ∈ T` and `m ∈ ℤ`, the twisted Euler characteristic of Stacks 0DNF,
`χ(X_t, 𝒬_t ⊗ 𝓛_t^{⊗ m})`, computed on the small étale site of the algebraic space `X_t`, is the
value at `m` of the Hilbert polynomial (Stacks 08AD) of the fibre over `t` of the reading of `𝒬`
on `ℙⁿ_T`.  So `Quot^P_{F/X/B}` with respect to `𝓛`
(`AlgebraicGeometry.Space.QuotSituation.hilbertPolynomialQuot`) is the subfunctor of quotients
with fibrewise Hilbert polynomial `P` on projective spaces
(`AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertSubfunctor`).

The comparison runs along `X_t ≅ h_{ℙⁿ_{κ(t)}}`: the Euler characteristic is invariant under that
isomorphism; the module `𝒬_t ⊗ 𝓛_t^{⊗ m}` becomes the associated module of
`G ⊗ 𝒪(1)^{⊗ m}` with `G` the fibre of the reading of `𝒬` (Stacks 03DX, 03EL, 01CU and the reading
of `𝓛`); its étale cohomology is the Zariski cohomology of `G ⊗ 𝒪(1)^{⊗ m}` (Stacks 03DW); and
`𝒪(1)^{⊗ m} ≅ 𝒪(m)`.

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 08AD](https://stacks.math.columbia.edu/tag/08AD)
* [Stacks Project, Tag 0DNF](https://stacks.math.columbia.edu/tag/0DNF)
* [Stacks Project, Tag 0DPB](https://stacks.math.columbia.edu/tag/0DPB)
-/

attribute [local instance] Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_twistingModule
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasWeakSheafify
attribute [local instance]
  Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasWeakSheafify_addCommGrpCat
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProjectiveQuotOverSpace

open _root_.Stacks.AlgebraicGeometry.ProjectiveQuot

universe u

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {n : ℕ}

local notation "𝒯" => Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase

/-! ### Quasi-coherence of a twisting step -/

/-- A twisting step `M ⊗ N^{⊗ m}` of a quasi-coherent module by an invertible module is
quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_twistStep (Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase)
    (N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z.obj Z.property)
    [hN : Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structurePresheaf B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase Z.obj)
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase
        B.contains_integerBase Z.obj Z.property).O).property N]
    (m : ℤ) (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z.obj Z.property)
    (hM : (Stacks.SheafOfModules.IsQuasicoherentOnSite M)) :
    (Stacks.SheafOfModules.IsQuasicoherentOnSite (Stacks.AlgebraicGeometry.Space.twistStep B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z.obj Z.property N m
        M)) :=
  Stacks.SheafOfModules.DerivedTensorProduct.isQuasicoherentOnSite_sheafTensor
    (X := Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z.obj Z.property) M _ hM
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isInvertible B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z _
      (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
        (Stacks.AlgebraicGeometry.Space.isInvertible_invertibleTensorPower B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase Z.obj
            Z.property
          N m)))

/-! ### The twisted module on a fibre, read on `ℙⁿ_{κ(t)}` -/

section Fibre

variable {D : Stacks.AlgebraicGeometry.Space.QuotSituation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase} (E : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.ProjectiveFrame B n D)
  (A : Stacks.AlgebraicGeometry.Space.CoherentObject D.toCoherentSituation) (t : A.testScheme)

/-- `ℙⁿ_{κ(t)}`, as an object of the site, for a point `t` of the test scheme of `A`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase :=
  projectiveSite B n (A.pointScheme t)

/-- The associated module of Stacks 03DX on the algebraic space of `ℙⁿ_{κ(t)}`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreAssociated :
    ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).Modules ⥤
      SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.representedStructureRingSheaf B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)) :=
  Stacks.AlgebraicGeometry.SmallEtale.associatedModule (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
      ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t).left.property ⋙
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).functor

/-- The fibre `𝒬_t` of the module of `A` is quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_fibreModule : (Stacks.SheafOfModules.IsQuasicoherentOnSite (A.fibreModule t)) :=
  Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase _ _ A.quasicoherent

/-- `𝓛_t`, the pullback of `𝓛` to the fibre `X_t`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwisting : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    (A.fibreSpace t).obj (A.fibreSpace t).property :=
  (Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    (D.sourceProjection (A.pointTest t))).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistingModule E)

/-- `𝓛_t` is an invertible module on the fibre `X_t`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwisting :
    Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structurePresheaf B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase (D.space (A.pointTest t)).obj)
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase
        B.contains_integerBase (D.space (A.pointTest t)).obj
            (D.space (A.pointTest t)).property).O).property
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwisting E A t) :=
  Stacks.AlgebraicGeometry.Space.stacksIsInvertible_modulePullback_obj B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ _

attribute [local instance] Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwisting

/-- `𝓛_t` is invertible, in the spelling of `AlgebraicGeometry.Space.CoherentObject.fibreSpace`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwisting' :
    Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structurePresheaf B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase (A.fibreSpace t).obj)
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase
        B.contains_integerBase (A.fibreSpace t).obj (A.fibreSpace t).property).O).property
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwisting E A t) :=
  Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwisting E A t

attribute [local instance] Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwisting'

/-- `𝓛` is invertible, in the spelling of the coherent situation underlying `D`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_twistingModule' :
    Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structurePresheaf B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase D.toCoherentSituation.X.obj)
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase
        B.contains_integerBase D.toCoherentSituation.X.obj
            D.toCoherentSituation.X.property).O).property
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistingModule E) :=
  Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_twistingModule E

attribute [local instance] Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_twistingModule'

/-- `𝒪(1)` on `ℙⁿ_{κ(t)}` is invertible. -/
instance _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwistingSheaf :
    Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).presheaf
      ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).ringCatSheaf.property
      (twistingSheaf n ((𝒯).obj (A.pointScheme t)) 1) :=
  Stacks.AlgebraicGeometry.ProjTwistTensorPow.isInvertibleModule_twistOver n _ 1

/-- `𝒪(1)` on `ℙⁿ_{κ(t)}` is invertible, in the spelling of Stacks 01CU. -/
instance _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.stacksIsInvertible_fibreTwistingSheaf :
    Stacks.SheafOfModules.IsInvertible ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).presheaf
      ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).ringCatSheaf.property
      (twistingSheaf n ((𝒯).obj (A.pointScheme t)) 1) :=
  Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwistingSheaf A t)

/-- `𝓛_t` read on the algebraic space of `ℙⁿ_{κ(t)}`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwistingRead : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).obj (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).property :=
  (Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)).hom).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwisting E A t)

/-- `𝓛_t` read on the algebraic space of `ℙⁿ_{κ(t)}` is an invertible module. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwistingRead :
    Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structurePresheaf B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).obj)
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase
        B.contains_integerBase (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).obj
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).property).O).property
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwistingRead E A t) :=
  Stacks.AlgebraicGeometry.Space.stacksIsInvertible_modulePullback_obj B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ _
    (hM := Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwisting E A t)

attribute [local instance] Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwistingRead

/-- `𝓛_t` read on `h_{ℙⁿ_{κ(t)}}` is invertible, in the spelling of the represented space. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwistingRead' :
    Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structurePresheaf B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase (yoneda.obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)))
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase
        B.contains_integerBase (yoneda.obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t))
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
            (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t))).O).property
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwistingRead E A t) :=
  Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwistingRead E A t

attribute [local instance] Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwistingRead'

/-- `𝒬_t` on the algebraic space of `ℙⁿ_{κ(t)}` is the associated module of its reading. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreModuleReadIso :
    (Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)).hom).obj (A.fibreModule t) ≅
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreAssociated A t).obj ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E (A.pointTest t)).obj (A.fibreModule t)) :=
  haveI := isIso_zariskiAdjunction_counit_app (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)
    ((Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)).hom).obj (A.fibreModule t))
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_modulePullback_spaceIso E _ _ (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_fibreModule A t))
  (asIso ((zariskiAdjunction B (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).counit.app
    ((Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)).hom).obj (A.fibreModule t)))).symm

/-- `𝓛_t` on the algebraic space of `ℙⁿ_{κ(t)}` is the associated module of `𝒪(1)`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwistingReadIso :
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreAssociated A t).obj (twistingSheaf n ((𝒯).obj (A.pointScheme t)) 1) ≅
      Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwistingRead E A t :=
  (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreAssociated A t).mapIso (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingTwistingModuleIso E (A.pointTest t)).symm ≪≫
    @asIso _ _ _ _ ((zariskiAdjunction B (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).counit.app
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwistingRead E A t))
      (isIso_zariskiAdjunction_counit_app (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwistingRead E A t)
        (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isInvertible B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ _
          (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
            (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwistingRead E A t))))

/-- The reading `G` of `𝒬_t` on `ℙⁿ_{κ(t)}`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreReading : ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).Modules :=
  (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E (A.pointTest t)).obj (A.fibreModule t)

/-- `G ⊗ 𝒪(1)^{⊗ m}` on `ℙⁿ_{κ(t)}`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreReadingTwist (m : ℤ) : ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).presheaf
        (forget₂ CommRingCat RingCat) ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).ringCatSheaf.property⟩).obj
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreReading E A t)).obj
    (Stacks.SheafOfModules.Invertible.tensorPower ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).presheaf
      ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).ringCatSheaf.property
      (twistingSheaf n ((𝒯).obj (A.pointScheme t)) 1) m)

/-- **`𝒬_t ⊗ 𝓛_t^{⊗ m}`, carried to the algebraic space of `ℙⁿ_{κ(t)}`, is the associated module
of `G ⊗ 𝒪(1)^{⊗ m}`** (Stacks 03EL, 01CU, 03DX). -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwistStepIso (m : ℤ) :
    (Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)).hom).obj
        (Stacks.AlgebraicGeometry.Space.twistStep B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (A.fibreSpace t).obj
          (A.fibreSpace t).property (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwisting E A t) m (A.fibreModule t)) ≅
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreAssociated A t).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreReadingTwist E A t m) :=
  Stacks.AlgebraicGeometry.Space.modulePullbackSheafTensorIso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)).hom (A.fibreModule t)
      (Stacks.AlgebraicGeometry.Space.invertibleTensorPower B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (A.fibreSpace t).obj
        (A.fibreSpace t).property (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwisting E A t) m) ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).obj
            (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).property).O).obj
        ((Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
          (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)).hom).obj (A.fibreModule t))).mapIso
      (Stacks.AlgebraicGeometry.Space.modulePullbackInvertibleTensorPowerIso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)).hom (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwisting E A t) m) ≪≫
    Stacks.AlgebraicGeometry.Space.twistStepIso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).obj (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).property
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwistingRead E A t) m (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreModuleReadIso E A t) ≪≫
    (Stacks.AlgebraicGeometry.Space.representedAssociatedModuleTwistStepIso B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t) (twistingSheaf n ((𝒯).obj (A.pointScheme t)) 1)
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwistingRead E A t) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwistingReadIso E A t) m (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreReading E A t)).symm

/-- **`𝒪(1)^{⊗ m} ≅ 𝒪(m)` on `ℙⁿ_{κ(t)}`** (Stacks 01CU and 01MN), in the spelling of the
twists of `AlgebraicGeometry.ProjectiveQuot.twist`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTensorPowerIso (m : ℤ) :
    Stacks.SheafOfModules.Invertible.tensorPower ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).presheaf
        ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).ringCatSheaf.property
        (twistingSheaf n ((𝒯).obj (A.pointScheme t)) 1) m ≅
      twistingSheaf n ((𝒯).obj (A.pointScheme t)) m :=
  Stacks.PowerFamilyBridge.tensorPowerModuleIso (Stacks.AlgebraicGeometry.projectiveSpaceOver n ((𝒯).obj (A.pointScheme t)))
      (twistingSheaf n ((𝒯).obj (A.pointScheme t)) 1) m ≪≫
    Stacks.AlgebraicGeometry.ProjTwistTensorPow.tensorPowModuleProjectiveTwistIso n _ m

/-- **`G ⊗ 𝒪(1)^{⊗ m}` is the twist `F_t(m)` of the fibre `F_t` of the reading `F` of the module of
`A` on `ℙⁿ_T`**: the reading of `𝒬_t` is the fibre of the reading of `𝒬`. -/
def _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreReadingTwistIso (m : ℤ) :
    Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreReadingTwist E A t m ≅ Stacks.AlgebraicGeometry.projectiveTwist n (fibre t ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E A.T).obj A.F)) m :=
  Stacks.SheafOfModules.Invertible.tensorProductIso ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).presheaf
    ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).ringCatSheaf.property
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.readingPullbackIso E (A.pointTestHom t) A.F A.quasicoherent) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTensorPowerIso A t m)

/-! ### Euler characteristics -/

/-- The ring map `κ(t) ⟶ Γ(ℙⁿ_{κ(t)}, 𝒪)` read on the algebraic space of `ℙⁿ_{κ(t)}`: through the
structure morphism to `Spec κ(t)`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSpaceFieldHom : A.testScheme.residueField t →+*
    Stacks.Cohomology.SiteModules.GlobalSectionRing
      ((Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase
        B.contains_integerBase (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).obj
          (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).property).O)) :=
  (Stacks.AlgebraicGeometry.Space.globalSectionsRingHom B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ _
      (Stacks.AlgebraicGeometry.schemeSpaceMap (projectiveSiteStructure B n (A.pointScheme t))).hom).comp
    (Scheme.ΓSpecIso (.of (A.testScheme.residueField t))).inv.hom

/-- **The twisted Euler characteristic with respect to `𝓛` is an Euler characteristic on the
algebraic space of `ℙⁿ_{κ(t)}`**: move along `h_{ℙⁿ_{κ(t)}} ≅ X_t`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistedEuler_twistingModule_eq (m : ℤ) :
    A.twistedEuler (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistingModule E) t m =
      Stacks.AlgebraicGeometry.Space.eulerCharacteristicAlong B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).obj (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).property
        (A.testScheme.residueField t) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSpaceFieldHom A t)
        ((Stacks.AlgebraicGeometry.Space.modulePullback B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
          (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)).hom).obj
          (Stacks.AlgebraicGeometry.Space.twistStep B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (A.fibreSpace t).obj
            (A.fibreSpace t).property (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwisting E A t) m (A.fibreModule t))) := by
  have hproj : (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)).inv.hom ≫
      (Stacks.AlgebraicGeometry.schemeSpaceMap (projectiveSiteStructure B n (A.pointScheme t))).hom =
        (D.toCoherentSituation.projection (A.pointTest t)).hom :=
    have h : (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)).inv ≫
        Stacks.AlgebraicGeometry.schemeSpaceMap (projectiveSiteStructure B n (A.pointScheme t)) =
          D.projection (A.pointTest t) :=
      (Iso.inv_comp_eq _).mpr (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso_hom_projection E (A.pointTest t)).symm
    congrArg (fun k => k.hom) h
  have hc : Stacks.AlgebraicGeometry.Space.GlobalSectionRingHomsCompatible B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)).inv
      (Stacks.AlgebraicGeometry.Space.relativelyRepresentable_of_isAffineHom B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _
        (Stacks.AlgebraicGeometry.Space.isAffineHom_of_isIso (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)).inv.hom))
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSpaceFieldHom A t) (A.fibreFieldHom t) := by
    unfold Stacks.AlgebraicGeometry.Space.CoherentObject.fibreFieldHom
    rw [← hproj]
    exact Stacks.AlgebraicGeometry.Space.globalSectionRingHomsCompatible_globalSectionsRingHom B Stacks.AlgebraicGeometry.integerBase
      B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)).inv _ _ _
  have h0 := Stacks.AlgebraicGeometry.Space.CoherentObject.twistedEuler_eq_fibreTensorPower (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistingModule E) A t m
  have h3 : ((Stacks.SheafOfModules.Tensor.sheafTensor
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (A.fibreSpace t).obj
        (A.fibreSpace t).property).O).obj (A.fibreModule t)).obj
      (Stacks.AlgebraicGeometry.Space.invertibleTensorPower B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (A.fibreSpace t).obj
        (A.fibreSpace t).property (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwisting E A t) m) =
      Stacks.AlgebraicGeometry.Space.twistStep B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (A.fibreSpace t).obj
            (A.fibreSpace t).property (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwisting E A t) m (A.fibreModule t) := rfl
  have h4 : A.twistedEuler (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistingModule E) t m =
      Stacks.AlgebraicGeometry.Space.eulerCharacteristicAlong B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (A.fibreSpace t).obj (A.fibreSpace t).property (A.testScheme.residueField
            t) (A.fibreFieldHom t)
        (((Stacks.SheafOfModules.Tensor.sheafTensor
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (A.fibreSpace t).obj
        (A.fibreSpace t).property).O).obj (A.fibreModule t)).obj
      (Stacks.AlgebraicGeometry.Space.invertibleTensorPower B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (A.fibreSpace t).obj
        (A.fibreSpace t).property (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwisting E A t) m)) := h0
  rw [h3] at h4
  exact h4.trans (Stacks.AlgebraicGeometry.Space.eulerCharacteristicAlong_modulePullback_of_iso
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)) _ _ _ hc _
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_twistStep _ _ m _ (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_fibreModule A t))).symm

/-- The twisted Euler characteristic with respect to `𝓛` is the Euler characteristic of the
associated module of `G ⊗ 𝒪(1)^{⊗ m}` on the algebraic space of `ℙⁿ_{κ(t)}`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistedEuler_twistingModule_eq_associated (m : ℤ) :
    A.twistedEuler (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistingModule E) t m =
      Stacks.AlgebraicGeometry.Space.eulerCharacteristicAlong B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).obj (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).property
        (A.testScheme.residueField t) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSpaceFieldHom A t)
        ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreAssociated A t).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreReadingTwist E A t m)) :=
  (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistedEuler_twistingModule_eq E A t m).trans
    (Stacks.AlgebraicGeometry.Space.eulerCharacteristicAlong_congr B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase _ _ _ _
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreTwistStepIso E A t m))

/-- The ring map `κ(t) ⟶ Γ(ℙⁿ_{κ(t)}, 𝒪)` of `AlgebraicGeometry.cohomologyOverField`. -/
abbrev _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreZariskiFieldHom : A.testScheme.residueField t →+*
    ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).ringCatSheaf.obj.obj (Opposite.op ⊤) :=
  ((Scheme.ΓSpecIso (.of (A.testScheme.residueField t))).inv ≫
    (Stacks.AlgebraicGeometry.projectiveSpaceOverRing n (.of (A.testScheme.residueField t)) ↘
      Spec (.of (A.testScheme.residueField t))).appLE ⊤ ⊤ (by simp)).hom

/-- The structure morphism of `ℙⁿ_{κ(t)}`, through the identity chart, is the structure
morphism. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.chartToScheme_idChart_projectiveSiteStructure :
    Stacks.AlgebraicGeometry.Space.chartToScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).obj
        (Stacks.AlgebraicGeometry.schemeSpaceMap (projectiveSiteStructure B n (A.pointScheme t))).hom
        (Stacks.AlgebraicGeometry.Space.idChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)) =
      projectiveSiteStructure B n (A.pointScheme t) := by
  apply Yoneda.fullyFaithful.map_injective
  simp only [Stacks.AlgebraicGeometry.Space.chartToScheme, Functor.FullyFaithful.map_preimage]
  exact Category.id_comp _

/-- **The two readings of a scalar of `κ(t)` agree on the open `⊤`**, the compatibility through
which Stacks 03DW is read over `κ(t)`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreFieldHom_compatible (a : A.testScheme.residueField t) :
    (Stacks.AlgebraicGeometry.Space.representedSchemeStructureSheaf B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).obj.map
        (Stacks.AlgebraicGeometry.Space.representedTopToIdChartAlong B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
          (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).op
        ((Stacks.Cohomology.SiteModules.globalSectionEval
          (Stacks.AlgebraicGeometry.Space.representedStructureRingSheaf B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
            (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t))
          (Opposite.op (Stacks.AlgebraicGeometry.Space.idChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
            (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)))) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSpaceFieldHom A t a)) =
      (Stacks.AlgebraicGeometry.SmallEtale.structureMap (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t).left.property).hom.app
          (Opposite.op ⊤) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreZariskiFieldHom A t a) := by
  have key : ∀ x, (Stacks.AlgebraicGeometry.Space.representedSchemeStructureSheaf B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).obj.map
      (Stacks.AlgebraicGeometry.Space.representedTopToIdChartAlong B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).op x =
        (Scheme.Γ.map ((Stacks.AlgebraicGeometry.associatedBigEtaleSite B).inclusion.map
          (Stacks.AlgebraicGeometry.Space.representedTopToIdChartAlong B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
            (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).hom.left).op).hom x := fun _ => rfl
  refine (key _).trans ?_
  rw [Stacks.AlgebraicGeometry.Space.representedTopToIdChartAlong_hom_left]
  have hev : (Stacks.Cohomology.SiteModules.globalSectionEval
          (Stacks.AlgebraicGeometry.Space.representedStructureRingSheaf B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
            (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t))
          (Opposite.op (Stacks.AlgebraicGeometry.Space.idChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
            (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)))) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSpaceFieldHom A t a) =
      (Scheme.Γ.map ((𝒯).map (Stacks.AlgebraicGeometry.Space.chartToScheme B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).obj
        (Stacks.AlgebraicGeometry.schemeSpaceMap (projectiveSiteStructure B n (A.pointScheme t))).hom
        (Stacks.AlgebraicGeometry.Space.idChart B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)))).op).hom
        ((Scheme.ΓSpecIso (.of (A.testScheme.residueField t))).inv.hom a) := rfl
  rw [hev, Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.chartToScheme_idChart_projectiveSiteStructure]
  have hcomp : Scheme.Γ.map ((𝒯).map (projectiveSiteStructure B n (A.pointScheme t))).op ≫
      Scheme.Γ.map ((⊤ : ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).Opens).ι).op =
      (Stacks.AlgebraicGeometry.projectiveSpaceOverRing n (.of (A.testScheme.residueField t)) ↘
        Spec (.of (A.testScheme.residueField t))).appLE ⊤ ⊤ (by simp) ≫
        (Scheme.Opens.topIso (⊤ : ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).Opens)).inv := by
    simp only [Scheme.Γ_map_op, Scheme.Hom.appLE, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv,
      Scheme.Hom.appTop]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ (((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).presheaf.map_comp _ _)
    exact congrArg ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).presheaf.map (Subsingleton.elim _ _)
  exact congrArg (fun f => ((Scheme.ΓSpecIso (.of (A.testScheme.residueField t))).inv ≫ f).hom a)
    hcomp

/-- **The Euler characteristic of an associated module on the algebraic space of `ℙⁿ_{κ(t)}` is
the Euler characteristic of the module on the scheme** (Stacks 03DW over `κ(t)`). -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.eulerCharacteristicAlong_fibreAssociated (H : ((𝒯).obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).Modules)
    (hH : SheafOfModules.IsQuasicoherent H) :
    Stacks.AlgebraicGeometry.Space.eulerCharacteristicAlong B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
        (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).obj (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t)).property
        (A.testScheme.residueField t) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSpaceFieldHom A t) ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreAssociated A t).obj H) =
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.finrank (A.testScheme.residueField t)
        (Stacks.AlgebraicGeometry.cohomologyOverField (A.testScheme.residueField t)
          (Stacks.AlgebraicGeometry.projectiveSpaceOverRing n (.of (A.testScheme.residueField t)) ↘
            Spec (.of (A.testScheme.residueField t))) H i) : ℤ) := by
  refine (Stacks.AlgebraicGeometry.Space.eulerCharacteristicAlong_eq_finsum_rightDerived B Stacks.AlgebraicGeometry.integerBase
    B.contains_integerBase _ _ _ _ _).trans ?_
  congr 1
  funext i
  congr 2
  exact ((Stacks.AlgebraicGeometry.Space.representedCohomologyAssociatedModuleIsoAlong B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSite (n := n) A t) (A.testScheme.residueField t) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreSpaceFieldHom A t)
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreZariskiFieldHom A t) (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreFieldHom_compatible A t) H hH i).toLinearEquiv.trans
      ULift.moduleEquiv).finrank_eq

/-- The reading of the module of `A` on `ℙⁿ_T` is of finite presentation. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFinitePresentation_reading_F : ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E A.T).obj A.F).IsFinitePresentation :=
  Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFinitePresentation_reading E A.T A.F A.quasicoherent A.finitePresentation

/-- `G ⊗ 𝒪(1)^{⊗ m}` is quasi-coherent. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherent_fibreReadingTwist (m : ℤ) :
    SheafOfModules.IsQuasicoherent (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreReadingTwist E A t m) :=
  Stacks.AlgebraicGeometry.SmallEtale.isQuasicoherent_tensorSheaf_of_isQuasicoherent _ _ _
    (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherent_isoReading_obj (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.spaceIso E (A.pointTest t)) _
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherentOnSite_fibreModule A t))
    (Stacks.AlgebraicGeometry.Scheme.Modules.isQuasicoherent_tensorPower_of_isInvertible _ m)

/-- **The twisted Euler characteristic with respect to the pullback `𝓛` of `𝒪(1)` is the Hilbert
polynomial on the fibre**: for an object `(T, 𝒬)` of `Coh_{X/B}`, a point `t ∈ T` and `m ∈ ℤ`,
`χ(X_t, 𝒬_t ⊗ 𝓛_t^{⊗ m})` is the value at `m` of the Hilbert polynomial of the fibre over `t` of
the reading of `𝒬` on `ℙⁿ_T`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistedEuler_twistingModule_eq_hilbertPolynomial (m : ℤ) :
    A.twistedEuler (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistingModule E) t m =
      @Stacks.AlgebraicGeometry.hilbertPolynomial (A.testScheme.residueField t) _ n (fibre t ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E A.T).obj A.F))
        (@isCoherent_fibre n _ t _ (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFinitePresentation_reading_F E A)) m := by
  refine (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistedEuler_twistingModule_eq_associated E A t m).trans
    ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.eulerCharacteristicAlong_fibreAssociated A t _
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isQuasicoherent_fibreReadingTwist E A t m)).trans ?_)
  unfold Stacks.AlgebraicGeometry.hilbertPolynomial
  congr 1
  funext i
  congr 2
  exact Stacks.AlgebraicGeometry.finrank_cohomologyOverField_eq_of_iso _ _ (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.fibreReadingTwistIso E A t m) i

end Fibre

attribute [local instance] Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwisting

attribute [local instance] Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwisting'

attribute [local instance] Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwistingRead

attribute [local instance] Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_fibreTwistingRead'

attribute [local instance] Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isInvertible_twistingModule'

/-! ### `Quot^P` with respect to `𝓛` -/

section Subfunctor

variable {D : Stacks.AlgebraicGeometry.Space.QuotSituation B Stacks.AlgebraicGeometry.integerBase B.contains_integerBase} (E : Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.ProjectiveFrame B n D)

/-- **`Quot^P_{F/X/B}` with respect to the pullback `𝓛` of `𝒪(1)` is the subfunctor of quotients
with fibrewise Hilbert polynomial `P` on projective spaces** (Stacks 0DP6 and 0DNF at
`E_m = 𝓛^{⊗ m}`), for `P` the function of a rational polynomial `p`. -/
theorem _root_.Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertPolynomialQuot_twistingModule_eq {P : ℤ → ℤ} {p : Polynomial ℚ}
    (hP : ∀ m : ℤ, p.eval (m : ℚ) = (P m : ℚ)) :
    D.hilbertPolynomialQuot (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistingModule E) P = Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.hilbertSubfunctor E p := by
  ext T x
  change (∀ (t : x.cohObject.testScheme) (m : ℤ),
      P m = x.cohObject.twistedEuler (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistingModule E) t m) ↔
    x.subobject ∈ D.properlySupportedQuotients _ ∧
      HasFibreHilbertPolynomial p ((Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.reading E (CostructuredArrow.mk x.toBase)).obj
        (D.quotientModule _ x.subobject))
  constructor
  · intro h
    refine ⟨x.mem, fun t => ⟨@isCoherent_fibre n _ t _
      (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.isFinitePresentation_reading_F E x.cohObject), fun d => ?_⟩⟩
    rw [hP d, h t d, Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistedEuler_twistingModule_eq_hilbertPolynomial E x.cohObject t d]
    rfl
  · rintro ⟨-, hfib⟩ t m
    obtain ⟨_, hd⟩ := hfib t
    have h : (x.cohObject.twistedEuler (Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistingModule E) t m : ℚ) = p.eval (m : ℚ) := by
      rw [Stacks.AlgebraicGeometry.ProjectiveQuotOverSpace.twistedEuler_twistingModule_eq_hilbertPolynomial E x.cohObject t m]
      exact hd m
    exact_mod_cast (h.trans (hP m)).symm

end Subfunctor

end AlgebraicGeometry.ProjectiveQuotOverSpace

end
