module

public import StacksFrontier.AlgebraicGeometry.Spaces.GlobalSectionsSquareComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeProjTwistDescent.RepresentedPullbackTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedModulePullbackConjugate
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleModulePushforwardComparison
public import StacksFrontier.CategoryTheory.Adjunction.Mates
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeProjTwistDescent.RepresentedPullbackTensorMate

/-!
# The identity of comparisons of direct images round the square of a represented morphism

Let `g : T' ⟶ T` be a morphism of the big fppf site over `S` and `φ` the morphism of
representable algebraic spaces it represents.
`AlgebraicGeometry.Space.RepresentedSquareRightAdjointCompat`
is the one identity of comparisons of direct images round the square of ringed topoi of `g` on
which `AlgebraicGeometry.Space.representedSquareModulePullbackIso_hom_app_of_rightAdjointCompat`
rests.  This file proves it, by reading every factor on sections.

The reindexing of Stacks 04M0 is written here as a morphism of ringed sites
(`AlgebraicGeometry.Space.representedReindexSiteHom`) whose source is the small étale ringed site
of `yoneda.obj U` itself, so that the equivalence of Stacks 04M0 is the native equivalence of
direct images `SheafOfModules.pushforwardPushforwardEquivalence`
(`AlgebraicGeometry.Space.representedReindexSitePushforwardEquivalence`).  On sections the two
sides of the identity are computed separately: the right-hand side by
`Stacks.ReindexSquare.sections_rhs`, the left-hand side factor by factor
(`Stacks.ReindexSquare.lhsSections_of`).

## Main results

* `AlgebraicGeometry.Space.representedSquareRightAdjointCompat`: the identity
  `AlgebraicGeometry.Space.RepresentedSquareRightAdjointCompat`.
* `AlgebraicGeometry.Space.representedSquareModulePullbackIso_hom_eq`: the comparison of the two
  factorizations of the square of `g` is the inverse mate of
  `AlgebraicGeometry.Space.representedModulePullbackIso`.
-/

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.isContinuous_representedSchemeBaseChange_ringedSite
attribute [local instance]
  Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_inverse_ringedSite

@[expose] public noncomputable section

open CategoryTheory
open Stacks.Sheaves.RingedToposModules

universe u

namespace Stacks.SheafOfModules

universe wX vX uX wZ vZ uZ wA vA uA wB vB uB

variable {X : AlgebraicGeometry.RingedSite.{uX, vX, wX}}
    {Z : AlgebraicGeometry.RingedSite.{uZ, vZ, wZ}}
    {Y₁ : AlgebraicGeometry.RingedSite.{uA, vA, wA}}
    {Y₂ : AlgebraicGeometry.RingedSite.{uB, vB, wB}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{wX} RingCat.{wX})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{wZ} RingCat.{wZ})]
  [Y₁.J.HasSheafCompose (forget₂ CommRingCat.{wA} RingCat.{wA})]
  [Y₂.J.HasSheafCompose (forget₂ CommRingCat.{wB} RingCat.{wB})]
  [X.J.HasSheafCompose (forget RingCat.{wX})] [Z.J.HasSheafCompose (forget RingCat.{wZ})]
  [Y₁.J.HasSheafCompose (forget RingCat.{wA})] [Y₂.J.HasSheafCompose (forget RingCat.{wB})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{wX})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{wZ})]
  [Y₁.J.HasSheafCompose (forget AddCommGrpCat.{wA})]
  [Y₂.J.HasSheafCompose (forget AddCommGrpCat.{wB})]
  [HasWeakSheafify X.J AddCommGrpCat.{wX}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{wX}]
  [HasWeakSheafify Z.J AddCommGrpCat.{wZ}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{wZ}]
  [HasWeakSheafify Y₁.J AddCommGrpCat.{wA}] [Y₁.J.WEqualsLocallyBijective AddCommGrpCat.{wA}]
  [HasWeakSheafify Y₂.J AddCommGrpCat.{wB}] [Y₂.J.WEqualsLocallyBijective AddCommGrpCat.{wB}]
  (φ₁ : RingedToposHom X Y₁) (ψ₁ : RingedToposHom Y₁ Z)
  (φ₂ : RingedToposHom X Y₂) (ψ₂ : RingedToposHom Y₂ Z) (χ : RingedToposHom X Z)
  (τ₁ : φ₁.toToposHom.pushforward ⋙ ψ₁.toToposHom.pushforward ≅ χ.toToposHom.pushforward)
  (hτ₁ : fSharpSetComp φ₁ ψ₁ ≫
    τ₁.hom.app (CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) = fSharpSet χ)
  (τ₂ : φ₂.toToposHom.pushforward ⋙ ψ₂.toToposHom.pushforward ≅ χ.toToposHom.pushforward)
  (hτ₂ : fSharpSetComp φ₂ ψ₂ ≫
    τ₂.hom.app (CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) = fSharpSet χ)
  {Lφ₁ : _root_.SheafOfModules.{wA} (Tensor.ringSheaf Y₁.O) ⥤
    _root_.SheafOfModules.{wX} (Tensor.ringSheaf X.O)}
  {Lψ₁ : _root_.SheafOfModules.{wZ} (Tensor.ringSheaf Z.O) ⥤
    _root_.SheafOfModules.{wA} (Tensor.ringSheaf Y₁.O)}
  {Lψ₂ : _root_.SheafOfModules.{wZ} (Tensor.ringSheaf Z.O) ⥤
    _root_.SheafOfModules.{wB} (Tensor.ringSheaf Y₂.O)}
  (αφ₁ : φ₁.pullbackModules ≅ Lφ₁) (αψ₁ : ψ₁.pullbackModules ≅ Lψ₁) (αψ₂ : ψ₂.pullbackModules ≅ Lψ₂)

/-- `Stacks.SheafOfModules.pullbackTensorIsoTransport_square_factorizationPullbackIso` with the
comparison of the factorizations replaced by a natural transformation `θ` it is equal to.  Stated
for the whole natural transformation, so that a description of the comparison is matched once,
against `θ`, and not componentwise. -/
theorem pullbackTensorIsoTransport_square_factorizationPullbackIso_of_hom_eq
    (θ : Lψ₁ ⋙ Lφ₁ ⟶ Lψ₂ ⋙ φ₂.pullbackModules)
    (hθ : (factorizationPullbackIso φ₁ ψ₁ φ₂ ψ₂ χ τ₁ hτ₁ τ₂ hτ₂ αφ₁ αψ₁ αψ₂).hom = θ)
    (F G : _root_.SheafOfModules.{wZ} (Tensor.ringSheaf Z.O)) :
    Lφ₁.map (pullbackTensorIsoTransport ψ₁ αψ₁ F G).hom ≫
        (pullbackTensorIsoTransport φ₁ αφ₁ (Lψ₁.obj F) (Lψ₁.obj G)).hom ≫
          ((Tensor.sheafTensor X.O).map (θ.app F)).app (Lφ₁.obj (Lψ₁.obj G)) ≫
            ((Tensor.sheafTensor X.O).obj (φ₂.pullbackModules.obj (Lψ₂.obj F))).map (θ.app G) =
      θ.app (((Tensor.sheafTensor Z.O).obj F).obj G) ≫
        φ₂.pullbackModules.map (pullbackTensorIsoTransport ψ₂ αψ₂ F G).hom ≫
          (pullbackTensorIsoTransport φ₂ (Iso.refl _) (Lψ₂.obj F) (Lψ₂.obj G)).hom := by
  subst hθ
  exact pullbackTensorIsoTransport_square_factorizationPullbackIso φ₁ ψ₁ φ₂ ψ₂ χ τ₁ hτ₁ τ₂ hτ₂
    αφ₁ αψ₁ αψ₂ F G

end Stacks.SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The reindexing of the small étale ringed site of the scheme underlying `U` to the small étale
ringed site of the representable algebraic space `yoneda.obj U`, along the comparison of Stacks
04M0, as a morphism of ringed sites: the functor is the inverse of the comparison of sites and the
structure map is that of `Stacks.SheafOfModules.reindexRingedSiteHom`.

It is `Stacks.SheafOfModules.reindexRingedSiteHom` with its source written as the small étale
ringed site `AlgebraicGeometry.Space.smallEtaleRingedSite` of `yoneda.obj U` rather than as the
reindexed ringed site: the two structure sheaves agree
(`AlgebraicGeometry.Space.reindexRing_representedSmallEtaleEquivalence`), and at this spelling the
sheaves of modules of its source are those of the small étale ringed topos of `yoneda.obj U` with
no comparison of structure sheaves. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedReindexSiteHom (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    Stacks.AlgebraicGeometry.RingedSite.HomGeneral
      (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)))
      (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U.left.obj
        U.left.property) where
  u := (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).inverse
  isMorphismOfSites := (Stacks.SheafOfModules.reindexRingedSiteHom
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U)) (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U)
    (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U)).isMorphismOfSites
  fsharp := (Stacks.SheafOfModules.reindexRingedSiteHom
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U)) (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U)
    (Stacks.AlgebraicGeometry.Space.representedSchemeCommRingStructureSheaf B S hS U)).fsharp

variable {T' T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : T' ⟶ T)

/-- Base change of schemes along `g` is continuous, with both topologies spelled as the
projections of the small étale ringed sites. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isContinuous_representedSchemeBaseChange_smallEtaleRingedSite :
    (Stacks.AlgebraicGeometry.Space.representedSchemeBaseChange B S hS g).IsContinuous
      (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj
        T.left.property).J
      (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T'.left.obj
        T'.left.property).J :=
  Stacks.AlgebraicGeometry.Space.isContinuous_representedSchemeBaseChange B S hS g

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.isContinuous_representedSchemeBaseChange_smallEtaleRingedSite

/-- Base change of schemes along `g` followed by the inverse of the comparison of Stacks 04M0 for
`T'` is continuous, with the topology of `T` spelled as the projection of its small étale ringed
site. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isContinuous_representedSchemeBaseChange_comp_inverse_smallEtaleRingedSite :
    (Stacks.AlgebraicGeometry.Space.representedSchemeBaseChange B S hS g ⋙
        (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').inverse).IsContinuous
      (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj
        T.left.property).J
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T')) :=
  Stacks.AlgebraicGeometry.Space.isContinuous_representedSchemeBaseChange_comp_inverse B S hS g

end AlgebraicGeometry.Space

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.isContinuous_representedSchemeBaseChange_comp_inverse_smallEtaleRingedSite

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.isContinuous_representedSchemeBaseChange_smallEtaleRingedSite

open Opposite

namespace AlgebraicGeometry.RingedToposHom

variable {X Y : Stacks.AlgebraicGeometry.RingedSite}
  [X.J.HasSheafCompose (CategoryTheory.forget RingCat)]
  [Y.J.HasSheafCompose (CategoryTheory.forget RingCat)]
  [X.J.HasSheafCompose (CategoryTheory.forget₂ CommRingCat RingCat)]
  [Y.J.HasSheafCompose (CategoryTheory.forget₂ CommRingCat RingCat)]
  [X.J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat)]
  [Y.J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat)]
  (f : Stacks.AlgebraicGeometry.RingedToposHom X Y)

/-- The comparison between the two spellings of the direct image of sheaves of modules is the
identity on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModulesIso_hom_app_val_app
    (N : SheafOfModules (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) (U : Y.Cᵒᵖ)
    (y : (f.pushforwardModules.obj N).val.obj U) :
    (f.pushforwardModulesIso.hom.app N).val.app U y = y :=
  congrArg (fun m => m.hom.app U y) (Stacks.AlgebraicGeometry.RingedToposHom.moduleSheafFunctor_map_pushforwardModulesIso f N)

/-- The inverse comparison between the two spellings of the direct image of sheaves of modules is
the identity on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModulesIso_inv_app_val_app
    (N : SheafOfModules (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) (U : Y.Cᵒᵖ)
    (y : ((Stacks.Sheaves.RingedToposModules.pushforwardModules
      f.toRingedToposModulesHom).obj N).val.obj U) :
    (f.pushforwardModulesIso.inv.app N).val.app U y = y :=
  (Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModulesIso_hom_app_val_app f N U _).symm.trans
    (congrArg (fun m => m.val.app U y) (f.pushforwardModulesIso.inv_hom_id_app N))

end AlgebraicGeometry.RingedToposHom

namespace AlgebraicGeometry.RingedSite

universe uX vX uY vY w

variable {X : Stacks.AlgebraicGeometry.RingedSite.{uX, vX, w}} {Y : Stacks.AlgebraicGeometry.RingedSite.{uY, vY, w}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (f : Stacks.AlgebraicGeometry.RingedSite.HomGeneral X Y)

/-- The comparison of the two pushforwards of sheaves of modules along a morphism of ringed
sites is the identity on sections, at independent universes. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.HomGeneral.val_app_pushforwardModulesToposIsoGeneral_hom_app
    (N : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos X).O))
    (U : Y.Cᵒᵖ)
    (y : ((Stacks.Sheaves.RingedToposModules.pushforwardModules
      f.toRingedToposHom.toRingedToposModulesHom).obj N).val.obj U) :
    (f.pushforwardModulesToposIsoGeneral.hom.app N).val.app U y = y :=
  Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModulesIso_hom_app_val_app f.toRingedToposHom N U y

/-- The inverse comparison of the two pushforwards of sheaves of modules along a morphism of
ringed sites is the identity on sections, at independent universes. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.HomGeneral.val_app_pushforwardModulesToposIsoGeneral_inv_app
    (N : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos X).O))
    (U : Y.Cᵒᵖ) (y : (f.toRingedToposSiteHom.pushforwardTopos.obj N).val.obj U) :
    (f.pushforwardModulesToposIsoGeneral.inv.app N).val.app U y = y :=
  Stacks.AlgebraicGeometry.RingedToposHom.pushforwardModulesIso_inv_app_val_app f.toRingedToposHom N U y

/-- The comparison of the two pushforwards is the identity on sections of the underlying
sheaves of sets. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.HomGeneral.sections_pushforwardModulesToposIsoGeneral_hom_app
    (N : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos X).O))
    (U : Y.Cᵒᵖ)
    (y : (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos Y).J U).obj
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos Y).O)).obj
        ((Stacks.Sheaves.RingedToposModules.pushforwardModules
          f.toRingedToposHom.toRingedToposModulesHom).obj N))) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos Y).J U).map
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos Y).O)).map
        (f.pushforwardModulesToposIsoGeneral.hom.app N)) y = y :=
  Stacks.AlgebraicGeometry.RingedSite.HomGeneral.val_app_pushforwardModulesToposIsoGeneral_hom_app f N U y

end AlgebraicGeometry.RingedSite

namespace Stacks.Sheaves.RingedToposModules

open CategoryTheory

universe wc vc₁ uc₁ vc₂ uc₂ vc₃ uc₃

variable {X : AlgebraicGeometry.RingedSite.{uc₁, vc₁, wc}}
  {Y : AlgebraicGeometry.RingedSite.{uc₂, vc₂, wc}} {Z :
      AlgebraicGeometry.RingedSite.{uc₃, vc₃, wc}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{wc} RingCat.{wc})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{wc} RingCat.{wc})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{wc} RingCat.{wc})]
  [X.J.HasSheafCompose (forget RingCat.{wc})] [Y.J.HasSheafCompose (forget RingCat.{wc})]
  [Z.J.HasSheafCompose (forget RingCat.{wc})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{wc})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{wc})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{wc})]

/-- The comparison of direct images of modules attached to the identity of the composite of
two morphisms of ringed topoi is, inversely, the identity on sections. -/
theorem sections_pushforwardModulesCompIso_comp_inv_app (ψ : RingedToposHom Y Z)
    (φ : RingedToposHom X Y)
    (hτ : fSharpSetComp φ ψ ≫ (Iso.refl (φ.toToposHom.pushforward ⋙
        ψ.toToposHom.pushforward)).hom.app
        (Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) =
            fSharpSet (RingedToposHom.comp ψ φ))
    (M : SheafOfModules.{wc} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) (W : Z.Cᵒᵖ)
    (y : (Sheaf.sectionsFunctor Z.J W).obj
        ((Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Z.O)).obj
      ((pushforwardModules (RingedToposHom.comp ψ φ)).obj M))) :
    (Sheaf.sectionsFunctor Z.J W).map ((Sheaf.moduleSheafFunctor
        (Stacks.SheafOfModules.Tensor.ringSheaf Z.O)).map
      ((pushforwardModulesCompIso φ ψ (RingedToposHom.comp ψ φ)
          (Iso.refl _) hτ).inv.app M)) y = y :=
  rfl

end Stacks.Sheaves.RingedToposModules

namespace Stacks.Mates

variable {𝒵 𝒴₁ 𝒴₂ 𝒳 : Type*} [Category 𝒵] [Category 𝒴₁] [Category 𝒴₂] [Category 𝒳]
  {χr : 𝒳 ⥤ 𝒵} {ψ₁r : 𝒴₁ ⥤ 𝒵} {φ₁r : 𝒳 ⥤ 𝒴₁} {ψ₂r : 𝒴₂ ⥤ 𝒵} {φ₂r φr : 𝒳 ⥤ 𝒴₂}
  {pbr : 𝒴₁ ⥤ 𝒵}

/-- `Stacks.Mates.RightAdjointSquareCompat` only depends on the two equivalences and the
comparisons with their inverses through their values. -/
theorem rightAdjointSquareCompat_of_eq {E₁ E₂ : 𝒵 ≌ 𝒴₂} {E₁' E₂' : 𝒴₁ ≌ 𝒳} (μ : φ₂r ≅ φr)
    (τ₁ : φ₁r ⋙ ψ₁r ≅ χr) (τ₂ : φ₂r ⋙ ψ₂r ≅ χr) (Pψ₁ : ψ₁r ≅ pbr)
    {Pφ₁ : φ₁r ≅ E₁'.inverse} {Pφ₁' : φ₁r ≅ E₂'.inverse} {Pψ₂ : ψ₂r ≅ E₁.inverse}
    {Pψ₂' : ψ₂r ≅ E₂.inverse} {Sg : pbr ⋙ E₁.functor ≅ E₁'.functor ⋙ φr}
    {Sg' : pbr ⋙ E₂.functor ≅ E₂'.functor ⋙ φr} (hE : E₁ = E₂) (hE' : E₁' = E₂')
    (hφ : HEq Pφ₁ Pφ₁') (hψ : HEq Pψ₂ Pψ₂') (hS : HEq Sg Sg')
    (H : RightAdjointSquareCompat E₂ E₂' μ τ₁ τ₂ Pψ₁ Pφ₁' Pψ₂' Sg') :
    RightAdjointSquareCompat E₁ E₁' μ τ₁ τ₂ Pψ₁ Pφ₁ Pψ₂ Sg := by
  subst hE hE'
  cases hφ
  cases hψ
  cases hS
  exact H

/-- `Stacks.Mates.RightAdjointSquareCompat` only depends on the two equivalences, the target of
the comparison `Pψ₁` and the comparisons with the inverses through their values. -/
theorem rightAdjointSquareCompat_of_heq {E₁ E₂ : 𝒵 ≌ 𝒴₂} {E₁' E₂' : 𝒴₁ ≌ 𝒳} {μ : φ₂r ≅ φr}
    {τ₁ : φ₁r ⋙ ψ₁r ≅ χr} {τ₂ : φ₂r ⋙ ψ₂r ≅ χr} {pbr' : 𝒴₁ ⥤ 𝒵} {Pψ₁ : ψ₁r ≅ pbr}
    {Pψ₁' : ψ₁r ≅ pbr'} {Pφ₁ : φ₁r ≅ E₁'.inverse} {Pφ₁' : φ₁r ≅ E₂'.inverse}
    {Pψ₂ : ψ₂r ≅ E₁.inverse} {Pψ₂' : ψ₂r ≅ E₂.inverse} {Sg : pbr ⋙ E₁.functor ≅ E₁'.functor ⋙ φr}
    {Sg' : pbr' ⋙ E₂.functor ≅ E₂'.functor ⋙ φr}
    (H : RightAdjointSquareCompat E₂ E₂' μ τ₁ τ₂ Pψ₁' Pφ₁' Pψ₂' Sg')
        (hE : E₁ = E₂) (hE' : E₁' = E₂')
    (hp : pbr = pbr') (hP : HEq Pψ₁ Pψ₁') (hφ : HEq Pφ₁ Pφ₁')
        (hψ : HEq Pψ₂ Pψ₂') (hS : HEq Sg Sg') :
    RightAdjointSquareCompat E₁ E₁' μ τ₁ τ₂ Pψ₁ Pφ₁ Pψ₂ Sg := by
  subst hE hE' hp
  cases hP
  cases hφ
  cases hψ
  cases hS
  exact H

end Stacks.Mates

namespace AlgebraicGeometry.Space

/-- The triangle identity of an equivalence `e`, read in the opposite categories at an object
`A`: the counit at `e.functor A` followed by the image of the unit at `A`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.counit_op_comp_functor_op_map_unit_op {C D : Type*} [Category C] [Category D]
    (e : C ≌ D) (A : Cᵒᵖ) :
    (e.counit.app (e.functor.obj A.unop)).op ≫ e.functor.op.map ((NatTrans.op e.unit).app A) =
      𝟙 _ := by
  rw [NatTrans.op_app, Functor.op_map, Quiver.Hom.unop_op, ← op_comp]
  exact congrArg Quiver.Hom.op (e.functor_unit_comp A.unop)

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local implicit_reducible] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite

/-- The comparison functor of Stacks 04M0 is continuous, for the topology of the small étale ringed
site of the scheme underlying `U`. The continuity of the functor,
`AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_functor`, is stated with
that scheme written `(BigFppfOver.toScheme B S hS).obj U`, while the ringed site writes it
`U.left.obj`; the two are equal by `rfl` but not reducibly, so instance search does not find the
one at the other's spelling. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_functor_toRingedTopos
    (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).functor.IsContinuous
      (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
        (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)))).J
      (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U.left.obj
          U.left.property).toRingedTopos.J :=
  inferInstanceAs ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).functor.IsContinuous
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U)) (Stacks.AlgebraicGeometry.Space.representedSchemeSmallEtaleTopology B S hS U))

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_functor_toRingedTopos

/-- The structure map of the functor of the native comparison of Stacks 04M0: the identity of
the structure sheaf of `yoneda.obj U`, typed at the two ringed-site spellings. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.representedReindexRingHom (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
        (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)))).O) ⟶
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).functor.sheafPushforwardContinuous RingCat.{u}
        (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
        (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)))).J
        (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U.left.obj
          U.left.property).toRingedTopos.J).obj
        (Stacks.SheafOfModules.Tensor.ringSheaf
            (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U.left.obj
          U.left.property).toRingedTopos.O) :=
  𝟙 _

/-- The structure sheaf of `yoneda.obj U` is the structure sheaf of the scheme underlying `U`
read through the comparison functor. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedStructureRing_map (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    {A A' : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj U))ᵒᵖ} (f : A ⟶ A') :
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
        (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)))).O).obj.map f =
      (Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U.left.obj
          U.left.property).toRingedTopos.O).obj.map
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).functor.op.map f) :=
  rfl

/-- The structure map of `AlgebraicGeometry.Space.representedReindexSiteHom` is restriction
along the counit of the comparison of Stacks 04M0. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedReindexSiteHom_fSharpRing_app (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (X : (Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U) U.left.property)ᵒᵖ) :
    (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS U).toRingedToposSiteHom.fSharpRing.hom.app X =
      (Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U.left.obj
          U.left.property).toRingedTopos.O).obj.map
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).counit.app X.unop).op :=
  rfl

/-- The counit condition of `SheafOfModules.pushforwardPushforwardEquivalence` for the
comparison of Stacks 04M0. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedReindexRing_counit (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    Functor.whiskerRight (NatTrans.op (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).counit)
        (Stacks.SheafOfModules.Tensor.ringSheaf
            (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U.left.obj
          U.left.property).toRingedTopos.O).obj =
      (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS U).toRingedToposSiteHom.fSharpRing.hom ≫
        (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).inverse.op.whiskerLeft
          (Stacks.AlgebraicGeometry.Space.representedReindexRingHom B S hS U).hom :=
  NatTrans.ext (funext fun X =>
    (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom_fSharpRing_app B S hS U X).symm.trans (Category.comp_id _).symm)

/-- The unit condition of `SheafOfModules.pushforwardPushforwardEquivalence` for the
comparison of Stacks 04M0, at an object. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedReindexRing_unit_app (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (A : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj U))ᵒᵖ) :
    (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS U).toRingedToposSiteHom.fSharpRing.hom.app
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).functor.op.obj A) ≫
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
        (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)))).O).obj.map
        ((NatTrans.op (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).unit).app A) = 𝟙 _ := by
  ext x
  refine (ConcreteCategory.congr_hom (Stacks.AlgebraicGeometry.Space.representedStructureRing_map B S hS U
      ((NatTrans.op (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).unit).app A)) _).trans ?_
  refine (congrArg (fun y => ConcreteCategory.hom ((Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U.left.obj
          U.left.property).toRingedTopos.O).obj.map
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).functor.op.map
          ((NatTrans.op (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).unit).app A))) y)
    (ConcreteCategory.congr_hom (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom_fSharpRing_app B S hS U _) x)).trans ?_
  refine (ConcreteCategory.comp_apply _ _ x).symm.trans ?_
  rw [← CategoryTheory.Functor.map_comp]
  exact (congrArg (fun k => ConcreteCategory.hom ((Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U.left.obj
          U.left.property).toRingedTopos.O).obj.map k) x)
    (Stacks.AlgebraicGeometry.Space.counit_op_comp_functor_op_map_unit_op (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U) A)).trans
    (ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id _ _) x)

/-- The unit condition of `SheafOfModules.pushforwardPushforwardEquivalence` for the
comparison of Stacks 04M0. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedReindexRing_unit (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    (Stacks.AlgebraicGeometry.Space.representedReindexRingHom B S hS U).hom ≫
        (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).functor.op.whiskerLeft
          (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS U).toRingedToposSiteHom.fSharpRing.hom ≫
        Functor.whiskerRight (NatTrans.op (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U).unit)
          (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
        (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)))).O).obj =
      𝟙 _ :=
  NatTrans.ext (funext fun A =>
    (Category.id_comp _).trans (Stacks.AlgebraicGeometry.Space.representedReindexRing_unit_app B S hS U A))

/-- The equivalence of Stacks 04M0 of direct images along the comparison of sites. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.representedReindexSitePushforwardEquivalence (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :=
  SheafOfModules.pushforwardPushforwardEquivalence (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS U)
    (S := Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
        (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U))
          (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)))).O)
    (R := Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U.left.obj
          U.left.property).toRingedTopos.O)
    (Stacks.AlgebraicGeometry.Space.representedReindexRingHom B S hS U)
    (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS U).toRingedToposSiteHom.fSharpRing
    (Stacks.AlgebraicGeometry.Space.representedReindexRing_counit B S hS U) (Stacks.AlgebraicGeometry.Space.representedReindexRing_unit B S hS U)

/-- `AlgebraicGeometry.Space.representedReindexEquivalence` is the native equivalence
`AlgebraicGeometry.Space.representedReindexSitePushforwardEquivalence`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedReindexEquivalence_eq_pushforward (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    Stacks.AlgebraicGeometry.Space.representedReindexEquivalence B S hS U =
        Stacks.AlgebraicGeometry.Space.representedReindexSitePushforwardEquivalence B S hS U :=
  rfl

variable {T' T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : T' ⟶ T)
  (hg : yoneda.relativelyRepresentable (yoneda.map g))

/-- `AlgebraicGeometry.Space.representedModulePushforwardSquareIso` with the functors of the
native comparisons of Stacks 04M0. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.representedSitePushforwardSquareIso :
    @Iso ((_root_.SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T'.left.obj
        T'.left.property).toRingedTopos.O)) ⥤
      (_root_.SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS (Stacks.AlgebraicGeometry.schemeSpace T)).O))) _
    ((Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        g.left).toRingedToposSiteHom.pushforwardTopos ⋙
      (Stacks.AlgebraicGeometry.Space.representedReindexSitePushforwardEquivalence B S hS T).functor)
    ((Stacks.AlgebraicGeometry.Space.representedReindexSitePushforwardEquivalence B S hS T').functor ⋙
      Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap g)) :=
  Stacks.AlgebraicGeometry.Space.representedModulePushforwardSquareIso B S hS g hg

/-- H at the native spelling. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.RepresentedSquarePushforwardRightAdjointCompat : Prop :=
  Stacks.Mates.RightAdjointSquareCompat (Stacks.AlgebraicGeometry.Space.representedReindexSitePushforwardEquivalence B S hS T)
      (Stacks.AlgebraicGeometry.Space.representedReindexSitePushforwardEquivalence B S hS T')
      (Stacks.AlgebraicGeometry.Space.modulePushforwardIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
      (pushforwardModulesCompIso (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T')
        (Stacks.AlgebraicGeometry.Space.representedSchemeBaseChangeHom B S hS g) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g) (Iso.refl _)
        (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareHom B S hS g))
      (pushforwardModulesCompIso
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
        (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g)
        (Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg)
        (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareDirectImageIso B S hS g hg))
      (Stacks.AlgebraicGeometry.Space.representedSchemeBaseChangePushforwardIso B S hS g)
      (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T').pushforwardModulesToposIsoGeneral
      (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T).pushforwardModulesToposIsoGeneral
      (Stacks.AlgebraicGeometry.Space.representedSitePushforwardSquareIso B S hS g hg)

/-- `AlgebraicGeometry.Space.RepresentedSquareRightAdjointCompat` from its native form. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedSquareRightAdjointCompat_of_pushforward
    (H : Stacks.AlgebraicGeometry.Space.RepresentedSquarePushforwardRightAdjointCompat B S hS g hg) :
    Stacks.AlgebraicGeometry.Space.RepresentedSquareRightAdjointCompat B S hS g hg :=
  Stacks.Mates.rightAdjointSquareCompat_of_eq
    (Stacks.AlgebraicGeometry.Space.modulePushforwardIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
    (pushforwardModulesCompIso (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T')
        (Stacks.AlgebraicGeometry.Space.representedSchemeBaseChangeHom B S hS g) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g) (Iso.refl _)
        (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareHom B S hS g))
    (pushforwardModulesCompIso
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
        (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g)
        (Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg)
        (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareDirectImageIso B S hS g hg))
    (Stacks.AlgebraicGeometry.Space.representedSchemeBaseChangePushforwardIso B S hS g)
    (Stacks.AlgebraicGeometry.Space.representedReindexEquivalence_eq_pushforward B S hS T)
    (Stacks.AlgebraicGeometry.Space.representedReindexEquivalence_eq_pushforward B S hS T')
    HEq.rfl HEq.rfl HEq.rfl H

end AlgebraicGeometry.Space

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_functor_toRingedTopos

namespace Stacks.ReindexSquare

open CategoryTheory Opposite

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Conj

variable {A D A' D' : Type*} [Category A] [Category D] [Category A'] [Category D']
  (e : D ≌ A) (e' : D' ≌ A') (bc : A ⥤ A') (sbc : D ⥤ D') (s : sbc ⋙ e'.functor ≅ e.functor ⋙ bc)

/-- The components of the inverse of the square `s` conjugated by `e` and `e'`. -/
theorem conj_inv_app (W : A) :
    ((Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft (e.inverse ⋙ sbc) e'.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft e.inverse s ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight e.counitIso bc ≪≫
        Functor.leftUnitor _) e'.inverse).inv.app W =
      e'.inverse.map (bc.map (e.counitIso.inv.app W)) ≫
          e'.inverse.map (s.inv.app (e.inverse.obj W)) ≫
        e'.unitIso.inv.app (sbc.obj (e.inverse.obj W)) := by
  simp

end Conj

variable {A : Type u₁} [Category.{v₁} A] {D : Type u₂} [Category.{v₂} D]
  {A' : Type u₃} [Category.{v₃} A'] {D' : Type u₄} [Category.{v₄} D']
  {JA : GrothendieckTopology A} {JD : GrothendieckTopology D}
  {JA' : GrothendieckTopology A'} {JD' : GrothendieckTopology D'}
  [JA.HasSheafCompose (forget AddCommGrpCat.{w})] [JD.HasSheafCompose (forget AddCommGrpCat.{w})]
  [JA'.HasSheafCompose (forget AddCommGrpCat.{w})] [JD'.HasSheafCompose (forget AddCommGrpCat.{w})]

section Pushforward

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
  [J₁.HasSheafCompose (forget AddCommGrpCat.{w})] [J₂.HasSheafCompose (forget AddCommGrpCat.{w})]
  {F : C₁ ⥤ C₂} [F.IsContinuous J₁ J₂] {R₁ : Sheaf J₁ RingCat.{w}} {R₂ : Sheaf J₂ RingCat.{w}}
  (φ : R₁ ⟶ (F.sheafPushforwardContinuous RingCat.{w} J₁ J₂).obj R₂)

/-- The direct image of a morphism of modules on sections. -/
theorem sections_pushforward_map {M N : SheafOfModules.{w} R₂} (f : M ⟶ N) (W : C₁)
    (x : (Sheaf.sectionsFunctor J₁ (op W)).obj ((Sheaf.moduleSheafFunctor R₁).obj
      ((SheafOfModules.pushforward.{w} φ).obj M))) :
    (Sheaf.sectionsFunctor J₁ (op W)).map ((Sheaf.moduleSheafFunctor R₁).map
      ((SheafOfModules.pushforward.{w} φ).map f)) x =
      (Sheaf.sectionsFunctor J₂ (op (F.obj W))).map ((Sheaf.moduleSheafFunctor R₂).map f) x :=
  rfl

/-- The restriction maps of a direct image of modules. -/
theorem moduleSheaf_pushforward_map (M : SheafOfModules.{w} R₂) {W W' : C₁} (k : W ⟶ W')
    (x : ((Sheaf.moduleSheafFunctor R₁).obj ((SheafOfModules.pushforward.{w} φ).obj M)).obj.obj
      (op W')) :
    ((Sheaf.moduleSheafFunctor R₁).obj ((SheafOfModules.pushforward.{w} φ).obj M)).obj.map k.op x =
      ((Sheaf.moduleSheafFunctor R₂).obj M).obj.map (F.map k).op x :=
  rfl

end Pushforward

variable {e : D ≌ A} {e' : D' ≌ A'}
  [e.functor.IsContinuous JD JA] [e.inverse.IsContinuous JA JD]
  [e'.functor.IsContinuous JD' JA'] [e'.inverse.IsContinuous JA' JD']
  {RA : Sheaf JA RingCat.{w}} {RD : Sheaf JD RingCat.{w}}
  {RA' : Sheaf JA' RingCat.{w}} {RD' : Sheaf JD' RingCat.{w}}
  {φe : RD ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} JD JA).obj RA}
  {ψe : RA ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{w} JA JD).obj RD}
  {H₁ : Functor.whiskerRight (NatTrans.op e.counit) RA.obj =
    ψe.hom ≫ e.inverse.op.whiskerLeft φe.hom}
  {H₂ : φe.hom ≫ e.functor.op.whiskerLeft ψe.hom ≫
    Functor.whiskerRight (NatTrans.op e.unit) RD.obj = 𝟙 RD.obj}
  {φe' : RD' ⟶ (e'.functor.sheafPushforwardContinuous RingCat.{w} JD' JA').obj RA'}
  {ψe' : RA' ⟶ (e'.inverse.sheafPushforwardContinuous RingCat.{w} JA' JD').obj RD'}
  {H₁' : Functor.whiskerRight (NatTrans.op e'.counit) RA'.obj =
    ψe'.hom ≫ e'.inverse.op.whiskerLeft φe'.hom}
  {H₂' : φe'.hom ≫ e'.functor.op.whiskerLeft ψe'.hom ≫
    Functor.whiskerRight (NatTrans.op e'.unit) RD'.obj = 𝟙 RD'.obj}

/-- The inverse of the equivalence of pushforwards on sections of morphisms. -/
theorem sections_inverse_map {M N : SheafOfModules.{w} RD} (f : M ⟶ N) (W : A)
    (x : (Sheaf.sectionsFunctor JA (op W)).obj ((Sheaf.moduleSheafFunctor RA).obj
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂).inverse.obj M))) :
    (Sheaf.sectionsFunctor JA (op W)).map ((Sheaf.moduleSheafFunctor RA).map
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂).inverse.map f)) x =
      (Sheaf.sectionsFunctor JD (op (e.inverse.obj W))).map
          ((Sheaf.moduleSheafFunctor RD).map f) x :=
  rfl

/-- The restriction maps of the inverse of the equivalence of pushforwards. -/
theorem moduleSheaf_inverse_obj_map (N : SheafOfModules.{w} RD) {W W' : A} (k : W ⟶ W')
    (y : ((Sheaf.moduleSheafFunctor RA).obj
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂).inverse.obj N)).obj.obj
      (op W')) :
    ((Sheaf.moduleSheafFunctor RA).obj
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂).inverse.obj N)).obj.map
        k.op y =
      ((Sheaf.moduleSheafFunctor RD).obj N).obj.map (e.inverse.map k).op y :=
  rfl

omit [JD.HasSheafCompose (forget AddCommGrpCat)] in
/-- The inverse unit of the equivalence of pushforwards is restriction along the counit. -/
theorem sections_unitIso_inv_app (X : SheafOfModules.{w} RA) (W : A)
    (x : (Sheaf.sectionsFunctor JA (op W)).obj ((Sheaf.moduleSheafFunctor RA).obj
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂).inverse.obj
        ((SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂).functor.obj X)))) :
    (Sheaf.sectionsFunctor JA (op W)).map ((Sheaf.moduleSheafFunctor RA).map
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂).unitIso.inv.app X)) x =
      ((Sheaf.moduleSheafFunctor RA).obj X).obj.map (e.counitIso.inv.app W).op x :=
  rfl

omit [JA'.HasSheafCompose (forget AddCommGrpCat)] in
/-- The inverse counit of the equivalence of pushforwards is restriction along the unit. -/
theorem sections_counitIso_inv_app (N : SheafOfModules.{w} RD') (U : D')
    (x : (Sheaf.sectionsFunctor JD' (op U)).obj ((Sheaf.moduleSheafFunctor RD').obj N)) :
    (Sheaf.sectionsFunctor JD' (op U)).map ((Sheaf.moduleSheafFunctor RD').map
      ((SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁' H₂').counitIso.inv.app N))
        x =
      ((Sheaf.moduleSheafFunctor RD').obj N).obj.map (e'.unitIso.inv.app U).op x :=
  rfl

variable {bc : A ⥤ A'} {sbc : D ⥤ D'} [bc.IsContinuous JA JA'] [sbc.IsContinuous JD JD']
  {ρ : RA ⟶ (bc.sheafPushforwardContinuous RingCat.{w} JA JA').obj RA'}
  {σ : RD ⟶ (sbc.sheafPushforwardContinuous RingCat.{w} JD JD').obj RD'}
  (s : sbc ⋙ e'.functor ≅ e.functor ⋙ bc)
  {Φm : SheafOfModules.{w} RD' ⥤ SheafOfModules.{w} RD} (χ : Φm ≅ SheafOfModules.pushforward.{w} σ)
  (Sg : SheafOfModules.pushforward.{w} ρ ⋙ SheafOfModules.pushforward.{w} φe ≅
    SheafOfModules.pushforward.{w} φe' ⋙ Φm)

/-- The components of the square `Sg` of right adjoints on sections, through `s` and `χ`. -/
def SectionsSquareInv (Sg : SheafOfModules.pushforward.{w} ρ ⋙ SheafOfModules.pushforward.{w} φe ≅
    SheafOfModules.pushforward.{w} φe' ⋙ Φm) : Prop :=
  ∀ (M : SheafOfModules.{w} RA') (V : D)
    (y : (Sheaf.sectionsFunctor JD (op V)).obj ((Sheaf.moduleSheafFunctor RD).obj
      (Φm.obj ((SheafOfModules.pushforward.{w} φe').obj M)))),
    (Sheaf.sectionsFunctor JD (op V)).map ((Sheaf.moduleSheafFunctor RD).map (Sg.inv.app M)) y =
      ((Sheaf.moduleSheafFunctor RA').obj M).obj.map (s.inv.app V).op
        ((Sheaf.sectionsFunctor JD (op V)).map ((Sheaf.moduleSheafFunctor RD).map
          (χ.hom.app ((SheafOfModules.pushforward.{w} φe').obj M))) y)

omit [JA.HasSheafCompose (forget AddCommGrpCat)] [JD'.HasSheafCompose (forget AddCommGrpCat)]
  [e.inverse.IsContinuous JA JD] [e'.inverse.IsContinuous JA' JD'] in
/-- The structural square of `s` followed by `χ` satisfies `SectionsSquareInv`. -/
theorem sectionsSquareInv_of_squareIso [(e.functor ⋙ bc).IsContinuous JD JA']
    [(sbc ⋙ e'.functor).IsContinuous JD JA']
    (he : SheafOfModules.comparisonComp φe ρ ≫
      (Functor.sheafPushforwardContinuousNatTrans s.hom RingCat.{w} JD JA').app RA' =
        SheafOfModules.comparisonComp σ φe') :
    SectionsSquareInv s χ (SheafOfModules.pushforwardComp.{w} φe ρ ≪≫
      SheafOfModules.pushforwardCongr₂.{w} _ s he ≪≫
      (SheafOfModules.pushforwardComp.{w} σ φe').symm ≪≫
      Functor.isoWhiskerLeft (SheafOfModules.pushforward.{w} φe') χ.symm) :=
  fun _ _ _ => rfl

/-- The right-hand side of `Stacks.Mates.RightAdjointSquareCompat` on sections, for an
equivalence of pushforwards and a square satisfying
`Stacks.ReindexSquare.SectionsSquareInv`. -/
theorem sections_rhs
    (hSg : SectionsSquareInv s χ Sg)
    (N : SheafOfModules.{w} RD') (W : A)
    (x : (Sheaf.sectionsFunctor JA (op W)).obj ((Sheaf.moduleSheafFunctor RA).obj
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂).inverse.obj
        (Φm.obj N)))) :
    (Sheaf.sectionsFunctor JA (op W)).map ((Sheaf.moduleSheafFunctor RA).map
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂).inverse.map
          (Φm.map ((SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁'
            H₂').counitIso.inv.app N)) ≫
        (SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂).inverse.map
          (Sg.inv.app ((SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁'
            H₂').inverse.obj N)) ≫
        (SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂).unitIso.inv.app
          ((SheafOfModules.pushforward.{w} ρ).obj
            ((SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁'
              H₂').inverse.obj N)))) x =
      ((Sheaf.moduleSheafFunctor RD').obj N).obj.map
        (e'.inverse.map (bc.map (e.counitIso.inv.app W)) ≫
          e'.inverse.map (s.inv.app (e.inverse.obj W)) ≫
          e'.unitIso.inv.app (sbc.obj (e.inverse.obj W))).op
        ((Sheaf.sectionsFunctor JD (op (e.inverse.obj W))).map
          ((Sheaf.moduleSheafFunctor RD).map (χ.hom.app N)) x) := by
  have hχ : ∀ y : (Sheaf.sectionsFunctor JD (op (e.inverse.obj W))).obj
      ((Sheaf.moduleSheafFunctor RD).obj (Φm.obj N)),
      (Sheaf.sectionsFunctor JD (op (e.inverse.obj W))).map
        ((Sheaf.moduleSheafFunctor RD).map (χ.hom.app
          ((SheafOfModules.pushforward.{w} φe').obj
            ((SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁' H₂').inverse.obj N))))
        ((Sheaf.sectionsFunctor JD (op (e.inverse.obj W))).map
          ((Sheaf.moduleSheafFunctor RD).map (Φm.map
            ((SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁'
              H₂').counitIso.inv.app N))) y) =
      (Sheaf.sectionsFunctor JD' (op (sbc.obj (e.inverse.obj W)))).map
        ((Sheaf.moduleSheafFunctor RD').map
          ((SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁' H₂').counitIso.inv.app
            N))
        ((Sheaf.sectionsFunctor JD (op (e.inverse.obj W))).map
          ((Sheaf.moduleSheafFunctor RD).map (χ.hom.app N)) y) := fun y => by
    have h := congrArg (fun f => (Sheaf.sectionsFunctor JD (op (e.inverse.obj W))).map
      ((Sheaf.moduleSheafFunctor RD).map f) y)
      (χ.hom.naturality ((SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁'
        H₂').counitIso.inv.app N))
    simp only [Functor.map_comp, ConcreteCategory.comp_apply, Functor.comp_obj,
      Functor.id_obj] at h
    exact h
  have hk : ∀ z : ((Sheaf.moduleSheafFunctor RD').obj N).obj.obj
      (op (sbc.obj (e.inverse.obj W))),
      ((Sheaf.moduleSheafFunctor RD').obj N).obj.map
        (e'.inverse.map (bc.map (e.counitIso.inv.app W)) ≫
          e'.inverse.map (s.inv.app (e.inverse.obj W)) ≫
          e'.unitIso.inv.app (sbc.obj (e.inverse.obj W))).op z =
      ((Sheaf.moduleSheafFunctor RD').obj N).obj.map
        (e'.inverse.map (bc.map (e.counitIso.inv.app W))).op
        (((Sheaf.moduleSheafFunctor RD').obj N).obj.map
          (e'.inverse.map (s.inv.app (e.inverse.obj W))).op
          (((Sheaf.moduleSheafFunctor RD').obj N).obj.map
            (e'.unitIso.inv.app (sbc.obj (e.inverse.obj W))).op z)) := fun z => by
    simp only [op_comp, Functor.map_comp_apply]
  change ((Sheaf.moduleSheafFunctor RA).obj ((SheafOfModules.pushforward.{w} ρ).obj
      ((SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁'
          H₂').inverse.obj N))).obj.map
      (e.counitIso.inv.app W).op
      ((Sheaf.sectionsFunctor JD (op (e.inverse.obj W))).map ((Sheaf.moduleSheafFunctor RD).map
        (Sg.inv.app ((SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁'
          H₂').inverse.obj N)))
        ((Sheaf.sectionsFunctor JD (op (e.inverse.obj W))).map ((Sheaf.moduleSheafFunctor RD).map
          (Φm.map ((SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁'
            H₂').counitIso.inv.app N))) x)) = _
  rw [hSg ((SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁' H₂').inverse.obj N)
    (e.inverse.obj W) ((Sheaf.sectionsFunctor JD (op (e.inverse.obj W))).map
      ((Sheaf.moduleSheafFunctor RD).map (Φm.map
        ((SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁' H₂').counitIso.inv.app
          N))) x), hχ x]
  exact (hk _).symm

section Compat

variable {φ₂r : SheafOfModules.{w} RD' ⥤ SheafOfModules.{w} RD} (μ : φ₂r ≅ Φm)
  {χr : SheafOfModules.{w} RD' ⥤ SheafOfModules.{w} RA}
  {ψ₁r : SheafOfModules.{w} RA' ⥤ SheafOfModules.{w} RA}
  {φ₁r : SheafOfModules.{w} RD' ⥤ SheafOfModules.{w} RA'}
  {ψ₂r : SheafOfModules.{w} RD ⥤ SheafOfModules.{w} RA}
  (τ₁ : φ₁r ⋙ ψ₁r ≅ χr) (τ₂ : φ₂r ⋙ ψ₂r ≅ χr) (Pψ₁ : ψ₁r ≅ SheafOfModules.pushforward.{w} ρ)
  (Pφ₁ : φ₁r ≅ (SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁' H₂').inverse)
  (Pψ₂ : ψ₂r ≅ (SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂).inverse)

/-- The left-hand side of `Stacks.Mates.RightAdjointSquareCompat` on sections: restriction of
the chart comparison `χ` along the components of the conjugate of `s`. -/
def LHSSections : Prop :=
  ∀ (N : SheafOfModules.{w} RD') (W : A)
    (x : (Sheaf.sectionsFunctor JA (op W)).obj ((Sheaf.moduleSheafFunctor RA).obj
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂).inverse.obj
        (Φm.obj N)))),
    (Sheaf.sectionsFunctor JA (op W)).map ((Sheaf.moduleSheafFunctor RA).map
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂).inverse.map
          (μ.inv.app N) ≫ Pψ₂.inv.app (φ₂r.obj N) ≫ τ₂.hom.app N ≫ τ₁.inv.app N ≫
        Pψ₁.hom.app (φ₁r.obj N) ≫ (SheafOfModules.pushforward.{w} ρ).map (Pφ₁.hom.app N))) x =
      ((Sheaf.moduleSheafFunctor RD').obj N).obj.map
        (e'.inverse.map (bc.map (e.counitIso.inv.app W)) ≫
          e'.inverse.map (s.inv.app (e.inverse.obj W)) ≫
          e'.unitIso.inv.app (sbc.obj (e.inverse.obj W))).op
        ((Sheaf.sectionsFunctor JD (op (e.inverse.obj W))).map
          ((Sheaf.moduleSheafFunctor RD).map (χ.hom.app N)) x)

/-- `Stacks.Mates.RightAdjointSquareCompat` from its two sides on sections. -/
theorem rightAdjointSquareCompat_of_sections (hSg : SectionsSquareInv s χ Sg)
    (hL : LHSSections s χ μ τ₁ τ₂ Pψ₁ Pφ₁ Pψ₂) :
    Stacks.Mates.RightAdjointSquareCompat
      (SheafOfModules.pushforwardPushforwardEquivalence e φe ψe H₁ H₂)
      (SheafOfModules.pushforwardPushforwardEquivalence e' φe' ψe' H₁' H₂') μ τ₁ τ₂ Pψ₁ Pφ₁ Pψ₂
      Sg := fun N =>
  Stacks.Sheaves.RingedToposModules.hom_ext_moduleSheafFunctor
    (Sheaf.hom_ext_sections fun W x => (hL N W.unop x).trans
      (sections_rhs s χ Sg hSg N W.unop x).symm)

end Compat

section Chain

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget AddCommGrpCat.{w})] {R : Sheaf J RingCat.{w}}

/-- A composite of six morphisms of sheaves of modules on a section, from the values of the
first two factors, of the third, and of the last three. -/
theorem sections_comp₆_eq {M₁ M₂ M₃ M₄ M₅ M₆ M₇ : SheafOfModules.{w} R} (f₁ : M₁ ⟶ M₂)
    (f₂ : M₂ ⟶ M₃) (f₃ : M₃ ⟶ M₄) (f₄ : M₄ ⟶ M₅) (f₅ : M₅ ⟶ M₆) (f₆ : M₆ ⟶ M₇) {X : Cᵒᵖ}
    (x₁ : (Sheaf.sectionsFunctor J X).obj ((Sheaf.moduleSheafFunctor R).obj M₁))
    (x₃ : (Sheaf.sectionsFunctor J X).obj ((Sheaf.moduleSheafFunctor R).obj M₃))
    (x₄ : (Sheaf.sectionsFunctor J X).obj ((Sheaf.moduleSheafFunctor R).obj M₄))
    (x₇ : (Sheaf.sectionsFunctor J X).obj ((Sheaf.moduleSheafFunctor R).obj M₇))
    (h₁₂ : (Sheaf.sectionsFunctor J X).map ((Sheaf.moduleSheafFunctor R).map f₂)
      ((Sheaf.sectionsFunctor J X).map ((Sheaf.moduleSheafFunctor R).map f₁) x₁) = x₃)
    (h₃ : (Sheaf.sectionsFunctor J X).map ((Sheaf.moduleSheafFunctor R).map f₃) x₃ = x₄)
    (h₄₅₆ : (Sheaf.sectionsFunctor J X).map ((Sheaf.moduleSheafFunctor R).map f₆)
      ((Sheaf.sectionsFunctor J X).map ((Sheaf.moduleSheafFunctor R).map f₅)
        ((Sheaf.sectionsFunctor J X).map ((Sheaf.moduleSheafFunctor R).map f₄) x₄)) = x₇) :
    (Sheaf.sectionsFunctor J X).map ((Sheaf.moduleSheafFunctor R).map
      (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆)) x₁ = x₇ := by
  subst h₁₂ h₃ h₄₅₆
  simp only [Functor.map_comp, ConcreteCategory.comp_apply]

end Chain

section HomGeneralSquare

/-! The left-hand side on sections when the three comparisons of pushforwards are those of
morphisms of ringed sites.  Every category of the four sites is written as the category of its
ringed topos, `(AlgebraicGeometry.RingedSite.toRingedTopos X).C` with its own instance; the kernel
checks of the statements below are syntactic only at that uniform spelling. -/

open _root_.Stacks.AlgebraicGeometry.RingedSite (HomGeneral)

local notation "𝒯" => AlgebraicGeometry.RingedSite.toRingedTopos

local notation "𝒪" => Stacks.SheafOfModules.Tensor.ringSheaf

variable {XD : AlgebraicGeometry.RingedSite.{u₂, v₂, w}} {YA : AlgebraicGeometry.RingedSite.{u₁,
    v₁, w}}
  {XD' : AlgebraicGeometry.RingedSite.{u₄, v₄, w}} {YA' : AlgebraicGeometry.RingedSite.{u₃, v₃, w}}
  [XD.J.HasSheafCompose (forget RingCat.{w})] [XD.J.HasSheafCompose (forget₂ CommRingCat.{w}
      RingCat.{w})]
  [XD.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [YA.J.HasSheafCompose (forget RingCat.{w})] [YA.J.HasSheafCompose (forget₂ CommRingCat.{w}
      RingCat.{w})]
  [YA.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [XD'.J.HasSheafCompose (forget RingCat.{w})] [XD'.J.HasSheafCompose (forget₂ CommRingCat.{w}
      RingCat.{w})]
  [XD'.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [YA'.J.HasSheafCompose (forget RingCat.{w})] [YA'.J.HasSheafCompose (forget₂ CommRingCat.{w}
      RingCat.{w})]
  [YA'.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (e : @CategoryTheory.Equivalence (AlgebraicGeometry.RingedSite.toRingedTopos XD).C (AlgebraicGeometry.RingedSite.toRingedTopos YA).C (AlgebraicGeometry.RingedSite.toRingedTopos XD).category (AlgebraicGeometry.RingedSite.toRingedTopos YA).category) [hc₁ :
      e.functor.IsContinuous (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (AlgebraicGeometry.RingedSite.toRingedTopos YA).J]
  [hc₂ : e.inverse.IsContinuous (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (AlgebraicGeometry.RingedSite.toRingedTopos XD).J] (hm : IsMorphismOfSites.{w} e.inverse YA.J XD.J)
  (fs : YA.O ⟶ (e.inverse.sheafPushforwardContinuous CommRingCat.{w} YA.J XD.J).obj XD.O)
  (φe : (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O) ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (AlgebraicGeometry.RingedSite.toRingedTopos YA).J).obj (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).O))
  {H₁ : Functor.whiskerRight (NatTrans.op e.counit) (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O).obj =
      (HomGeneral.mk (X := XD) (Y := YA) e.inverse hm fs).toRingedToposSiteHom.fSharpRing.hom ≫
        e.inverse.op.whiskerLeft φe.hom}
  {H₂ : φe.hom ≫ e.functor.op.whiskerLeft (HomGeneral.mk (X := XD) (Y := YA) e.inverse hm
      fs).toRingedToposSiteHom.fSharpRing.hom ≫
      Functor.whiskerRight (NatTrans.op e.unit) (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O).obj = 𝟙 (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O).obj}
  (e' : @CategoryTheory.Equivalence (AlgebraicGeometry.RingedSite.toRingedTopos XD').C (AlgebraicGeometry.RingedSite.toRingedTopos YA').C (AlgebraicGeometry.RingedSite.toRingedTopos XD').category (AlgebraicGeometry.RingedSite.toRingedTopos YA').category) [hc₃ :
      e'.functor.IsContinuous (AlgebraicGeometry.RingedSite.toRingedTopos XD').J (AlgebraicGeometry.RingedSite.toRingedTopos YA').J]
  [hc₄ : e'.inverse.IsContinuous (AlgebraicGeometry.RingedSite.toRingedTopos YA').J (AlgebraicGeometry.RingedSite.toRingedTopos XD').J] (hm' : IsMorphismOfSites.{w} e'.inverse YA'.J
      XD'.J)
  (fs' : YA'.O ⟶ (e'.inverse.sheafPushforwardContinuous CommRingCat.{w} YA'.J XD'.J).obj XD'.O)
  (φe' : (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O) ⟶ (e'.functor.sheafPushforwardContinuous RingCat.{w} (AlgebraicGeometry.RingedSite.toRingedTopos XD').J (AlgebraicGeometry.RingedSite.toRingedTopos
      YA').J).obj (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA').O))
  {H₁' : Functor.whiskerRight (NatTrans.op e'.counit) (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA').O).obj =
      (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm' fs').toRingedToposSiteHom.fSharpRing.hom
        ≫ e'.inverse.op.whiskerLeft φe'.hom}
  {H₂' : φe'.hom ≫ e'.functor.op.whiskerLeft (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
      fs').toRingedToposSiteHom.fSharpRing.hom ≫
      Functor.whiskerRight (NatTrans.op e'.unit) (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O).obj = 𝟙 (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O).obj}
  (g₀ : AlgebraicGeometry.RingedSite.HomGeneral YA' YA)
  [hc₅ : g₀.toRingedToposSiteHom.u.IsContinuous (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (AlgebraicGeometry.RingedSite.toRingedTopos YA').J]
  {Φm φ₂r : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O) ⥤ SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)}

/-- Sections over `W` of the inverse of the equivalence of pushforwards, read on the site `D`. -/
def castSectionsInverse (M : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C) (z :
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor (𝒪
    (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X := XD)
    (Y := YA) e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.obj M)))) :
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD).C (e.inverse.obj W))).obj
      ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)).obj M)) := z

/-- Sections over `e⁻¹ W` read as sections of the inverse of the equivalence of pushforwards. -/
def castSectionsToInverse (M : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C) (z :
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD).C (e.inverse.obj W))).obj
    ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)).obj M))) :
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X :=
      XD) (Y := YA) e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.obj M))) := z

/-- Sections of the inverse of the equivalence of pushforwards read as sections of the
pushforward along the morphism of ringed sites. -/
def castSectionsInverseToPushforwardModules (M : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C) (z
    : ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor (𝒪
    (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X := XD)
    (Y := YA) e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.obj M)))) :
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj ((pushforwardModules (HomGeneral.mk (X := XD) (Y := YA) e.inverse hm
      fs).toRingedToposHom.toRingedToposModulesHom).obj M))) := z

/-- Sections of the direct image of modules along the ringed topos morphism of `g₀` read as
sections of the pushforward along its structure map. -/
def castSectionsPushforwardModules (M : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA').O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C) (z :
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor (𝒪
    (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj ((pushforwardModules g₀.toRingedToposHom.toRingedToposModulesHom).obj M)))) :
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj ((SheafOfModules.pushforward.{w} g₀.toRingedToposSiteHom.fSharpRing).obj M)))
      := z

/-- The same along the second equivalence of pushforwards, under the pushforward along `g₀`. -/
def castSectionsPushforwardInverse (N : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C)
    (z : ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor
      (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj ((SheafOfModules.pushforward.{w} g₀.toRingedToposSiteHom.fSharpRing).obj
      ((pushforwardModules (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
      fs').toRingedToposHom.toRingedToposModulesHom).obj N))))) :
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj ((SheafOfModules.pushforward.{w} g₀.toRingedToposSiteHom.fSharpRing).obj
      ((SheafOfModules.pushforwardPushforwardEquivalence e' φe' (HomGeneral.mk (X := XD') (Y :=
      YA') e'.inverse hm' fs').toRingedToposSiteHom.fSharpRing H₁' H₂').inverse.obj N)))) := z

/-- The comparison of the two pushforwards along the morphism of ringed sites of `e`, with the
target written as the inverse of the equivalence of pushforwards. -/
def homGeneralPushforwardInverseIso : (pushforwardModules (HomGeneral.mk (X := XD) (Y := YA)
    e.inverse hm fs).toRingedToposHom.toRingedToposModulesHom) ≅
    (SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X := XD) (Y := YA)
    e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse := (HomGeneral.mk (X := XD) (Y
    := YA) e.inverse hm fs).pushforwardModulesToposIsoGeneral

/-- The comparison of the two pushforwards along `g₀`, with the target written as the
pushforward along the structure map. -/
def pushforwardModulesIsoPushforward : (pushforwardModules
    g₀.toRingedToposHom.toRingedToposModulesHom) ≅ (SheafOfModules.pushforward.{w}
    g₀.toRingedToposSiteHom.fSharpRing) := g₀.pushforwardModulesToposIsoGeneral

omit [XD.J.HasSheafCompose (forget RingCat)] [XD.J.HasSheafCompose (forget₂ CommRingCat RingCat)]
  [YA.J.HasSheafCompose (forget RingCat)] [YA.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The inverse of the equivalence of pushforwards on sections of a morphism, read on the site
`D` through the casts of sections. -/
theorem sections_inverse_map_castSections (M M' : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)) (f : M ⟶ M') (W
    : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C)
    (x : ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor
      (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X
      := XD) (Y := YA) e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.obj M)))) (y
      : ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD).C (e.inverse.obj W))).obj
      ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)).obj M')))
    (h : ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD).C (e.inverse.obj W))).map
      ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)).map (f)) (castSectionsInverse (e := e) (hm := hm)
      (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) M W x)) = y) :
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X :=
      XD) (Y := YA) e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.map f)) x) =
      castSectionsToInverse (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) M' W y
      := h

/-- The inverse comparison of the two pushforwards along the morphism of ringed sites of `e` is
the cast of sections. -/
theorem sections_homGeneralPushforwardInverseIso_inv_app (M : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)) (W :
    (AlgebraicGeometry.RingedSite.toRingedTopos YA).C)
    (x : ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor
      (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X
      := XD) (Y := YA) e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.obj M)))) :
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map ((homGeneralPushforwardInverseIso (e := e) (hm := hm) (fs := fs) (φe := φe)
      (H₁ := H₁) (H₂ := H₂)).inv.app M)) x) = castSectionsInverseToPushforwardModules (e := e) (hm
      := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) M W x :=
  AlgebraicGeometry.RingedSite.HomGeneral.val_app_pushforwardModulesToposIsoGeneral_inv_app
      (HomGeneral.mk (X := XD) (Y := YA) e.inverse hm fs) M (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W) x

omit [YA.J.HasSheafCompose (forget RingCat)]
  [YA.J.HasSheafCompose (forget₂ CommRingCat RingCat)] hc₅ in
/-- The pushforward along `g₀` of the comparison of the two pushforwards along the morphism of
ringed sites of `e'` is the cast of sections. -/
theorem sections_pushforward_map_homGeneralPushforwardInverseIso_hom_app (N : SheafOfModules.{w} (𝒪
    (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C)
    (x : ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor
      (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj ((SheafOfModules.pushforward.{w} g₀.toRingedToposSiteHom.fSharpRing).obj
      ((pushforwardModules (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
      fs').toRingedToposHom.toRingedToposModulesHom).obj N))))) :
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map ((SheafOfModules.pushforward.{w} g₀.toRingedToposSiteHom.fSharpRing).map
      ((homGeneralPushforwardInverseIso (e := e') (hm := hm') (fs := fs') (φe := φe') (H₁ := H₁')
      (H₂ := H₂')).hom.app N))) x) =
      castSectionsPushforwardInverse (e' := e') (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁')
        (H₂' := H₂') (g₀ := g₀) N W x :=
  have : g₀.toRingedToposSiteHom.u.IsContinuous (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (AlgebraicGeometry.RingedSite.toRingedTopos YA').J :=
    g₀.toRingedToposSiteHom.isContinuous
  (sections_pushforward_map g₀.toRingedToposSiteHom.fSharpRing ((homGeneralPushforwardInverseIso
      (e := e') (hm := hm') (fs := fs') (φe := φe') (H₁ := H₁') (H₂ := H₂')).hom.app N) W x).trans
    (AlgebraicGeometry.RingedSite.HomGeneral.sections_pushforwardModulesToposIsoGeneral_hom_app
      (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm' fs') N (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA').C
        (g₀.toRingedToposSiteHom.u.obj W)) x)

omit hc₃ hc₄ hc₅ fs' in
/-- The comparison of the two pushforwards along `g₀`, at a pushforward along the morphism of
ringed sites of `e'`, is the cast of sections. -/
theorem sections_pushforwardModulesIsoPushforward_hom_app
    (fs' : letI : e'.inverse.IsContinuous YA'.J XD'.J := hm'.toIsContinuous
      YA'.O ⟶ (e'.inverse.sheafPushforwardContinuous CommRingCat.{w} YA'.J XD'.J).obj XD'.O)
    (N : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C)
    (x : (Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor
      (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj (((pushforwardModules (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
      fs').toRingedToposHom.toRingedToposModulesHom) ⋙ (pushforwardModules
      g₀.toRingedToposHom.toRingedToposModulesHom)).obj N))) :
    (Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos
      YA).O)).map (X := ((pushforwardModules (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
      fs').toRingedToposHom.toRingedToposModulesHom) ⋙ (pushforwardModules
      g₀.toRingedToposHom.toRingedToposModulesHom)).obj N) ((pushforwardModulesIsoPushforward (g₀
      := g₀)).hom.app ((pushforwardModules (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
      fs').toRingedToposHom.toRingedToposModulesHom).obj N))) x =
      castSectionsPushforwardModules (g₀ := g₀) ((pushforwardModules (HomGeneral.mk (X := XD') (Y
        := YA') e'.inverse hm' fs').toRingedToposHom.toRingedToposModulesHom).obj N) W x :=
  AlgebraicGeometry.RingedSite.HomGeneral.val_app_pushforwardModulesToposIsoGeneral_hom_app g₀
      ((pushforwardModules (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
      fs').toRingedToposHom.toRingedToposModulesHom).obj N) (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W) x

variable {sbc : @CategoryTheory.Functor (AlgebraicGeometry.RingedSite.toRingedTopos XD).C (AlgebraicGeometry.RingedSite.toRingedTopos XD).category (AlgebraicGeometry.RingedSite.toRingedTopos XD').C (AlgebraicGeometry.RingedSite.toRingedTopos XD').category} [hc₆ :
    sbc.IsContinuous (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (AlgebraicGeometry.RingedSite.toRingedTopos XD').J]
  {σ : (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O) ⟶ (sbc.sheafPushforwardContinuous RingCat.{w} (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (AlgebraicGeometry.RingedSite.toRingedTopos XD').J).obj (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos
      XD').O)}
  (s : sbc ⋙ e'.functor ≅ e.functor ⋙ g₀.toRingedToposSiteHom.u)
  (χ : Φm ≅ SheafOfModules.pushforward.{w} σ) (μ : φ₂r ≅ Φm)
  {χr : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O) ⥤ SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)}
  (τ₁ : (pushforwardModules (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
      fs').toRingedToposHom.toRingedToposModulesHom) ⋙ (pushforwardModules
      g₀.toRingedToposHom.toRingedToposModulesHom) ≅ χr) (τ₂ : φ₂r ⋙ (pushforwardModules
      (HomGeneral.mk (X := XD) (Y := YA) e.inverse hm fs).toRingedToposHom.toRingedToposModulesHom)
      ≅ χr)
  (Rμ : ∀ (N : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (V : (AlgebraicGeometry.RingedSite.toRingedTopos XD).C), ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos XD).J
      (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD).C V)).obj ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)).obj (Φm.obj N))) →
      ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD).C V)).obj ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)).obj (φ₂r.obj N))))

/-- The comparison `μ` on sections over the site `D`. -/
def SectionsInvApp : Prop :=
  ∀ (N : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (V : (AlgebraicGeometry.RingedSite.toRingedTopos XD).C) (x : ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos XD).J
      (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD).C V)).obj ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)).obj (Φm.obj N)))),
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD).C V)).map ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)).map (μ.inv.app N)) x) = Rμ N V x

/-- The value of the left-hand side of `Stacks.Mates.RightAdjointSquareCompat` on sections, after
the three comparisons of pushforwards along morphisms of ringed sites are read as identities, is
the right-hand side of `Stacks.ReindexSquare.LHSSections`. -/
def LHSSectionsTail : Prop :=
  ∀ (N : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C) (x : ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J
      (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X := XD) (Y := YA)
      e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.obj (Φm.obj N))))),
    castSectionsPushforwardInverse (e' := e') (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁')
      (H₂' := H₂') (g₀ := g₀) N W (castSectionsPushforwardModules (g₀ := g₀) ((pushforwardModules
      (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
      fs').toRingedToposHom.toRingedToposModulesHom).obj N) W ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J
      (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map ((τ₁.inv.app N)))
      ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map ((τ₂.hom.app N))) (castSectionsInverseToPushforwardModules (e := e) (hm := hm)
      (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (φ₂r.obj N) W (castSectionsToInverse (e := e) (hm
      := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (φ₂r.obj N) W (Rμ N (e.inverse.obj W)
      (castSectionsInverse (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (Φm.obj
      N) W x))))))) =
      ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)).obj N).obj.map
        (e'.inverse.map (g₀.toRingedToposSiteHom.u.map (e.counitIso.inv.app W)) ≫
          e'.inverse.map (s.inv.app (e.inverse.obj W)) ≫
          e'.unitIso.inv.app (sbc.obj (e.inverse.obj W))).op
        ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD).C (e.inverse.obj W))).map
          ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)).map (χ.hom.app N)) x)

/-- The left-hand side of `Stacks.ReindexSquare.LHSSectionsTail` has the value `F`. -/
def LHSSectionsTailEq (F : ∀ (N : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C),
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J
      (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X := XD) (Y := YA)
      e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.obj (Φm.obj N)))) →
          ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)).obj N).obj.obj
          (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD').C (e'.inverse.obj (g₀.toRingedToposSiteHom.u.obj W)))) : Prop :=
  ∀ (N : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C) (x : ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J
      (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X := XD) (Y := YA)
      e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.obj (Φm.obj N))))),
    castSectionsPushforwardInverse (e' := e') (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁')
      (H₂' := H₂') (g₀ := g₀) N W (castSectionsPushforwardModules (g₀ := g₀) ((pushforwardModules
      (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
      fs').toRingedToposHom.toRingedToposModulesHom).obj N) W ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J
      (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map ((τ₁.inv.app N)))
      ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map ((τ₂.hom.app N))) (castSectionsInverseToPushforwardModules (e := e) (hm := hm)
      (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (φ₂r.obj N) W (castSectionsToInverse (e := e) (hm
      := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (φ₂r.obj N) W (Rμ N (e.inverse.obj W)
      (castSectionsInverse (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (Φm.obj
      N) W x))))))) = F N W x

/-- The value `F` is the right-hand side of `Stacks.ReindexSquare.LHSSectionsTail`. -/
def LHSSectionsTailValue (F : ∀ (N : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C),
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J
      (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X := XD) (Y := YA)
      e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.obj (Φm.obj N)))) →
          ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)).obj N).obj.obj
          (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD').C (e'.inverse.obj (g₀.toRingedToposSiteHom.u.obj W)))) : Prop :=
  ∀ (N : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C) (x : ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J
      (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X := XD) (Y := YA)
      e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.obj (Φm.obj N))))),
    F N W x = ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)).obj N).obj.map
        (e'.inverse.map (g₀.toRingedToposSiteHom.u.map (e.counitIso.inv.app W)) ≫
          e'.inverse.map (s.inv.app (e.inverse.obj W)) ≫
          e'.unitIso.inv.app (sbc.obj (e.inverse.obj W))).op
        ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD).C (e.inverse.obj W))).map
          ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)).map (χ.hom.app N)) x)

/-- The components of the inverse of the conjugate of `s`: the restriction map of the
right-hand side of `Stacks.ReindexSquare.LHSSectionsTail`. -/
def conjRestriction (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C) : e'.inverse.obj (g₀.toRingedToposSiteHom.u.obj W) ⟶
    sbc.obj (e.inverse.obj W) :=
  e'.inverse.map (g₀.toRingedToposSiteHom.u.map (e.counitIso.inv.app W)) ≫
    e'.inverse.map (s.inv.app (e.inverse.obj W)) ≫ e'.unitIso.inv.app (sbc.obj (e.inverse.obj W))

omit hc₅ in
/-- `Stacks.ReindexSquare.LHSSectionsTail` through an intermediate value `F`. -/
theorem lhsSectionsTail_of_eq (F : ∀ (N : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C),
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J
      (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X := XD) (Y := YA)
      e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.obj (Φm.obj N)))) →
          ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)).obj N).obj.obj
          (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD').C (e'.inverse.obj (g₀.toRingedToposSiteHom.u.obj W))))
    (hF : LHSSectionsTailEq (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂)
        (e' := e') (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁') (H₂' := H₂') (g₀ := g₀)
        (τ₁ := τ₁) (τ₂ := τ₂) (Rμ := Rμ) F)
    (hR : LHSSectionsTailValue (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂)
        (e' := e') (g₀ := g₀) (s := s) (χ := χ) F) :
    LHSSectionsTail (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (e' := e')
        (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁') (H₂' := H₂') (g₀ := g₀) (s := s)
        (χ := χ) (τ₁ := τ₁) (τ₂ := τ₂) (Rμ := Rμ) :=
  fun N W x => (hF N W x).trans (hR N W x)

omit hc₅ in
/-- `Stacks.ReindexSquare.LHSSectionsTail` from the value of the left-hand side written through
`Stacks.ReindexSquare.conjRestriction` and a family `Gχ` of maps of sections over the objects of
the site `D` that is `χ` on sections over each object. -/
theorem lhsSectionsTail_of_chart
    (Gχ : ∀ (N : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (V : (AlgebraicGeometry.RingedSite.toRingedTopos XD).C),
      (Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD).C V)).obj
        ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)).obj (Φm.obj N)) →
      ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)).obj N).obj.obj (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD').C (sbc.obj V)))
    (hG : ∀ N V y, (Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD).C V)).map
        ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)).map (χ.hom.app N)) y = Gχ N V y)
    (hF : LHSSectionsTailEq (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂)
        (e' := e') (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁') (H₂' := H₂') (g₀ := g₀)
        (τ₁ := τ₁) (τ₂ := τ₂) (Rμ := Rμ)
      (fun N W x => ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)).obj N).obj.map
        (conjRestriction (e := e) (e' := e') (g₀ := g₀) (s := s) W).op
        (Gχ N (e.inverse.obj W) (castSectionsInverse (e := e) (hm := hm) (fs := fs) (φe := φe)
            (H₁ := H₁) (H₂ := H₂) (Φm.obj N) W x)))) :
    LHSSectionsTail (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (e' := e')
        (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁') (H₂' := H₂') (g₀ := g₀) (s := s)
        (χ := χ) (τ₁ := τ₁) (τ₂ := τ₂) (Rμ := Rμ) :=
  lhsSectionsTail_of_eq (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (e' := e')
      (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁') (H₂' := H₂') (g₀ := g₀) (s := s) (χ := χ)
      (τ₁ := τ₁) (τ₂ := τ₂) (Rμ := Rμ) _ hF
    (fun N W x => congrArg (fun y => ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)).obj N).obj.map
        (conjRestriction (e := e) (e' := e') (g₀ := g₀) (s := s) W).op y)
      (hG N (e.inverse.obj W) (castSectionsInverse (e := e) (hm := hm) (fs := fs) (φe := φe)
          (H₁ := H₁) (H₂ := H₂) (Φm.obj N) W x)).symm)

omit [XD'.J.HasSheafCompose (forget RingCat)]
  [XD'.J.HasSheafCompose (forget₂ CommRingCat RingCat)]
  [XD'.J.HasSheafCompose (forget AddCommGrpCat)] in
/-- The first two factors of the left-hand side of `Stacks.Mates.RightAdjointSquareCompat` on
sections: `μ⁻¹` on sections over the site `D`, then the casts of sections. -/
theorem sections_lhs_first_two (hμ : SectionsInvApp (μ := μ) (Rμ := Rμ)) (N : SheafOfModules.{w} (𝒪
    (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C) (x : ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj
    ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj ((SheafOfModules.pushforwardPushforwardEquivalence
    e φe (HomGeneral.mk (X := XD) (Y := YA) e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁
    H₂).inverse.obj (Φm.obj N))))) :
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map ((homGeneralPushforwardInverseIso (e := e) (hm := hm) (fs := fs) (φe := φe)
      (H₁ := H₁) (H₂ := H₂)).inv.app (φ₂r.obj N))) ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X := XD) (Y := YA)
      e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.map (μ.inv.app N))) x)) =
      (castSectionsInverseToPushforwardModules (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁)
      (H₂ := H₂) (φ₂r.obj N) W (castSectionsToInverse (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁
      := H₁) (H₂ := H₂) (φ₂r.obj N) W (Rμ N (e.inverse.obj W) (castSectionsInverse (e := e) (hm :=
      hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (Φm.obj N) W x)))) :=
  (congrArg (fun z => ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map
      ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map ((homGeneralPushforwardInverseIso (e := e) (hm
      := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂)).inv.app (φ₂r.obj N))) z))
    (sections_inverse_map_castSections (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ :=
      H₂) (Φm.obj N) (φ₂r.obj N) (μ.inv.app N) W x _
      (hμ N (e.inverse.obj W) (castSectionsInverse (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ :=
        H₁) (H₂ := H₂) (Φm.obj N) W x)))).trans
    (sections_homGeneralPushforwardInverseIso_inv_app (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁
      := H₁) (H₂ := H₂) (φ₂r.obj N) W (castSectionsToInverse (e := e) (hm := hm) (fs := fs) (φe :=
      φe) (H₁ := H₁) (H₂ := H₂) (φ₂r.obj N) W (Rμ N (e.inverse.obj W) (castSectionsInverse (e := e)
      (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (Φm.obj N) W x))))

omit hc₅ in
/-- The last three factors of the left-hand side of `Stacks.Mates.RightAdjointSquareCompat` on
sections: `τ₁⁻¹`, then the casts of sections. -/
theorem sections_lhs_last_three (N : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C) (y : _) :
    ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map ((SheafOfModules.pushforward.{w} g₀.toRingedToposSiteHom.fSharpRing).map
      ((homGeneralPushforwardInverseIso (e := e') (hm := hm') (fs := fs') (φe := φe') (H₁ := H₁')
      (H₂ := H₂')).hom.app N))) ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map
      ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map (X := ((pushforwardModules (HomGeneral.mk (X :=
      XD') (Y := YA') e'.inverse hm' fs').toRingedToposHom.toRingedToposModulesHom) ⋙
      (pushforwardModules g₀.toRingedToposHom.toRingedToposModulesHom)).obj N)
      ((pushforwardModulesIsoPushforward (g₀ := g₀)).hom.app ((pushforwardModules (HomGeneral.mk (X
      := XD') (Y := YA') e'.inverse hm' fs').toRingedToposHom.toRingedToposModulesHom).obj N)))
      ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map (τ₁.inv.app N)) y))) =
      castSectionsPushforwardInverse (e' := e') (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁')
        (H₂' := H₂') (g₀ := g₀) N W (castSectionsPushforwardModules (g₀ := g₀) ((pushforwardModules
        (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
        fs').toRingedToposHom.toRingedToposModulesHom).obj N) W ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J
        (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map (τ₁.inv.app N))
        y)) :=
  have : g₀.toRingedToposSiteHom.u.IsContinuous (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (AlgebraicGeometry.RingedSite.toRingedTopos YA').J :=
    g₀.toRingedToposSiteHom.isContinuous
  (congrArg (fun z => ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map
      ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map ((SheafOfModules.pushforward.{w}
      g₀.toRingedToposSiteHom.fSharpRing).map ((homGeneralPushforwardInverseIso (e := e') (hm :=
      hm') (fs := fs') (φe := φe') (H₁ := H₁') (H₂ := H₂')).hom.app N))) z))
    (sections_pushforwardModulesIsoPushforward_hom_app (e' := e') (hm' := hm') (fs' := fs') (g₀ :=
      g₀) N W ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map
      ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map (τ₁.inv.app N)) y))).trans
    (sections_pushforward_map_homGeneralPushforwardInverseIso_hom_app (e' := e') (hm' := hm') (fs'
      := fs') (H₁' := H₁') (H₂' := H₂') (φe' := φe') (g₀ := g₀) N W _)

omit hc₅ in
/-- The left-hand side of `Stacks.Mates.RightAdjointSquareCompat` on sections, up to its last
factor, when the three comparisons of pushforwards are those of morphisms of ringed sites. -/
theorem sections_lhs_eq_of_homGeneral (hμ : SectionsInvApp (μ := μ) (Rμ := Rμ))
    (N : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C)
    (x : ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor
      (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X
      := XD) (Y := YA) e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.obj (Φm.obj
      N))))) :
    (Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos
      YA).O)).map
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X := XD) (Y := YA)
        e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.map (μ.inv.app N) ≫
        (homGeneralPushforwardInverseIso (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂
        := H₂)).inv.app (φ₂r.obj N) ≫ τ₂.hom.app N ≫ τ₁.inv.app N ≫
        (pushforwardModulesIsoPushforward (g₀ := g₀)).hom.app ((pushforwardModules (HomGeneral.mk
          (X := XD') (Y := YA') e'.inverse hm' fs').toRingedToposHom.toRingedToposModulesHom).obj
          N) ≫
        (SheafOfModules.pushforward.{w} g₀.toRingedToposSiteHom.fSharpRing).map
          ((homGeneralPushforwardInverseIso (e := e') (hm := hm') (fs := fs') (φe := φe') (H₁ :=
          H₁') (H₂ := H₂')).hom.app N))) x =
      (castSectionsPushforwardInverse (e' := e') (hm' := hm') (fs' := fs') (φe' := φe') (H₁' :=
        H₁') (H₂' := H₂') (g₀ := g₀) N W (castSectionsPushforwardModules (g₀ := g₀)
        ((pushforwardModules (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
        fs').toRingedToposHom.toRingedToposModulesHom).obj N) W ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J
        (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map (τ₁.inv.app N))
        ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor
        (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map (τ₂.hom.app N)) (castSectionsInverseToPushforwardModules (e := e) (hm :=
        hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (φ₂r.obj N) W (castSectionsToInverse (e :=
        e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (φ₂r.obj N) W (Rμ N
        (e.inverse.obj W) (castSectionsInverse (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁)
        (H₂ := H₂) (Φm.obj N) W x)))))))) :=
  have : g₀.toRingedToposSiteHom.u.IsContinuous (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (AlgebraicGeometry.RingedSite.toRingedTopos YA').J :=
    g₀.toRingedToposSiteHom.isContinuous
  sections_comp₆_eq (M₅ := ((pushforwardModules (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
      fs').toRingedToposHom.toRingedToposModulesHom) ⋙ (pushforwardModules
      g₀.toRingedToposHom.toRingedToposModulesHom)).obj N) _ _ _ _ _ _ x
      (castSectionsInverseToPushforwardModules (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁)
      (H₂ := H₂) (φ₂r.obj N) W (castSectionsToInverse (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁
      := H₁) (H₂ := H₂) (φ₂r.obj N) W (Rμ N (e.inverse.obj W) (castSectionsInverse (e := e) (hm :=
      hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (Φm.obj N) W x)))) ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos
      YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map (τ₂.hom.app
      N)) (castSectionsInverseToPushforwardModules (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ :=
      H₁) (H₂ := H₂) (φ₂r.obj N) W (castSectionsToInverse (e := e) (hm := hm) (fs := fs) (φe := φe)
      (H₁ := H₁) (H₂ := H₂) (φ₂r.obj N) W (Rμ N (e.inverse.obj W) (castSectionsInverse (e := e) (hm
      := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (Φm.obj N) W x)))))
      (castSectionsPushforwardInverse (e' := e') (hm' := hm') (fs' := fs') (φe' := φe') (H₁' :=
      H₁') (H₂' := H₂') (g₀ := g₀) N W (castSectionsPushforwardModules (g₀ := g₀)
      ((pushforwardModules (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
      fs').toRingedToposHom.toRingedToposModulesHom).obj N) W ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J
      (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map (τ₁.inv.app N))
      ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪
      (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map (τ₂.hom.app N)) (castSectionsInverseToPushforwardModules (e := e) (hm := hm)
      (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (φ₂r.obj N) W (castSectionsToInverse (e := e) (hm
      := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (φ₂r.obj N) W (Rμ N (e.inverse.obj W)
      (castSectionsInverse (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (Φm.obj
      N) W x))))))))
    (sections_lhs_first_two (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) μ Rμ hμ
      N W x) rfl (sections_lhs_last_three (e' := e') (hm' := hm') (fs' := fs') (H₁' := H₁') (H₂' :=
      H₂') (φe' := φe') (g₀ := g₀) (τ₁ := τ₁) N W ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos
      YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).map (τ₂.hom.app N))
      (castSectionsInverseToPushforwardModules (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁)
      (H₂ := H₂) (φ₂r.obj N) W (castSectionsToInverse (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁
      := H₁) (H₂ := H₂) (φ₂r.obj N) W (Rμ N (e.inverse.obj W) (castSectionsInverse (e := e) (hm :=
      hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (Φm.obj N) W x))))))

omit hc₅ in
/-- The left-hand side of `Stacks.Mates.RightAdjointSquareCompat` on sections when the three
comparisons of pushforwards are those of morphisms of ringed sites. -/
theorem sections_lhs_of_homGeneral (hμ : SectionsInvApp (μ := μ) (Rμ := Rμ))
    (h₇ : LHSSectionsTail (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (e' :=
      e') (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁') (H₂' := H₂') (g₀ := g₀) (s := s) (χ
      := χ) (τ₁ := τ₁) (τ₂ := τ₂) (Rμ := Rμ))
    (N : SheafOfModules.{w} (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (W : (AlgebraicGeometry.RingedSite.toRingedTopos YA).C)
    (x : ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).obj ((Sheaf.moduleSheafFunctor
      (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)).obj ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X
      := XD) (Y := YA) e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.obj (Φm.obj
      N))))) :
    (Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos YA).C W)).map ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos
      YA).O)).map
      ((SheafOfModules.pushforwardPushforwardEquivalence e φe (HomGeneral.mk (X := XD) (Y := YA)
        e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂).inverse.map (μ.inv.app N) ≫
        (homGeneralPushforwardInverseIso (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂
        := H₂)).inv.app (φ₂r.obj N) ≫ τ₂.hom.app N ≫ τ₁.inv.app N ≫
        (pushforwardModulesIsoPushforward (g₀ := g₀)).hom.app ((pushforwardModules (HomGeneral.mk
          (X := XD') (Y := YA') e'.inverse hm' fs').toRingedToposHom.toRingedToposModulesHom).obj
          N) ≫
        (SheafOfModules.pushforward.{w} g₀.toRingedToposSiteHom.fSharpRing).map
          ((homGeneralPushforwardInverseIso (e := e') (hm := hm') (fs := fs') (φe := φe') (H₁ :=
          H₁') (H₂ := H₂')).hom.app N))) x =
      ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)).obj N).obj.map
        (e'.inverse.map (g₀.toRingedToposSiteHom.u.map (e.counitIso.inv.app W)) ≫
          e'.inverse.map (s.inv.app (e.inverse.obj W)) ≫
          e'.unitIso.inv.app (sbc.obj (e.inverse.obj W))).op
        ((Sheaf.sectionsFunctor (AlgebraicGeometry.RingedSite.toRingedTopos XD).J (@Opposite.op (AlgebraicGeometry.RingedSite.toRingedTopos XD).C (e.inverse.obj W))).map
          ((Sheaf.moduleSheafFunctor (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)).map (χ.hom.app N)) x) :=
  have : g₀.toRingedToposSiteHom.u.IsContinuous (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (AlgebraicGeometry.RingedSite.toRingedTopos YA').J :=
    g₀.toRingedToposSiteHom.isContinuous
  (sections_lhs_eq_of_homGeneral (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂)
      (e' := e') (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁') (H₂' := H₂') (g₀ := g₀) (μ :=
      μ) (τ₁ := τ₁) (τ₂ := τ₂) (Rμ := Rμ) hμ N W x).trans (h₇ N W x)

omit hc₅ in
/-- `Stacks.ReindexSquare.LHSSections` when the three comparisons of pushforwards are those of
morphisms of ringed sites, from `μ` on sections and the value of the remaining composite. -/
theorem lhsSections_of_homGeneral (hμ : SectionsInvApp (μ := μ) (Rμ := Rμ))
    (h₇ : LHSSectionsTail (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂) (e' :=
      e') (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁') (H₂' := H₂') (g₀ := g₀) (s := s) (χ
      := χ) (τ₁ := τ₁) (τ₂ := τ₂) (Rμ := Rμ)) :
    LHSSections (A := (AlgebraicGeometry.RingedSite.toRingedTopos YA).C) (D := (AlgebraicGeometry.RingedSite.toRingedTopos XD).C) (A' := (AlgebraicGeometry.RingedSite.toRingedTopos YA').C) (D' := (AlgebraicGeometry.RingedSite.toRingedTopos XD').C) (JA := (AlgebraicGeometry.RingedSite.toRingedTopos
      YA).J) (JD := (AlgebraicGeometry.RingedSite.toRingedTopos XD).J) (JA' := (AlgebraicGeometry.RingedSite.toRingedTopos YA').J) (JD' := (AlgebraicGeometry.RingedSite.toRingedTopos XD').J)
      (RA := (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA).O)) (RD := (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD).O)) (RA' := (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos YA').O)) (RD' := (𝒪 (AlgebraicGeometry.RingedSite.toRingedTopos XD').O)) (e :=
        e) (e' := e')
      (φe := φe) (ψe := (HomGeneral.mk (X := XD) (Y := YA) e.inverse hm
        fs).toRingedToposSiteHom.fSharpRing) (H₁ := H₁) (H₂ := H₂)
      (φe' := φe') (ψe' := (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
        fs').toRingedToposSiteHom.fSharpRing) (H₁' := H₁') (H₂' := H₂')
      (bc := g₀.toRingedToposSiteHom.u) (ρ := g₀.toRingedToposSiteHom.fSharpRing) s χ μ τ₁ τ₂
        (pushforwardModulesIsoPushforward (g₀ := g₀))
      (homGeneralPushforwardInverseIso (e := e') (hm := hm') (fs := fs') (φe := φe') (H₁ := H₁')
        (H₂ := H₂')) (homGeneralPushforwardInverseIso (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁
        := H₁) (H₂ := H₂)) :=
  have : g₀.toRingedToposSiteHom.u.IsContinuous (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (AlgebraicGeometry.RingedSite.toRingedTopos YA').J :=
    g₀.toRingedToposSiteHom.isContinuous
  fun N W x => sections_lhs_of_homGeneral (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂
      := H₂) (e' := e') (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁') (H₂' := H₂') (g₀ := g₀)
      (s := s) (χ := χ) (μ := μ) (τ₁ := τ₁) (τ₂ := τ₂) (Rμ := Rμ) hμ h₇ N W x

omit hc₅ in
/-- `Stacks.Mates.RightAdjointSquareCompat` for the two equivalences of pushforwards of morphisms
of ringed sites `e` and `e'`, the three comparisons of pushforwards along morphisms of ringed
sites, and a square `Sg` of right adjoints satisfying `Stacks.ReindexSquare.SectionsSquareInv`,
from `μ` on sections and the value of the remaining composite. -/
theorem rightAdjointSquareCompat_of_homGeneral
    (Sg : SheafOfModules.pushforward.{w} g₀.toRingedToposSiteHom.fSharpRing ⋙
      SheafOfModules.pushforward.{w} φe ≅ SheafOfModules.pushforward.{w} φe' ⋙ Φm)
    (hSg : SectionsSquareInv s χ Sg)
    (hμ : SectionsInvApp (μ := μ) (Rμ := Rμ))
    (h₇ : LHSSectionsTail (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁) (H₂ := H₂)
      (e' := e') (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁') (H₂' := H₂') (g₀ := g₀)
      (s := s) (χ := χ) (τ₁ := τ₁) (τ₂ := τ₂) (Rμ := Rμ)) :
    Stacks.Mates.RightAdjointSquareCompat
      (SheafOfModules.pushforwardPushforwardEquivalence e φe
        (HomGeneral.mk (X := XD) (Y := YA) e.inverse hm fs).toRingedToposSiteHom.fSharpRing H₁ H₂)
      (SheafOfModules.pushforwardPushforwardEquivalence e' φe'
        (HomGeneral.mk (X := XD') (Y := YA') e'.inverse hm'
            fs').toRingedToposSiteHom.fSharpRing H₁' H₂')
      μ τ₁ τ₂ (pushforwardModulesIsoPushforward (g₀ := g₀))
      (homGeneralPushforwardInverseIso (e := e') (hm := hm') (fs := fs') (φe := φe') (H₁ := H₁')
        (H₂ := H₂'))
      (homGeneralPushforwardInverseIso (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁)
        (H₂ := H₂))
      Sg :=
  have : g₀.toRingedToposSiteHom.u.IsContinuous (AlgebraicGeometry.RingedSite.toRingedTopos YA).J (AlgebraicGeometry.RingedSite.toRingedTopos YA').J :=
    g₀.toRingedToposSiteHom.isContinuous
  rightAdjointSquareCompat_of_sections (s := s) (χ := χ) (μ := μ)
    (hSg := hSg)
    (hL := lhsSections_of_homGeneral (e := e) (hm := hm) (fs := fs) (φe := φe) (H₁ := H₁)
      (H₂ := H₂)
      (e' := e') (hm' := hm') (fs' := fs') (φe' := φe') (H₁' := H₁') (H₂' := H₂') (g₀ := g₀)
      (s := s) (χ := χ) (μ := μ) (τ₁ := τ₁) (τ₂ := τ₂) (Rμ := Rμ) hμ h₇)

end HomGeneralSquare

end Stacks.ReindexSquare

namespace AlgebraicGeometry.Space

open CategoryTheory Opposite
open Stacks.Sheaves.RingedToposModules

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {T' T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : T' ⟶ T)
  (hg : yoneda.relativelyRepresentable (yoneda.map g))

attribute [local implicit_reducible] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite

/-- The structure sheaf of rings of `yoneda.obj U` at the spelling of the native 04M0
equivalence. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.representedSiteRing (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :=
  Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
    (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj U))
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj U))
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)))).O

/-- The structure sheaf of rings of the scheme underlying `U` at the spelling of the ringed
topos of its small étale site. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.representedSchemeRing (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :=
  Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) U.left.obj U.left.property).toRingedTopos.O

/-- `AlgebraicGeometry.Space.representedModulePushforwardSquareIso` on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sectionsSquareInv_representedModulePushforwardSquareIso :
    Stacks.ReindexSquare.SectionsSquareInv.{u, u, u, u, u, u + 1, u + 1, u + 1, u + 1}
      (JA := Stacks.AlgebraicGeometry.Space.representedSchemeSmallEtaleTopology B S hS T)
      (JA' := Stacks.AlgebraicGeometry.Space.representedSchemeSmallEtaleTopology B S hS T')
      (JD := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
      (JD' := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
      (Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg)
      (Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg)
      (Stacks.AlgebraicGeometry.Space.representedModulePushforwardSquareIso B S hS g hg) :=
  Stacks.ReindexSquare.sectionsSquareInv_of_squareIso
    (JA := Stacks.AlgebraicGeometry.Space.representedSchemeSmallEtaleTopology B S hS T)
    (JA' := Stacks.AlgebraicGeometry.Space.representedSchemeSmallEtaleTopology B S hS T')
    (JD := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (JD' := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg)
    (Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg)
    (Stacks.AlgebraicGeometry.Space.representedStructureMapRing_square B S hS g hg)

/-- `AlgebraicGeometry.Space.representedSitePushforwardSquareIso` on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sectionsSquareInv_representedSitePushforwardSquareIso :
    Stacks.ReindexSquare.SectionsSquareInv.{u, u, u, u, u, u + 1, u + 1, u + 1, u + 1}
        (JA := Stacks.AlgebraicGeometry.Space.representedSchemeSmallEtaleTopology B S hS T)
      (JA' := Stacks.AlgebraicGeometry.Space.representedSchemeSmallEtaleTopology B S hS T')
      (JD := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
      (JD' := Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
      (RD := Stacks.AlgebraicGeometry.Space.representedSiteRing B S hS T) (RD' := Stacks.AlgebraicGeometry.Space.representedSiteRing B S hS T')
      (RA := Stacks.AlgebraicGeometry.Space.representedSchemeRing B S hS T) (RA' := Stacks.AlgebraicGeometry.Space.representedSchemeRing B S hS T')
      (Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg)
      (Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg)
      (Stacks.AlgebraicGeometry.Space.representedSitePushforwardSquareIso B S hS g hg) :=
  Stacks.AlgebraicGeometry.Space.sectionsSquareInv_representedModulePushforwardSquareIso B S hS g hg

/-- A functor to types takes the same value on equal morphisms. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.functor_map_apply_congr {C : Type*} [Category C] {F : C ⥤ Type*} {X Y : C}
    {f g : X ⟶ Y} (h : f = g) (x : F.obj X) : F.map f x = F.map g x :=
  congrArg (fun k => F.map k x) h

/-- The inverse comparison of the two direct images along `φ` is the identity on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_modulePushforwardIso_inv_app_representedSpaceMap
    (N : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨yoneda.obj T', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T'⟩).O))
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
    (x : (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) (op V)).obj
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨yoneda.obj T, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T⟩).O)).obj
      ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj N))) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) (op V)).map
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨yoneda.obj T, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T⟩).O)).map
      ((Stacks.AlgebraicGeometry.Space.modulePushforwardIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).inv.app N)) x = x :=
  Stacks.AlgebraicGeometry.Space.functor_map_apply_congr
    (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePushforwardIso_inv_app (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) N) x

/-- The structure sheaf of rings of `yoneda.obj U` at the spelling of its small étale ringed
topos. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.representedToposRing (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :=
  Stacks.SheafOfModules.Tensor.ringSheaf
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS ⟨yoneda.obj U, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U⟩).O

/-- The inverse comparison of the two direct images along the reindexing of `U` is the
identity on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_representedReindexSiteHom_pushforwardModulesToposIsoGeneral_inv_app
    (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.representedToposRing B S hS U))
    (W : (Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U) U.left.property)ᵒᵖ)
    (x : (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ W).obj
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedSchemeRing B S hS U)).obj
      ((Stacks.AlgebraicGeometry.Space.representedReindexSitePushforwardEquivalence B S hS U).inverse.obj N))) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ W).map ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedSchemeRing B S hS U)).map
      ((Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS U).pushforwardModulesToposIsoGeneral.inv.app N)) x = x :=
  Stacks.AlgebraicGeometry.RingedSite.HomGeneral.val_app_pushforwardModulesToposIsoGeneral_inv_app
    (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS U) N W x

/-- The first two factors of the space route of the square are the identity on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_representedSquare_reindexInverse_modulePushforwardIso
    (N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.representedToposRing B S hS T'))
    (W : (Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T) T.left.property)ᵒᵖ)
    (x : (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ W).obj
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedSchemeRing B S hS T)).obj
      ((Stacks.AlgebraicGeometry.Space.representedReindexSitePushforwardEquivalence B S hS T).inverse.obj
      ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj N)))) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ W).map ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedSchemeRing B S hS T)).map
      ((Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T).pushforwardModulesToposIsoGeneral.inv.app
        ((pushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))).obj N)))
      ((Stacks.CategoryTheory.Sheaf.sectionsFunctor _ W).map ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor
          (Stacks.AlgebraicGeometry.Space.representedSchemeRing B S hS T)).map
        ((Stacks.AlgebraicGeometry.Space.representedReindexSitePushforwardEquivalence B S hS T).inverse.map
          ((Stacks.AlgebraicGeometry.Space.modulePushforwardIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).inv.app N))) x) = x :=
  (Stacks.AlgebraicGeometry.Space.sections_representedReindexSiteHom_pushforwardModulesToposIsoGeneral_inv_app B S hS T
      ((pushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS
      (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))).obj N) W
    ((Stacks.CategoryTheory.Sheaf.sectionsFunctor _ W).map ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor
        (Stacks.AlgebraicGeometry.Space.representedSchemeRing B S hS T)).map
        ((Stacks.AlgebraicGeometry.Space.representedReindexSitePushforwardEquivalence B S hS T).inverse.map
          ((Stacks.AlgebraicGeometry.Space.modulePushforwardIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).inv.app N))) x)).trans
    (Stacks.AlgebraicGeometry.Space.sections_modulePushforwardIso_inv_app_representedSpaceMap B S hS g N
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj W.unop) x)

/-- The chart comparison on sections is `AlgebraicGeometry.Space.modulePushforwardChartIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_chartComparison_eq_modulePushforwardChartIso
    (N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.representedToposRing B S hS T'))
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
    (x : (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) (op V)).obj
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedToposRing B S hS T)).obj
        ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj N))) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) (op V)).map
          ((Stacks.AlgebraicGeometry.Space.chartComparison B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).hom.app
            ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedToposRing B S hS T')).obj N)) x =
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) (op V)).map
          ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedToposRing B S hS T)).map
            ((Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).hom.app N)) x :=
  Stacks.AlgebraicGeometry.Space.functor_map_apply_congr (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePushforwardChartIso_hom_app B S hS
    (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg N).symm x

/-- The comparison of direct images along the scheme route is the identity on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_representedSquare_schemeRoute_inv_app
    (N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.representedToposRing B S hS T'))
    (W : (Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T) T.left.property)ᵒᵖ) (x) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ W).map ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedSchemeRing B S hS T)).map
          ((pushforwardModulesCompIso (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T')
            (Stacks.AlgebraicGeometry.Space.representedSchemeBaseChangeHom B S hS g) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g) (Iso.refl _)
            (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareHom B S hS g)).inv.app N)) x = x :=
  Stacks.AlgebraicGeometry.Space.functor_map_apply_congr
    (moduleSheafFunctor_map_pushforwardModulesCompInv (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T')
      (Stacks.AlgebraicGeometry.Space.representedSchemeBaseChangeHom B S hS g) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g) N (Iso.refl _)
      (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareHom B S hS g)) x

end AlgebraicGeometry.Space

namespace Stacks.ReindexSquare

open CategoryTheory Opposite

universe w

section DirectImage

variable {C D E C' : Type*} [Category C] [Category D] [Category E] [Category C']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {L : GrothendieckTopology E}
  {J' : GrothendieckTopology C'} {F : C ⥤ D} {G : D ⥤ E} {F' : C ⥤ C'} {G' : C' ⥤ E}
  [F.IsContinuous J K] [G.IsContinuous K L] [F'.IsContinuous J J'] [G'.IsContinuous J' L]
  [(F' ⋙ G').IsContinuous J L]

/-- On sections, a comparison of direct images of sheaves of sets built as the direct image of
the comparison `R` followed by the comparison `r` of the two composite site functors is
restriction along `r⁻¹` of `R` on sections. -/
theorem sections_directImageSquare_hom_app (r : F ⋙ G ≅ F' ⋙ G')
    {Φ : Sheaf L (Type w) ⥤ Sheaf K (Type w)} (R : Φ ≅ G.sheafPushforwardContinuous (Type w) K L)
    (P : Sheaf L (Type w)) (W : C)
    (z : (Sheaf.sectionsFunctor J (op W)).obj
      ((F.sheafPushforwardContinuous (Type w) J K).obj (Φ.obj P))) :
    (Sheaf.sectionsFunctor J (op W)).map
      ((Functor.isoWhiskerRight R (F.sheafPushforwardContinuous (Type w) J K) ≪≫
        Functor.sheafPushforwardContinuousComp' r (Type w) J K L ≪≫
        (Functor.sheafPushforwardContinuousComp F' G' (Type w) J J' L).symm).hom.app P) z =
      P.obj.map (r.inv.app W).op
        ((Sheaf.sectionsFunctor K (op (F.obj W))).map (R.hom.app P) z) :=
  rfl
end DirectImage

end Stacks.ReindexSquare

namespace AlgebraicGeometry.RingedSite

open CategoryTheory Opposite

universe w uX vX uY vY

variable {X : Stacks.AlgebraicGeometry.RingedSite.{uX, vX, w}} {Y : Stacks.AlgebraicGeometry.RingedSite.{uY, vY, w}}
  {Z : Stacks.AlgebraicGeometry.RingedSite}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (h : Stacks.AlgebraicGeometry.RingedSite.HomGeneral X Y) (f : Stacks.AlgebraicGeometry.RingedToposSiteHom (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos Y) Z)
/-- The direct image along a morphism of ringed topoi of the comparison of the two pushforwards
along a morphism of ringed sites is the identity on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.RingedSite.HomGeneral.sections_pushforwardTopos_map_pushforwardModulesToposIsoGeneral_hom_app
    (N : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos X).O))
    (W : Z.Cᵒᵖ)
    (y : (Stacks.CategoryTheory.Sheaf.sectionsFunctor Z.J W).obj
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Z.O)).obj
        (f.pushforwardTopos.obj ((Stacks.Sheaves.RingedToposModules.pushforwardModules
          h.toRingedToposHom.toRingedToposModulesHom).obj N)))) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor Z.J W).map
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.SheafOfModules.Tensor.ringSheaf Z.O)).map
        (f.pushforwardTopos.map (h.pushforwardModulesToposIsoGeneral.hom.app N))) y = y :=
  h.val_app_pushforwardModulesToposIsoGeneral_hom_app N (op (f.u.obj W.unop)) y

end AlgebraicGeometry.RingedSite

namespace AlgebraicGeometry.Space

open CategoryTheory Opposite
open Stacks.Sheaves.RingedToposModules

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {T' T : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (g : T' ⟶ T)
  (hg : yoneda.relativelyRepresentable (yoneda.map g))

attribute [local implicit_reducible] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite

/-- On sections over `W`, `AlgebraicGeometry.Space.representedSquareDirectImageIso` is the chart
comparison over `e_T⁻¹ W` followed by restriction along the inverse of
`AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso`, for every sheaf of sets. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_representedSquareDirectImageIso_hom_app (P : Sheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos B S hS
      ⟨yoneda.obj T', Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T'⟩).J (Type u))
    (W : (Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T) T.left.property)ᵒᵖ) (z) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.representedSchemeSmallEtaleTopology B S hS T) W).map
      ((Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg).hom.app P) z =
      P.obj.map ((Stacks.AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso B S hS g hg).inv.app W.unop).op
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor _
          (op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj W.unop))).map
          ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRanIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ≪≫
            Stacks.AlgebraicGeometry.Space.chartRanIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).hom.app P) z) :=
  Stacks.ReindexSquare.sections_directImageSquare_hom_app
    (Stacks.AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso B S hS g hg)
    (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRanIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ≪≫
      Stacks.AlgebraicGeometry.Space.chartRanIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg) P W.unop z

/-- The comparison of direct images of modules of the space route round the square of `g`, on
sections: the chart comparison followed by restriction along the inverse of
`AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_representedSquareDirectImageIso_compIso_hom_app
    (N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.representedToposRing B S hS T'))
    (W : (Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T) T.left.property)ᵒᵖ)
    (x : (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ W).obj
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedSchemeRing B S hS T)).obj
      ((pushforwardModules (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T)).obj
        ((pushforwardModules (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS
          (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))).obj N)))) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ W).map ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedSchemeRing B S hS T)).map
      ((pushforwardModulesCompIso
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
        (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g)
        (Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg)
        (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareDirectImageIso B S hS g hg)).hom.app N)) x =
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedToposRing B S hS T')).obj N).obj.map
        ((Stacks.AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso B S hS g hg).inv.app W.unop).op
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
          (op ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj W.unop))).map
          ((Stacks.AlgebraicGeometry.Space.chartComparison B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).hom.app
            ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedToposRing B S hS T')).obj N)) x) :=
  (Stacks.AlgebraicGeometry.Space.functor_map_apply_congr
    (moduleSheafFunctor_map_pushforwardModulesCompIso_hom_app
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
      (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g)
      (Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg)
      (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareDirectImageIso B S hS g hg) N) x).trans
  (Stacks.AlgebraicGeometry.Space.sections_representedSquareDirectImageIso_hom_app B S hS g hg
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedToposRing B S hS T')).obj N) W x)

/-- The functor of the morphism of ringed sites of Stacks 070R (2) for the morphism underlying
`g` is continuous, for the topologies of the small étale ringed sites of `T` and `T'`. Instance
search finds this by neither of the two routes: `AlgebraicGeometry.smallEtaleRingedSiteHom` and
`AlgebraicGeometry.RingedSite.HomGeneral.toRingedToposSiteHom` are definitions, so the functor is
not reduced to small étale base change, whose continuity is an instance; and the generic
`AlgebraicGeometry.RingedToposSiteHom.isContinuous` states continuity for the topology fields of
variable ringed topoi, which stay projections in its discrimination-tree key, while the topology
of `AlgebraicGeometry.smallEtaleRingedSite`, an abbreviation, reduces to
`AlgebraicGeometry.SmallEtale.topology` in the key of the goal. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isContinuous_smallEtaleRingedSiteHom_u_toRingedTopos :
    (Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left).toRingedToposSiteHom.u.IsContinuous
      (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj
        T.left.property).toRingedTopos.J
      (Stacks.AlgebraicGeometry.smallEtaleRingedSite (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T'.left.obj
        T'.left.property).toRingedTopos.J :=
  (Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left).toRingedToposSiteHom.isContinuous

attribute [local instance]
  Stacks.AlgebraicGeometry.Space.isContinuous_smallEtaleRingedSiteHom_u_toRingedTopos

/-- The comparison of the two direct images along base change of schemes is the identity on
sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_smallEtaleRingedSiteHom_pushforwardModulesToposIsoGeneral_hom_app
    (N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.representedToposRing B S hS T'))
    (W : (Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T) T.left.property)ᵒᵖ) (x) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ W).map ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedSchemeRing B S hS T)).map
        ((Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
            g.left).pushforwardModulesToposIsoGeneral.hom.app
          ((pushforwardModules (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T')).obj N))) x = x :=
  Stacks.AlgebraicGeometry.RingedSite.HomGeneral.sections_pushforwardModulesToposIsoGeneral_hom_app
    (Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left)
    ((pushforwardModules (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T')).obj N) W x

/-- The direct image along base change of schemes of the comparison of the two direct images
along the reindexing of `T'` is the identity on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_pushforwardTopos_map_representedReindexSiteHom_hom_app
    (N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.representedToposRing B S hS T'))
    (W : (Stacks.AlgebraicGeometry.SmallEtale (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T) T.left.property)ᵒᵖ) (x) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor _ W).map ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (Stacks.AlgebraicGeometry.Space.representedSchemeRing B S hS T)).map
      ((Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B)
        g.left).toRingedToposSiteHom.pushforwardTopos.map
        ((Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T').pushforwardModulesToposIsoGeneral.hom.app N))) x =
      x :=
  Stacks.AlgebraicGeometry.RingedSite.HomGeneral.sections_pushforwardTopos_map_pushforwardModulesToposIsoGeneral_hom_app
    (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T')
    (Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left).toRingedToposSiteHom N W x


section HomGeneralSquare

/-! The inputs of `Stacks.ReindexSquare.rightAdjointSquareCompat_of_homGeneral` for the square of
`g`, at the uniform ringed-topos spelling of that section. -/

local notation "𝒯" => Stacks.AlgebraicGeometry.RingedSite.toRingedTopos

local notation "𝒪" => Stacks.SheafOfModules.Tensor.ringSheaf

/-- Sections over a chart of the direct image of modules along `φ` read as sections of the direct
image along the morphism of small étale ringed topoi of `φ`. -/
def _root_.Stacks.AlgebraicGeometry.Space.representedSpaceMapSectionsCast (N : SheafOfModules.{u} (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
    (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T')
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)) (V : (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u,
    u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).C)
    (x : (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S
      hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS
      (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).J (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
      (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).C V)).obj ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
      (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).O)).obj ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap
      B S hS g)).obj N))) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS
      (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS
      (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).J (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
      (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).C V)).obj ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
      (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).O)).obj ((pushforwardModules
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))).obj N)) := x

/-- The inverse comparison of the two direct images of modules along `φ` is the cast of sections
`AlgebraicGeometry.Space.representedSpaceMapSectionsCast` on sections over every chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sectionsInvApp_modulePushforwardIso : Stacks.ReindexSquare.SectionsInvApp (XD :=
    (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T)
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))) (XD' := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))) (μ :=
    Stacks.AlgebraicGeometry.Space.modulePushforwardIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)) (Rμ :=
    Stacks.AlgebraicGeometry.Space.representedSpaceMapSectionsCast B S hS g) :=
  fun N _ x => Stacks.AlgebraicGeometry.Space.functor_map_apply_congr
    (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePushforwardIso_inv_app (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) N) x

/-- The comparison of direct images of modules along the space route round the square of `g` is
`AlgebraicGeometry.Space.representedSquareDirectImageIso` on underlying sheaves of sets, at the
ringed-topos spelling. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_representedSquareSpaceRoute_hom_app
    (N : SheafOfModules.{u} (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)) :
    (Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).O)).map
    ((pushforwardModulesCompIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS
    (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)) (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g)
    (Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg)
    (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareDirectImageIso B S hS g hg)).hom.app N) =
    (Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg).hom.app
    ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)).obj N) :=
  moduleSheafFunctor_map_pushforwardModulesCompIso_hom_app
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
      (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g)
      (Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg)
      (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareDirectImageIso B S hS g hg) N

/-- `AlgebraicGeometry.Space.sections_representedSquareDirectImageIso_hom_app` at the ringed-topos
spelling, for the underlying sheaf of sets of a module. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_representedSquareDirectImageIso_hom_app_toRingedTopos
    (N : SheafOfModules.{u} (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O))
    (W : (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).C) (x) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).J
    (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).C W)).map
    ((Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg).hom.app
    ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)).obj N)) x =
    ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
        (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)).obj
        N).obj.map ((Stacks.AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso B S hS g hg).inv.app W).op
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
        (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).J
        (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
        (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).C
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj W))).map
        ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRanIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ≪≫
        Stacks.AlgebraicGeometry.Space.chartRanIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).hom.app
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
        (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T'))
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T')
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)).obj N)) x) :=
  Stacks.ReindexSquare.sections_directImageSquare_hom_app
      (Stacks.AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso B S hS g hg)
      (Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRanIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ≪≫
      Stacks.AlgebraicGeometry.Space.chartRanIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg)
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
      (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)).obj N) W x

/-- The chart comparison on sections is `AlgebraicGeometry.Space.modulePushforwardChartIso`, at the
ringed-topos spelling. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_chartRanIso_hom_app_eq_modulePushforwardChartIso
    (N : SheafOfModules.{u} (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O))
    (W : (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).C) (x) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).J
    (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).C
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj W))).map
    ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRanIso B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap g) ≪≫
    Stacks.AlgebraicGeometry.Space.chartRanIso B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap g) hg).hom.app
    ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)).obj N)) x =
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).J
    (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).C
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj W))).map
    ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).O)).map
    ((Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap g) hg).hom.app N)) x :=
  Stacks.AlgebraicGeometry.Space.functor_map_apply_congr
    (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePushforwardChartIso_hom_app B S hS (Stacks.AlgebraicGeometry.schemeSpaceMap g) hg N).symm x

/-- The components of the inverse of
`AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso`, at the ringed-topos spelling. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso_inv_app_toRingedTopos
    (W : (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).C) :
    (Stacks.AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso B S hS g hg).inv.app W =
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').inverse.map
    ((Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left).toRingedToposSiteHom.u.map
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).counitIso.inv.app W)) ≫
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').inverse.map
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg).inv.app
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj W)) ≫
    (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T').unitIso.inv.app
    ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).obj
    ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj W))) :=
  Stacks.ReindexSquare.conj_inv_app (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T)
      (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T') (Stacks.AlgebraicGeometry.Space.representedSchemeBaseChange B S hS g)
      (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg)
      (Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg) W

/-- The comparison of direct images of modules along the space route round the square of `g`, on
sections: the chart comparison followed by restriction along the inverse of
`AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_representedSquareSpaceRoute_hom_app_eq_directImage
    (N : SheafOfModules.{u} (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O))
    (W : (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).C) (a) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).J
    (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).C W)).map
    ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).O)).map
    ((pushforwardModulesCompIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS
    (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)) (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g)
    (Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg)
    (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareDirectImageIso B S hS g hg)).hom.app N)) a =
    ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
        (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)).obj
        N).obj.map ((Stacks.AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso B S hS g hg).inv.app W).op
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
        (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).J
        (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
        (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).C
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj W))).map
        ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRanIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ≪≫
        Stacks.AlgebraicGeometry.Space.chartRanIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).hom.app
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
        (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T'))
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T')
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)).obj N)) a) :=
  (Stacks.AlgebraicGeometry.Space.functor_map_apply_congr
    (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_representedSquareSpaceRoute_hom_app B S hS g hg N) a).trans
      (Stacks.AlgebraicGeometry.Space.sections_representedSquareDirectImageIso_hom_app_toRingedTopos B S hS g hg N W a)

/-- The chart comparison `AlgebraicGeometry.Space.modulePushforwardChartIso` on sections over an
object `V` of the small étale site of `yoneda.obj T`, read as sections of the module over
`yoneda.obj T'` over the base change of `V`. -/
def _root_.Stacks.AlgebraicGeometry.Space.representedChartSectionsMap (N : SheafOfModules.{u}
    (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O))
    (V : (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).C)
    (y : (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).J
    (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).C V)).obj
    ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).O)).obj
    ((Stacks.AlgebraicGeometry.Space.modulePushforward B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).obj N))) :
    ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
        (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)).obj
        N).obj.obj (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
        (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).C
        ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).obj V)) :=
  (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
      (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).J
      (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
      (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).C V)).map
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
      (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).O)).map
      ((Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).hom.app N)) y

/-- The comparison of direct images of sheaves of sets of the chart, on sections over every
object, is `AlgebraicGeometry.Space.representedChartSectionsMap`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_chartRanIso_hom_app_eq_representedChartSectionsMap
    (N : SheafOfModules.{u} (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O))
    (V : (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).C) (y) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).J
    (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).C V)).map
    ((Stacks.AlgebraicGeometry.Space.smallEtaleDirectImageRanIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) ≪≫
    Stacks.AlgebraicGeometry.Space.chartRanIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).hom.app
    ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)).obj N)) y =
    (Stacks.AlgebraicGeometry.Space.representedChartSectionsMap B S hS g hg) N V y :=
  Stacks.AlgebraicGeometry.Space.functor_map_apply_congr (Stacks.AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePushforwardChartIso_hom_app B S hS
    (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg N).symm y

/-- The components of the inverse of `AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso`
are the restriction maps `Stacks.ReindexSquare.conjRestriction`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso_inv_app_eq_conjRestriction
    (W : (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).C) :
    (Stacks.AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso B S hS g hg).inv.app W =
    (Stacks.ReindexSquare.conjRestriction
    (XD := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))))
    (YA := (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property))
    (XD' := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T'))))
    (YA' := (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T'.left.obj T'.left.property))
    (e := (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T))
    (e' := (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T'))
    (g₀ := (Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left))
    (sbc := (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)
    hg))  (s := (Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg)) W) :=
  Stacks.AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso_inv_app_toRingedTopos B S hS g hg W

/-- The comparison of direct images of modules along the space route round the square of `g`, on
sections over `W`: the chart comparison over `e_T⁻¹ W` followed by restriction along
`Stacks.ReindexSquare.conjRestriction`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_representedSquareSpaceRoute_hom_app_eq_conjRestriction
    (N : SheafOfModules.{u} (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O))
    (W : (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).C) (a) :
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).J
    (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).C W)).map
    ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).O)).map
    ((pushforwardModulesCompIso (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS
    (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)) (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g)
    (Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg)
    (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareDirectImageIso B S hS g hg)).hom.app N)) a =
    ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
        (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)).obj
        N).obj.map (Stacks.ReindexSquare.conjRestriction
        (XD := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))))
        (YA := (Stacks.AlgebraicGeometry.smallEtaleRingedSite
        (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property))
        (XD' := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T'))
        (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T'))))
        (YA' := (Stacks.AlgebraicGeometry.smallEtaleRingedSite
        (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T'.left.obj T'.left.property))
        (e := (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T))
        (e' := (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T'))
        (g₀ := (Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left))
        (sbc := (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)
        hg))  (s := (Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg)) W).op
        ((Stacks.AlgebraicGeometry.Space.representedChartSectionsMap B S hS g hg) N
        ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj W) a) := by
  refine (Stacks.AlgebraicGeometry.Space.sections_representedSquareSpaceRoute_hom_app_eq_directImage B S hS g hg N W a).trans ?_
  refine (congrArg (fun z => ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor
      (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T'))
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)).obj
      N).obj.map ((Stacks.AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso B S hS g hg).inv.app W).op z)
      (Stacks.AlgebraicGeometry.Space.sections_chartRanIso_hom_app_eq_representedChartSectionsMap B S hS g hg N
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj W) a)).trans ?_
  exact congrArg (fun (k : type_of% (Stacks.ReindexSquare.conjRestriction
      (XD := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))))
      (YA := (Stacks.AlgebraicGeometry.smallEtaleRingedSite
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property))
      (XD' := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T'))
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T'))))
      (YA' := (Stacks.AlgebraicGeometry.smallEtaleRingedSite
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T'.left.obj T'.left.property))
      (e := (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T))
      (e' := (Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T'))
      (g₀ := (Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left))
      (sbc := (Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)
      hg))  (s := (Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg)) W)) =>
      ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
      (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T')) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T')))).O)).obj
      N).obj.map k.op ((Stacks.AlgebraicGeometry.Space.representedChartSectionsMap B S hS g hg) N
      ((Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T).inverse.obj W) a))
      (Stacks.AlgebraicGeometry.Space.representedEquivInverseBaseChangeIso_inv_app_eq_conjRestriction B S hS g hg W)

/-- `AlgebraicGeometry.Space.modulePushforwardChartIso` on sections over every object is
`AlgebraicGeometry.Space.representedChartSectionsMap`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sections_modulePushforwardChartIso_hom_app_eq_representedChartSectionsMap : ∀ N V y,
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).J
    (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u}
    (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T)) (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).C V)).map
        ((Stacks.CategoryTheory.Sheaf.moduleSheafFunctor (𝒪 (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos
            (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
            (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
            (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T)))).O)).map
            ((Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg).hom.app N)) y =
            (Stacks.AlgebraicGeometry.Space.representedChartSectionsMap B S hS g hg) N V y :=
  fun _ _ _ => rfl

/-- `Stacks.ReindexSquare.LHSSectionsTail` for the square of `g`. -/
def _root_.Stacks.AlgebraicGeometry.Space.RepresentedLHSSectionsTail : Prop :=
    Stacks.ReindexSquare.LHSSectionsTail
    (XD := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))))
    (YA := (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property))
    (XD' := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T'))))
    (YA' := (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T'.left.obj T'.left.property))
    (e := Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T)
    (hc₁ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_functor_toRingedTopos B S hS T)
    (hc₂ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_inverse_ringedSite B S hS T)
    (hm := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T).isMorphismOfSites)
    (fs := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T).fsharp)
    (φe := Stacks.AlgebraicGeometry.Space.representedReindexRingHom B S hS T)
    (H₁ := Stacks.AlgebraicGeometry.Space.representedReindexRing_counit B S hS T) (H₂ := Stacks.AlgebraicGeometry.Space.representedReindexRing_unit B S hS T)
    (e' := Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T')
    (hc₃ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_functor_toRingedTopos B S hS T')
    (hc₄ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_inverse_ringedSite B S hS T')
    (hm' := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T').isMorphismOfSites)
    (fs' := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T').fsharp)
    (φe' := Stacks.AlgebraicGeometry.Space.representedReindexRingHom B S hS T')
    (H₁' := Stacks.AlgebraicGeometry.Space.representedReindexRing_counit B S hS T') (H₂' := Stacks.AlgebraicGeometry.Space.representedReindexRing_unit B S hS T')
    (g₀ := Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left)
    (hc₆ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallBaseChange B S hS g hg)
    (s := Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg)
    (χ := Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg)
    (τ₁ := (pushforwardModulesCompIso (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T')
        (Stacks.AlgebraicGeometry.Space.representedSchemeBaseChangeHom B S hS g) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g) (Iso.refl _)
        (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareHom B S hS g) : _))
    (τ₂ := (pushforwardModulesCompIso
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
        (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g)
        (Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg)
        (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareDirectImageIso B S hS g hg) : _))
            (Rμ := Stacks.AlgebraicGeometry.Space.representedSpaceMapSectionsCast B S hS g)

/-- The value of the left-hand side of the identity of comparisons of direct images round the
square of `g` on sections, once the comparisons along morphisms of ringed sites are read as
identities. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedLHSSectionsTail : Stacks.AlgebraicGeometry.Space.RepresentedLHSSectionsTail B S hS g hg := by
  refine Stacks.ReindexSquare.lhsSectionsTail_of_chart
      (XD := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))))
      (YA := (Stacks.AlgebraicGeometry.smallEtaleRingedSite
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property))
      (XD' := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T'))
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T'))))
      (YA' := (Stacks.AlgebraicGeometry.smallEtaleRingedSite
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T'.left.obj T'.left.property))
    (e := Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T)
    (hc₁ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_functor_toRingedTopos B S hS T)
    (hc₂ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_inverse_ringedSite B S hS T)
    (hm := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T).isMorphismOfSites)
    (fs := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T).fsharp)
    (φe := Stacks.AlgebraicGeometry.Space.representedReindexRingHom B S hS T)
    (H₁ := Stacks.AlgebraicGeometry.Space.representedReindexRing_counit B S hS T) (H₂ := Stacks.AlgebraicGeometry.Space.representedReindexRing_unit B S hS T)
    (e' := Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T')
    (hc₃ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_functor_toRingedTopos B S hS T')
    (hc₄ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_inverse_ringedSite B S hS T')
    (hm' := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T').isMorphismOfSites)
    (fs' := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T').fsharp)
    (φe' := Stacks.AlgebraicGeometry.Space.representedReindexRingHom B S hS T')
    (H₁' := Stacks.AlgebraicGeometry.Space.representedReindexRing_counit B S hS T') (H₂' := Stacks.AlgebraicGeometry.Space.representedReindexRing_unit B S hS T')
    (g₀ := Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left)
    (hc₆ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallBaseChange B S hS g hg)
    (s := Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg)
    (χ := Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg)
    (τ₁ := _) (τ₂ := _) (Rμ := Stacks.AlgebraicGeometry.Space.representedSpaceMapSectionsCast B S hS g) (Gχ := ?Gχ) (hG := ?hG)
    (hF := ?hF)
  case Gχ => exact (Stacks.AlgebraicGeometry.Space.representedChartSectionsMap B S hS g hg)
  case hG =>
    exact Stacks.AlgebraicGeometry.Space.sections_modulePushforwardChartIso_hom_app_eq_representedChartSectionsMap B S hS g hg
  case hF =>
    intro N W x
    refine (Stacks.Sheaves.RingedToposModules.sections_pushforwardModulesCompIso_comp_inv_app
        (Stacks.AlgebraicGeometry.Space.representedSchemeBaseChangeHom B S hS g) (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T')
        (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareHom B S hS g) N
        (@Opposite.op (Stacks.AlgebraicGeometry.RingedSite.toRingedTopos (Stacks.AlgebraicGeometry.smallEtaleRingedSite
        (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property)).C W) _).trans ?_
    exact Stacks.AlgebraicGeometry.Space.sections_representedSquareSpaceRoute_hom_app_eq_conjRestriction B S hS g hg N W _

/-- `Stacks.ReindexSquare.rightAdjointSquareCompat_of_homGeneral` for the square of `g`, as a
proposition. -/
def _root_.Stacks.AlgebraicGeometry.Space.RepresentedRightAdjointCompatGeneral : Prop :=
    type_of% (Stacks.ReindexSquare.rightAdjointSquareCompat_of_homGeneral
    (XD := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))))
    (YA := (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property))
    (XD' := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T'))))
    (YA' := (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T'.left.obj T'.left.property))
    (e := Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T)
    (hc₁ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_functor_toRingedTopos B S hS T)
    (hc₂ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_inverse_ringedSite B S hS T)
    (hm := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T).isMorphismOfSites)
    (fs := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T).fsharp)
    (φe := Stacks.AlgebraicGeometry.Space.representedReindexRingHom B S hS T)
    (H₁ := Stacks.AlgebraicGeometry.Space.representedReindexRing_counit B S hS T) (H₂ := Stacks.AlgebraicGeometry.Space.representedReindexRing_unit B S hS T)
    (e' := Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T')
    (hc₃ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_functor_toRingedTopos B S hS T')
    (hc₄ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_inverse_ringedSite B S hS T')
    (hm' := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T').isMorphismOfSites)
    (fs' := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T').fsharp)
    (φe' := Stacks.AlgebraicGeometry.Space.representedReindexRingHom B S hS T')
    (H₁' := Stacks.AlgebraicGeometry.Space.representedReindexRing_counit B S hS T') (H₂' := Stacks.AlgebraicGeometry.Space.representedReindexRing_unit B S hS T')
    (g₀ := Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left)
    (hc₆ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallBaseChange B S hS g hg)
    (s := Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg)
    (χ := Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg)
    (μ := Stacks.AlgebraicGeometry.Space.modulePushforwardIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
    (τ₁ := (pushforwardModulesCompIso (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T')
        (Stacks.AlgebraicGeometry.Space.representedSchemeBaseChangeHom B S hS g) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g) (Iso.refl _)
        (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareHom B S hS g) : _))
    (τ₂ := (pushforwardModulesCompIso
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
        (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g)
        (Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg)
        (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareDirectImageIso B S hS g hg) : _))
            (Rμ := Stacks.AlgebraicGeometry.Space.representedSpaceMapSectionsCast B S hS g)
            (Sg := Stacks.AlgebraicGeometry.Space.representedSitePushforwardSquareIso B S hS g hg)
            (hSg := Stacks.AlgebraicGeometry.Space.sectionsSquareInv_representedSitePushforwardSquareIso B S hS g hg)
            (Stacks.AlgebraicGeometry.Space.sectionsInvApp_modulePushforwardIso B S hS g) (Stacks.AlgebraicGeometry.Space.representedLHSSectionsTail B S hS g hg))

/-- The identity of comparisons of direct images round the square of `g`, at the spelling of
`Stacks.ReindexSquare.rightAdjointSquareCompat_of_homGeneral`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedRightAdjointCompatGeneral :
    Stacks.AlgebraicGeometry.Space.RepresentedRightAdjointCompatGeneral B S hS g hg := by
  refine Stacks.ReindexSquare.rightAdjointSquareCompat_of_homGeneral
      (XD := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T))
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T))
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))))
      (YA := (Stacks.AlgebraicGeometry.smallEtaleRingedSite
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property))
      (XD' := (Stacks.AlgebraicGeometry.RingedSite.mk.{u + 1, u, u} (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS (yoneda.obj T'))
      (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS (yoneda.obj T'))
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS (yoneda.obj T') (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T'))))
      (YA' := (Stacks.AlgebraicGeometry.smallEtaleRingedSite
      (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T'.left.obj T'.left.property))
    (e := Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T)
    (hc₁ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_functor_toRingedTopos B S hS T)
    (hc₂ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_inverse_ringedSite B S hS T)
    (hm := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T).isMorphismOfSites)
    (fs := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T).fsharp)
    (φe := Stacks.AlgebraicGeometry.Space.representedReindexRingHom B S hS T)
    (H₁ := Stacks.AlgebraicGeometry.Space.representedReindexRing_counit B S hS T) (H₂ := Stacks.AlgebraicGeometry.Space.representedReindexRing_unit B S hS T)
    (e' := Stacks.AlgebraicGeometry.Space.representedSmallEtaleEquivalence B S hS T')
    (hc₃ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_functor_toRingedTopos B S hS T')
    (hc₄ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_inverse_ringedSite B S hS T')
    (hm' := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T').isMorphismOfSites)
    (fs' := (Stacks.AlgebraicGeometry.Space.representedReindexSiteHom B S hS T').fsharp)
    (φe' := Stacks.AlgebraicGeometry.Space.representedReindexRingHom B S hS T')
    (H₁' := Stacks.AlgebraicGeometry.Space.representedReindexRing_counit B S hS T') (H₂' := Stacks.AlgebraicGeometry.Space.representedReindexRing_unit B S hS T')
    (g₀ := Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left)
    (hc₆ := Stacks.AlgebraicGeometry.Space.isContinuous_representedSmallBaseChange B S hS g hg)
    (s := Stacks.AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso B S hS g hg)
    (χ := Stacks.AlgebraicGeometry.Space.modulePushforwardChartIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g) hg)
    (μ := Stacks.AlgebraicGeometry.Space.modulePushforwardIso B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
    (τ₁ := _) (τ₂ := _) (Rμ := Stacks.AlgebraicGeometry.Space.representedSpaceMapSectionsCast B S hS g)
        (Sg := Stacks.AlgebraicGeometry.Space.representedSitePushforwardSquareIso B S hS g hg)
        (hSg := ?hSg) (hμ := ?hμ) (h₇ := ?h₇)
  case hSg => exact Stacks.AlgebraicGeometry.Space.sectionsSquareInv_representedSitePushforwardSquareIso B S hS g hg
  case hμ => exact Stacks.AlgebraicGeometry.Space.sectionsInvApp_modulePushforwardIso B S hS g
  case h₇ => exact Stacks.AlgebraicGeometry.Space.representedLHSSectionsTail B S hS g hg

/-- `AlgebraicGeometry.Space.RepresentedSquarePushforwardRightAdjointCompat`: the identity of
comparisons of direct images round the square of `g` at the native spelling. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedSquarePushforwardRightAdjointCompat :
    Stacks.AlgebraicGeometry.Space.RepresentedSquarePushforwardRightAdjointCompat B S hS g hg :=
  Stacks.Mates.rightAdjointSquareCompat_of_heq
      (Stacks.AlgebraicGeometry.Space.representedRightAdjointCompatGeneral B S hS g hg) rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

/-- **The identity of comparisons of direct images round the square of a represented morphism.**
`AlgebraicGeometry.Space.RepresentedSquareRightAdjointCompat` holds for every morphism `g` of the
big fppf site over `S` whose image under the Yoneda embedding is relatively representable. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedSquareRightAdjointCompat : Stacks.AlgebraicGeometry.Space.RepresentedSquareRightAdjointCompat B S hS g hg :=
  Stacks.AlgebraicGeometry.Space.representedSquareRightAdjointCompat_of_pushforward B S hS g hg
      (Stacks.AlgebraicGeometry.Space.representedSquarePushforwardRightAdjointCompat B S hS g hg)

end HomGeneralSquare

/-- `AlgebraicGeometry.Space.representedModulePullbackIso` with the categories of modules and the
pullbacks spelled as those of the native comparisons of Stacks 04M0
(`AlgebraicGeometry.Space.representedReindexEquivalence`) and of the morphisms of ringed sites. -/
def _root_.Stacks.AlgebraicGeometry.Space.representedSiteModulePullbackIso : ((Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS
    (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g)).pullbackModules ⋙
    (Stacks.AlgebraicGeometry.Space.representedReindexEquivalence B S hS T').inverse ≅
    (Stacks.AlgebraicGeometry.Space.representedReindexEquivalence B S hS T).inverse ⋙ (Stacks.AlgebraicGeometry.smallEtaleRingedSiteHom
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left).toRingedToposSiteHom.pullbackToposGeneral) :=
  Stacks.AlgebraicGeometry.Space.representedModulePullbackIso B S hS g hg

/-- The components of the comparison of the two factorizations of the square of `g` are those of
the inverse mate of `AlgebraicGeometry.Space.representedModulePullbackIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedSquareModulePullbackIso_hom_app_eq_mateEquiv
    (M : (_root_.SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf
    (Stacks.AlgebraicGeometry.smallEtaleRingedSite
    (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) T.left.obj T.left.property).toRingedTopos.O))) :
    (Stacks.AlgebraicGeometry.Space.representedSquareModulePullbackIso B S hS g hg).hom.app M =
        ((mateEquiv (Stacks.AlgebraicGeometry.Space.representedReindexEquivalence B S hS T).toAdjunction
        (Stacks.AlgebraicGeometry.Space.representedReindexEquivalence B S hS T').toAdjunction).symm
        (Stacks.AlgebraicGeometry.Space.representedSiteModulePullbackIso B S hS g hg).inv).app M :=
  (Stacks.AlgebraicGeometry.Space.representedSquareModulePullbackIso_hom_app_of_rightAdjointCompat B S hS g hg
      (Stacks.AlgebraicGeometry.Space.representedSquareRightAdjointCompat B S hS g hg) M).trans
    (Stacks.Mates.app_eq_of_mateEquiv_eq (Stacks.AlgebraicGeometry.Space.representedReindexEquivalence B S hS T)
      (Stacks.AlgebraicGeometry.Space.representedReindexEquivalence B S hS T') _ (Stacks.AlgebraicGeometry.Space.representedSiteModulePullbackIso B S hS g hg)
      (Equiv.apply_symm_apply _ _) M).symm

/-- The comparison of the two factorizations of the square of `g` is the inverse mate of
`AlgebraicGeometry.Space.representedModulePullbackIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedSquareModulePullbackIso_hom_eq :
    (Stacks.AlgebraicGeometry.Space.representedSquareModulePullbackIso B S hS g hg).hom =
        ((mateEquiv (Stacks.AlgebraicGeometry.Space.representedReindexEquivalence B S hS T).toAdjunction
        (Stacks.AlgebraicGeometry.Space.representedReindexEquivalence B S hS T').toAdjunction).symm
        (Stacks.AlgebraicGeometry.Space.representedSiteModulePullbackIso B S hS g hg).inv) :=
  NatTrans.ext (funext fun M =>
      Stacks.AlgebraicGeometry.Space.representedSquareModulePullbackIso_hom_app_eq_mateEquiv B S hS g hg M)

/-- Stacks 03EL round the square of `g`, with the comparison of the two factorizations written
as the inverse mate of `AlgebraicGeometry.Space.representedModulePullbackIso`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.representedSquare_pullbackTensorIsoTransport_mateEquiv
    (M N : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.representedSchemeStructureSheaf B S hS T)) :
    type_of%
      (Stacks.SheafOfModules.pullbackTensorIsoTransport_square_factorizationPullbackIso_of_hom_eq
        (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T') (Stacks.AlgebraicGeometry.Space.representedSchemeBaseChangeHom B S hS g)
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
        (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g) (Iso.refl _)
        (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareHom B S hS g)
        (Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg)
        (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareDirectImageIso B S hS g hg)
        (Stacks.AlgebraicGeometry.Space.representedReindexPullbackIso B S hS T')
        (Stacks.AlgebraicGeometry.SmallEtale.pullbackModulesBaseChangeIso (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left)
        (Stacks.AlgebraicGeometry.Space.representedReindexPullbackIso B S hS T)
        ((mateEquiv (Stacks.AlgebraicGeometry.Space.representedReindexEquivalence B S hS T).toAdjunction
            (Stacks.AlgebraicGeometry.Space.representedReindexEquivalence B S hS T').toAdjunction).symm
            (Stacks.AlgebraicGeometry.Space.representedSiteModulePullbackIso B S hS g hg).inv)
        (Stacks.AlgebraicGeometry.Space.representedSquareModulePullbackIso_hom_eq B S hS g hg) M N) :=
  Stacks.SheafOfModules.pullbackTensorIsoTransport_square_factorizationPullbackIso_of_hom_eq
      (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T') (Stacks.AlgebraicGeometry.Space.representedSchemeBaseChangeHom B S hS g)
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS (Stacks.AlgebraicGeometry.Space.representedSpaceMap B S hS g))
      (Stacks.AlgebraicGeometry.Space.representedReindexHom B S hS T) (Stacks.AlgebraicGeometry.Space.representedSquareHom B S hS g) (Iso.refl _)
      (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareHom B S hS g)
      (Stacks.AlgebraicGeometry.Space.representedSquareDirectImageIso B S hS g hg)
      (Stacks.AlgebraicGeometry.Space.fSharpSetComp_representedSquareDirectImageIso B S hS g hg)
      (Stacks.AlgebraicGeometry.Space.representedReindexPullbackIso B S hS T')
      (Stacks.AlgebraicGeometry.SmallEtale.pullbackModulesBaseChangeIso (Stacks.AlgebraicGeometry.associatedBigEtaleSite B) g.left)
      (Stacks.AlgebraicGeometry.Space.representedReindexPullbackIso B S hS T)
      ((mateEquiv (Stacks.AlgebraicGeometry.Space.representedReindexEquivalence B S hS T).toAdjunction
          (Stacks.AlgebraicGeometry.Space.representedReindexEquivalence B S hS T').toAdjunction).symm
          (Stacks.AlgebraicGeometry.Space.representedSiteModulePullbackIso B S hS g hg).inv)
      (Stacks.AlgebraicGeometry.Space.representedSquareModulePullbackIso_hom_eq B S hS g hg) M N

end AlgebraicGeometry.Space

end
