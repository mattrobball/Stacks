module

public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
public import StacksFrontier.AlgebraicGeometry.Quot.PicardFunctor
public import StacksFrontier.AlgebraicGeometry.Spaces.AtlasCovering
public import StacksFrontier.AlgebraicGeometry.Spaces.BlowupTowerEtaleDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.PrivateChern.FirstChernClassOfRankOne
public import StacksFrontier.AlgebraicGeometry.Spaces.InvertibleMapClosedFibre
public import StacksFrontier.AlgebraicGeometry.Spaces.InvertibleQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.ProjectiveBundleLocallyProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Spaces.ProjectiveBundleTwist
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleModulePullbackComp
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleModulePullbackId

/-!
# The projective bundle of an invertible module on an algebraic space

Let `X` be an algebraic space over a scheme `S` and `ℒ` an invertible `𝒪_X`-module on the small
étale site of `X`.  With the normalization of Stacks 0ERT, the projective bundle
`π : P = 𝐏(ℒ) = Proj_X(Sym^*(ℒ)) ⟶ X` is `X` itself, and `𝒪_P(1) = ℒ`: the projection `π` is an
isomorphism, and the tautological surjection `π^*ℒ ⟶ 𝒪_P(1)` is an isomorphism.  This is the
normalization the proof of Stacks 0ES0 reads off ("`P = 𝐏(ℒ) = X` with `𝒪_P(1) = ℒ`").

The first statement is read on the presenting chart `U` of `X`.  There `π` is the projection of
the projective bundle of the chart restriction `ℒ|_U`, a module of rank one, which is
Zariski-locally on `U` the projective space `ℙ⁰`, that is an isomorphism; and a morphism of
algebraic spaces whose base change along a surjective étale chart is an isomorphism is an
isomorphism (Stacks 041Y).  The second is that a surjection between invertible modules is an
isomorphism: `π^*ℒ` is invertible (Stacks 0B8P) and so is `𝒪_P(1)`.

## Main results

* `Stacks.ProjectiveBundle.isIso_of_isLocallyProjectiveSpace_zero`: a morphism of schemes which
  is Zariski-locally on the target `ℙ⁰` is an isomorphism.
* `AlgebraicGeometry.Space.isIso_of_isPullback_of_isIso_of_surjective_of_etale`: a morphism of
  algebraic spaces whose base change along a surjective étale scheme chart of the target is an
  isomorphism is an isomorphism.
* `AlgebraicGeometry.Space.isIso_projectiveBundleProj_of_rank_one` and
  `AlgebraicGeometry.Space.isIso_projectiveBundleProj_of_isInvertibleModule`: **the projection
  `𝐏(ℒ) ⟶ X` is an isomorphism.**
* `AlgebraicGeometry.Space.projectiveBundleTwistIsoOfIsInvertibleModule`: **`π^*ℒ ≅ 𝒪_P(1)`**,
  through the tautological surjection, an isomorphism by
  `AlgebraicGeometry.Space.PrivateChern.isIso_projectiveBundleTautological`.
* `AlgebraicGeometry.Space.projectiveBundleTwistInvPullbackIso`: the same read on `X`,
  `(π⁻¹)^*𝒪_P(1) ≅ ℒ`.

## References

* [Stacks Project, Tag 0ERT](https://stacks.math.columbia.edu/tag/0ERT)
* [Stacks Project, Tag 0ES0](https://stacks.math.columbia.edu/tag/0ES0)
* [Stacks Project, Tag 041Y](https://stacks.math.columbia.edu/tag/041Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace Stacks.ProjectiveBundle

/-- **A morphism of schemes which is Zariski-locally on the target the projective space `ℙ⁰` is
an isomorphism**: being an isomorphism is local on the target, and `ℙ⁰_V ⟶ V` is an
isomorphism. -/
theorem isIso_of_isLocallyProjectiveSpace_zero {H P : AlgebraicGeometry.Scheme.{u}} {f : H ⟶ P}
    (hf : IsLocallyProjectiveSpace f 0) : IsIso f := by
  change MorphismProperty.isomorphisms AlgebraicGeometry.Scheme f
  refine AlgebraicGeometry.IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (f := f) fun y => ?_
  obtain ⟨V, hyV, e, he⟩ := hf y
  refine ⟨V, hyV, ?_⟩
  rw [← he]
  exact inferInstanceAs (IsIso (e.hom ≫ (AlgebraicGeometry.projectiveSpaceOver 0 V.toScheme ↘
    V.toScheme)))

end Stacks.ProjectiveBundle

namespace AlgebraicGeometry.Space

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-- **A morphism of algebraic spaces whose base change along a surjective étale scheme chart of
the target is an isomorphism is an isomorphism.**  Given a cartesian square
`P ×_X U = P'` with `c : U ⟶ X` surjective and étale and `P' ⟶ U` an isomorphism of the site,
`f : Y ⟶ X` is an isomorphism: the chart is an fppf covering of `X`, and being an isomorphism is
fppf local on the target (Stacks 041Y). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_of_isPullback_of_isIso_of_surjective_of_etale {Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (f : Y ⟶ X) {U P : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {c : yoneda.obj U ⟶ X.obj} {c' : yoneda.obj P ⟶ Y.obj}
    {p : P ⟶ U}
    (hsurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)).presheaf c)
    (het : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)).presheaf c)
    (hpb : IsPullback c' (yoneda.map p) f.hom c) [IsIso p] : IsIso f := by
  let V : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS := ⟨yoneda.obj U, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U⟩
  let cV : V ⟶ X := ObjectProperty.homMk c
  refine Stacks.AlgebraicGeometry.Space.isIso_of_forall_isIso_pullback_snd B S hS f (fun _ : PUnit.{1} => V) (fun _ => cV)
    (Stacks.AlgebraicGeometry.Space.isFppfCovering_atlas B S hS X.property hsurj het) fun _ => ?_
  refine Stacks.AlgebraicGeometry.Space.isIso_pullback_snd_of_isIso_pullback_snd_hom B S hS f cV ?_
  change IsIso (pullback.snd f.hom c)
  rw [← hpb.isoPullback_inv_snd]
  infer_instance

section RankOne

variable (E : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) [hE : (Stacks.SheafOfModules.IsQuasicoherentOnSite E)]

/-- Over an étale chart, the projection of the chart bundle of a module of rank one is an
isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_chartBundleToChart_of_rank_one
    (hr : Stacks.AlgebraicGeometry.RingedSite.IsFiniteLocallyFreeOfRank (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property) E 1)
    (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) : IsIso (Stacks.AlgebraicGeometry.Space.chartBundleToChart E V) :=
  Stacks.ProjectiveBundle.isIso_of_isLocallyProjectiveSpace_zero
    (Stacks.AlgebraicGeometry.Space.isLocallyProjectiveSpace_chartBundleToChart E 0 hr V)

/-- **The projection of the projective bundle of a module of rank one is an isomorphism**:
`𝐏(ℒ) = X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_projectiveBundleProj_of_rank_one
    (hr : Stacks.AlgebraicGeometry.RingedSite.IsFiniteLocallyFreeOfRank (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property) E 1)
    (hfree : Stacks.SheafOfModules.IsFiniteLocallyFreeOnSite E) :
    IsIso (Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree) := by
  have : IsIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
      ((Stacks.AlgebraicGeometry.Space.projectiveBundleChartFamily E hfree).siteToChart
        (Stacks.AlgebraicGeometry.Space.presentationChart (Stacks.AlgebraicGeometry.Space.projectiveBundlePresentation X)))) := by
    rw [Stacks.AlgebraicGeometry.Space.CartesianChartFamily.toScheme_map_siteToChart]
    exact Stacks.AlgebraicGeometry.Space.isIso_chartBundleToChart_of_rank_one E hr _
  have : IsIso ((Stacks.AlgebraicGeometry.Space.projectiveBundleChartFamily E hfree).siteToChart
      (Stacks.AlgebraicGeometry.Space.presentationChart (Stacks.AlgebraicGeometry.Space.projectiveBundlePresentation X))) :=
    isIso_of_reflects_iso _ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)
  exact Stacks.AlgebraicGeometry.Space.isIso_of_isPullback_of_isIso_of_surjective_of_etale (Stacks.AlgebraicGeometry.Space.projectiveBundleProj E hfree)
    (Stacks.AlgebraicGeometry.Space.surjective_projectiveBundlePresentation X)
    (Stacks.AlgebraicGeometry.Space.presentationChart (Stacks.AlgebraicGeometry.Space.projectiveBundlePresentation X)).property
    (Stacks.AlgebraicGeometry.Space.isPullback_projectiveBundleProj E hfree)

end RankOne

section Invertible

variable (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) [hLq : (Stacks.SheafOfModules.IsQuasicoherentOnSite L)]
  (hfree : Stacks.SheafOfModules.IsFiniteLocallyFreeOnSite L) (hL : Stacks.AlgebraicGeometry.Space.IsInvertibleModule X L)

include hL

/-- **The projective bundle of an invertible module is the base**: for `ℒ` invertible on `X` the
projection `π : 𝐏(ℒ) ⟶ X` is an isomorphism.  An invertible module has rank one (Stacks 0B8Q). -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isIso_projectiveBundleProj_of_isInvertibleModule :
    IsIso (Stacks.AlgebraicGeometry.Space.projectiveBundleProj L hfree) :=
  Stacks.AlgebraicGeometry.Space.isIso_projectiveBundleProj_of_rank_one L
    (Stacks.AlgebraicGeometry.Space.isFiniteLocallyFreeOfRank_one_of_isInvertible B S hS X L
      (Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ L hL)) hfree

/-- **`𝒪_P(1) = π^*ℒ` on the projective bundle `P = 𝐏(ℒ)` of an invertible module**: the
tautological surjection `π^*ℒ ⟶ 𝒪_P(1)` is an isomorphism
(`AlgebraicGeometry.Space.PrivateChern.isIso_projectiveBundleTautological`). -/
def _root_.Stacks.AlgebraicGeometry.Space.projectiveBundleTwistIsoOfIsInvertibleModule :
    (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (Stacks.AlgebraicGeometry.Space.projectiveBundleProj L hfree)).obj L ≅
      (Stacks.AlgebraicGeometry.Space.projectiveBundleTwist L hfree).obj :=
  haveI := Stacks.AlgebraicGeometry.Space.PrivateChern.isIso_projectiveBundleTautological L hfree hL
  asIso (Stacks.AlgebraicGeometry.Space.projectiveBundleTautological L hfree).hom

/-- The forward map of `projectiveBundleTwistIsoOfIsInvertibleModule` is the tautological
surjection `π^*ℒ ⟶ 𝒪_P(1)`. -/
@[simp]
theorem _root_.Stacks.AlgebraicGeometry.Space.projectiveBundleTwistIsoOfIsInvertibleModule_hom :
    (Stacks.AlgebraicGeometry.Space.projectiveBundleTwistIsoOfIsInvertibleModule L hfree hL).hom =
      (Stacks.AlgebraicGeometry.Space.projectiveBundleTautological L hfree).hom :=
  rfl

/-- **`𝒪_P(1) = ℒ` under the identification `P = 𝐏(ℒ) = X`**: the inverse image of `𝒪_P(1)`
along the inverse `X ⟶ P` of the projection is `ℒ`. -/
def _root_.Stacks.AlgebraicGeometry.Space.projectiveBundleTwistInvPullbackIso :
    haveI := Stacks.AlgebraicGeometry.Space.isIso_projectiveBundleProj_of_isInvertibleModule L hfree hL
    (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (inv (Stacks.AlgebraicGeometry.Space.projectiveBundleProj L hfree))).obj
        (Stacks.AlgebraicGeometry.Space.projectiveBundleTwist L hfree).obj ≅ L :=
  haveI := Stacks.AlgebraicGeometry.Space.isIso_projectiveBundleProj_of_isInvertibleModule L hfree hL
  (Stacks.AlgebraicGeometry.Space.modulePullback B S hS (inv (Stacks.AlgebraicGeometry.Space.projectiveBundleProj L hfree))).mapIso
      (Stacks.AlgebraicGeometry.Space.projectiveBundleTwistIsoOfIsInvertibleModule L hfree hL).symm ≪≫
    (Stacks.AlgebraicGeometry.Space.modulePullbackCompIso B S hS (inv (Stacks.AlgebraicGeometry.Space.projectiveBundleProj L hfree))
      (Stacks.AlgebraicGeometry.Space.projectiveBundleProj L hfree)).app L ≪≫
    eqToIso (congrArg (fun g => (Stacks.AlgebraicGeometry.Space.modulePullback B S hS g).obj L) (IsIso.inv_hom_id _)) ≪≫
    (Stacks.AlgebraicGeometry.Space.modulePullbackIdIso B S hS X).app L

end Invertible

end AlgebraicGeometry.Space

end
