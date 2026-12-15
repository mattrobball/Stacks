module

public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleAffineFlatRefinement

/-!
# The sections of a quasi-coherent module of finite type over an affine étale object

Let `S` be a scheme contained in a big étale site and let `𝓖` be a sheaf of modules on the small
étale site of `S` which is quasi-coherent and of finite type.  This file proves that the sections
of `𝓖` over an *affine* object of that site form a finite module over the ring of regular
functions there.

## Main definitions

* `AlgebraicGeometry.SmallEtale.affineChartModule` and
  `AlgebraicGeometry.SmallEtale.affineChartPresheaf`: the restriction of a sheaf of modules on
  the small étale site to the small affine étale site, as a sheaf of modules over the restricted
  structure sheaf and as a presheaf of modules over the chart rings.

## Main results

* `Stacks.SheafOfModules.generates_pushforward`: a finite family of sections generating a sheaf of
  modules on a site generates its restriction to a cocontinuous subsite.
* `AlgebraicGeometry.SmallEtale.bijective_restrictionBaseChange_affineChartModule`: a
  quasi-coherent sheaf of modules on the small étale site is cartesian over every arrow of the
  small affine étale site, for the chart rings.
* `AlgebraicGeometry.SmallEtale.module_finite_sections_affineChartModule_of_isFiniteTypeOnSite`:
  **the sections over an affine object of the small étale site of a quasi-coherent module of
  finite type form a finite module over the ring of regular functions there.**

## Implementation notes

The restriction of the module is spelled twice.  `affineChartModule` is the sheaf of modules over
the pushforward of the structure sheaf along the inclusion, which is what
`Stacks.SheafOfModules.isQuasicoherentOnSite_restriction` and
`Stacks.SheafOfModules.generates_pushforward` produce; `affineChartPresheaf` is the same object
ascribed the type `PresheafOfModules (affineChartRings ⋙ forget₂ CommRingCat RingCat)`, which is
the type whose `Module` instances type class inference finds when the ring of scalars is written
as `affineChartRings`.  The two are definitionally equal and the ascription is the whole content
of the second.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04HR](https://stacks.math.columbia.edu/tag/04HR)
* [Stacks Project, Tag 08HD](https://stacks.math.columbia.edu/tag/08HD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w m u' v'

namespace Stacks.SheafOfModules

/-- **A finite generating family transports to a cocontinuous subsite.**  If the sections
`s` over `F U` generate a sheaf of modules `M` on the ambient site, then they generate the
restriction of `M` along `F` on the subsite. -/
theorem generates_pushforward {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (F : C ⥤ D)
    [F.IsContinuous J K] [F.IsCocontinuous J K]
    {R : Sheaf K RingCat.{w}} (M : SheafOfModules.{m} R) {U : C} {n : ℕ}
    (s : Fin n → M.val.obj (op (F.obj U)))
    (hs : PresheafOfModules.Generates K M.val s) :
    PresheafOfModules.Generates J
      ((_root_.SheafOfModules.pushforward.{m} (F := F) (J := J) (K := K)
        (S := (F.sheafPushforwardContinuous RingCat.{w} J K).obj R) (𝟙 _)).obj M).val s := by
  intro V f t
  obtain ⟨T, hT, hc⟩ := hs (F.obj V) (F.map f) t
  refine ⟨Sieve.functorPullback F T, Functor.IsCocontinuous.cover_lift (G := F) hT, ?_⟩
  intro W g hg
  obtain ⟨a, ha⟩ := hc (F.obj W) (F.map g) hg
  refine ⟨fun i => a i, ?_⟩
  change ∑ i, a i • (M.val.restrictₛₗ (F.map (g ≫ f)).op) (s i) =
    (M.val.restrictₛₗ (F.map g).op) t
  rw [F.map_comp]
  exact ha

end Stacks.SheafOfModules

namespace AlgebraicGeometry.SmallEtale

open Stacks.PresheafOfModules

variable (B : Stacks.AlgebraicGeometry.BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The small affine étale site as a dense cocontinuous subsite -/

/-- The inclusion of the small affine étale site of `S` into its small étale site exhibits the
first as a dense subsite of the second. -/
theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.smallAffineEtale_inclusion_isDenseSubsite :
    (Stacks.AlgebraicGeometry.SmallAffineEtale.inclusion B S hS).IsDenseSubsite
      (Stacks.AlgebraicGeometry.SmallAffineEtale.topology B S hS) (Stacks.AlgebraicGeometry.SmallEtale.topology B S hS) :=
  (Stacks.AlgebraicGeometry.SmallAffineEtale.inclusion_isSpecialCocontinuous B S hS).2

/-- The inclusion of the small affine étale site of `S` into its small étale site is
cocontinuous. -/
theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.smallAffineEtale_inclusion_isCocontinuous :
    (Stacks.AlgebraicGeometry.SmallAffineEtale.inclusion B S hS).IsCocontinuous
      (Stacks.AlgebraicGeometry.SmallAffineEtale.topology B S hS) (Stacks.AlgebraicGeometry.SmallEtale.topology B S hS) :=
  (Stacks.AlgebraicGeometry.SmallAffineEtale.inclusion_isSpecialCocontinuous B S hS).1

attribute [local instance] Stacks.AlgebraicGeometry.SmallEtale.smallAffineEtale_inclusion_isDenseSubsite
  Stacks.AlgebraicGeometry.SmallEtale.smallAffineEtale_inclusion_isCocontinuous

/-- The inclusion of the small affine étale site is continuous on every slice. -/
instance _root_.Stacks.AlgebraicGeometry.SmallEtale.smallAffineEtale_overPost_isContinuous (X : Stacks.AlgebraicGeometry.SmallAffineEtale B S hS) :
    (Over.post (X := X) (Stacks.AlgebraicGeometry.SmallAffineEtale.inclusion B S hS)).IsContinuous
      ((Stacks.AlgebraicGeometry.SmallAffineEtale.topology B S hS).over X)
      ((Stacks.AlgebraicGeometry.SmallEtale.topology B S hS).over ((Stacks.AlgebraicGeometry.SmallAffineEtale.inclusion B S hS).obj X)) := by
  have _ := Stacks.Sites.overPost_isDenseSubsite
    (J := Stacks.AlgebraicGeometry.SmallAffineEtale.topology B S hS) (K := Stacks.AlgebraicGeometry.SmallEtale.topology B S hS)
    (Stacks.AlgebraicGeometry.SmallAffineEtale.inclusion B S hS) X
  infer_instance

/-! ### The restriction of a module to the affine subsite -/

/-- The restriction to the small affine étale site of a sheaf of modules on the small étale site
of `S`, over the restriction of the structure sheaf. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.SmallEtale.affineChartModule (G : SheafOfModules.{u} (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B S hS)) :
    SheafOfModules.{u}
      (((Stacks.AlgebraicGeometry.SmallAffineEtale.inclusion B S hS).sheafPushforwardContinuous RingCat.{u}
        (Stacks.AlgebraicGeometry.SmallAffineEtale.topology B S hS) (Stacks.AlgebraicGeometry.SmallEtale.topology B S hS)).obj (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B S hS)) :=
  (_root_.SheafOfModules.pushforward.{u} (𝟙 _)).obj G

/-- `AlgebraicGeometry.SmallEtale.affineChartModule`, read as a presheaf of modules over the
chart rings `AlgebraicGeometry.SmallEtale.affineChartRings`.  The two types are definitionally
equal. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.SmallEtale.affineChartPresheaf (G : SheafOfModules.{u} (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B S hS)) :
    PresheafOfModules.{u} (Stacks.AlgebraicGeometry.SmallEtale.affineChartRings B S hS ⋙ forget₂ CommRingCat RingCat) :=
  (Stacks.AlgebraicGeometry.SmallEtale.affineChartModule B S hS G).val

/-! ### Quasi-coherent implies cartesian on the affine subsite -/

/-- **A quasi-coherent sheaf of modules on the small étale site of a scheme is cartesian over
every arrow of the small affine étale site**, for the chart rings.  This is a step of the proof of
Descent, Proposition 03DX (2) at `τ = étale`, not the clause itself (an equivalence of
categories, `AlgebraicGeometry.SmallEtale.isEquivalence_associatedModuleQcohOnSite'`), and it
carries no `stacks` attribute. -/
theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.bijective_restrictionBaseChange_affineChartModule
    (G : SheafOfModules.{u} (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B S hS)) (hG : (Stacks.SheafOfModules.IsQuasicoherentOnSite G))
    {X Y : (Stacks.AlgebraicGeometry.SmallAffineEtale B S hS)ᵒᵖ} (a : X ⟶ Y) :
    Function.Bijective (restrictionBaseChange.{u + 1, u, u, u}
      (R := Stacks.AlgebraicGeometry.SmallEtale.affineChartRings B S hS) (Stacks.AlgebraicGeometry.SmallEtale.affineChartPresheaf B S hS G) a) := by
  have h₁ := Stacks.SheafOfModules.isQuasicoherentOnSite_restriction
    (J := Stacks.AlgebraicGeometry.SmallEtale.topology B S hS) (K := Stacks.AlgebraicGeometry.SmallAffineEtale.topology B S hS)
    (Stacks.AlgebraicGeometry.SmallAffineEtale.inclusion B S hS) (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B S hS) G hG
  have h₂ := Stacks.SheafOfModules.isQuasicoherentOnSite_uliftForPresentation h₁
  have h₃ := Stacks.AlgebraicGeometry.SmallEtale.isIso_restrictionBaseChange_affineChart_of_isQuasicoherentOnSite.{u, u}
    B S hS _ _ h₂ a.unop
  exact bijective_restrictionBaseChange_of_uliftForPresentation
    (Stacks.AlgebraicGeometry.SmallEtale.affineChartRings B S hS) _ _ _ h₃

/-! ### Finiteness of the sections over an affine object -/

/-- **The sections of a quasi-coherent sheaf of modules of finite type over an affine object of
the small étale site of `S` form a finite module over the ring of regular functions there.** -/
theorem _root_.Stacks.AlgebraicGeometry.SmallEtale.module_finite_sections_affineChartModule_of_isFiniteTypeOnSite
    (G : SheafOfModules.{u} (Stacks.AlgebraicGeometry.SmallEtale.structureSheaf B S hS)) (hG : (Stacks.SheafOfModules.IsQuasicoherentOnSite G))
    (hft : Stacks.SheafOfModules.IsFiniteTypeOnSite G) (W : Stacks.AlgebraicGeometry.SmallAffineEtale B S hS) :
    Module.Finite ((Stacks.AlgebraicGeometry.SmallEtale.affineChartRings B S hS).obj (op W))
      ((Stacks.AlgebraicGeometry.SmallEtale.affineChartPresheaf B S hS G).obj (op W)) := by
  classical
  obtain ⟨I, V, f, hcov, hgg⟩ :=
    hft.locally_finitelyGenerated ((Stacks.AlgebraicGeometry.SmallAffineEtale.inclusion B S hS).obj W)
  set T : Sieve W :=
    Sieve.functorPullback (Stacks.AlgebraicGeometry.SmallAffineEtale.inclusion B S hS) (Sieve.ofArrows V f) with hTdef
  have hTmem : T ∈ Stacks.AlgebraicGeometry.SmallAffineEtale.topology B S hS W :=
    Functor.IsCocontinuous.cover_lift (G := Stacks.AlgebraicGeometry.SmallAffineEtale.inclusion B S hS) hcov
  refine Stacks.AlgebraicGeometry.SmallEtale.module_finite_sections_affineChart_of_locally_generates.{u, u} B S hS
    (Stacks.AlgebraicGeometry.SmallEtale.affineChartPresheaf B S hS G)
    (fun a => Stacks.AlgebraicGeometry.SmallEtale.bijective_restrictionBaseChange_affineChartModule B S hS G hG a)
    (I := Σ X : Stacks.AlgebraicGeometry.SmallAffineEtale B S hS, {g : X ⟶ W // T.arrows g})
    (V := fun x => x.1) (f := fun x => x.2.val) ?_ ?_
  · refine (Stacks.AlgebraicGeometry.SmallAffineEtale.topology B S hS).superset_covering ?_ hTmem
    intro Z g hg
    exact Sieve.ofArrows_mk _ _ (⟨Z, g, hg⟩ :
      Σ X : Stacks.AlgebraicGeometry.SmallAffineEtale B S hS, {g : X ⟶ W // T.arrows g})
  · rintro ⟨Z, g, hg⟩
    obtain ⟨j, b, hb⟩ := (Sieve.mem_ofArrows_iff V f _).1 hg
    obtain ⟨k, σ, hσ⟩ :=
      Stacks.SheafOfModules.exists_generates_of_hasFiniteGlobalGenerators_over G (V j) (hgg j)
    refine ⟨k, fun l => G.val.restrictₛₗ b.op (σ l), ?_⟩
    exact Stacks.SheafOfModules.generates_pushforward
      (Stacks.AlgebraicGeometry.SmallAffineEtale.inclusion B S hS) G _
      (Stacks.SheafOfModules.generates_restrict b σ hσ)

end AlgebraicGeometry.SmallEtale

end
