module

public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationConeBase
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationSize
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.BaseChangeTransfer
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictlyHenselianStrictHenselization

/-!
# Base change to the strict henselization of the base

Let `f : X ⟶ S` be a morphism of schemes of a big étale site, `x` a geometric point of `X` and
`S₁ = Spec 𝒪^{sh}_{S,f(x)}` the strict henselization of `S` at the image of `x`. The proof of
Proposition 0GJQ replaces `f` by its base change `X₁ = X ×_S S₁ ⟶ S₁` at the geometric point `x₁`
of `X₁` determined by `x` and the canonical geometric point of `S₁`. This file records that base
change and the square of étale local rings at `x₁`, which is a pushout: `S₁` is the limit of the
affine étale neighbourhoods of `f(x)` (Stacks 0GIP (2)).

## Main definitions

* `Stacks.EtaleCohomology.SmoothBaseChange.strictHenselizationBaseChangePoint` — the geometric
  point `x₁` of `X ×_S S₁`.

## Main results

* `Stacks.EtaleCohomology.SmoothBaseChange.isPushout_strictHenselizationBaseChange` — the square
  of étale local rings at `x₁` is a pushout.

## References

* [Stacks Project, Tag 0GJQ](https://stacks.math.columbia.edu/tag/0GJQ)
* [Stacks Project, Tag 0GIP](https://stacks.math.columbia.edu/tag/0GIP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace Stacks.EtaleCohomology.SmoothBaseChange

variable (B : AlgebraicGeometry.BigEtaleSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S)
  (f : X ⟶ S) (x : AlgebraicGeometry.GeometricPoint X)

/-- **The geometric point of `X ×_S Spec 𝒪^{sh}_{S,f(x)}` determined by `x`** and the canonical
geometric point of the strict henselization. -/
def strictHenselizationBaseChangePoint :
    AlgebraicGeometry.GeometricPoint (pullback f (AlgebraicGeometry.strictHenselizationToBase B S hS (x.map f))) :=
  ⟨x.residueField, pullback.lift x.hom (AlgebraicGeometry.geometricPointToStrictHenselization B S hS (x.map f))
    (AlgebraicGeometry.geometricPointToStrictHenselization_comp B S hS (x.map f)).symm⟩

include hX in
/-- The base change `X ×_S Spec 𝒪^{sh}_{S,f(x)}` is contained in the big étale site. -/
theorem contains_strictHenselizationBaseChange :
    B.Contains (pullback f (AlgebraicGeometry.strictHenselizationToBase B S hS (x.map f))) :=
  AlgebraicGeometry.Scheme.size_pullback_lt _ _ hX (AlgebraicGeometry.contains_strictHenselization B S hS (x.map f))

/-- **The square of étale local rings of the base change to the strict henselization is a
pushout** (Stacks 0GIP (2)): `Spec 𝒪^{sh}_{S,f(x)}` is the limit of the affine étale
neighbourhoods of `f(x)`, which are étale, hence locally of finite type and locally
quasi-finite, over `S`, with affine transition morphisms. -/
theorem isPushout_strictHenselizationBaseChange :
    IsPushout (CommRingCat.ofHom (AlgebraicGeometry.baseChangeEtaleLocalRingHom B hS
        (AlgebraicGeometry.contains_strictHenselization B S hS (x.map f))
        (IsPullback.of_hasPullback f (AlgebraicGeometry.strictHenselizationToBase B S hS (x.map f)))
        (strictHenselizationBaseChangePoint B hS f x)))
      (CommRingCat.ofHom (AlgebraicGeometry.etaleLocalRingHom B hX hS f
        ((strictHenselizationBaseChangePoint B hS f x).map (pullback.fst _ _))))
      (CommRingCat.ofHom (AlgebraicGeometry.etaleLocalRingHom B (contains_strictHenselizationBaseChange B hX hS f x)
        (AlgebraicGeometry.contains_strictHenselization B S hS (x.map f)) (pullback.snd _ _)
        (strictHenselizationBaseChangePoint B hS f x)))
      (CommRingCat.ofHom (AlgebraicGeometry.etaleLocalRingHom B (contains_strictHenselizationBaseChange B hX hS f x)
        hX (pullback.fst _ _) (strictHenselizationBaseChangePoint B hS f x))) := by
  let s := x.map f
  let p : ∀ a : AlgebraicGeometry.etaleNeighborhoodAffineIndex B S hS s,
      (AlgebraicGeometry.etaleNeighborhoodAffineDiagram B S hS s).obj a ⟶ S :=
    fun a => B.inclusion.map ((AlgebraicGeometry.etaleNeighborhoodAffineInclusion B S hS s).obj a).obj.obj.hom
  have : ∀ a, LocallyOfFiniteType (p a) := fun a => inferInstance
  have : ∀ a, LocallyQuasiFinite (p a) := fun a => (AlgebraicGeometry.locallyQuasiFinite_of_etale (p a)).2
  exact AlgebraicGeometry.isPushout_etaleLocalRingHom_of_limit B hX hS
    (AlgebraicGeometry.strictHenselizationAffineConeIsLimit B S hS s)
    (AlgebraicGeometry.contains_strictHenselization B S hS s) (contains_strictHenselizationBaseChange B hX hS f x)
    (IsPullback.of_hasPullback f (AlgebraicGeometry.strictHenselizationToBase B S hS s)) p
    (AlgebraicGeometry.strictHenselizationAffineCone_π_comp_hom_eq B S hS s)
    (fun {i j} a => (B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map
      ((AlgebraicGeometry.etaleNeighborhoodAffineInclusion B S hS s).map a).hom.hom.w))
    (strictHenselizationBaseChangePoint B hS f x)

/-! ### The strict henselizations of the base agree -/

section Iso

variable {B} {hS}

/-- Transport of strict henselizations along an equality of geometric points lies over the
base. -/
theorem eqToHom_strictHenselizationToBase {a b : AlgebraicGeometry.GeometricPoint S} (e : a = b) :
    eqToHom (congrArg (AlgebraicGeometry.strictHenselization B S hS) e) ≫ AlgebraicGeometry.strictHenselizationToBase B S hS b =
      AlgebraicGeometry.strictHenselizationToBase B S hS a := by
  subst e
  simp

/-- Transport of strict henselizations along an equality of geometric points carries the
canonical geometric point to the canonical geometric point. -/
theorem geometricPointToStrictHenselization_eqToHom {a b : AlgebraicGeometry.GeometricPoint S} (e : a = b) :
    AlgebraicGeometry.geometricPointToStrictHenselization B S hS a ≫
        eqToHom (congrArg (AlgebraicGeometry.strictHenselization B S hS) e) =
      eqToHom (by rw [e]) ≫ AlgebraicGeometry.geometricPointToStrictHenselization B S hS b := by
  subst e
  simp

/-- Invertibility of the spectrum of a transported homomorphism of étale local rings does not
depend on the transport. -/
theorem isIso_SpecMap_etaleLocalRingHomCongr_iff {T : Type u} [CommRing T]
    {a b : AlgebraicGeometry.GeometricPoint S} (e : a = b) (φ : ↥(AlgebraicGeometry.etaleLocalRing B S hS a) →+* T) :
    IsIso (Spec.map (CommRingCat.ofHom (AlgebraicGeometry.etaleLocalRingHomCongr B hS e φ))) ↔
      IsIso (Spec.map (CommRingCat.ofHom φ)) := by
  subst e
  rfl

end Iso

/-- **The strict henselization of the base change at `x₁` is the strict henselization of the base
at `f(x)`.** The induced morphism of strict henselizations of the bases is an isomorphism. -/
theorem isIso_baseChangeStrictHenselizationMap :
    IsIso (AlgebraicGeometry.baseChangeStrictHenselizationMap B hS (AlgebraicGeometry.contains_strictHenselization B S hS (x.map f))
      (IsPullback.of_hasPullback f (AlgebraicGeometry.strictHenselizationToBase B S hS (x.map f)))
      (strictHenselizationBaseChangePoint B hS f x)) := by
  let s := x.map f
  let π := AlgebraicGeometry.strictHenselizationToBase B S hS s
  let hS₁ := AlgebraicGeometry.contains_strictHenselization B S hS s
  let σ := (strictHenselizationBaseChangePoint B hS f x).map (pullback.snd f π)
  have hσ : σ.hom = AlgebraicGeometry.geometricPointToStrictHenselization B S hS s := pullback.lift_snd _ _ _
  have e : σ.map π = s :=
    congrArg (fun m : Spec (.of x.residueField) ⟶ S => AlgebraicGeometry.GeometricPoint.mk x.residueField m)
      (hσ ▸ AlgebraicGeometry.geometricPointToStrictHenselization_comp B S hS s)
  have hθ : IsIso (AlgebraicGeometry.strictHenselizationToBase B _ hS₁ σ) := by
    refine AlgebraicGeometry.isIso_strictHenselizationToBase_of_strictlyHenselian B _ hS₁ σ ?_
    change σ.hom default = _
    rw [hσ]
    exact AlgebraicGeometry.geometricPointToStrictHenselization_base_default B S hS s
  have hsq : AlgebraicGeometry.strictHenselizationSquareMap B hS₁ hS π σ =
      AlgebraicGeometry.strictHenselizationToBase B _ hS₁ σ ≫
        eqToHom (congrArg (AlgebraicGeometry.strictHenselization B S hS) e.symm) := by
    refine (AlgebraicGeometry.existsUnique_strictHenselizationSquareMap B hS₁ hS π σ).unique
      ⟨AlgebraicGeometry.strictHenselizationSquareMap_comp B hS₁ hS π σ,
        AlgebraicGeometry.geometricPointToStrictHenselization_strictHenselizationSquareMap B hS₁ hS π σ⟩ ⟨?_, ?_⟩
    · rw [Category.assoc, eqToHom_strictHenselizationToBase e.symm]
    · rw [← Category.assoc, AlgebraicGeometry.geometricPointToStrictHenselization_comp, hσ]
      exact (geometricPointToStrictHenselization_eqToHom (B := B) (hS := hS) e.symm).trans
        ((congrArg (· ≫ AlgebraicGeometry.geometricPointToStrictHenselization B S hS (σ.map π))
          (eqToHom_refl _ _)).trans (Category.id_comp _))
  have : IsIso (AlgebraicGeometry.strictHenselizationSquareMap B hS₁ hS π σ) := by
    rw [hsq]
    infer_instance
  exact (isIso_SpecMap_etaleLocalRingHomCongr_iff _ _).2 this

end Stacks.EtaleCohomology.SmoothBaseChange

end
