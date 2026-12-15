module

public import StacksFrontier.CategoryTheory.Sites.Stack.Transport.DescentDatumMap

/-!
# Effectivity of descent transports along an equivalence over the base

Given an equivalence `e : BasedCategory.Equivalence 𝒳 𝒴` of fibred categories over `𝒞`, this
file proves that if every descent datum in `𝒳` relative to a covering sieve is effective
(condition (3) of Stacks 026F), then so is every descent datum in `𝒴`.

## Main results

* `CategoryTheory.BasedCategory.Equivalence.hasEffectiveDescent`: Stacks 026F (3) transported along
  an equivalence over `𝒞`.
-/

@[expose] public section

-- The declarations below relate `p` and `𝒴.p` through `BasedFunctor.comp`, whose instance
-- arguments are only found after unfolding the composite; each of them that needs this carries
-- `set_option backward.isDefEq.respectTransparency false in`.

namespace Stacks
namespace CategoryTheory
open scoped _root_.CategoryTheory

open _root_.CategoryTheory.Limits Opposite

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {𝒞 : Type u₁} [CategoryTheory.Category.{v₁} 𝒞]

namespace BasedCategory.Equivalence
open scoped _root_.CategoryTheory.BasedCategory

variable {𝒳 : CategoryTheory.BasedCategory.{v₂, u₂} 𝒞} {𝒴 : CategoryTheory.BasedCategory.{v₃, u₃} 𝒞}
  (e : BasedCategory.Equivalence 𝒳 𝒴)

-- Every declaration below is a statement about `e`, but several mention it only in their proofs.
include e

open _root_.CategoryTheory.Functor

/-- The component of the inverse of the counit at `y`, a morphism `y ⟶ F (G y)` lying over an
identity. -/
noncomputable abbrev counitInv (y : 𝒴.obj) : y ⟶ e.functor.obj (e.inverse.obj y) :=
  e.counitIso.inv.toNatTrans.app y

/-- The inverse of the counit of an equivalence over `𝒞` has components lying over identities. -/
instance isHomLift_counitInv (y : 𝒴.obj) : 𝒴.p.IsHomLift (𝟙 (𝒴.p.obj y)) (e.counitInv y) :=
  e.counitIso.inv.app_isHomLift y

/-- Each component of the inverse of the counit of an equivalence over `𝒞` is an isomorphism. -/
instance isIso_counitInv (y : 𝒴.obj) : CategoryTheory.IsIso (e.counitInv y) := by
  refine ⟨e.counitIso.hom.toNatTrans.app y, ?_, ?_⟩
  · change (e.counitIso.inv ≫ e.counitIso.hom).toNatTrans.app y = _
    rw [e.counitIso.inv_hom_id]; rfl
  · change (e.counitIso.hom ≫ e.counitIso.inv).toNatTrans.app y = _
    rw [e.counitIso.hom_inv_id]; rfl

/-- Naturality of the inverse of the counit. -/
lemma counitInv_naturality {y y' : 𝒴.obj} (m : y ⟶ y') :
    m ≫ e.counitInv y' = e.counitInv y ≫ e.functor.map (e.inverse.map m) :=
  e.counitIso.inv.toNatTrans.naturality m

set_option backward.isDefEq.respectTransparency false in
/-- **Stacks 026F (3) transports along an equivalence over `𝒞`.** If every descent datum in `𝒳`
relative to a covering sieve of `J` is effective, then so is every descent datum in `𝒴`. -/
theorem hasEffectiveDescent [𝒳.p.IsFibered] [𝒴.p.IsFibered] (J : CategoryTheory.GrothendieckTopology 𝒞)
    (h : Functor.HasEffectiveDescent 𝒳.p J) : Functor.HasEffectiveDescent 𝒴.p J := by
  intro U R hR D
  obtain ⟨x, ζ, hζcart, hglue⟩ := h R hR (Functor.SieveDescentDatum.mapEquiv e.symm D)
  refine ⟨e.fiberMap x, fun V f hf => e.counitInv (D.obj f hf).val ≫ e.functor.map (ζ f hf), ?_, ?_⟩
  · intro V f hf
    have := hζcart f hf
    have : 𝒳.p.IsStronglyCartesian f (ζ f hf) := inferInstance
    have := e.isStronglyCartesian_map f (ζ f hf)
    have : 𝒴.p.IsHomLift (𝟙 V) (e.counitInv (D.obj f hf).val) := by
      have h0 := e.isHomLift_counitInv (D.obj f hf).val
      rwa [(D.obj f hf).property] at h0
    have : 𝒴.p.IsStronglyCartesian (𝟙 V) (e.counitInv (D.obj f hf).val) :=
      IsStronglyCartesian.of_isIso 𝒴.p (𝟙 V) _
    have hcomp : 𝒴.p.IsStronglyCartesian (𝟙 V ≫ f)
        (e.counitInv (D.obj f hf).val ≫ e.functor.map (ζ f hf)) := IsStronglyCartesian.comp 𝒴.p
    rw [CategoryTheory.Category.id_comp] at hcomp
    exact inferInstance
  · intro V W Z f hf g hg ε ε' heq
    have hg' := (e.symm.pullbackFiberFunctorIso (D.obj f hf) ε).hom ≫= hglue hf hg ε ε' heq
    simp only [Functor.SieveDescentDatum.mapEquiv_iso, Functor.SieveDescentDatum.mapEquiv_obj, CategoryTheory.Iso.trans_hom,
      CategoryTheory.Iso.symm_hom, mapIso_hom, map_comp, CategoryTheory.Category.assoc,
      fiberInclusion_map_pullbackFiberFunctorFiberIso_hom,
      fiberInclusion_map_pullbackFiberFunctorFiberIso_inv, fiberInclusion_map_fiberMapFunctor_map,
      CategoryTheory.Iso.hom_inv_id_assoc, symm_functor, pullbackFiberFunctorIso_hom_fac_assoc] at hg'
    calc Fiber.fiberInclusion.map (D.iso hf hg ε ε' heq).hom ≫
            IsPreFibered.pullbackMap (D.obj g hg).property ε' ≫
            (e.counitInv (D.obj g hg).val ≫ e.functor.map (ζ g hg))
        = (Fiber.fiberInclusion.map (D.iso hf hg ε ε' heq).hom ≫
            IsPreFibered.pullbackMap (D.obj g hg).property ε' ≫
            e.counitInv (D.obj g hg).val) ≫ e.functor.map (ζ g hg) := by
          simp [CategoryTheory.Category.assoc]
      _ = (e.counitInv (Functor.pullbackFiber 𝒴.p (D.obj f hf) ε).val ≫
            e.functor.map (e.inverse.map (Fiber.fiberInclusion.map
              (D.iso hf hg ε ε' heq).hom ≫
              IsPreFibered.pullbackMap (D.obj g hg).property ε'))) ≫ e.functor.map (ζ g hg) := by
          rw [← CategoryTheory.Category.assoc, e.counitInv_naturality]
          rfl
      _ = e.counitInv (Functor.pullbackFiber 𝒴.p (D.obj f hf) ε).val ≫
            e.functor.map (e.inverse.map (Fiber.fiberInclusion.map
              (D.iso hf hg ε ε' heq).hom ≫
              IsPreFibered.pullbackMap (D.obj g hg).property ε') ≫ ζ g hg) := by
          rw [CategoryTheory.Category.assoc, ← map_comp]
      _ = e.counitInv (Functor.pullbackFiber 𝒴.p (D.obj f hf) ε).val ≫
            e.functor.map (e.inverse.map (IsPreFibered.pullbackMap (D.obj f hf).property ε) ≫
              ζ f hf) := by
          congr 2
          rw [map_comp, CategoryTheory.Category.assoc]
          exact hg'
      _ = IsPreFibered.pullbackMap (D.obj f hf).property ε ≫
            (e.counitInv (D.obj f hf).val ≫ e.functor.map (ζ f hf)) := by
          rw [map_comp, ← CategoryTheory.Category.assoc, ← e.counitInv_naturality]
          simp [CategoryTheory.Category.assoc]

end BasedCategory.Equivalence

end CategoryTheory
end Stacks
