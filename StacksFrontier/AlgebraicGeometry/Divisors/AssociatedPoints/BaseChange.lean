module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.AffineComparison
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.WeaklyAssociated
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTilde
public import StacksFrontier.RingTheory.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.Flatness.EtaleLocalization.PullbackOpen

/-!
# Weakly associated points after extending the ground field

Let a scheme over a field be base changed along a field extension. The image of a weakly
associated point of the pullback of a quasi-coherent module is weakly associated to the original
module.

## Main results

* `AlgebraicGeometry.isWeaklyAssociatedPoint_of_baseChange` is that descent statement.
* `AlgebraicGeometry.isWeaklyAssociatedPoint_iff_of_moduleIso`: weak association of a point is
  invariant under an isomorphism of modules, which is how the descent moves the condition along
  the comparisons of modules it builds.

## Implementation notes

The base-changed scheme is the categorical pullback of the structure morphism along
`Spec K ⟶ Spec k`, and the base-changed module is the pullback along its first projection. The
equality identifying the image of the chosen point is retained explicitly rather than being
substituted, so that the statement can be applied to any point of the pullback.

The proof is local on the source: over an affine open `U` the base change is
`Spec (Γ(X, U) ⊗[k] K)`, where the assertion is the ring-theoretic statement that a weakly
associated prime of a tensor product with a field extension contracts to a weakly associated
prime (Stacks tag 0CUB).

## References

* [Stacks Project, Tag 0CUC](https://stacks.math.columbia.edu/tag/0CUC)
-/

@[expose] public section

namespace Stacks
open _root_.CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- A weakly associated prime maps to a weakly associated prime along a semilinear bijection of
modules over a ring isomorphism. -/
private theorem isWeaklyAssociatedPrime_map_of_semilinear {R S M N : Type*} [CommRing R]
    [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (e : R ≃+* S)
    (f : M ≃+ N) (hf : ∀ r m, f (r • m) = e r • f m) {p : Ideal R}
    (h : IsWeaklyAssociatedPrime R M p) : IsWeaklyAssociatedPrime S N (p.map e.toRingHom) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨f m, ?_⟩
  have hann : (S ∙ f m).annihilator.comap e.toRingHom = (R ∙ m).annihilator := by
    ext r
    simp only [Ideal.mem_comap, Submodule.mem_annihilator_span_singleton]
    change e r • f m = 0 ↔ r • m = 0
    rw [← hf]
    exact EmbeddingLike.map_eq_zero_iff
  rw [← hann] at hm
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_comap_eq e.toRingHom p hm
  rwa [← hqp, Ideal.map_comap_of_surjective e.toRingHom e.surjective]

/-- Weak association of a prime transfers along a semilinear bijection of modules over a ring
isomorphism. -/
private theorem isWeaklyAssociatedPrime_iff_of_semilinear {R S M N : Type*} [CommRing R]
    [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (e : R ≃+* S)
    (f : M ≃+ N) (hf : ∀ r m, f (r • m) = e r • f m) {p : Ideal R} :
    IsWeaklyAssociatedPrime R M p ↔
      IsWeaklyAssociatedPrime S N (p.map e.toRingHom) := by
  refine ⟨isWeaklyAssociatedPrime_map_of_semilinear e f hf, fun h => ?_⟩
  have hf' (s : S) (n : N) : f.symm (s • n) = e.symm s • f.symm n := f.injective (by
    rw [hf, f.apply_symm_apply, f.apply_symm_apply, e.apply_symm_apply])
  have := isWeaklyAssociatedPrime_map_of_semilinear e.symm f.symm hf' h
  rwa [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id] at this

/-- On an affine scheme, weak association of a point to a quasi-coherent module is weak
association of the corresponding prime to the module of global sections. -/
private theorem affineSpec_weakAssocPoint_to_module (R : Type u) [CommRing R]
    (G : (AlgebraicGeometry.Spec (.of R)).Modules) [G.IsQuasicoherent] (x : AlgebraicGeometry.Spec (.of R)) :
    Stacks.Divisors.IsWeaklyAssociatedPoint G x ↔
      IsWeaklyAssociatedPrime R ((AlgebraicGeometry.moduleSpecΓFunctor (R := .of R)).obj G) x.asIdeal := by
  let hU := AlgebraicGeometry.isAffineOpen_top (AlgebraicGeometry.Spec (.of R))
  let q : Ideal Γ(AlgebraicGeometry.Spec (.of R), ⊤) := (hU.primeIdealOf ⟨x, trivial⟩).asIdeal
  let e : Γ(AlgebraicGeometry.Spec (.of R), ⊤) ≃+* R := (AlgebraicGeometry.Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  let f : Γ(G, ⊤) ≃+ ↑((AlgebraicGeometry.moduleSpecΓFunctor (R := .of R)).obj G) := AddEquiv.refl _
  have hf : ∀ r m, f (r • m) = e r • f m := fun r m => by
    change r • m = (AlgebraicGeometry.Scheme.ΓSpecIso (.of R)).inv.hom (e r) • m
    rw [show (AlgebraicGeometry.Scheme.ΓSpecIso (.of R)).inv.hom (e r) = r from e.symm_apply_apply r]
  have hqeq : q = PrimeSpectrum.comap e.toRingHom x := by
    dsimp [q]
    apply congrArg PrimeSpectrum.asIdeal
    change hU.isoSpec.hom ⟨x, trivial⟩ = PrimeSpectrum.comap e.toRingHom x
    rw [AlgebraicGeometry.IsAffineOpen.isoSpec_hom, AlgebraicGeometry.Scheme.Opens.toSpecΓ_top, ← AlgebraicGeometry.SpecMap_ΓSpecIso_hom]
    rfl
  have hmap : q.map e.toRingHom = x.asIdeal := by
    rw [hqeq]
    exact Ideal.map_comap_of_surjective e.toRingHom e.surjective x.asIdeal
  rw [← isWeaklyAssociatedPrime_iff_isWeaklyAssociatedPoint G ⊤ hU x trivial, ← hmap]
  exact isWeaklyAssociatedPrime_iff_of_semilinear e f hf

/-- A point weakly associated to an `𝒪_X`-module is weakly associated to any isomorphic one. -/
theorem isWeaklyAssociatedPoint_of_moduleIso {X : AlgebraicGeometry.Scheme.{u}} {F G : X.Modules} (e : F ≅ G)
    {x : X} (hx : Stacks.Divisors.IsWeaklyAssociatedPoint F x) :
    Stacks.Divisors.IsWeaklyAssociatedPoint G x :=
  (isWeaklyAssociatedPoint_iff_of_iso e x).mp hx

/-- Alias of `AlgebraicGeometry.isWeaklyAssociatedPoint_iff_of_iso`. -/
alias isWeaklyAssociatedPoint_iff_of_moduleIso := isWeaklyAssociatedPoint_iff_of_iso

/-- The inverse of the stalk map of an open immersion sends a germ to the germ of its image. -/
private theorem stalkMap_inv_germ {X Y : AlgebraicGeometry.Scheme.{u}} (j : X ⟶ Y) [AlgebraicGeometry.IsOpenImmersion j] (x : X)
    (U : X.Opens) (hx : x ∈ U) (a : Γ(X, U)) :
    (asIso (j.stalkMap x)).symm.commRingCatIsoToRingEquiv (X.presheaf.germ U x hx a) =
      Y.presheaf.germ (j ''ᵁ U) (j.base x) (by simpa) ((j.appIso U).inv a) := by
  apply (asIso (j.stalkMap x)).symm.commRingCatIsoToRingEquiv.symm.injective
  simp only [RingEquiv.symm_apply_apply]
  change X.presheaf.germ U x hx a =
    j.stalkMap x (Y.presheaf.germ (j ''ᵁ U) (j.base x) (by simpa) ((j.appIso U).inv a))
  rw [j.germ_stalkMap_apply, AlgebraicGeometry.Scheme.Hom.appIso_inv_app_apply]
  exact (X.presheaf.germ_res_apply _ _ _ _).symm

/-- Alias of `AlgebraicGeometry.isWeaklyAssociatedPoint_pullback_iff_of_isOpenImmersion`. -/
private alias isWeaklyAssociatedPoint_pullback_open_iff :=
  isWeaklyAssociatedPoint_pullback_iff_of_isOpenImmersion

open scoped _root_.TensorProduct in
/-- The affine case of the descent: a weakly associated point of the pullback of `M~` to
`Spec (A ⊗[k] K)` contracts to a weakly associated prime of `M`. -/
private theorem weaklyAssociatedPoint_fieldChange_affine {k K A : Type u} [Field k] [Field K]
    [Algebra k K] [CommRing A] [Algebra k A] (M : ModuleCat (CommRingCat.of A))
    (q : PrimeSpectrum (A ⊗[k] K)) :
    Stacks.Divisors.IsWeaklyAssociatedPoint
        ((AlgebraicGeometry.Scheme.Modules.pullback
          (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A (A ⊗[k] K))))).obj
          ((AlgebraicGeometry.tilde.functor (CommRingCat.of A)).obj M)) q →
      IsWeaklyAssociatedPrime A M (Ideal.comap (algebraMap A (A ⊗[k] K)) q.asIdeal) := by
  intro hq
  let B := A ⊗[k] K
  let f : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
  let G : (AlgebraicGeometry.Spec (.of B)).Modules :=
    (AlgebraicGeometry.Scheme.Modules.pullback (AlgebraicGeometry.Spec.map f)).obj ((AlgebraicGeometry.tilde.functor (.of A)).obj M)
  let M' : ModuleCat (CommRingCat.of B) := (ModuleCat.extendScalars f.hom).obj M
  have ePB' : G ≅ (AlgebraicGeometry.tilde.functor (CommRingCat.of B)).obj M' := by
    simpa [f, G, M', ModuleCat.extendScalars, ModuleCat.ExtendScalars.obj',
      ModuleCat.RestrictScalars.obj', ModuleCat.of] using
      (pullbackTildeIso (.of A) (.of B) f).app M
  have hG : G.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (AlgebraicGeometry.Spec (.of B)).ringCatSheaf).prop_of_iso ePB'.symm
      inferInstance
  have hq' : IsWeaklyAssociatedPrime B ((AlgebraicGeometry.moduleSpecΓFunctor (R := .of B)).obj G) q.asIdeal :=
    (affineSpec_weakAssocPoint_to_module B G q).mp hq
  let eΓ' := (AlgebraicGeometry.moduleSpecΓFunctor (R := .of B)).mapIso ePB' ≪≫
    (AlgebraicGeometry.tilde.toTildeΓNatIso (R := .of B)).symm.app M'
  have hq'' : IsWeaklyAssociatedPrime B (↑M') q.asIdeal :=
    (LinearEquiv.isWeaklyAssociatedPrime_iff eΓ'.toLinearEquiv q.asIdeal).mp hq'
  let eN : (B ⊗[A] M) ≃ₗ[B] (↑M') := by
    let T := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
    let : Module B T := inferInstance
    let : IsScalarTower A B T :=
      IsScalarTower.of_algebraMap_smul (A := B) (M := ↑T) (fun _ _ => rfl)
    change (B ⊗[A] M) ≃ₗ[B] (TensorProduct A T M)
    exact TensorProduct.AlgebraTensorModule.congr
      (LinearEquiv.refl (R := B) (M := B)) (LinearEquiv.refl (R := A) (M := M))
  exact IsWeaklyAssociatedPrime.comap_tensorProduct_field
    ((LinearEquiv.isWeaklyAssociatedPrime_iff eN.symm q.asIdeal).mp hq'')

open scoped _root_.TensorProduct in
/-- Over an affine open `U` of a `k`-scheme `X`, the preimage of `U` in the base change of `X`
to `K` is `Spec (Γ(X, U) ⊗[k] K)`, compatibly with the projections to `U`. -/
private theorem exists_specTensorIso_preimage_baseChange {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ AlgebraicGeometry.Spec (.of k)) (U : X.Opens) (hU : AlgebraicGeometry.IsAffineOpen U)
    [Algebra k Γ(X, U)]
    (hfA : AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) = hU.fromSpec ≫ f) :
    ∃ e : AlgebraicGeometry.Spec (.of (Γ(X, U) ⊗[k] K)) ≅
        (pullback.fst f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))) ⁻¹ᵁ U).toScheme,
      e.hom ≫ (pullback.fst f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))) ⁻¹ᵁ U).ι ≫
          pullback.fst f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))) =
        AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (Γ(X, U) ⊗[k] K))) ≫
          hU.isoSpec.inv ≫ U.ι := by
  let g := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))
  let π := pullback.fst f g
  let fA := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U)))
  have hfrom : hU.fromSpec = hU.isoSpec.inv ≫ U.ι := rfl
  let ePB := AlgebraicGeometry.pullbackSpecIso k Γ(X, U) K
  let m := pullback.map fA g (U.ι ≫ f) g hU.isoSpec.inv (𝟙 _) (𝟙 _)
    (by
      change AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) = hU.isoSpec.inv ≫ U.ι ≫ f
      rw [hfA, hfrom]
      simp) (by simp)
  have : IsIso m := by
    dsimp [m]
    infer_instance
  let eAssoc := pullbackRightPullbackFstIso f g U.ι
  let eRestrict := AlgebraicGeometry.pullbackRestrictIsoRestrict π U
  let eSymm := pullbackSymmetry U.ι (pullback.fst f g)
  let eC : pullback (U.ι ≫ f) g ≅ (π ⁻¹ᵁ U).toScheme := eAssoc.symm ≪≫ eSymm ≪≫ eRestrict
  let B := Γ(X, U) ⊗[k] K
  let j : AlgebraicGeometry.Spec (CommRingCat.of B) ⟶ AlgebraicGeometry.Spec Γ(X, U) :=
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) B))
  refine ⟨ePB.symm ≪≫ asIso m ≪≫ eC, ?_⟩
  dsimp [eC, ePB, eAssoc, eSymm, eRestrict, π, g]
  simp only [Category.assoc]
  rw [AlgebraicGeometry.pullbackRestrictIsoRestrict_hom_ι_assoc, pullbackSymmetry_hom_comp_fst_assoc,
    pullbackRightPullbackFstIso_inv_snd_fst]
  change (AlgebraicGeometry.pullbackSpecIso k Γ(X, U) K).inv ≫ m ≫ pullback.fst (U.ι ≫ f) g ≫ U.ι =
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) B)) ≫ hU.fromSpec
  have hm : m ≫ pullback.fst (U.ι ≫ f) g = pullback.fst fA g ≫ hU.isoSpec.inv := by
    change pullback.lift (pullback.fst fA g ≫ hU.isoSpec.inv)
      (pullback.snd fA g ≫ 𝟙 _) _ ≫ pullback.fst (U.ι ≫ f) g = _
    rw [pullback.lift_fst]
  have hspec : ePB.inv ≫ pullback.fst fA g = j := AlgebraicGeometry.pullbackSpecIso_inv_fst' k Γ(X, U) K
  rw [reassoc_of% hm, reassoc_of% hspec]
  rfl

open scoped _root_.TensorProduct in
/-- Descent of weak association through an open `V` of a scheme over `X` identified with
`Spec (Γ(X, U) ⊗[k] K)` compatibly with an affine open `U` of `X`. -/
private theorem isWeaklyAssociatedPoint_of_specTensorIso {k K : Type u} [Field k] [Field K]
    [Algebra k K] {X Y : AlgebraicGeometry.Scheme.{u}} (π : Y ⟶ X) (F : X.Modules) [F.IsQuasicoherent]
    (U : X.Opens) (hU : AlgebraicGeometry.IsAffineOpen U) [Algebra k Γ(X, U)] (V : Y.Opens)
    (e : AlgebraicGeometry.Spec (.of (Γ(X, U) ⊗[k] K)) ≅ V.toScheme)
    (hmap : e.hom ≫ V.ι ≫ π =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (Γ(X, U) ⊗[k] K))) ≫ hU.isoSpec.inv ≫ U.ι)
    (y : V.toScheme) (hy : Stacks.Divisors.IsWeaklyAssociatedPoint
      ((AlgebraicGeometry.Scheme.Modules.pullback π).obj F) (V.ι.base y)) :
    Stacks.Divisors.IsWeaklyAssociatedPoint F (π.base (V.ι.base y)) := by
  let B := Γ(X, U) ⊗[k] K
  let j : AlgebraicGeometry.Spec (CommRingCat.of B) ⟶ AlgebraicGeometry.Spec Γ(X, U) :=
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) B))
  let q : AlgebraicGeometry.Spec (CommRingCat.of B) := e.inv.base y
  have hq : e.hom.base q = y := by simp [q]
  let HV : V.toScheme.Modules :=
    (AlgebraicGeometry.Scheme.Modules.pullback V.ι).obj ((AlgebraicGeometry.Scheme.Modules.pullback π).obj F)
  let FU : U.toScheme.Modules := (AlgebraicGeometry.Scheme.Modules.pullback U.ι).obj F
  have hFU : FU.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback_of_isOpenImmersion U.ι F
  let GA : (AlgebraicGeometry.Spec Γ(X, U)).Modules := (AlgebraicGeometry.Scheme.Modules.pullback hU.isoSpec.inv).obj FU
  have hGA : GA.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback_of_isOpenImmersion
      hU.isoSpec.inv FU
  let M : ModuleCat Γ(X, U) := (AlgebraicGeometry.moduleSpecΓFunctor (R := Γ(X, U))).obj GA
  let HB : (AlgebraicGeometry.Spec (CommRingCat.of B)).Modules := (AlgebraicGeometry.Scheme.Modules.pullback e.hom).obj HV
  have hyB : Stacks.Divisors.IsWeaklyAssociatedPoint HB q := by
    refine (isWeaklyAssociatedPoint_pullback_open_iff e.hom HV q).mpr ?_
    rw [hq]
    exact (isWeaklyAssociatedPoint_pullback_open_iff V.ι _ y).mpr hy
  have hHB : HB ≅ (AlgebraicGeometry.Scheme.Modules.pullback j).obj ((AlgebraicGeometry.tilde.functor (.of Γ(X, U))).obj M) := by
    let c₁ := (AlgebraicGeometry.Scheme.Modules.pullback e.hom).mapIso ((AlgebraicGeometry.Scheme.Modules.pullbackComp V.ι π).app F)
    let c₂ := (AlgebraicGeometry.Scheme.Modules.pullbackComp e.hom (V.ι ≫ π)).app F
    let c₃ := (AlgebraicGeometry.Scheme.Modules.pullbackCongr hmap).app F
    let c₄ := (AlgebraicGeometry.Scheme.Modules.pullback j).mapIso
      ((AlgebraicGeometry.Scheme.Modules.pullbackComp hU.isoSpec.inv U.ι).app F)
    let c₅ := (AlgebraicGeometry.Scheme.Modules.pullbackComp j (hU.isoSpec.inv ≫ U.ι)).app F
    exact c₁ ≪≫ c₂ ≪≫ c₃ ≪≫ c₅.symm ≪≫ c₄.symm ≪≫
      (AlgebraicGeometry.Scheme.Modules.pullback j).mapIso (asIso GA.fromTildeΓ).symm
  have hweakA : IsWeaklyAssociatedPrime Γ(X, U) M
      (Ideal.comap (algebraMap Γ(X, U) B) q.asIdeal) :=
    weaklyAssociatedPoint_fieldChange_affine M q
      ((isWeaklyAssociatedPoint_iff_of_moduleIso hHB q).mp hyB)
  have hweakF : Stacks.Divisors.IsWeaklyAssociatedPoint F
      (U.ι.base (hU.isoSpec.inv.base (j.base q))) :=
    (isWeaklyAssociatedPoint_pullback_open_iff U.ι F _).mp
      ((isWeaklyAssociatedPoint_pullback_open_iff hU.isoSpec.inv FU (j.base q)).mp
        ((affineSpec_weakAssocPoint_to_module Γ(X, U) GA (j.base q)).mpr hweakA))
  have he : π.base (V.ι.base (e.hom.base q)) = U.ι.base (hU.isoSpec.inv.base (j.base q)) :=
    congrArg (fun a : AlgebraicGeometry.Spec (CommRingCat.of B) ⟶ X => a.base q) hmap
  rwa [← hq, he]

open scoped _root_.TensorProduct in
/-- The descent, localized on an affine open of the source. -/
private theorem weaklyAssociatedPoint_pullback_baseChange_affineOpen {k K : Type u} [Field k]
    [Field K] [Algebra k K] {X : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ AlgebraicGeometry.Spec (.of k)) (F : X.Modules)
    [F.IsQuasicoherent]
    (y : (pullback f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))) : AlgebraicGeometry.Scheme.{u})) (x : X)
    (hyx : (pullback.fst f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K)))).base y = x)
    (U : X.Opens) (hU : AlgebraicGeometry.IsAffineOpen U) (hxU : x ∈ U)
    (hy : Stacks.Divisors.IsWeaklyAssociatedPoint
      ((AlgebraicGeometry.Scheme.Modules.pullback
        (pullback.fst f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))))).obj F) y) :
    Stacks.Divisors.IsWeaklyAssociatedPoint F x := by
  subst hyx
  have hApp : U ≤ f ⁻¹ᵁ (⊤ : (AlgebraicGeometry.Spec (.of k)).Opens) := by simp
  let ψ : CommRingCat.of k ⟶ Γ(X, U) := (AlgebraicGeometry.Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U hApp
  let : Algebra k Γ(X, U) := ψ.hom.toAlgebra
  have hψ : ψ = CommRingCat.ofHom (algebraMap k Γ(X, U)) := rfl
  have hfA : AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) = hU.fromSpec ≫ f := by
    rw [← hψ]
    simpa only [AlgebraicGeometry.IsAffineOpen.fromSpec_top, AlgebraicGeometry.Scheme.isoSpec_Spec_inv, ← AlgebraicGeometry.Spec.map_comp] using
      (AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec f (AlgebraicGeometry.isAffineOpen_top (AlgebraicGeometry.Spec (.of k))) hU hApp)
  obtain ⟨e, hmap⟩ := exists_specTensorIso_preimage_baseChange (K := K) f U hU hfA
  exact isWeaklyAssociatedPoint_of_specTensorIso _ F U hU _ e hmap ⟨y, hxU⟩ hy

/-- **Stacks Project, Tag 0CUC.** If a point of a field base change is weakly associated to the
pullback of a quasi-coherent module, then its image is weakly associated to the original
module. -/
@[stacks 0CUC]
lemma isWeaklyAssociatedPoint_of_baseChange {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ AlgebraicGeometry.Spec (.of k)) (F : X.Modules) [F.IsQuasicoherent]
    (y : (pullback f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))) : AlgebraicGeometry.Scheme.{u})) (x : X)
    (hyx : (pullback.fst f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K)))).base y = x)
    (hy : Stacks.Divisors.IsWeaklyAssociatedPoint
      ((AlgebraicGeometry.Scheme.Modules.pullback
        (pullback.fst f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K))))).obj F) y) :
    Stacks.Divisors.IsWeaklyAssociatedPoint F x := by
  obtain ⟨U, hU, hxU, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) trivial
  exact weaklyAssociatedPoint_pullback_baseChange_affineOpen f F y x hyx U hU hxU hy

end AlgebraicGeometry
end Stacks
