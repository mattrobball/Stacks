module

public import StacksFrontier.AlgebraicGeometry.Spaces.ProperGlobalSections.FibreThickeningSections

/-!
# Formal functions on a proper algebraic space, read on the fibres over `Spec (A / Iⁿ)`

Let `V` be an affine locally Noetherian object of the big fppf site over `S`, `A = Γ(V, 𝒪_V)`,
`I ⊆ A` an ideal and `f : X ⟶ V` a proper morphism of algebraic spaces.  This file proves

* `Γ(X, 𝒪_X)` is a finite `A`-module (Stacks 08AS in degree zero), and
* the restriction maps `Γ(X, 𝒪_X) ⟶ Γ(X ×_V Spec (A / Iⁿ), 𝒪)` induce an isomorphism of
  `A`-modules `Γ(X, 𝒪_X)^∧_I ≅ limₙ Γ(X ×_V Spec (A / Iⁿ), 𝒪)` (the theorem on formal functions
  in degree zero, Stacks 08AZ, read on the fibres).

The second statement combines `AlgebraicGeometry.Space.adicCompletionSectionsEquiv` (the
theorem on formal functions for `H⁰(X, 𝒪_X / Iⁿ 𝒪_X)`) with the identification of
`𝒪_X / Iⁿ 𝒪_X` with the direct image of the structure sheaf of the fibre
(`AlgebraicGeometry.Space.idealQuotientIsoPushforwardFibreThickening`) and the compatibility of
that identification with projections and transitions
(`AlgebraicGeometry.Space.pushforwardSectionsTopos_map_eq`,
`AlgebraicGeometry.Space.pushforwardSectionsTopos_transition`).

## Main definitions

* `AlgebraicGeometry.Space.globalFunctionsOver`: `Γ(W, 𝒪_W)` as an `A`-module along `W ⟶ V`.
* `AlgebraicGeometry.Space.fibreSpace`: the fibre `X ×_V Spec (A / Iⁿ)`, with its inclusion
  `fibreInclusion` into `X` and the inclusions `fibreTransition` between fibres.
* `AlgebraicGeometry.Space.fibreFunctionsMap`, `AlgebraicGeometry.Space.fibreRestriction`:
  restriction of functions.
* `AlgebraicGeometry.Space.adicCompletionFibreFunctionsEquiv`: the isomorphism.

## Main results

* `AlgebraicGeometry.Space.moduleFinite_globalFunctionsOver_of_isProper`.
* `AlgebraicGeometry.Space.adicCompletionFibreFunctionsEquiv_of`.
-/

attribute [local instance] Stacks.AlgebraicGeometry.Space.isCoherent_structureSheaf
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
attribute [local instance] Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Cohomology.SiteModules

universe u

namespace Stacks.IntertwinedFiltration

/-- The comparison of `Stacks.IntertwinedFiltration.adicCompletionEquivTowerLimitOfEventualRange`,
precomposed with the completion of a linear equivalence, read at a level on a representative. -/
theorem adicCompletionEquivTowerLimitOfEventualRange_congr_apply {A : Type*} [CommRing A]
    {M H : Type*} [AddCommGroup M] [Module A M] [AddCommGroup H] [Module A H]
    (P : ℕ → Type*) [∀ n, AddCommGroup (P n)] [∀ n, Module A (P n)]
    (T : ∀ m n : ℕ, m ≤ n → P n →ₗ[A] P m) (π : ∀ n, H →ₗ[A] P n) (I : Ideal A) (c : ℕ)
    (hπ : ∀ (m n : ℕ) (h : m ≤ n), (T m n h).comp (π n) = π m)
    (hker : ∀ n, I ^ n • (⊤ : Submodule A H) ≤ LinearMap.ker (π n))
    (hker' : ∀ n, c ≤ n → LinearMap.ker (π n) ≤ I ^ (n - c) • (⊤ : Submodule A H))
    (hrange : ∀ n : ℕ, ∃ c₂ : ℕ, n ≤ c₂ ∧ ∀ (k : ℕ) (h : n ≤ k), c₂ ≤ k →
      LinearMap.range (T n k h) = LinearMap.range (π n))
    (e : M ≃ₗ[A] H) (x : AdicCompletion I M) (n : ℕ) (m : M)
    (hm : x.val n = Submodule.Quotient.mk m) :
    (adicCompletionEquivTowerLimitOfEventualRange P T π I c hπ hker hker' hrange
      (AdicCompletion.congr I e x)).val n = π n (e m) := by
  change quotKerEmbed P π n (Submodule.factor (hker n) ((AdicCompletion.congr I e x).val n)) = _
  rw [AdicCompletion.congr_apply, AdicCompletion.map_val_apply, hm]
  rfl

end Stacks.IntertwinedFiltration

namespace AlgebraicGeometry.Space

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] Stacks.AlgebraicGeometry.Space.hasInjectiveResolutions_modules

section Functions

variable (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)

/-- `Γ(W, 𝒪_W)` as a module over `Γ(V, 𝒪_V)` along `g : W ⟶ V`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.globalFunctionsOver {W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (g : W ⟶ Stacks.AlgebraicGeometry.schemeSpace V) :
    ModuleCat.{u + 1} Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤) :=
  (ModuleCat.restrictScalars (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V g)).obj
    (ModuleCat.of _ ↥(GlobalSectionRing (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS W.obj W.property).O)))

/-- Restriction of functions along a morphism `k : W ⟶ W'` over `V`, as a map of
`Γ(V, 𝒪_V)`-modules. -/
def _root_.Stacks.AlgebraicGeometry.Space.restrictFunctionsOver {W W' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (k : W ⟶ W') (g' : W' ⟶ Stacks.AlgebraicGeometry.schemeSpace V)
    (g : W ⟶ Stacks.AlgebraicGeometry.schemeSpace V) (hg : k ≫ g' = g) :
    Stacks.AlgebraicGeometry.Space.globalFunctionsOver V g' →ₗ[Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)]
      Stacks.AlgebraicGeometry.Space.globalFunctionsOver V g where
  toFun x := Stacks.AlgebraicGeometry.Space.globalSectionsRingHomSite B S hS k x
  map_add' := map_add _
  map_smul' a x :=
    (map_mul (Stacks.AlgebraicGeometry.Space.globalSectionsRingHomSite B S hS k) (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V g' a) x).trans
      (congrArg (· * Stacks.AlgebraicGeometry.Space.globalSectionsRingHomSite B S hS k x) (by
        rw [← hg, ← Stacks.AlgebraicGeometry.Space.globalSectionsRingHomSite_comp_pullbackRingHom]
        rfl))

/-- `restrictFunctionsOver` is the pullback of global functions along `k`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.restrictFunctionsOver_apply {W W' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (k : W ⟶ W')
    (g' : W' ⟶ Stacks.AlgebraicGeometry.schemeSpace V) (g : W ⟶ Stacks.AlgebraicGeometry.schemeSpace V) (hg : k ≫ g' = g)
    (x : Stacks.AlgebraicGeometry.Space.globalFunctionsOver V g') :
    Stacks.AlgebraicGeometry.Space.restrictFunctionsOver V k g' g hg x = Stacks.AlgebraicGeometry.Space.globalSectionsRingHomSite B S hS k x :=
  rfl

end Functions

section Fibres

variable (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V)]
  (I : Ideal Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)) {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
  (f : X ⟶ Stacks.AlgebraicGeometry.schemeSpace V)

/-- For `m ≤ n`, the subspace `Spec (A / Iᵐ)` of `V` is contained in `Spec (A / Iⁿ)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.adicQuotientSubspace_le {m n : ℕ} (h : m ≤ n) :
    (Stacks.AlgebraicGeometry.Space.adicQuotientSubspace V I m).val ≤ (Stacks.AlgebraicGeometry.Space.adicQuotientSubspace V I n).val := by
  obtain ⟨t, ht⟩ := (Stacks.AlgebraicGeometry.Space.exists_comp_adicCompletionQuotientObjHom_iff (V := V) (K := I)
    (Stacks.AlgebraicGeometry.Space.adicCompletionQuotientObjHom B S hS V I m) n).2 (by
      rw [Stacks.AlgebraicGeometry.Space.ker_appTop_adicCompletionQuotientObjHom]
      exact Ideal.pow_le_pow_right h)
  rintro T y ⟨x, rfl⟩
  refine ⟨x ≫ t, ?_⟩
  change (x ≫ t) ≫ Stacks.AlgebraicGeometry.Space.adicCompletionQuotientObjHom B S hS V I n =
    x ≫ Stacks.AlgebraicGeometry.Space.adicCompletionQuotientObjHom B S hS V I m
  rw [Category.assoc, ht]

/-- For `m ≤ n`, the fibre `X ×_V Spec (A / Iᵐ)` is contained in `X ×_V Spec (A / Iⁿ)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.fibreThickening_le {m n : ℕ} (h : m ≤ n) :
    (Stacks.AlgebraicGeometry.Space.fibreThickening V I f m).val ≤ (Stacks.AlgebraicGeometry.Space.fibreThickening V I f n).val :=
  fun T => Set.preimage_mono (Stacks.AlgebraicGeometry.Space.adicQuotientSubspace_le V I h T)

/-- **The fibre `X ×_V Spec (A / Iⁿ)`**, as an algebraic space. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.fibreSpace (n : ℕ) : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS :=
  ⟨(Stacks.AlgebraicGeometry.Space.fibreThickening V I f n).val.toFunctor, (Stacks.AlgebraicGeometry.Space.fibreThickening V I f n).property.1⟩

/-- The inclusion of the fibre `X ×_V Spec (A / Iⁿ)` into `X`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.fibreInclusion (n : ℕ) : Stacks.AlgebraicGeometry.Space.fibreSpace V I f n ⟶ X :=
  Stacks.AlgebraicGeometry.Space.subspaceInclusion B S hS X (Stacks.AlgebraicGeometry.Space.fibreThickening V I f n)

/-- The inclusion `X ×_V Spec (A / Iᵐ) ⟶ X ×_V Spec (A / Iⁿ)` for `m ≤ n`. -/
def _root_.Stacks.AlgebraicGeometry.Space.fibreTransition {m n : ℕ} (h : m ≤ n) : Stacks.AlgebraicGeometry.Space.fibreSpace V I f m ⟶ Stacks.AlgebraicGeometry.Space.fibreSpace V I f n :=
  ObjectProperty.homMk (Subfunctor.homOfLe (Stacks.AlgebraicGeometry.Space.fibreThickening_le V I f h))

/-- The transition between fibres commutes with their inclusions into `X`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.fibreTransition_comp {m n : ℕ} (h : m ≤ n) :
    Stacks.AlgebraicGeometry.Space.fibreTransition V I f h ≫ Stacks.AlgebraicGeometry.Space.fibreInclusion V I f n = Stacks.AlgebraicGeometry.Space.fibreInclusion V I f m :=
  ObjectProperty.hom_ext _ (Subfunctor.homOfLe_ι (Stacks.AlgebraicGeometry.Space.fibreThickening_le V I f h))

/-- `Γ(X ×_V Spec (A / Iⁿ), 𝒪)` as an `A`-module. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.fibreFunctions (n : ℕ) : ModuleCat.{u + 1} Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤) :=
  Stacks.AlgebraicGeometry.Space.globalFunctionsOver V (Stacks.AlgebraicGeometry.Space.fibreInclusion V I f n ≫ f)

/-- Restriction of functions from `X ×_V Spec (A / Iⁿ)` to `X ×_V Spec (A / Iᵐ)`, `m ≤ n`. -/
def _root_.Stacks.AlgebraicGeometry.Space.fibreFunctionsMap (m n : ℕ) (h : m ≤ n) :
    Stacks.AlgebraicGeometry.Space.fibreFunctions V I f n →ₗ[Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)] Stacks.AlgebraicGeometry.Space.fibreFunctions V I f m :=
  Stacks.AlgebraicGeometry.Space.restrictFunctionsOver V (Stacks.AlgebraicGeometry.Space.fibreTransition V I f h) _ _
    (by rw [← Category.assoc, Stacks.AlgebraicGeometry.Space.fibreTransition_comp])

/-- Restriction of functions from `X` to `X ×_V Spec (A / Iⁿ)`. -/
def _root_.Stacks.AlgebraicGeometry.Space.fibreRestriction (n : ℕ) :
    Stacks.AlgebraicGeometry.Space.globalFunctionsOver V f →ₗ[Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)] Stacks.AlgebraicGeometry.Space.fibreFunctions V I f n :=
  Stacks.AlgebraicGeometry.Space.restrictFunctionsOver V (Stacks.AlgebraicGeometry.Space.fibreInclusion V I f n) f _ rfl

end Fibres

section ZeroCohomology

variable {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {A : Type u} [CommRing A]
  (φ : A →+* ↥(GlobalSectionRing ((Stacks.SheafOfModules.Tensor.ringSheaf
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O))))

/-- The identification `R⁰Γ = Γ` of the right derived functors of the global sections in degree
zero, `Γ` being left exact. -/
def _root_.Stacks.AlgebraicGeometry.Space.rightDerivedZeroIsoGlobalSections (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :=
  haveI := preservesFiniteLimits_globalSectionsFunctor_ringUniverse
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)
  Functor.rightDerivedZeroIsoSelf (globalSectionsFunctor.{u + 1, u, u, u}
    (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O))

/-- `H⁰(X, M) ⟶ Γ(X, M)`, the identification of degree-zero cohomology with global sections. -/
def _root_.Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    Stacks.AlgebraicGeometry.Space.cohomologyRes φ 0 M → M.sections :=
  fun y => ((Stacks.AlgebraicGeometry.Space.rightDerivedZeroIsoGlobalSections X).hom.app M).hom y

/-- `Γ(X, M) ⟶ H⁰(X, M)`, the inverse identification. -/
def _root_.Stacks.AlgebraicGeometry.Space.cohomologyZeroOfSections (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    M.sections → Stacks.AlgebraicGeometry.Space.cohomologyRes φ 0 M :=
  fun s => ((Stacks.AlgebraicGeometry.Space.rightDerivedZeroIsoGlobalSections X).inv.app M).hom s

/-- `sectionsOfCohomologyZero` is a left inverse of `cohomologyZeroOfSections`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero_cohomologyZeroOfSections (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj
    X.property)
    (s : M.sections) : Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero φ M (Stacks.AlgebraicGeometry.Space.cohomologyZeroOfSections φ M s) = s :=
  congrArg (fun h => h.hom s) (Iso.inv_hom_id_app (Stacks.AlgebraicGeometry.Space.rightDerivedZeroIsoGlobalSections X) M)

/-- `cohomologyZeroOfSections` is a left inverse of `sectionsOfCohomologyZero`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.cohomologyZeroOfSections_sectionsOfCohomologyZero (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj
    X.property)
    (y : Stacks.AlgebraicGeometry.Space.cohomologyRes φ 0 M) : Stacks.AlgebraicGeometry.Space.cohomologyZeroOfSections φ M (Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero φ M y) = y :=
  congrArg (fun h => h.hom y) (Iso.hom_inv_id_app (Stacks.AlgebraicGeometry.Space.rightDerivedZeroIsoGlobalSections X) M)

/-- The map `H⁰(X, M) ⟶ Γ(X, M)` is bijective. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.bijective_sectionsOfCohomologyZero (M : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) :
    Function.Bijective (Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero φ M) :=
  Function.bijective_iff_has_inverse.2 ⟨Stacks.AlgebraicGeometry.Space.cohomologyZeroOfSections φ M,
    Stacks.AlgebraicGeometry.Space.cohomologyZeroOfSections_sectionsOfCohomologyZero φ M,
    Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero_cohomologyZeroOfSections φ M⟩

/-- The identification `H⁰(X, M) ⟶ Γ(X, M)` is natural in the module `M`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero_naturality {M N : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property}
    (g : M ⟶ N)
    (y : Stacks.AlgebraicGeometry.Space.cohomologyRes φ 0 M) :
    Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero φ N (Stacks.AlgebraicGeometry.Space.cohomologyResMap φ 0 g y) =
      SheafOfModules.sectionsMap g (Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero φ M y) :=
  congrArg (fun h => h.hom y) ((Stacks.AlgebraicGeometry.Space.rightDerivedZeroIsoGlobalSections X).hom.naturality g)

/-- The global sections of the structure module are the ring of global functions, as modules over
that ring. -/
def _root_.Stacks.AlgebraicGeometry.Space.unitSectionsLinearEquiv (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    ↥(GlobalSectionRing (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)) ≃ₗ[↥(GlobalSectionRing
        (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O))]
      (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)).sections where
  toFun m := ⟨m.val, m.property⟩
  invFun s := ⟨s.val, s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `H⁰(X, 𝒪_X)` is `Γ(X, 𝒪_X)`, linearly over `A`. -/
def _root_.Stacks.AlgebraicGeometry.Space.globalFunctionsEquivCohomologyZero :
    (ModuleCat.restrictScalars φ).obj (ModuleCat.of _ ↥(GlobalSectionRing
      (Stacks.SheafOfModules.Tensor.ringSheaf
          (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O))) ≃ₗ[A]
      Stacks.AlgebraicGeometry.Space.cohomologyRes φ 0 (SheafOfModules.unit _) :=
  ((ModuleCat.restrictScalars φ).mapIso ((Stacks.AlgebraicGeometry.Space.unitSectionsLinearEquiv X).toModuleIso ≪≫
    ((Stacks.AlgebraicGeometry.Space.rightDerivedZeroIsoGlobalSections X).app (SheafOfModules.unit _)).symm)).toLinearEquiv

/-- `globalFunctionsEquivCohomologyZero` sends a global function to the degree-zero cohomology
class of the corresponding section of the structure module. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.globalFunctionsEquivCohomologyZero_apply
    (m : (ModuleCat.restrictScalars φ).obj (ModuleCat.of _ ↥(GlobalSectionRing
      (Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)))) :
    Stacks.AlgebraicGeometry.Space.globalFunctionsEquivCohomologyZero φ m =
      Stacks.AlgebraicGeometry.Space.cohomologyZeroOfSections φ (SheafOfModules.unit _) ⟨m.val, m.property⟩ :=
  rfl

end ZeroCohomology

section Bijections

/-- An isomorphism of sheaves of modules induces a bijection on global sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sectionsMap_bijective_of_iso {C : Type*} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R} (e : M ≅ N) :
    Function.Bijective (SheafOfModules.sectionsMap e.hom) :=
  Function.bijective_iff_has_inverse.2 ⟨SheafOfModules.sectionsMap e.inv,
    fun x => (congrArg (fun h => SheafOfModules.sectionsMap h x) e.hom_inv_id).trans
      (SheafOfModules.sectionsMap_id x),
    fun x => (congrArg (fun h => SheafOfModules.sectionsMap h x) e.inv_hom_id).trans
      (SheafOfModules.sectionsMap_id x)⟩

/-- For a module `Q` on `Y` isomorphic to `k_* 𝒪_W`, the map from global sections of `Q` to global
sections of the structure module of `W` is bijective. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.pushforwardSectionsTopos_bijective {W Y : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (k : W ⟶ Y)
    {Q : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS Y.obj Y.property}
    (c : Q ≅ (Stacks.AlgebraicGeometry.Space.modulePushforward B S hS k).obj (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS W))) :
    Function.Bijective (Stacks.AlgebraicGeometry.Space.pushforwardSectionsTopos k c) :=
  (Equiv.bijective _).comp (Stacks.AlgebraicGeometry.Space.sectionsMap_bijective_of_iso
    (c ≪≫ ((Stacks.AlgebraicGeometry.Space.modulePushforwardIso B S hS k).app (Stacks.AlgebraicGeometry.Space.toposUnit B S hS W)).symm))

/-- Global sections of the structure module at the topos spelling, as global functions. -/
def _root_.Stacks.AlgebraicGeometry.Space.toposSectionsToGlobalFunctions (W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (z : (Stacks.AlgebraicGeometry.Space.toposUnit B S hS W).sections) :
    ↥(GlobalSectionRing (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS W.obj W.property).O)) :=
  ⟨z.val, z.property⟩

/-- Restriction of functions at the site spelling, on global sections at the topos spelling, is
restriction at the topos spelling. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.globalSectionsRingHomSite_toposSectionsToGlobalFunctions {W W' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
    (j : W ⟶ W') (z : (Stacks.AlgebraicGeometry.Space.toposUnit B S hS W').sections) :
    (Stacks.AlgebraicGeometry.Space.globalSectionsRingHomSite B S hS j (Stacks.AlgebraicGeometry.Space.toposSectionsToGlobalFunctions W' z)).val =
      (globalSectionsRingHom (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposModulesHom B S hS j) ⟨z.val, z.property⟩).val :=
  rfl

/-- `toposSectionsToGlobalFunctions` is bijective. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toposSectionsToGlobalFunctions_bijective (W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) :
    Function.Bijective (Stacks.AlgebraicGeometry.Space.toposSectionsToGlobalFunctions W) :=
  Function.bijective_iff_has_inverse.2 ⟨fun w => ⟨w.val, w.property⟩, fun _ => rfl, fun _ => rfl⟩

end Bijections

section Main

variable (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V)]
  (I : Ideal Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)) {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
  (f : X ⟶ Stacks.AlgebraicGeometry.schemeSpace V)

/-- `H⁰(X, 𝒪_X / Iⁿ 𝒪_X) ⟶ Γ(X ×_V Spec (A / Iⁿ), 𝒪)`, the composite of `H⁰ = Γ`, of
`𝒪_X / Iⁿ 𝒪_X ≅ i_*𝒪` and of Stacks 0732. -/
def _root_.Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero (n : ℕ) :
    Stacks.AlgebraicGeometry.Space.sectionsTower (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I n →
      Stacks.AlgebraicGeometry.Space.fibreFunctions V I f n :=
  Stacks.AlgebraicGeometry.Space.toposSectionsToGlobalFunctions (Stacks.AlgebraicGeometry.Space.fibreSpace V I f n) ∘
    Stacks.AlgebraicGeometry.Space.pushforwardSectionsTopos (Stacks.AlgebraicGeometry.Space.fibreInclusion V I f n)
      (Stacks.AlgebraicGeometry.Space.idealQuotientIsoPushforwardFibreThickening V I f n) ∘
    Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f)
      (Stacks.AlgebraicGeometry.Space.idealQuotient (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) (I ^ n))

/-- The map `H⁰(X, 𝒪_X / Iⁿ 𝒪_X) ⟶ Γ(X ×_V Spec (A / Iⁿ), 𝒪)` is bijective. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero_bijective (n : ℕ) :
    Function.Bijective (Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero V I f n) :=
  (Stacks.AlgebraicGeometry.Space.toposSectionsToGlobalFunctions_bijective _).comp ((Stacks.AlgebraicGeometry.Space.pushforwardSectionsTopos_bijective _ _).comp
    (Stacks.AlgebraicGeometry.Space.bijective_sectionsOfCohomologyZero _ _))

/-- The underlying section of `fibreSectionsOfCohomologyZero` applied to a class. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero_val (n : ℕ)
    (y : Stacks.AlgebraicGeometry.Space.sectionsTower (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I n) :
    (Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero V I f n y).val =
      (Stacks.AlgebraicGeometry.Space.pushforwardSectionsTopos (Stacks.AlgebraicGeometry.Space.fibreInclusion V I f n)
        (Stacks.AlgebraicGeometry.Space.idealQuotientIsoPushforwardFibreThickening V I f n) (Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero
          (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f)
          (Stacks.AlgebraicGeometry.Space.idealQuotient (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) (I ^ n)) y)).val :=
  rfl

/-- `fibreSectionsOfCohomologyZero` is the composite of its three constituent maps. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero_apply (n : ℕ)
    (y : Stacks.AlgebraicGeometry.Space.sectionsTower (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I n) :
    Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero V I f n y =
      Stacks.AlgebraicGeometry.Space.toposSectionsToGlobalFunctions (Stacks.AlgebraicGeometry.Space.fibreSpace V I f n) (Stacks.AlgebraicGeometry.Space.pushforwardSectionsTopos
        (Stacks.AlgebraicGeometry.Space.fibreInclusion V I f n) (Stacks.AlgebraicGeometry.Space.idealQuotientIsoPushforwardFibreThickening V I f n)
          (Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f)
            (Stacks.AlgebraicGeometry.Space.idealQuotient (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) (I ^ n)) y)) :=
  rfl

/-- `fibreFunctionsMap` is the pullback of functions along `fibreTransition`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.fibreFunctionsMap_apply (m n : ℕ) (h : m ≤ n) (x : Stacks.AlgebraicGeometry.Space.fibreFunctions V I f n) :
    Stacks.AlgebraicGeometry.Space.fibreFunctionsMap V I f m n h x =
      Stacks.AlgebraicGeometry.Space.globalSectionsRingHomSite B S hS (Stacks.AlgebraicGeometry.Space.fibreTransition V I f h) x :=
  rfl

/-- The image of a global function `m` of `X` in `H⁰(X, 𝒪_X / Iⁿ 𝒪_X)` corresponds to the
restriction of `m` to the fibre `X ×_V Spec (A / Iⁿ)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero_proj (n : ℕ) (m : Stacks.AlgebraicGeometry.Space.globalFunctionsOver V f) :
    Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero V I f n (Stacks.AlgebraicGeometry.Space.sectionsTowerProj (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f)
      (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I n
      (Stacks.AlgebraicGeometry.Space.globalFunctionsEquivCohomologyZero (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) m)) =
      Stacks.AlgebraicGeometry.Space.fibreRestriction V I f n m := by
  refine Subtype.ext ?_
  have h1 : Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f)
      (Stacks.AlgebraicGeometry.Space.idealQuotient (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) (I ^ n))
      (Stacks.AlgebraicGeometry.Space.sectionsTowerProj (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I n
        (Stacks.AlgebraicGeometry.Space.globalFunctionsEquivCohomologyZero (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) m)) =
      SheafOfModules.sectionsMap
        (Stacks.AlgebraicGeometry.Space.idealQuotientπ (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) (I ^ n))
        ⟨m.val, m.property⟩ := by
    rw [Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero_naturality, Stacks.AlgebraicGeometry.Space.globalFunctionsEquivCohomologyZero_apply]
    exact congrArg (SheafOfModules.sectionsMap _)
      (Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero_cohomologyZeroOfSections _ _ _)
  change (Stacks.AlgebraicGeometry.Space.pushforwardSectionsTopos (Stacks.AlgebraicGeometry.Space.fibreInclusion V I f n)
      (Stacks.AlgebraicGeometry.Space.idealQuotientIsoPushforwardFibreThickening V I f n) (Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero
        (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f)
        (Stacks.AlgebraicGeometry.Space.idealQuotient (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) (I ^ n))
        (Stacks.AlgebraicGeometry.Space.sectionsTowerProj (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I n
          (Stacks.AlgebraicGeometry.Space.globalFunctionsEquivCohomologyZero (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) m)))).val = _
  rw [h1]
  exact Stacks.AlgebraicGeometry.Space.pushforwardSectionsTopos_map_eq (Stacks.AlgebraicGeometry.Space.fibreThickening V I f n)
    (Stacks.AlgebraicGeometry.Space.idealQuotientπ (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) (I ^ n))
    (Stacks.AlgebraicGeometry.Space.idealQuotientIsoPushforwardFibreThickening V I f n)
    (Stacks.AlgebraicGeometry.Space.idealQuotientπ_comp_idealQuotientIsoPushforwardFibreThickening_hom V I f n) ⟨m.val, m.property⟩

/-- `fibreSectionsOfCohomologyZero` intertwines the transition maps of the tower
`H⁰(X, 𝒪_X / Iⁿ 𝒪_X)` with the restrictions between fibres. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero_transition (m n : ℕ) (h : m ≤ n)
    (y : Stacks.AlgebraicGeometry.Space.sectionsTower (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I n) :
    Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero V I f m
        (Stacks.AlgebraicGeometry.Space.sectionsTowerMap (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I m n h y) =
      Stacks.AlgebraicGeometry.Space.fibreFunctionsMap V I f m n h (Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero V I f n y) := by
  refine Subtype.ext ?_
  rw [Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero_val, Stacks.AlgebraicGeometry.Space.fibreFunctionsMap_apply,
    Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero_apply,
    Stacks.AlgebraicGeometry.Space.globalSectionsRingHomSite_toposSectionsToGlobalFunctions]
  rw [Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero_naturality]
  have key := Stacks.AlgebraicGeometry.Space.pushforwardSectionsTopos_transition (Stacks.AlgebraicGeometry.Space.fibreThickening V I f m)
    (Stacks.AlgebraicGeometry.Space.fibreThickening V I f n)
    (Stacks.AlgebraicGeometry.Space.fibreTransition V I f h) (Stacks.AlgebraicGeometry.Space.fibreTransition_comp V I f h)
    (Stacks.AlgebraicGeometry.Space.idealQuotientπ (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) (I ^ n))
    (Stacks.AlgebraicGeometry.Space.idealQuotientπ (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) (I ^ m))
    (Stacks.AlgebraicGeometry.Space.idealQuotientMap (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X)
      (Ideal.pow_le_pow_right h : I ^ n ≤ I ^ m))
    (Stacks.AlgebraicGeometry.Space.idealQuotientπ_idealQuotientMap _ _ _)
    (Stacks.AlgebraicGeometry.Space.idealQuotientIsoPushforwardFibreThickening V I f n)
    (Stacks.AlgebraicGeometry.Space.idealQuotientIsoPushforwardFibreThickening V I f m)
    (Stacks.AlgebraicGeometry.Space.idealQuotientπ_comp_idealQuotientIsoPushforwardFibreThickening_hom V I f n)
    (Stacks.AlgebraicGeometry.Space.idealQuotientπ_comp_idealQuotientIsoPushforwardFibreThickening_hom V I f m)
    (Stacks.AlgebraicGeometry.Space.sectionsOfCohomologyZero (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f)
      (Stacks.AlgebraicGeometry.Space.idealQuotient (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) (I ^ n)) y)
  exact key

end Main

section Theorem

variable (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V)]
  [_root_.AlgebraicGeometry.IsLocallyNoetherian ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V)]
  (I : Ideal Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)) {X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}
  (f : X ⟶ Stacks.AlgebraicGeometry.schemeSpace V) (hf : Stacks.AlgebraicGeometry.Space.IsProper B S hS f.hom)

include hf

/-- The `Fact` form of the étale-local Noetherian property of a proper space over an affine base. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.fact_hasEtaleLocalProperty_isLocallyNoetherian :
    Fact (Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B S hS X.obj
      (fun T : Scheme.{u} => _root_.AlgebraicGeometry.IsLocallyNoetherian T)) :=
  have := ‹IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V)›
  ⟨Stacks.AlgebraicGeometry.Space.hasEtaleLocalProperty_isLocallyNoetherian_of_isProper_of_isAffine V f hf⟩

/-- The tower of `H⁰(X, 𝒪_X / Iⁿ 𝒪_X)` attached to `x ∈ Γ(X, 𝒪_X)^∧_I` by the theorem on formal
functions for the structure sheaf. -/
def _root_.Stacks.AlgebraicGeometry.Space.formalSectionsTowerOf (x : AdicCompletion I (Stacks.AlgebraicGeometry.Space.globalFunctionsOver V f)) :
    Stacks.IntertwinedFiltration.towerLimit
      (fun n : ℕ => (Stacks.AlgebraicGeometry.Space.sectionsTower (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I n :
        Type (u + 1)))
      (Stacks.AlgebraicGeometry.Space.sectionsTowerMap (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I) :=
  haveI : Fact (Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B S hS X.obj
      (fun T : Scheme.{u} => _root_.AlgebraicGeometry.IsLocallyNoetherian T)) :=
    ⟨Stacks.AlgebraicGeometry.Space.hasEtaleLocalProperty_isLocallyNoetherian_of_isProper_of_isAffine V f hf⟩
  Stacks.AlgebraicGeometry.Space.adicCompletionSectionsEquiv V f hf (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I
    (AdicCompletion.congr I (Stacks.AlgebraicGeometry.Space.globalFunctionsEquivCohomologyZero (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f)) x)

/-- `formalSectionsTowerOf` is injective. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.formalSectionsTowerOf_injective : Function.Injective (Stacks.AlgebraicGeometry.Space.formalSectionsTowerOf V I f hf) := by
  have := Stacks.AlgebraicGeometry.Space.fact_hasEtaleLocalProperty_isLocallyNoetherian V f hf
  exact (Stacks.AlgebraicGeometry.Space.adicCompletionSectionsEquiv V f hf (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I).injective.comp
    (AdicCompletion.congr I (Stacks.AlgebraicGeometry.Space.globalFunctionsEquivCohomologyZero (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f))).injective

/-- `formalSectionsTowerOf` is surjective. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.formalSectionsTowerOf_surjective :
    Function.Surjective (Stacks.AlgebraicGeometry.Space.formalSectionsTowerOf V I f hf) := by
  have := Stacks.AlgebraicGeometry.Space.fact_hasEtaleLocalProperty_isLocallyNoetherian V f hf
  exact (Stacks.AlgebraicGeometry.Space.adicCompletionSectionsEquiv V f hf (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I).surjective.comp
    (AdicCompletion.congr I (Stacks.AlgebraicGeometry.Space.globalFunctionsEquivCohomologyZero (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f))).surjective

/-- If the level-`n` component of `x` is represented by a global function `m`, then the level-`n`
term of `formalSectionsTowerOf x` is the image of `m` in `H⁰(X, 𝒪_X / Iⁿ 𝒪_X)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.formalSectionsTowerOf_apply (x : AdicCompletion I (Stacks.AlgebraicGeometry.Space.globalFunctionsOver V f)) (n : ℕ)
    (m : Stacks.AlgebraicGeometry.Space.globalFunctionsOver V f) (hm : x.val n = Submodule.Quotient.mk m) :
    (Stacks.AlgebraicGeometry.Space.formalSectionsTowerOf V I f hf x).val n =
      Stacks.AlgebraicGeometry.Space.sectionsTowerProj (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I n
        (Stacks.AlgebraicGeometry.Space.globalFunctionsEquivCohomologyZero (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) m) := by
  have := Stacks.AlgebraicGeometry.Space.fact_hasEtaleLocalProperty_isLocallyNoetherian V f hf
  exact Stacks.IntertwinedFiltration.adicCompletionEquivTowerLimitOfEventualRange_congr_apply
    _ _ _ I _ _ _ _ _ (Stacks.AlgebraicGeometry.Space.globalFunctionsEquivCohomologyZero (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f)) x n m hm

/-- **The comparison map of the theorem on formal functions on the fibres**,
`Γ(X, 𝒪_X)^∧_I ⟶ limₙ Γ(X ×_V Spec (A / Iⁿ), 𝒪)`, as a function. -/
def _root_.Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf (x : AdicCompletion I (Stacks.AlgebraicGeometry.Space.globalFunctionsOver V f)) :
    Stacks.IntertwinedFiltration.towerLimit (fun n : ℕ => (Stacks.AlgebraicGeometry.Space.fibreFunctions V I f n : Type (u + 1)))
      (Stacks.AlgebraicGeometry.Space.fibreFunctionsMap V I f) :=
  ⟨fun n => Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero V I f n ((Stacks.AlgebraicGeometry.Space.formalSectionsTowerOf V I f hf x).val n),
    fun m n h => by
      change Stacks.AlgebraicGeometry.Space.fibreFunctionsMap V I f m n h (Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero V I f n _) = _
      rw [← Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero_transition,
        Stacks.IntertwinedFiltration.towerLimit_compat]⟩

/-- If the level-`n` component of `x` is represented by a global function `m`, then the level-`n`
term of `fibreFunctionsTowerOf x` is the restriction of `m` to the fibre `X ×_V Spec (A / Iⁿ)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf_apply (x : AdicCompletion I (Stacks.AlgebraicGeometry.Space.globalFunctionsOver V f)) (n : ℕ)
    (m : Stacks.AlgebraicGeometry.Space.globalFunctionsOver V f) (hm : x.val n = Submodule.Quotient.mk m) :
    (Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf V I f hf x).val n = Stacks.AlgebraicGeometry.Space.fibreRestriction V I f n m := by
  change Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero V I f n ((Stacks.AlgebraicGeometry.Space.formalSectionsTowerOf V I f hf x).val n) = _
  rw [Stacks.AlgebraicGeometry.Space.formalSectionsTowerOf_apply V I f hf x n m hm, Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero_proj]

/-- **The comparison map of the theorem on formal functions on the fibres**, as a map of
`A`-modules. -/
def _root_.Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerMap :
    AdicCompletion I (Stacks.AlgebraicGeometry.Space.globalFunctionsOver V f) →ₗ[Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)]
      Stacks.IntertwinedFiltration.towerLimit (fun n : ℕ => (Stacks.AlgebraicGeometry.Space.fibreFunctions V I f n : Type (u + 1)))
        (Stacks.AlgebraicGeometry.Space.fibreFunctionsMap V I f) where
  toFun := Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf V I f hf
  map_add' x y := by
    refine Stacks.IntertwinedFiltration.towerLimit_ext fun n => ?_
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
    have hab : (x + y).val n = Submodule.Quotient.mk (a + b) := by
      rw [AdicCompletion.val_add_apply, ← ha, ← hb]
      rfl
    change (Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf V I f hf (x + y)).val n =
      (Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf V I f hf x).val n + (Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf V I f hf y).val n
    rw [Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf_apply V I f hf _ n _ hab,
      Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf_apply V I f hf _ n _ ha.symm,
      Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf_apply V I f hf _ n _ hb.symm, map_add]
  map_smul' r x := by
    refine Stacks.IntertwinedFiltration.towerLimit_ext fun n => ?_
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    have hra : (r • x).val n = Submodule.Quotient.mk (r • a) := by
      rw [AdicCompletion.val_smul_apply, ← ha]
      rfl
    change (Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf V I f hf (r • x)).val n =
      r • (Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf V I f hf x).val n
    rw [Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf_apply V I f hf _ n _ hra,
      Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf_apply V I f hf _ n _ ha.symm,
      map_smul]

/-- `fibreFunctionsTowerMap` is injective. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerMap_injective :
    Function.Injective (Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerMap V I f hf) := by
  intro x y hxy
  refine Stacks.AlgebraicGeometry.Space.formalSectionsTowerOf_injective V I f hf
    (Stacks.IntertwinedFiltration.towerLimit_ext fun n => ?_)
  exact (Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero_bijective V I f n).1
    (congrArg (fun z : Stacks.IntertwinedFiltration.towerLimit _ (Stacks.AlgebraicGeometry.Space.fibreFunctionsMap V I f) =>
      z.val n) hxy)

/-- `fibreFunctionsTowerMap` is surjective. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerMap_surjective :
    Function.Surjective (Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerMap V I f hf) := by
  intro w
  choose z hz using fun n => (Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero_bijective V I f n).2 (w.val n)
  have hzc : ∀ (m n : ℕ) (h : m ≤ n),
      Stacks.AlgebraicGeometry.Space.sectionsTowerMap (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f) (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) I m n h (z n) =
        z m := fun m n h =>
    (Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero_bijective V I f m).1 (by
      rw [Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero_transition, hz, hz]
      exact Stacks.IntertwinedFiltration.towerLimit_compat w m n h)
  obtain ⟨x, hx⟩ := Stacks.AlgebraicGeometry.Space.formalSectionsTowerOf_surjective V I f hf ⟨z, hzc⟩
  refine ⟨x, Stacks.IntertwinedFiltration.towerLimit_ext fun n => ?_⟩
  change Stacks.AlgebraicGeometry.Space.fibreSectionsOfCohomologyZero V I f n ((Stacks.AlgebraicGeometry.Space.formalSectionsTowerOf V I f hf x).val n) = _
  rw [hx]
  exact hz n

/-- **The theorem on formal functions in degree zero, on the fibres** (Stacks 08AZ for `p = 0` and
`F = 𝒪_X`): for an affine locally Noetherian object `V` of the site with `A = Γ(V, 𝒪_V)`, an ideal
`I ⊆ A` and a proper morphism of algebraic spaces `f : X ⟶ V`, the restriction maps
`Γ(X, 𝒪_X) ⟶ Γ(X ×_V Spec (A / Iⁿ), 𝒪)` induce an isomorphism of `A`-modules
`Γ(X, 𝒪_X)^∧_I ≅ limₙ Γ(X ×_V Spec (A / Iⁿ), 𝒪)`. -/
def _root_.Stacks.AlgebraicGeometry.Space.adicCompletionFibreFunctionsEquiv :
    AdicCompletion I (Stacks.AlgebraicGeometry.Space.globalFunctionsOver V f) ≃ₗ[Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤)]
      Stacks.IntertwinedFiltration.towerLimit (fun n : ℕ => (Stacks.AlgebraicGeometry.Space.fibreFunctions V I f n : Type (u + 1)))
        (Stacks.AlgebraicGeometry.Space.fibreFunctionsMap V I f) :=
  LinearEquiv.ofBijective (Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerMap V I f hf)
    ⟨Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerMap_injective V I f hf, Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerMap_surjective V I f hf⟩

/-- **The isomorphism is defined by the restriction maps**: the image in the completion of a global
function `x` of `X` goes to the family of its restrictions to the fibres. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.adicCompletionFibreFunctionsEquiv_of (x : Stacks.AlgebraicGeometry.Space.globalFunctionsOver V f) (n : ℕ) :
    Stacks.IntertwinedFiltration.towerLimit.proj n
        (Stacks.AlgebraicGeometry.Space.adicCompletionFibreFunctionsEquiv V I f hf (AdicCompletion.of I _ x)) =
      Stacks.AlgebraicGeometry.Space.fibreRestriction V I f n x :=
  Stacks.AlgebraicGeometry.Space.fibreFunctionsTowerOf_apply V I f hf _ n x rfl

/-- **Global functions of a proper algebraic space over an affine Noetherian object are finite**
(Stacks 08AS in degree zero): `Γ(X, 𝒪_X)` is a finite `Γ(V, 𝒪_V)`-module. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.moduleFinite_globalFunctionsOver_of_isProper :
    Module.Finite Γ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V, ⊤) (Stacks.AlgebraicGeometry.Space.globalFunctionsOver V f) := by
  have := Stacks.AlgebraicGeometry.Space.fact_hasEtaleLocalProperty_isLocallyNoetherian V f hf
  have := Stacks.AlgebraicGeometry.Space.moduleFinite_cohomology_of_isProper_of_isAffine B V f hf (Stacks.AlgebraicGeometry.Space.structureSheafModule B S hS X) 0
  exact Module.Finite.equiv (Stacks.AlgebraicGeometry.Space.globalFunctionsEquivCohomologyZero (Stacks.AlgebraicGeometry.Space.pullbackRingHom B V f)).symm

end Theorem

end AlgebraicGeometry.Space
