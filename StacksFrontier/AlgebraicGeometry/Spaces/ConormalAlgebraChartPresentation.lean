module

public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceIdeals
public import StacksFrontier.AlgebraicGeometry.Spaces.ConormalAlgebraQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleSourceModuleFMapCompDischarge
public import StacksFrontier.AlgebraicGeometry.Spaces.MeromorphicFunctionsPushforward
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackChartSectionMul
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleBaseChange
public import StacksFrontier.RingTheory.Sequence.QuasiRegular.GradedBasis

/-!
# The conormal algebra of a closed immersion over an affine étale chart

Let `k : Z ⟶ X` be a closed immersion of algebraic spaces over a scheme `S` contained in a big
fppf site `B`, with kernel ideal sheaf `𝓘 ⊆ 𝒪_X` and conormal algebra `𝒞_{Z/X,*} = k^*(⨁ 𝓘ⁿ)`
of Stacks 09RN.  Let `V` be an étale scheme chart of `X` whose scheme is affine, with ring of
functions `A = 𝒪_X(V)`, and let `Z_V = Z ×_X V` be the base-changed chart of `Z`, with ring of
functions `𝒪_Z(Z_V)`.  This file computes the conormal algebra over `Z_V`:

`𝒞_{Z/X,n}(Z_V) = Iⁿ/Iⁿ⁺¹`, for `I = 𝓘(V) = Ker(A ⟶ 𝒪_Z(Z_V))`,

through the class map `Iⁿ ⟶ 𝒞_{Z/X,n}(Z_V)`, the chart section of Stacks 03D7 of the inverse
image.  The class map is surjective, its kernel is `Iⁿ⁺¹`, it is semilinear over the surjection
`A ⟶ 𝒪_Z(Z_V)` and it is multiplicative; in the language of
`Stacks.RingTheory.QuasiRegular.GradedPresentation` it is a graded presentation of the degree-`n`
piece, which is the form in which the commutative algebra of quasi-regular sequences
(Stacks 061M, 063G) applies to it.

## Main definitions

* `AlgebraicGeometry.Space.conormalChartClass`: the class map `Iⁿ ⟶ 𝒞_{Z/X,n}(Z_V)`.
* `AlgebraicGeometry.Space.conormalChartPresentation`: the class map as a graded presentation.

## Main results

* `AlgebraicGeometry.Space.ker_chartDiagramRestrict_baseChangeChartDiagram`: the kernel of
  `A ⟶ 𝒪_Z(Z_V)` is `𝓘(V)`, for the diagram `AlgebraicGeometry.Space.baseChangeChartDiagram` of
  a chart and its base change.
* `AlgebraicGeometry.Space.sectionIdeal_kernelIdealSheafZPow_eq_pow`: over an affine chart the
  sections of `𝓘ⁿ` are `𝓘(V)ⁿ`.
* `AlgebraicGeometry.Space.surjective_conormalChartClass` and
  `AlgebraicGeometry.Space.conormalChartClass_eq_zero_iff`: the class map is surjective with
  kernel `Iⁿ⁺¹`.
* `AlgebraicGeometry.Space.modulePullbackChartSection_kernel_mul`: the class maps are
  multiplicative.

## Implementation notes

The computation is the base change comparison of Stacks 083K,
`AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite`: the
sections of `k^*(𝓘ⁿ)` over `Z_V` are `𝒪_Z(Z_V) ⊗_A 𝓘ⁿ(V)`, and as `𝒪_Z(Z_V) = A/I` that is
`𝓘ⁿ(V)/I·𝓘ⁿ(V) = Iⁿ/Iⁿ⁺¹`, by `TensorProduct.quotTensorEquivQuotSMul`.

## References

* [Stacks Project, Tag 09RN](https://stacks.math.columbia.edu/tag/09RN)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 083K](https://stacks.math.columbia.edu/tag/083K)
-/

@[expose] public section

open CategoryTheory Opposite
open scoped TensorProduct

universe u

/-- **Over a surjective algebra map with kernel `J`, a pure tensor `1 ⊗ m` vanishes exactly when
`m ∈ J • ⊤`.**  The base change along `R ⟶ R/J` is the quotient by `J • ⊤`. -/
theorem _root_.Stacks.TensorProduct.one_tmul_eq_zero_iff_of_surjective {R A M : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    (hψ : Function.Surjective (algebraMap R A)) (m : M) :
    (1 : A) ⊗ₜ[R] m = 0 ↔ m ∈ RingHom.ker (algebraMap R A) • (⊤ : Submodule R M) := by
  let e : A ≃ₐ[R] R ⧸ RingHom.ker (algebraMap R A) :=
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R A) hψ).symm
  let φ : A ⊗[R] M ≃ₗ[R] M ⧸ (RingHom.ker (algebraMap R A) • (⊤ : Submodule R M)) :=
    (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl R M)).trans
      (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker (algebraMap R A)))
  have hφ : φ ((1 : A) ⊗ₜ[R] m) = Submodule.Quotient.mk m := by
    simp only [φ, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      AlgEquiv.toLinearEquiv_apply, map_one]
    have h := TensorProduct.quotTensorEquivQuotSMul_mk_tmul (M := M)
      (RingHom.ker (algebraMap R A)) 1 m
    rwa [one_smul, map_one] at h
  rw [← Submodule.Quotient.mk_eq_zero, ← hφ, LinearEquiv.map_eq_zero_iff]

/-- **Over a surjective algebra map every element of a base change is a pure tensor `1 ⊗ m`.** -/
theorem _root_.Stacks.TensorProduct.exists_one_tmul_eq_of_surjective {R A M : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    (hψ : Function.Surjective (algebraMap R A)) (z : A ⊗[R] M) :
    ∃ m : M, (1 : A) ⊗ₜ[R] m = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a m =>
    obtain ⟨r, rfl⟩ := hψ a
    refine ⟨r • m, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]
  | add x y hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨m', rfl⟩ := hy
    exact ⟨m + m', TensorProduct.tmul_add _ _ _⟩

/-- If a module `M` embeds in `R` with image `Jⁿ`, then `J • ⊤` consists of the elements of `M`
mapping into `Jⁿ⁺¹`. -/
private theorem _root_.Stacks.mem_smul_top_iff_of_injective_range_eq_pow {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (J : Ideal R) (n : ℕ) (φ : M →ₗ[R] R)
    (hφ : Function.Injective φ) (hrange : LinearMap.range φ = J ^ n) (m : M) :
    m ∈ J • (⊤ : Submodule R M) ↔ φ m ∈ J ^ (n + 1) := by
  have hmap : Submodule.map φ (J • (⊤ : Submodule R M)) = J ^ (n + 1) := by
    rw [Submodule.map_smul'', Submodule.map_top, hrange, pow_succ', Ideal.smul_eq_mul]
  rw [← hmap, ← Submodule.mem_comap, Submodule.comap_map_eq_of_injective hφ]

/-- In the `J`-module `Jⁿ`, the submodule `J • ⊤` consists of the elements of `Jⁿ⁺¹`. -/
theorem _root_.Stacks.Ideal.mem_smul_top_pow_iff {R : Type*} [CommRing R] (J : Ideal R) (n : ℕ)
    (x : ↥(J ^ n)) :
    x ∈ J • (⊤ : Submodule R ↥(J ^ n)) ↔ (x : R) ∈ J ^ (n + 1) :=
  Stacks.mem_smul_top_iff_of_injective_range_eq_pow J n (J ^ n).subtype (Submodule.injective_subtype _)
    (Submodule.range_subtype _) x

namespace Stacks.RingTheory.QuasiRegular.GradedPresentation

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] {N : Type*} [AddCommGroup N]
  [Module S N] {c' : ℕ}

/-- **Lifting a basis of the degree-one piece to generators modulo the square.**  If the
degree-one piece `J/J²` presented by `P` is free over `S = R/J` with a basis indexed by `Fin c`,
then `c` elements of `J` lifting the basis generate `J` modulo `J²`.

The class of `x ∈ J` is a combination of the basis with coefficients in `S`; lifting the
coefficients along the surjection `R ⟶ S` gives a combination of the lifts with the same class,
so `x` minus it lies in the kernel `J²` of the presentation. -/
theorem exists_mem_le_span_sup_sq (P : GradedPresentation R S c' 1 N) {c : ℕ}
    (b : Module.Basis (Fin c) S N) :
    ∃ f : Fin c → R, (∀ k, f k ∈ P.J) ∧ P.J ≤ Ideal.span (Set.range f) ⊔ P.J ^ 2 := by
  classical
  choose a ha using fun k : Fin c => P.surjective_g (b k)
  refine ⟨fun k => (a k : R), fun k => by simpa using (a k).property, fun x hx => ?_⟩
  have hx1 : x ∈ P.J ^ 1 := by rwa [pow_one]
  set t := P.g ⟨x, hx1⟩ with ht
  choose r hr using fun k : Fin c => P.surjective_ψ (b.repr t k)
  have hsum : P.g (∑ k, r k • a k) = t := by
    rw [map_sum]
    calc ∑ k, P.g (r k • a k) = ∑ k, b.repr t k • b k :=
          Finset.sum_congr rfl fun k _ => by rw [P.smul_g, ha k, hr k]
      _ = t := b.sum_repr t
  have hmem2 : x - ∑ k, r k * (a k : R) ∈ P.J ^ 2 := by
    have h0 : P.g (⟨x, hx1⟩ - ∑ k, r k • a k) = 0 := by rw [map_sub, hsum, sub_self]
    have h1 := (P.ker_g _).mp h0
    have hcoe : ((⟨x, hx1⟩ - ∑ k, r k • a k : ↥(P.J ^ 1)) : R) =
        x - ∑ k, r k * (a k : R) := by
      rw [Submodule.coe_sub, Submodule.coe_sum]
      simp [smul_eq_mul]
    rwa [hcoe] at h1
  refine Submodule.mem_sup.mpr ⟨∑ k, r k * (a k : R), ?_, x - ∑ k, r k * (a k : R), hmem2,
    by ring⟩
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)

end Stacks.RingTheory.QuasiRegular.GradedPresentation

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS}

/-! ### The base-changed chart -/

attribute [local instance] Stacks.AlgebraicGeometry.Space.isContinuous_smallBaseChange

/-- **The kernel of pullback of regular functions to the base-changed chart is the kernel ideal
sheaf.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.ker_chartDiagramRestrict_baseChangeChartDiagram (k : Z ⟶ X)
    (hk : yoneda.relativelyRepresentable k.hom) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    RingHom.ker (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS k (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk V)) =
      (Stacks.AlgebraicGeometry.Space.kernelIdealSheaf B S hS k).obj (op V) := by
  rw [Stacks.AlgebraicGeometry.Space.kernelIdealSheaf_obj, Stacks.AlgebraicGeometry.Space.ker_structureSharp_eq B S hS k hk V,
    Stacks.AlgebraicGeometry.Space.chartPullbackRingHom_chartBaseChangeArrow]
  rfl

/-- The base change of a chart along a closed immersion is a closed immersion of schemes. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isClosedImmersion_baseChangeChartDiagram_g (k : Z ⟶ X)
    (hk : Stacks.AlgebraicGeometry.Space.IsClosedImmersion B S hS k.hom) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    _root_.AlgebraicGeometry.IsClosedImmersion
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).g) :=
  hk.2 V.obj.hom (hk.1.fst V.obj.hom) (hk.1.snd V.obj.hom) (hk.1.isPullback V.obj.hom)

/-- **The base change of an affine chart along a closed immersion is affine, and pullback of
regular functions onto it is surjective.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isAffine_and_surjective_baseChangeChartDiagram (k : Z ⟶ X)
    (hk : Stacks.AlgebraicGeometry.Space.IsClosedImmersion B S hS k.hom) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (hV : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V)) :
    IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U) ∧
      Function.Surjective
        (Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS k (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V)) := by
  have : _root_.AlgebraicGeometry.IsClosedImmersion
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (hk.1.snd V.obj.hom)) :=
    Stacks.AlgebraicGeometry.Space.isClosedImmersion_baseChangeChartDiagram_g B S hS k hk V
  have : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V.obj.left) := hV
  exact _root_.AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (hk.1.snd V.obj.hom))

/-! ### The sections of the powers of the kernel ideal sheaf over an affine chart -/

/-- **Over an affine chart the sections of `𝓘ⁿ` are `𝓘(V)ⁿ`**, for the kernel ideal sheaf `𝓘` of
a closed immersion. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.sectionIdeal_kernelIdealSheafZPow_eq_pow (k : Z ⟶ X)
    (hk : Stacks.AlgebraicGeometry.Space.IsClosedImmersion B S hS k.hom) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (hV : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V)) (n : ℕ) :
    Stacks.Sites.sectionIdeal (O := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)
        (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPow B S hS k (n : ℤ)) (op V) =
      Stacks.Sites.sectionIdeal (O := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)
        (Stacks.AlgebraicGeometry.Space.kernelIdealSheaf B S hS k) (op V) ^ n := by
  have hpow : Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPow B S hS k (n : ℤ) =
      Stacks.AlgebraicGeometry.Space.idealPowSubmodule (Stacks.AlgebraicGeometry.Space.kernelIdealSheaf B S hS k) n (SheafOfModules.unit
        (Stacks.SheafOfModules.Tensor.ringSheaf
            (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)) := by
    have h := Stacks.SheafOfModules.idealSheafZPow_of_nonneg (Stacks.AlgebraicGeometry.Space.kernelIdealSheaf B S hS k)
      (Int.natCast_nonneg n)
    rw [Int.toNat_natCast] at h
    exact h.trans (Stacks.AlgebraicGeometry.Space.idealSheafPow_eq_idealPowSubmodule_ringSheaf B S hS X _ n)
  rw [hpow]
  exact (Stacks.AlgebraicGeometry.Space.chartSubmodule_idealPowSubmodule_eq_of_isAffine B S hS X.obj X.property
    (Stacks.AlgebraicGeometry.Space.kernelIdealSheaf B S hS k) _ Stacks.AlgebraicGeometry.Space.isCartesianOnAffineCharts_unit
    (Stacks.AlgebraicGeometry.Space.isCartesianOnAffineCharts_kernelIdealSheaf B S hS k
      (Stacks.AlgebraicGeometry.Space.isQuasiCompact_of_isClosedImmersion' B S hS hk)) n hV).trans (Ideal.mul_top _)

/-! ### The class map -/

section ClassMap

variable (k : Z ⟶ X) (hk : Stacks.AlgebraicGeometry.Space.IsClosedImmersion B S hS k.hom) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
  (hV : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V))

/-- The ideal `I = 𝓘(V)` of functions on the chart `V` vanishing on `Z_V`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.conormalChartIdeal : Ideal (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property V) :=
  Stacks.AlgebraicGeometry.Space.chartSectionIdeal B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.kernelIdealSheaf B S hS k) V

include hk hV in
/-- Over an affine chart, every element of `Iⁿ` is a section of `𝓘ⁿ` over `V`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.mem_kernelIdealSheafZPow_of_mem_pow (n : ℕ) {x : Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property V}
    (hx : x ∈ Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ n) :
    x ∈ (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPow B S hS k (n : ℤ)).obj (op V) := by
  change x ∈ Stacks.Sites.sectionIdeal (O := (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)
    (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPow B S hS k (n : ℤ)) (op V)
  rwa [Stacks.AlgebraicGeometry.Space.sectionIdeal_kernelIdealSheafZPow_eq_pow B S hS k hk V hV n]

/-- The `n`-th power of the kernel ideal sheaf, as an `𝒪_X`-module in the spelling whose sections
are modules over `AlgebraicGeometry.Space.chartRing`. -/
noncomputable abbrev _root_.Stacks.AlgebraicGeometry.Space.kernelPowModule (n : ℤ) : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property :=
  (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPow B S hS k n).toSheafOfModules

/-- The section of `𝓘ⁿ` over `V` determined by an element of `Iⁿ`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection (n : ℕ)
    (x : ↥(Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ n)) :
    (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ)).val.obj (op V) :=
  ⟨x.val, Stacks.AlgebraicGeometry.Space.mem_kernelIdealSheafZPow_of_mem_pow B S hS k hk V hV n x.property⟩

/-- The section of `𝓘ⁿ` determined by an element of `Iⁿ` is additive in that element. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection_add (n : ℕ) (x y : ↥(Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ n)) :
    Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV n (x + y) =
      Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV n x +
        Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV n y :=
  Stacks.SheafOfModules.reesPiece_ext (Stacks.AlgebraicGeometry.Space.kernelIdealSheaf B S hS k) rfl

/-- **The class map `Iⁿ ⟶ 𝒞_{Z/X,n}(Z_V)`**: the chart section of Stacks 03D7 of the inverse
image `k^*(𝓘ⁿ)` over the base-changed chart. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.conormalChartClass (n : ℕ) :
    ↥(Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ n) →+
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS k).obj (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ))).val.obj
        (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U) :=
  AddMonoidHom.mk' (fun x => Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS k
    (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ))
    (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V) (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV n x))
    (fun x y => by
      rw [Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection_add]
      exact Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_add B S hS k _ _ _ _)

/-- The class of `x ∈ Iⁿ` is the chart section of the inverse image of the section of `𝓘ⁿ`
determined by `x`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.conormalChartClass_apply (n : ℕ) (x : ↥(Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ n)) :
    Stacks.AlgebraicGeometry.Space.conormalChartClass B S hS k hk V hV n x = Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS k
      (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ))
      (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V)
      (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV n x) :=
  rfl

/-- **The class map is semilinear over pullback of regular functions.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.conormalChartClass_smul (n : ℕ) (r : Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property V)
    (x : ↥(Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ n)) :
    Stacks.AlgebraicGeometry.Space.conormalChartClass B S hS k hk V hV n (r • x) =
      Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS k (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V) r •
        Stacks.AlgebraicGeometry.Space.conormalChartClass B S hS k hk V hV n x := by
  rw [Stacks.AlgebraicGeometry.Space.conormalChartClass_apply, Stacks.AlgebraicGeometry.Space.conormalChartClass_apply]
  have h : Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV n (r • x) =
      r • Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV n x :=
    Subtype.ext rfl
  rw [h]
  exact Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_smul B S hS k (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ))
    (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V) r (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV n x)

include hV in
/-- The base change comparison at the `n`-th power of the kernel ideal sheaf over the
base-changed chart is bijective. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_kernelPowModule (n : ℕ) :
    letI := Stacks.AlgebraicGeometry.Space.chartDiagramAlgebra B S hS k (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V)
    Function.Bijective (Stacks.AlgebraicGeometry.Space.modulePullbackChartBaseChange B S hS k
      (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ)) (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V)) :=
  Stacks.AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite B S hS k
    (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ))
    (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_kernelIdealSheafZPow_natCast B S hS k
      (Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_kernelIdealSheaf B S hS k
        (Stacks.AlgebraicGeometry.Space.isQuasiCompact_of_isClosedImmersion' B S hS hk)) n)
    (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V)
    (Stacks.AlgebraicGeometry.Space.isAffine_and_surjective_baseChangeChartDiagram B S hS k hk V hV).1 hV

/-- Every section of `𝓘ⁿ` over the affine chart comes from an element of `Iⁿ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_kernelIdealSheafZPowSection_eq (n : ℕ)
    (m : (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ)).val.obj (op V)) :
    ∃ x : ↥(Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ n),
      Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV n x = m := by
  have hm : (m.val : Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property V) ∈ Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ n := by
    have hm' : m.val ∈ Stacks.Sites.sectionIdeal (O :=
        (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O)
        (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPow B S hS k (n : ℤ)) (op V) := m.property
    rwa [Stacks.AlgebraicGeometry.Space.sectionIdeal_kernelIdealSheafZPow_eq_pow B S hS k hk V hV n] at hm'
  exact ⟨⟨m.val, hm⟩, Subtype.ext rfl⟩

/-- The base change comparison on a pure tensor `1 ⊗ s` is the chart section of `s`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackChartBaseChange_one_tmul_kernelPowModule (n : ℕ)
    (s : (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ)).val.obj (op V)) :
    letI := Stacks.AlgebraicGeometry.Space.chartDiagramAlgebra B S hS k (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V)
    Stacks.AlgebraicGeometry.Space.modulePullbackChartBaseChange B S hS k (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ))
        (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V)
        ((1 : Stacks.AlgebraicGeometry.Space.chartRing B S hS Z.obj Z.property (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U) ⊗ₜ[
          Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).V] s) =
      Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS k (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ))
        (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V) s :=
  let := Stacks.AlgebraicGeometry.Space.chartDiagramAlgebra B S hS k (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V)
  (Stacks.AlgebraicGeometry.Space.modulePullbackChartBaseChange_tmul B S hS k (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ))
    (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V) 1 s).trans (one_smul _ _)

/-- **The class map is surjective.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.surjective_conormalChartClass (n : ℕ) :
    Function.Surjective (Stacks.AlgebraicGeometry.Space.conormalChartClass B S hS k hk V hV n) := by
  let := Stacks.AlgebraicGeometry.Space.chartDiagramAlgebra B S hS k (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V)
  intro y
  obtain ⟨z, rfl⟩ :=
    (Stacks.AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_kernelPowModule B S hS k hk V hV n).2 y
  obtain ⟨m, rfl⟩ := Stacks.TensorProduct.exists_one_tmul_eq_of_surjective
    (Stacks.AlgebraicGeometry.Space.isAffine_and_surjective_baseChangeChartDiagram B S hS k hk V hV).2 z
  obtain ⟨x, rfl⟩ := Stacks.AlgebraicGeometry.Space.exists_kernelIdealSheafZPowSection_eq B S hS k hk V hV n m
  exact ⟨x, (Stacks.AlgebraicGeometry.Space.modulePullbackChartBaseChange_one_tmul_kernelPowModule B S hS k hk V n _).symm⟩

/-- In the sections of `𝓘ⁿ` over the affine chart, `I • ⊤` consists of the sections lying in
`Iⁿ⁺¹`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection_mem_smul_top_iff (n : ℕ)
    (x : ↥(Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ n)) :
    Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV n x ∈
        Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V •
          (⊤ : Submodule (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property V)
            ((Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ)).val.obj (op V))) ↔
      (x : Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property V) ∈ Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ (n + 1) := by
  let φ : (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ)).val.obj (op V) →ₗ[Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property V]
      Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property V :=
    { toFun := fun m => m.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange : LinearMap.range φ = Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ n := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨m, rfl⟩
      obtain ⟨x, rfl⟩ := Stacks.AlgebraicGeometry.Space.exists_kernelIdealSheafZPowSection_eq B S hS k hk V hV n m
      exact x.property
    · exact ⟨Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV n ⟨y, hy⟩, rfl⟩
  exact Stacks.mem_smul_top_iff_of_injective_range_eq_pow _ n φ (fun _ _ h => Subtype.ext h) hrange _

/-- **The kernel of the class map is `Iⁿ⁺¹`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.conormalChartClass_eq_zero_iff (n : ℕ) (x : ↥(Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ n)) :
    Stacks.AlgebraicGeometry.Space.conormalChartClass B S hS k hk V hV n x = 0 ↔
      (x : Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property V) ∈ Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ (n + 1) := by
  let := Stacks.AlgebraicGeometry.Space.chartDiagramAlgebra B S hS k (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V)
  have h1 : Stacks.AlgebraicGeometry.Space.conormalChartClass B S hS k hk V hV n x =
      Stacks.AlgebraicGeometry.Space.modulePullbackChartBaseChange B S hS k (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ))
        (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V)
        ((1 : Stacks.AlgebraicGeometry.Space.chartRing B S hS Z.obj Z.property (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U) ⊗ₜ[
          Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).V]
          Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV n x) :=
    (Stacks.AlgebraicGeometry.Space.modulePullbackChartBaseChange_one_tmul_kernelPowModule B S hS k hk V n _).symm
  have h2 := Stacks.TensorProduct.one_tmul_eq_zero_iff_of_surjective
    (R := Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).V)
    (A := Stacks.AlgebraicGeometry.Space.chartRing B S hS Z.obj Z.property (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U)
    (M := (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ)).val.obj
      (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).V))
    (Stacks.AlgebraicGeometry.Space.isAffine_and_surjective_baseChangeChartDiagram B S hS k hk V hV).2
    (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV n x)
  rw [h1, ← map_zero (Stacks.AlgebraicGeometry.Space.modulePullbackChartBaseChange B S hS k (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ))
    (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V)),
    (Stacks.AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_kernelPowModule B S hS k hk V hV n).1.eq_iff]
  have hker : RingHom.ker (algebraMap
      (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).V)
      (Stacks.AlgebraicGeometry.Space.chartRing B S hS Z.obj Z.property (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U)) =
      Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V :=
    Stacks.AlgebraicGeometry.Space.ker_chartDiagramRestrict_baseChangeChartDiagram B S hS k hk.1 V
  rw [h2, hker]
  exact Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection_mem_smul_top_iff B S hS k hk V hV n x

/-- **The graded presentation of `𝒞_{Z/X,n}(Z_V)` by the `n`-th power of `I = 𝓘(V)`**, for a
finite generating sequence `f` of `I`: the class map `Iⁿ ⟶ 𝒞_{Z/X,n}(Z_V)` is surjective, has
kernel `Iⁿ⁺¹` and is semilinear over the surjection `𝒪_X(V) ⟶ 𝒪_Z(Z_V)` with kernel `I`. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.conormalChartPresentation {c : ℕ} (f : Fin c →
    Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property V)
    (hf : Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V = Ideal.span (Set.range f)) (n : ℕ) :
    Stacks.RingTheory.QuasiRegular.GradedPresentation (Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property V)
      (Stacks.AlgebraicGeometry.Space.chartRing B S hS Z.obj Z.property (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U) c n
      (((Stacks.AlgebraicGeometry.Space.modulePullback B S hS k).obj (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (n : ℤ))).val.obj
        (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U)) where
  f := f
  ψ := Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS k (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V)
  surjective_ψ := (Stacks.AlgebraicGeometry.Space.isAffine_and_surjective_baseChangeChartDiagram B S hS k hk V hV).2
  J := Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V
  span_J := hf
  ker_ψ := Stacks.AlgebraicGeometry.Space.ker_chartDiagramRestrict_baseChangeChartDiagram B S hS k hk.1 V
  g := Stacks.AlgebraicGeometry.Space.conormalChartClass B S hS k hk V hV n
  smul_g := Stacks.AlgebraicGeometry.Space.conormalChartClass_smul B S hS k hk V hV n
  surjective_g := Stacks.AlgebraicGeometry.Space.surjective_conormalChartClass B S hS k hk V hV n
  ker_g := Stacks.AlgebraicGeometry.Space.conormalChartClass_eq_zero_iff B S hS k hk V hV n

end ClassMap

/-! ### Multiplicativity -/

section Mul

variable (k : Z ⟶ X) (hk : yoneda.relativelyRepresentable k.hom) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)

/-- **The chart sections of the conormal algebra multiply as the sections of the powers of the
kernel ideal sheaf do**, read through an equality of degrees: over the base-changed chart, the
chart section of a product `st` of a section of `𝓘ⁱ` and a section of `𝓘ʲ` is the product, in the
conormal algebra, of the chart sections of `s` and `t`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_kernel_mul {i j l : ℤ} (h : i + j = l)
    (s : (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k i).val.obj (op V))
    (t : (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k j).val.obj (op V))
    (st : (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k l).val.obj (op V))
    (hst : Stacks.SheafOfModules.reesVal (Stacks.AlgebraicGeometry.Space.kernelIdealSheaf B S hS k) (n := l) st =
      Stacks.SheafOfModules.reesVal (Stacks.AlgebraicGeometry.Space.kernelIdealSheaf B S hS k) (n := i) s *
        Stacks.SheafOfModules.reesVal (Stacks.AlgebraicGeometry.Space.kernelIdealSheaf B S hS k) (n := j) t) :
    Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS k (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k l)
        (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk V) st =
      (eqToHom (congrArg (Stacks.AlgebraicGeometry.Space.conormalAlgebra B S hS k).piece h)).val.app
        (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk V).U)
        (((Stacks.AlgebraicGeometry.Space.conormalAlgebra B S hS k).mul i j).app (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk V).U)
          (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS k (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k i)
            (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk V) s)
          (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS k (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k j)
            (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk V) t)) := by
  subst h
  have hst' : st = ((Stacks.AlgebraicGeometry.Space.kernelIdealGradedAlgebra B S hS k).mul i j).app (op V) s t :=
    Stacks.SheafOfModules.reesPiece_ext (Stacks.AlgebraicGeometry.Space.kernelIdealSheaf B S hS k)
      (hst.trans (Stacks.SheafOfModules.reesVal_reesMul_app _ _ i j (op V) s t).symm)
  rw [hst', eqToHom_refl]
  exact Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_mul B S hS k (Stacks.AlgebraicGeometry.Space.kernelIdealGradedAlgebra B S hS k)
    (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk V) i j s t

end Mul

/-! ### Generation in degree one -/

section Generation

variable (k : Z ⟶ X) (hk : Stacks.AlgebraicGeometry.Space.IsClosedImmersion B S hS k.hom) (V : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
  (hV : IsAffine (Stacks.AlgebraicGeometry.Space.chartScheme V))
  (A : Stacks.SheafOfModules.GradedAlgebra.{u, u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z))
  (Φ : Stacks.SheafOfModules.GradedAlgebra.UnitalHom A (Stacks.AlgebraicGeometry.Space.conormalAlgebra B S hS k))

/-- The degree-`m` component of a homomorphism into the conormal algebra, with target spelled as
the inverse image of the `m`-th power of the kernel ideal sheaf. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.toKernelPowPullback (m : ℤ) :
    A.piece m ⟶ (Stacks.AlgebraicGeometry.Space.modulePullback B S hS k).obj (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k m) :=
  Φ.app m

/-- The multiplication of the conormal algebra, with source and target spelled as inverse images
of powers of the kernel ideal sheaf. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.kernelPowPullbackMul (i j : ℤ) (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Z.obj)ᵒᵖ) :
    ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS k).obj (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k i)).val.obj W →
      ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS k).obj (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k j)).val.obj W →
        ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS k).obj (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k (i + j))).val.obj W :=
  fun x y => ((Stacks.AlgebraicGeometry.Space.conormalAlgebra B S hS k).mul i j).app W x y

/-- The degreewise components of a homomorphism into the conormal algebra are multiplicative. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toKernelPowPullback_map_mul (i j : ℤ) (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Z.obj)ᵒᵖ)
    (x : (A.piece i).val.obj W) (y : (A.piece j).val.obj W) :
    (Stacks.AlgebraicGeometry.Space.toKernelPowPullback B S hS k A Φ (i + j)).val.app W ((A.mul i j).app W x y) =
      Stacks.AlgebraicGeometry.Space.kernelPowPullbackMul B S hS k i j W ((Stacks.AlgebraicGeometry.Space.toKernelPowPullback B S hS k A Φ i).val.app W x)
        ((Stacks.AlgebraicGeometry.Space.toKernelPowPullback B S hS k A Φ j).val.app W y) :=
  Φ.map_mul i j W x y

/-- The degreewise components commute with transport along an equality of degrees. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.toKernelPowPullback_eqToHom {i j : ℤ} (h : i = j) (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS Z.obj)ᵒᵖ)
    (y : (A.piece i).val.obj W) :
    (eqToHom (congrArg (fun m => (Stacks.AlgebraicGeometry.Space.modulePullback B S hS k).obj (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k m))
        h)).val.app W ((Stacks.AlgebraicGeometry.Space.toKernelPowPullback B S hS k A Φ i).val.app W y) =
      (Stacks.AlgebraicGeometry.Space.toKernelPowPullback B S hS k A Φ j).val.app W
        ((eqToHom (congrArg A.piece h)).val.app W y) := by
  subst h
  rfl

/-- **The chart sections multiply**, in the spelling of inverse images of powers of the kernel
ideal sheaf. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_kernelPowPullbackMul {i j l : ℤ} (h : i + j = l)
    (s : (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k i).val.obj (op V))
    (t : (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k j).val.obj (op V))
    (st : (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k l).val.obj (op V))
    (hst : Stacks.SheafOfModules.reesVal (Stacks.AlgebraicGeometry.Space.kernelIdealSheaf B S hS k) (n := l) st =
      Stacks.SheafOfModules.reesVal (Stacks.AlgebraicGeometry.Space.kernelIdealSheaf B S hS k) (n := i) s *
        Stacks.SheafOfModules.reesVal (Stacks.AlgebraicGeometry.Space.kernelIdealSheaf B S hS k) (n := j) t) :
    Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS k (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k l)
        (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V) st =
      (eqToHom (congrArg (fun m => (Stacks.AlgebraicGeometry.Space.modulePullback B S hS k).obj (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k m))
        h)).val.app (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U)
        (Stacks.AlgebraicGeometry.Space.kernelPowPullbackMul B S hS k i j (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U)
          (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS k (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k i)
            (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V) s)
          (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection B S hS k (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k j)
            (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V) t)) := by
  subst h
  exact Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_kernel_mul B S hS k hk.1 V rfl s t st hst

/-- **Every class of degree at least one is in the image of a unital homomorphism into the
conormal algebra which is the identity in degree one**: over the base-changed chart, the
classes of `Iⁿ` are generated by products of classes of `I`, and the homomorphism is
multiplicative. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_toKernelPowPullback_eq_conormalChartClass
    (ι : (Stacks.AlgebraicGeometry.Space.conormalAlgebra B S hS k).piece 1 ⟶ A.piece 1) (hι : ι ≫ Φ.app 1 = 𝟙 _)
    (n : ℕ) (hn : 1 ≤ n) (x : ↥(Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ n)) :
    ∃ a : (A.piece (n : ℤ)).val.obj (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U),
      (Stacks.AlgebraicGeometry.Space.toKernelPowPullback B S hS k A Φ (n : ℤ)).val.app _ a =
        Stacks.AlgebraicGeometry.Space.conormalChartClass B S hS k hk V hV n x := by
  have hι' : ∀ y : ((Stacks.AlgebraicGeometry.Space.modulePullback B S hS k).obj
      (Stacks.AlgebraicGeometry.Space.kernelPowModule B S hS k ((1 : ℕ) : ℤ))).val.obj
        (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U),
      (Stacks.AlgebraicGeometry.Space.toKernelPowPullback B S hS k A Φ ((1 : ℕ) : ℤ)).val.app
      (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U) (ι.val.app _ y) = y := fun y =>
    congrArg (fun m => m.val.app (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U) y) hι
  induction n, hn using Nat.le_induction with
  | base => exact ⟨_, hι' _⟩
  | succ n hn ih =>
    have hdeg : ((n : ℤ) + ((1 : ℕ) : ℤ)) = ((n + 1 : ℕ) : ℤ) :=
      (Nat.cast_add n 1).symm
    obtain ⟨z, hz⟩ := x
    have hz' : z ∈ Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ n * Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V := by
      rwa [← pow_succ]
    induction hz' using Submodule.mul_induction_on' with
    | mem_mul_mem p hp q hq =>
      obtain ⟨a₁, ha₁⟩ := ih ⟨p, hp⟩
      have hq1 : q ∈ Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ 1 := by rwa [pow_one]
      refine ⟨(eqToHom (congrArg A.piece hdeg)).val.app _
        ((A.mul (n : ℤ) ((1 : ℕ) : ℤ)).app _ a₁
          (ι.val.app _ (Stacks.AlgebraicGeometry.Space.conormalChartClass B S hS k hk V hV 1 ⟨q, hq1⟩))), ?_⟩
      rw [← Stacks.AlgebraicGeometry.Space.toKernelPowPullback_eqToHom B S hS k A Φ hdeg, Stacks.AlgebraicGeometry.Space.toKernelPowPullback_map_mul, ha₁,
        hι', Stacks.AlgebraicGeometry.Space.conormalChartClass_apply, Stacks.AlgebraicGeometry.Space.conormalChartClass_apply, Stacks.AlgebraicGeometry.Space.conormalChartClass_apply]
      exact (Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_kernelPowPullbackMul B S hS k hk V hdeg
        (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV n ⟨p, hp⟩)
        (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV 1 ⟨q, hq1⟩)
        (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV (n + 1) ⟨p * q, hz⟩) rfl).symm
    | add z₁ hz₁ z₂ hz₂ h₁ h₂ =>
      have hz₁' : z₁ ∈ Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ (n + 1) := by
        rwa [pow_succ]
      have hz₂' : z₂ ∈ Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ (n + 1) := by
        rwa [pow_succ]
      obtain ⟨b₁, hb₁⟩ := h₁ hz₁'
      obtain ⟨b₂, hb₂⟩ := h₂ hz₂'
      refine ⟨b₁ + b₂, ?_⟩
      rw [map_add, hb₁, hb₂]
      exact ((Stacks.AlgebraicGeometry.Space.conormalChartClass B S hS k hk V hV (n + 1)).map_add ⟨z₁, hz₁'⟩ ⟨z₂, hz₂'⟩).symm

include hV in
/-- **A unital homomorphism into the conormal algebra which is the identity in degree one is
surjective on the sections over the base-changed chart in every degree at least one.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.surjective_toKernelPowPullback_app
    (ι : (Stacks.AlgebraicGeometry.Space.conormalAlgebra B S hS k).piece 1 ⟶ A.piece 1) (hι : ι ≫ Φ.app 1 = 𝟙 _)
    (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective ((Stacks.AlgebraicGeometry.Space.toKernelPowPullback B S hS k A Φ (n : ℤ)).val.app
      (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U)) := by
  intro y
  obtain ⟨x, rfl⟩ := Stacks.AlgebraicGeometry.Space.surjective_conormalChartClass B S hS k hk V hV n y
  exact Stacks.AlgebraicGeometry.Space.exists_toKernelPowPullback_eq_conormalChartClass B S hS k hk V hV A Φ ι hι n hn x

/-- The function `1` lies in `I⁰`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.one_mem_conormalChartIdeal_pow_zero :
    (1 : Stacks.AlgebraicGeometry.Space.chartRing B S hS X.obj X.property V) ∈ Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ 0 := by
  simp

/-- **The class of `1` in degree zero is the unit of the conormal algebra.**  The unit `u` of the
conormal algebra over the base-changed chart is the class of some `s`, and the class `e` of `1`
satisfies `e = e·u = e·(class of s) = class of s = u`, by the unit law and multiplicativity. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.conormalChartClass_zero_one :
    Stacks.AlgebraicGeometry.Space.conormalChartClass B S hS k hk V hV 0 ⟨1, Stacks.AlgebraicGeometry.Space.one_mem_conormalChartIdeal_pow_zero B S hS k V⟩ =
      (Stacks.AlgebraicGeometry.Space.conormalAlgebra B S hS k).one.eval (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U) := by
  set T := op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U
  set e := Stacks.AlgebraicGeometry.Space.conormalChartClass B S hS k hk V hV 0
    ⟨1, Stacks.AlgebraicGeometry.Space.one_mem_conormalChartIdeal_pow_zero B S hS k V⟩
  obtain ⟨⟨s, hs⟩, hes⟩ := Stacks.AlgebraicGeometry.Space.surjective_conormalChartClass B S hS k hk V hV 0
    ((Stacks.AlgebraicGeometry.Space.conormalAlgebra B S hS k).one.eval T)
  have h1 : Stacks.AlgebraicGeometry.Space.kernelPowPullbackMul B S hS k ((0 : ℕ) : ℤ) 0 T e
      ((Stacks.AlgebraicGeometry.Space.conormalAlgebra B S hS k).one.eval T) = e :=
    eq_of_heq ((Stacks.AlgebraicGeometry.Space.conormalAlgebra B S hS k).mul_one ((0 : ℕ) : ℤ) T e)
  have h2 := Stacks.AlgebraicGeometry.Space.modulePullbackChartSection_kernelPowPullbackMul B S hS k hk V
    (i := ((0 : ℕ) : ℤ)) (j := ((0 : ℕ) : ℤ)) (l := ((0 : ℕ) : ℤ)) rfl
    (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV 0
      ⟨1, Stacks.AlgebraicGeometry.Space.one_mem_conormalChartIdeal_pow_zero B S hS k V⟩)
    (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV 0 ⟨s, hs⟩)
    (Stacks.AlgebraicGeometry.Space.kernelIdealSheafZPowSection B S hS k hk V hV 0 ⟨s, hs⟩) (one_mul _).symm
  rw [eqToHom_refl] at h2
  have h3 : Stacks.AlgebraicGeometry.Space.kernelPowPullbackMul B S hS k ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) T e
      (Stacks.AlgebraicGeometry.Space.conormalChartClass B S hS k hk V hV 0 ⟨s, hs⟩) =
      Stacks.AlgebraicGeometry.Space.conormalChartClass B S hS k hk V hV 0 ⟨s, hs⟩ := h2.symm
  rw [hes] at h3
  exact h1.symm.trans h3

include hV in
/-- **A unital homomorphism into the conormal algebra is surjective on the sections over the
base-changed chart in degree zero.**  Degree zero is generated by the class of `1`, which is
the unit, and the unit is in the image. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.surjective_toKernelPowPullback_app_zero :
    Function.Surjective ((Stacks.AlgebraicGeometry.Space.toKernelPowPullback B S hS k A Φ ((0 : ℕ) : ℤ)).val.app
      (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U)) := by
  intro y
  obtain ⟨⟨r, hr⟩, rfl⟩ := Stacks.AlgebraicGeometry.Space.surjective_conormalChartClass B S hS k hk V hV 0 y
  have hr' : (⟨r, hr⟩ : ↥(Stacks.AlgebraicGeometry.Space.conormalChartIdeal B S hS k V ^ 0)) =
      r • ⟨1, Stacks.AlgebraicGeometry.Space.one_mem_conormalChartIdeal_pow_zero B S hS k V⟩ :=
    Subtype.ext (mul_one r).symm
  refine ⟨(show (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS Z).obj.obj
      (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U) from
      Stacks.AlgebraicGeometry.Space.chartDiagramRestrict B S hS k (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V) r) •
    A.one.eval (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U), ?_⟩
  rw [hr', Stacks.AlgebraicGeometry.Space.conormalChartClass_smul, Stacks.AlgebraicGeometry.Space.conormalChartClass_zero_one]
  refine ((Stacks.AlgebraicGeometry.Space.toKernelPowPullback B S hS k A Φ ((0 : ℕ) : ℤ)).val.app
    (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U)).hom.map_smul _ _ |>.trans ?_
  exact congrArg _ (Φ.map_one (op (Stacks.AlgebraicGeometry.Space.baseChangeChartDiagram B S hS k hk.1 V).U))

end Generation

end AlgebraicGeometry.Space

end
