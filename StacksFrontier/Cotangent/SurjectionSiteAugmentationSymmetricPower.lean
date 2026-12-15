module

public import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ChaoticSite.SymmetricPowerVanishing
public import StacksFrontier.Cotangent.PolynomialAlgebraSiteCotangentComplex
public import StacksFrontier.Cotangent.SurjectionSiteAugmentationPowVanishing
public import StacksFrontier.Cotangent.SurjectionSiteAugmentationSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreePowerSheafify
import StacksCore.Tactic.EgaSgaAttribute

/-!
# The graded pieces of the augmentation filtration are the symmetric powers of `Ω`

We identify the graded pieces of the filtration `… ⊆ 𝒦² ⊆ 𝒦 ⊆ Ō` of the presheaf `Ō = 𝒪 ⊗_A B̲`
on the small model of the polynomial site `C_{B/A}` with the symmetric powers of
`Ω = i^*Ω_{𝒪/A}`:

`𝒦ⁿ/𝒦ⁿ⁺¹ ≅ Sym^n_{B̲}(Ω)`

as presheaves of `B`-modules, and packages the resulting short exact sequence
`0 → 𝒦ⁿ⁺¹ → 𝒦ⁿ → Sym^n_{B̲}(Ω) → 0`.

## Main definitions

* `Stacks.augDiff`: the conormal map `p ↦ 1 ⊗ p - α(p) ⊗ 1` of an `A`-algebra `P` augmented to
  `R`, with values in `R ⊗_A P`.
* `Stacks.symPowDiagramMap` and `Stacks.symPowDiagramMapIso`: the `n`-th symmetric power of a
  map, respectively of an isomorphism, of diagrams of modules over a constant coefficient ring.
* `CommAlgCat.smallPolynomialAugmentationSymProd`: multiplication in `Ō(U)`, as the `B`-algebra
  map out of `Sym_B(𝒦(U))` extending the inclusion of `𝒦(U)`.
* `CommAlgCat.smallPolynomialAugmentationSymMul`: the map of presheaves
  `Sym^n_{B̲}(𝒦/𝒦²) ⟶ 𝒦ⁿ/𝒦ⁿ⁺¹` induced by multiplication in `Ō`.
* `CommAlgCat.smallPolynomialCotangentToGraded`: the conormal map `Ω ⟶ 𝒦/𝒦²`, the map of
  presheaves sending the pure differential `1 ⊗ d p` to the class of `1 ⊗ p - α(p)`.
* `CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv` and
  `CommAlgCat.smallPolynomialAugmentationGradedOneSectionsEquiv`: the sections of `𝒦ⁿ/𝒦ⁿ⁺¹` and
  of `𝒦/𝒦²` over an object, in the coordinates of the polynomial ring `B[S]`.
* `CommAlgCat.smallPolynomialCotangentBasis`,
  `CommAlgCat.smallPolynomialAugmentationGradedOneBasis` and
  `CommAlgCat.smallPolynomialAugmentationGradedBasis`: the bases of `Ω(U)`, of `𝒦(U)/𝒦²(U)` and
  of `𝒦ⁿ(U)/𝒦ⁿ⁺¹(U)` on the variables, respectively on the degree-`n` monomials in the
  generators `X s - g(s)`.
* `CommAlgCat.smallPolynomialAugmentationSymmetricPowerShortComplex`: the short complex
  `𝒦ⁿ⁺¹ → 𝒦ⁿ → Sym^n_{B̲}(Ω)` of presheaves.

## Main results

* `CommAlgCat.smallPolynomialCotangentGradedIso`: **`Ω ≅ 𝒦/𝒦²`** as presheaves of `B`-modules.
* `CommAlgCat.smallPolynomialAugmentationSymMulIso`: **`Sym^n_{B̲}(𝒦/𝒦²) ≅ 𝒦ⁿ/𝒦ⁿ⁺¹`**,
  multiplication in `Ō` being an isomorphism.
* `CommAlgCat.smallPolynomialAugmentationGradedSymmetricPowerIso`: **the main result**,
  `𝒦ⁿ/𝒦ⁿ⁺¹ ≅ Sym^n_{B̲}(Ω)` as presheaves of `B`-modules.
* `CommAlgCat.smallPolynomialAugmentationSymmetricPowerShortComplex_shortExact`: the short exact
  sequence `0 → 𝒦ⁿ⁺¹ → 𝒦ⁿ → Sym^n_{B̲}(Ω) → 0` of presheaves of `B`-modules.

## Implementation notes

Both maps are the canonical ones of the source, so that naturality is a computation with ring
maps rather than with coordinates, and only their bijectivity is checked in coordinates.

The map `Sym^n_{B̲}(𝒦/𝒦²) ⟶ 𝒦ⁿ/𝒦ⁿ⁺¹` is multiplication: over an object `U` the `B`-algebra map
`Sym_B(𝒦(U)) → Ō(U)` extending the inclusion of `𝒦(U)` carries the degree-`n` part into `𝒦ⁿ(U)`,
and the resulting map `Sym^n_B(𝒦(U)) → 𝒦ⁿ(U)/𝒦ⁿ⁺¹(U)` factors through `Sym^n_B(𝒦(U)/𝒦²(U))`
because a product of `n` elements of `𝒦(U)` one of which lies in `𝒦²(U)` lies in `𝒦ⁿ⁺¹(U)`. The
factorization uses the right-exactness of `Sym^n`, `symmetric_ker_le_im_alpha`, to know the
kernel of `Sym^n(𝒦(U)) → Sym^n(𝒦(U)/𝒦²(U))`; in degree `0` that statement does not apply and the
kernel is instead computed to be zero, the degree-`0` symmetric power of any module being `B`
itself.

The map `Ω ⟶ 𝒦/𝒦²` is the conormal map `1 ⊗ d p ↦ [1 ⊗ p - α(p)]`, obtained from the
`A`-derivation `p ↦ [1 ⊗ p - α(p)]` of `P` into `𝒦(U)/𝒦²(U)` read as a `P`-module through the
augmentation; it is a derivation because the defect of the Leibniz rule is the product of two
elements of `𝒦(U)` (`Stacks.augDiff_mul`). The `P`-module and `A`-module structures on
`𝒦(U)/𝒦²(U)` that the derivation needs are not instances, so they are supplied as `local
instance`s in the section where the derivation is built, and nowhere else.

Bijectivity of both maps is read off from the coordinate description of the sections:
`MvPolynomial.augmentationGradedOneEquiv` makes `𝒦(U)/𝒦²(U)` free on the variables, matching the
basis of `Ω(U) = B ⊗_P Ω[P⁄A]` given by the differentials of the variables, and
`MvPolynomial.symmetricPowerEquivAugmentationGraded` identifies `Sym^n_B` of that free module
with `𝒦ⁿ(U)/𝒦ⁿ⁺¹(U)` by a map which, by its characterising equation
`MvPolynomial.symmetricPowerEquivAugmentationGraded_prod_ι`, is exactly multiplication on the
products of `n` generators. Since those products are the monomial basis of the symmetric power
(`SymPow.exists_prod_ι_eq_coe_basisSymmetricPower_uniform`, which is why the otherwise unrelated
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreePowerSheafify` is imported), the two maps agree
on a basis and multiplication is bijective.

Exactness of the sequence of presheaves is objectwise, `ShortComplex.shortExact_of_app`.

**Two spellings of the same type.** The polynomial algebra `((smallSiteToOver A B κ).obj X).left`
of an object is only *definitionally* `MvPolynomial ↥(X.unop.unop.1) A`, and the index type
`↥(X.unop.unop.1)` mentions `Cardinal.out κ`, which is not type-correct at `implicit`
transparency. A goal mixing the two spellings therefore defeats `rw` and `simp` with a
`Quotient.out κ` application-type-mismatch that is not a real type error. Every piece of tensor
algebra below is consequently factored through the generic `Stacks.augDiff` section, where the
augmented algebra is a variable and no such mixing can arise, and every site-level term is
wrapped in a `def` with a declared type so that the mixed spelling never enters a goal.

Nothing here needs `A → B` to be surjective.

## References

* [Stacks Project, Tag 08RF](https://stacks.math.columbia.edu/tag/08RF)
* [Stacks Project, Tag 08RD](https://stacks.math.columbia.edu/tag/08RD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

universe u

namespace Stacks

section AugmentedTensor

variable {A : Type*} [CommRing A] {R : Type*} [CommRing R] [Algebra A R]
  {P : Type*} [CommRing P] [Algebra A P] (α : P →ₐ[A] R)

/-- **The conormal map of an augmented algebra**: for an `A`-algebra `P` with an augmentation
`α : P → R`, the map `p ↦ 1 ⊗ p - α(p) ⊗ 1` from `P` to `R ⊗_A P`. Its values lie in the kernel
of the augmentation `R ⊗_A P → R`, and the defect of the Leibniz rule is a product of two such
values (`Stacks.augDiff_mul`), which is what makes it a derivation modulo the square of that
kernel. -/
def augDiff (p : P) : R ⊗[A] P :=
  (1 : R) ⊗ₜ[A] p - (α p) ⊗ₜ[A] (1 : P)

/-- The conormal map sends `p` to `1 ⊗ p - α(p) ⊗ 1`. -/
lemma augDiff_def (p : P) :
    augDiff α p = (1 : R) ⊗ₜ[A] p - (α p) ⊗ₜ[A] (1 : P) :=
  rfl

/-- The structure map of `R ⊗_A P` over `R` is `r ↦ r ⊗ 1`. -/
lemma algebraMap_tensor (r : R) :
    algebraMap R (R ⊗[A] P) r = r ⊗ₜ[A] (1 : P) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

/-- The conormal map is additive. -/
lemma augDiff_add (p q : P) : augDiff α (p + q) = augDiff α p + augDiff α q := by
  simp only [augDiff_def, map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
  abel

/-- The conormal map is `A`-linear, `A` acting on `R ⊗_A P` through `R`. -/
lemma augDiff_smul (a : A) (p : P) :
    augDiff α (a • p) = (algebraMap A R a) • augDiff α p := by
  rw [algebraMap_smul]
  simp only [augDiff_def, map_smul, smul_sub, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- **The Leibniz defect of the conormal map** is the product of two of its values. -/
lemma augDiff_mul (p q : P) :
    augDiff α (p * q) =
      α p • augDiff α q + α q • augDiff α p + augDiff α p * augDiff α q := by
  have hu : ((1 : R) ⊗ₜ[A] p) * ((1 : R) ⊗ₜ[A] q) = (1 : R) ⊗ₜ[A] (p * q) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  simp only [augDiff_def, ← algebraMap_tensor, map_mul, Algebra.smul_def]
  rw [← hu]
  ring

/-- The conormal map lands in the kernel of the augmentation of `R ⊗_A P`. -/
lemma augDiff_mem_ker (ε : (R ⊗[A] P) →ₐ[R] R)
    (hε : ∀ (r : R) (p : P), ε (r ⊗ₜ[A] p) = r • α p) (p : P) :
    augDiff α p ∈ RingHom.ker (ε : (R ⊗[A] P) →+* R) := by
  rw [RingHom.mem_ker]
  change ε (augDiff α p) = 0
  rw [augDiff_def, map_sub, hε, hε, map_one, one_smul, smul_eq_mul, mul_one, sub_self]

/-- **The conormal map is natural** in the augmented algebra: a map `g : P → Q` over the
augmentations carries `1 ⊗ p - α(p) ⊗ 1` to `1 ⊗ g(p) - α'(g(p)) ⊗ 1`. -/
lemma augDiff_map {Q : Type*} [CommRing Q] [Algebra A Q] (α' : Q →ₐ[A] R) (g : P →ₐ[A] Q)
    (φ : (R ⊗[A] P) →ₐ[R] (R ⊗[A] Q))
    (hφ : ∀ (r : R) (q : P), φ (r ⊗ₜ[A] q) = r ⊗ₜ[A] g q)
    (hg : ∀ q : P, α' (g q) = α q) (p : P) :
    φ (augDiff α p) = augDiff α' (g p) := by
  rw [augDiff_def, map_sub, hφ, hφ, map_one, augDiff_def, hg]

/-- **The conormal map of a polynomial algebra at a variable, in coordinates**: the
identification `R ⊗_A A[σ] = R[σ]` carries `1 ⊗ X s - ε(X s) ⊗ 1` to `X s - C (g s)`, the
standard generator of the augmentation ideal of `R[σ]` at `g`. -/
lemma algebraTensorAlgEquiv_augDiff_X {σ : Type*} (g : σ → R) (s : σ) :
    MvPolynomial.algebraTensorAlgEquiv A R
        (augDiff (MvPolynomial.aeval g : MvPolynomial σ A →ₐ[A] R) (MvPolynomial.X s)) =
      MvPolynomial.X s - MvPolynomial.C (g s) := by
  rw [augDiff_def, map_sub, MvPolynomial.algebraTensorAlgEquiv_tmul,
    MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X, map_one,
    MvPolynomial.aeval_X, Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]

end AugmentedTensor

section BasisHelpers

/-- **A linear map carrying one basis to another, index for index, is bijective.** -/
lemma bijective_of_basis_eq {R : Type*} [CommRing R] {ι : Type*} {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (b : Module.Basis ι R M) (b' : Module.Basis ι R N) (f : M →ₗ[R] N)
    (h : ∀ i, f (b i) = b' i) : Function.Bijective f := by
  have hf : f = (b.equiv b' (Equiv.refl ι)).toLinearMap :=
    b.ext fun i => by
      simp only [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply]
      exact h i
  rw [hf]
  exact (b.equiv b' (Equiv.refl ι)).bijective

/-- The basis transported from `ι →₀ R` along the inverse of an isomorphism, read on an index
whose basis vector is known. -/
lemma basisSingleOne_map_symm_apply {R : Type*} [CommRing R] {ι : Type*} {M : Type*}
    [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] (ι →₀ R)) (i : ι) (m : M)
    (h : e m = Finsupp.single i 1) :
    (Finsupp.basisSingleOne.map e.symm : Module.Basis ι R M) i = m := by
  rw [Module.Basis.map_apply, congrFun Finsupp.coe_basisSingleOne i, ← h,
    LinearEquiv.symm_apply_apply]

/-- The base change of the monomial basis of the differentials of a polynomial algebra, read on a
variable. -/
@[ega "0 20.4.13" "more general"]
lemma baseChange_basisOfMvPolynomialAlgEquiv_apply {A : Type*} [CommRing A]
    {P : Type*} [CommRing P] [Algebra A P] (R : Type*) [CommRing R] [Algebra P R]
    {ι : Type*} (E : P ≃ₐ[A] MvPolynomial ι A) (i : ι) :
    (KaehlerDifferential.basisOfMvPolynomialAlgEquiv E).baseChange R i =
      (1 : R) ⊗ₜ[P] KaehlerDifferential.D A P (E.symm (MvPolynomial.X i)) := by
  rw [Module.Basis.baseChange_apply, KaehlerDifferential.basisOfMvPolynomialAlgEquiv_apply]

/-- `Sym^n` of the identity is the identity. -/
lemma symMap_id_apply {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] (n : ℕ)
    (z : ↥(SymPow.symmetricPower n R M)) :
    SymPow.symMap n (LinearMap.id : M →ₗ[R] M) z = z :=
  Subtype.ext (by rw [SymPow.symMap_coe, Stacks.ChaoticSite.symAlgMap_id]; rfl)

/-- A product of `n` elements of an ideal lies in its `n`-th power. -/
lemma prod_mem_pow {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) (v : Fin n → R)
    (h : ∀ i, v i ∈ I) : ∏ i, v i ∈ I ^ n := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, pow_succ]
    exact Ideal.mul_mem_mul (ih (fun i => v i.castSucc) fun i => h _) (h _)

end BasisHelpers

section SymmetricPowerDiagram

open Stacks.ChaoticSite

universe v' w'

variable {C : Type u} [Category.{v'} C] {R : Type w'} [CommRing R]
  {F G : Cᵒᵖ ⥤ ModuleCat.{max u v' w'} R}

/-- **`Sym^n` of a map of diagrams of modules** over a constant coefficient ring. -/
def symPowDiagramMap (η : F ⟶ G) (n : ℕ) :
    symmetricPowerDiagram C R F n ⟶ symmetricPowerDiagram C R G n where
  app X := ModuleCat.ofHom (SymPow.symMap n (η.app X).hom)
  naturality X Y f := ModuleCat.hom_ext (LinearMap.ext fun z => by
    have h : ((η.app Y).hom).comp ((F.map f).hom) = ((G.map f).hom).comp ((η.app X).hom) :=
      congrArg ModuleCat.Hom.hom (η.naturality f)
    exact ((symMap_comp_apply n (F.map f).hom (η.app Y).hom z).trans
      (congrArg (fun φ => SymPow.symMap n φ z) h)).trans
      (symMap_comp_apply n (η.app X).hom (G.map f).hom z).symm)

/-- The component of `Sym^n` of a map of diagrams at an object is `Sym^n` of its component. -/
lemma symPowDiagramMap_app (η : F ⟶ G) (n : ℕ) (X : Cᵒᵖ) :
    (symPowDiagramMap η n).app X = ModuleCat.ofHom (SymPow.symMap n (η.app X).hom) :=
  rfl

/-- **`Sym^n` of an isomorphism of diagrams of modules** is an isomorphism. -/
def symPowDiagramMapIso (e : F ≅ G) (n : ℕ) :
    symmetricPowerDiagram C R F n ≅ symmetricPowerDiagram C R G n where
  hom := symPowDiagramMap e.hom n
  inv := symPowDiagramMap e.inv n
  hom_inv_id := by
    refine NatTrans.ext (funext fun X => ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
    have h : ((e.inv.app X).hom).comp ((e.hom.app X).hom) = LinearMap.id :=
      congrArg ModuleCat.Hom.hom (e.hom_inv_id_app X)
    exact ((symMap_comp_apply n (e.hom.app X).hom (e.inv.app X).hom z).trans
      (congrArg (fun φ => SymPow.symMap n φ z) h)).trans (Stacks.symMap_id_apply n z)
  inv_hom_id := by
    refine NatTrans.ext (funext fun X => ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
    have h : ((e.hom.app X).hom).comp ((e.inv.app X).hom) = LinearMap.id :=
      congrArg ModuleCat.Hom.hom (e.inv_hom_id_app X)
    exact ((symMap_comp_apply n (e.inv.app X).hom (e.hom.app X).hom z).trans
      (congrArg (fun φ => SymPow.symMap n φ z) h)).trans (Stacks.symMap_id_apply n z)

end SymmetricPowerDiagram

end Stacks

namespace CommAlgCat

variable (A : Type u) [CommRing A] (B : CommAlgCat.{u} A) (κ : Cardinal.{u})

/-! ### Multiplication from the symmetric powers of `𝒦` to the powers of `𝒦` -/

/-- **Multiplication in `Ō(U)`**, as a `B`-algebra map `Sym_B(𝒦(U)) → Ō(U)`: the algebra map
extending the inclusion of the sections of `𝒦` into those of `Ō`. On a product of `n` degree-one
generators it is the product of the corresponding `n` elements of `𝒦(U)`. -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymProd (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    SymmetricAlgebra (B : Type u)
        ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X) →ₐ[(B : Type u)]
      ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u) :=
  SymmetricAlgebra.lift (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X).subtype

/-- Multiplication sends a degree-one generator of `Sym_B(𝒦(U))` to the corresponding element of
`𝒦(U)`. -/
@[simp]
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymProd_ι (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (y : ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationSymProd A B κ X
        (SymmetricAlgebra.ι (B : Type u) _ y) = (y : _) :=
  SymmetricAlgebra.lift_ι_apply _ _

/-- Multiplication carries the degree-`n` part of `Sym_B(𝒦(U))` into `𝒦ⁿ(U)`: a product of `n`
elements of the ideal lies in its `n`-th power. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymProd_mem_pow
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) (n : ℕ)
    {x : SymmetricAlgebra (B : Type u)
      ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X)}
    (hx : x ∈ Stacks.SymPow.symmetricPower n (B : Type u)
      ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationSymProd A B κ X x ∈
      Stacks.CommAlgCat.smallPolynomialAugmentationIdeal A B κ X ^ n := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | add x y i hx hy ihx ihy =>
    rw [map_add]
    exact Ideal.add_mem _ ihx ihy
  | mem_mul m hm i x hx ih =>
    obtain ⟨y, rfl⟩ := hm
    have hy : (y : ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u)) ∈
        Stacks.CommAlgCat.smallPolynomialAugmentationIdeal A B κ X := by
      have : (y : ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u)) ∈
          Stacks.CommAlgCat.smallPolynomialAugmentationIdeal A B κ X ^ 1 := y.property
      rwa [pow_one] at this
    rw [map_mul, pow_succ']
    refine Ideal.mul_mem_mul ?_ ih
    rw [Stacks.CommAlgCat.smallPolynomialAugmentationSymProd_ι]
    exact hy

/-- **Multiplication as a map of sections `Sym^n_B(𝒦(U)) → 𝒦ⁿ(U)`.** -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToPow (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    ↥(Stacks.SymPow.symmetricPower n (B : Type u)
        ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X)) →ₗ[(B : Type u)]
      ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ n X) :=
  LinearMap.restrict (Stacks.CommAlgCat.smallPolynomialAugmentationSymProd A B κ X).toLinearMap
    (fun _ hx => Stacks.CommAlgCat.smallPolynomialAugmentationSymProd_mem_pow A B κ X n hx)

/-- The map `Sym^n_B(𝒦(U)) → 𝒦ⁿ(U)`, read in `Ō(U)`, is multiplication. -/
@[simp]
lemma _root_.Stacks.CommAlgCat.coe_smallPolynomialAugmentationSymPowToPow (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (x : ↥(Stacks.SymPow.symmetricPower n (B : Type u)
      ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X))) :
    (Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToPow A B κ n X x :
        ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u)) =
      Stacks.CommAlgCat.smallPolynomialAugmentationSymProd A B κ X x :=
  rfl

/-- **The sections of the graded piece `𝒦ⁿ/𝒦ⁿ⁺¹`** over an object of the site: the quotient of
the sections of `𝒦ⁿ` by those of `𝒦ⁿ⁺¹`, read off the presheaf.

This is a name for the value of `CommAlgCat.smallPolynomialAugmentationGraded`, not a second
spelling of it: the module structure of the presheaf's value is the one carried by the
`ModuleCat` object, and writing the quotient out instead makes every elaboration below rederive
it. -/
abbrev _root_.Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) : Type u :=
  ↥((Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ n).obj X)

/-- The projection `𝒦(U) → 𝒦(U)/𝒦²(U)` onto the sections of the first graded piece. -/
abbrev _root_.Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X) →ₗ[(B : Type u)]
      Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X :=
  (Submodule.comap (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X).subtype
    (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 2 X)).mkQ

/-- **Multiplication as a map of sections `Sym^n_B(𝒦(U)) → 𝒦ⁿ(U)/𝒦ⁿ⁺¹(U)`.** -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToGraded (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    ↥(Stacks.SymPow.symmetricPower n (B : Type u)
        ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X)) →ₗ[(B : Type u)]
      Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ n X :=
  (Submodule.comap (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ n X).subtype
      (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ (n + 1) X)).mkQ ∘ₗ
    Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToPow A B κ n X

/-! ### The factorization through the symmetric powers of `𝒦/𝒦²` -/

/-- Taking `n`-th symmetric powers of the projection `𝒦(U) → 𝒦(U)/𝒦²(U)` is surjective. -/
lemma _root_.Stacks.CommAlgCat.surjective_symMap_smallPolynomialAugmentationGradedOneπ (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    Function.Surjective
      (Stacks.SymPow.symMap n (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X)) :=
  Stacks.SymPow.symMap_surjective n _ (Submodule.mkQ_surjective _)

/-- `𝒦²(U)`, as a `B`-submodule of `𝒦(U)`: the kernel of the projection onto `𝒦(U)/𝒦²(U)`. -/
abbrev _root_.Stacks.CommAlgCat.smallPolynomialAugmentationIdealSqSubmodule
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    Submodule (B : Type u) ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X) :=
  Submodule.comap (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X).subtype
    (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 2 X)

/-- The kernel of the projection `𝒦(U) → 𝒦(U)/𝒦²(U)` is `𝒦²(U)`. -/
lemma _root_.Stacks.CommAlgCat.ker_smallPolynomialAugmentationGradedOneπ
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    LinearMap.ker (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X) =
      Stacks.CommAlgCat.smallPolynomialAugmentationIdealSqSubmodule A B κ X :=
  Submodule.ker_mkQ _

/-- A product of `n + 1` elements of `𝒦(U)` one of which lies in `𝒦²(U)` lies in `𝒦ⁿ⁺²(U)`, so
multiplication kills the image of `𝒦²(U) ⊗ Sym^n_B(𝒦(U))`. This is the vanishing which lets
multiplication factor through the symmetric powers of `𝒦(U)/𝒦²(U)`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToGraded_symMulMap (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (t : ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealSqSubmodule A B κ X) ⊗[(B : Type u)]
      ↥(Stacks.SymPow.symmetricPower n (B : Type u)
        ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X))) :
    Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToGraded A B κ (n + 1) X
        (Stacks.SymPow.symMulMap n
          (Stacks.CommAlgCat.smallPolynomialAugmentationIdealSqSubmodule A B κ X).subtype t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | tmul m y =>
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have hm : ((m : ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X)) :
        ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u)) ∈
        Stacks.CommAlgCat.smallPolynomialAugmentationIdeal A B κ X ^ 2 := m.property
    have hy : Stacks.CommAlgCat.smallPolynomialAugmentationSymProd A B κ X y ∈
        Stacks.CommAlgCat.smallPolynomialAugmentationIdeal A B κ X ^ n :=
      Stacks.CommAlgCat.smallPolynomialAugmentationSymProd_mem_pow A B κ X n y.property
    change Stacks.CommAlgCat.smallPolynomialAugmentationSymProd A B κ X
        (SymmetricAlgebra.ι (B : Type u) _
          ((Stacks.CommAlgCat.smallPolynomialAugmentationIdealSqSubmodule A B κ X).subtype m) *
          (y : SymmetricAlgebra (B : Type u) _)) ∈
      Stacks.CommAlgCat.smallPolynomialAugmentationIdeal A B κ X ^ (n + 1 + 1)
    rw [map_mul, Stacks.CommAlgCat.smallPolynomialAugmentationSymProd_ι,
      show n + 1 + 1 = 2 + n from by omega, pow_add]
    exact Ideal.mul_mem_mul hm hy

/-- Multiplication kills the kernel of `Sym^n_B(𝒦(U)) → Sym^n_B(𝒦(U)/𝒦²(U))`.

For `n ≥ 1` this is the right-exactness of `Sym^n`, `SymPow.symmetric_ker_le_im_alpha`, which
identifies that kernel with the image of `𝒦²(U) ⊗ Sym^{n-1}_B(𝒦(U))`. For `n = 0` the kernel is
zero: the degree-zero symmetric power of any module is the image of `B`, on which the map is the
identity, and `B` injects into the symmetric algebra because the zero linear map lifts to an
algebra map splitting the structure map. -/
lemma _root_.Stacks.CommAlgCat.ker_symMap_le_ker_smallPolynomialAugmentationSymPowToGraded (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    LinearMap.ker (Stacks.SymPow.symMap n (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X)) ≤
      LinearMap.ker (Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToGraded A B κ n X) := by
  cases n with
  | zero =>
    intro x hx
    have hx1 : (x : SymmetricAlgebra (B : Type u)
        ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X)) ∈
        (1 : Submodule (B : Type u) (SymmetricAlgebra (B : Type u)
          ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X))) := by
      have hle : Stacks.SymPow.symmetricPower 0 (B : Type u)
          ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X) ≤ 1 := le_of_eq (pow_zero _)
      exact hle x.property
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp hx1
    have hzero : (algebraMap (B : Type u) (SymmetricAlgebra (B : Type u)
        (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X))) r = 0 := by
      have h := Subtype.ext_iff.mp (LinearMap.mem_ker.mp hx)
      rw [Stacks.SymPow.symMap_coe, ← hr, AlgHom.commutes] at h
      exact h
    have hr0 : r = 0 := by
      have h := congrArg (SymmetricAlgebra.lift
        (0 : Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X →ₗ[(B : Type u)]
          (B : Type u))) hzero
      simpa using h
    have hx0 : x = 0 := Subtype.ext (by rw [← hr, hr0, map_zero]; rfl)
    rw [hx0]
    exact Submodule.zero_mem _
  | succ k =>
    intro x hx
    obtain ⟨t, rfl⟩ := Stacks.symmetric_ker_le_im_alpha
      (Stacks.CommAlgCat.smallPolynomialAugmentationIdealSqSubmodule A B κ X).subtype
      (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X) (Submodule.mkQ_surjective _)
      (by rw [Stacks.CommAlgCat.ker_smallPolynomialAugmentationGradedOneπ, Submodule.range_subtype]) k hx
    exact Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToGraded_symMulMap A B κ k X t

/-- **Multiplication from the symmetric power of `𝒦/𝒦²`**: the map of sections
`Sym^n_B(𝒦(U)/𝒦²(U)) → 𝒦ⁿ(U)/𝒦ⁿ⁺¹(U)` induced by multiplication in `Ō(U)`. -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    ↥(Stacks.SymPow.symmetricPower n (B : Type u)
        (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X)) →ₗ[(B : Type u)]
      Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ n X :=
  (Submodule.liftQ _ (Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToGraded A B κ n X)
      (Stacks.CommAlgCat.ker_symMap_le_ker_smallPolynomialAugmentationSymPowToGraded A B κ n X)).comp
    (LinearMap.quotKerEquivOfSurjective _
      (Stacks.CommAlgCat.surjective_symMap_smallPolynomialAugmentationGradedOneπ A B κ n X)).symm.toLinearMap

/-- **The characterising equation of `CommAlgCat.smallPolynomialAugmentationSymMulApp`**: it is
multiplication, read on the classes of `n` elements of `𝒦(U)`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp_symMap (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (x : ↥(Stacks.SymPow.symmetricPower n (B : Type u)
      ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X))) :
    Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp A B κ n X
        (Stacks.SymPow.symMap n (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X) x) =
      Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToGraded A B κ n X x := by
  have h : (LinearMap.quotKerEquivOfSurjective
        (Stacks.SymPow.symMap n (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X))
        (Stacks.CommAlgCat.surjective_symMap_smallPolynomialAugmentationGradedOneπ A B κ n X)).symm
        (Stacks.SymPow.symMap n (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X) x) =
      Submodule.Quotient.mk x :=
    LinearMap.quotKerEquivOfSurjective_symm_apply _ _ x
  exact (congrArg (fun z => Submodule.liftQ (LinearMap.ker (Stacks.SymPow.symMap n
      (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X)))
      (Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToGraded A B κ n X)
      (Stacks.CommAlgCat.ker_symMap_le_ker_smallPolynomialAugmentationSymPowToGraded A B κ n X) z) h).trans
    (Submodule.liftQ_apply _ _ x)

/-! ### Naturality of multiplication -/

/-- The transition map of the filtration step `𝒦ⁿ`, read as a map between the submodules of
sections rather than between the values of the presheaf. -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowRestrict (n : ℕ)
    {X Y : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)} (f : X ⟶ Y) :
    ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ n X) →ₗ[(B : Type u)]
      ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ n Y) :=
  LinearMap.restrict ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).map f).hom.toLinearMap
    (fun x hx => Stacks.CommAlgCat.smallPolynomialAugmentationIdealPow_map_mem A B κ n f x hx)

/-- The transition map of the presheaf `𝒦ⁿ` is the restriction of that of `Ō` to the submodules
of sections. -/
lemma _root_.Stacks.CommAlgCat.hom_smallPolynomialAugmentationIdealPow_map (n : ℕ)
    {X Y : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)} (f : X ⟶ Y) :
    ((Stacks.CommAlgCat.smallPolynomialAugmentationIdealPow A B κ n).map f).hom =
      Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowRestrict A B κ n f :=
  rfl

/-- **Multiplication is natural**: the transition maps of `Ō` are ring maps, so they commute with
the `n`-fold products of sections of `𝒦`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymProd_naturality
    {X Y : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)} (f : X ⟶ Y) :
    (((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).map f).hom).comp
        (Stacks.CommAlgCat.smallPolynomialAugmentationSymProd A B κ X) =
      (Stacks.CommAlgCat.smallPolynomialAugmentationSymProd A B κ Y).comp
        (Stacks.SymPow.symAlgMap (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowRestrict A B κ 1 f)) := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun y => ?_)
  change ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).map f).hom
      (Stacks.CommAlgCat.smallPolynomialAugmentationSymProd A B κ X (SymmetricAlgebra.ι (B : Type u) _ y)) =
    Stacks.CommAlgCat.smallPolynomialAugmentationSymProd A B κ Y
      (Stacks.SymPow.symAlgMap (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowRestrict A B κ 1 f)
        (SymmetricAlgebra.ι (B : Type u) _ y))
  rw [Stacks.SymPow.symAlgMap_ι, Stacks.CommAlgCat.smallPolynomialAugmentationSymProd_ι,
    Stacks.CommAlgCat.smallPolynomialAugmentationSymProd_ι]
  rfl

/-- Naturality of multiplication, read on the sections of `𝒦ⁿ`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToPow_naturality (n : ℕ)
    {X Y : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)} (f : X ⟶ Y)
    (x : ↥(Stacks.SymPow.symmetricPower n (B : Type u)
      ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X))) :
    Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToPow A B κ n Y
        (Stacks.SymPow.symMap n (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowRestrict A B κ 1 f) x) =
      Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowRestrict A B κ n f
        (Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToPow A B κ n X x) := by
  refine Subtype.ext ?_
  change Stacks.CommAlgCat.smallPolynomialAugmentationSymProd A B κ Y
      (Stacks.SymPow.symAlgMap (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowRestrict A B κ 1 f)
        (x : SymmetricAlgebra (B : Type u) _)) =
    ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).map f).hom
      (Stacks.CommAlgCat.smallPolynomialAugmentationSymProd A B κ X (x : SymmetricAlgebra (B : Type u) _))
  exact (DFunLike.congr_fun (Stacks.CommAlgCat.smallPolynomialAugmentationSymProd_naturality A B κ f)
    (x : SymmetricAlgebra (B : Type u) _)).symm

/-- Naturality of multiplication, read on the sections of the graded piece `𝒦ⁿ/𝒦ⁿ⁺¹`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToGraded_naturality (n : ℕ)
    {X Y : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)} (f : X ⟶ Y)
    (x : ↥(Stacks.SymPow.symmetricPower n (B : Type u)
      ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X))) :
    Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToGraded A B κ n Y
        (Stacks.SymPow.symMap n (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowRestrict A B κ 1 f) x) =
      ((Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ n).map f).hom
        (Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToGraded A B κ n X x) :=
  congrArg (Submodule.Quotient.mk (p := Submodule.comap
      (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ n Y).subtype
      (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ (n + 1) Y)))
    (Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToPow_naturality A B κ n f x)

/-- The projection `𝒦 ⟶ 𝒦/𝒦²` is natural, read on sections. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ_naturality
    {X Y : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)} (f : X ⟶ Y) :
    (((Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ 1).map f).hom).comp
        (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X) =
      (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ Y).comp
        (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowRestrict A B κ 1 f) :=
  LinearMap.ext fun _ => rfl

/-- **Multiplication from the symmetric power of `𝒦/𝒦²` is natural.** Every section of
`Sym^n_B(𝒦(U)/𝒦²(U))` is the image of one of `Sym^n_B(𝒦(U))`, where the statement is the
naturality of multiplication, `CommAlgCat.smallPolynomialAugmentationSymPowToGraded_naturality`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp_naturality (n : ℕ)
    {X Y : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)} (f : X ⟶ Y)
    (z : ↥(Stacks.SymPow.symmetricPower n (B : Type u)
      (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X))) :
    Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp A B κ n Y
        (Stacks.SymPow.symMap n ((Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ 1).map f).hom z) =
      ((Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ n).map f).hom
        (Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp A B κ n X z) := by
  obtain ⟨x, rfl⟩ := Stacks.CommAlgCat.surjective_symMap_smallPolynomialAugmentationGradedOneπ A B κ n X z
  rw [Stacks.ChaoticSite.symMap_comp_apply, Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ_naturality,
    ← Stacks.ChaoticSite.symMap_comp_apply, Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp_symMap,
    Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp_symMap]
  exact Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToGraded_naturality A B κ n f x

/-- **Multiplication in `Ō`, as a map of presheaves `Sym^n_{B̲}(𝒦/𝒦²) ⟶ 𝒦ⁿ/𝒦ⁿ⁺¹`.** -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymMul (n : ℕ) :
    Stacks.ChaoticSite.symmetricPowerDiagram (Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ) (B : Type u)
        (Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ 1) n ⟶
      Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ n where
  app X := ModuleCat.ofHom (Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp A B κ n X)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun z =>
    Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp_naturality A B κ n f z)

/-! ### The conormal map `Ω ⟶ 𝒦/𝒦²` -/

/-- **The conormal map `P → Ō(U)`**, `p ↦ 1 ⊗ p - α(p) ⊗ 1`: the conormal map of the augmented
algebra naming the object, read as a map into the sections of `Ō`. -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationDiff (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (p : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u) :=
  Stacks.augDiff (Stacks.CommAlgCat.smallSiteAug A B κ X) p

/-- The conormal map `P → Ō(U)` is additive. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationDiff_add (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (p q : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X (p + q) =
      Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X p +
        Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X q :=
  Stacks.augDiff_add (Stacks.CommAlgCat.smallSiteAug A B κ X) p q

/-- The conormal map `P → Ō(U)` is `A`-linear, `A` acting on `Ō(U)` through `B`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationDiff_smul (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) (a : A)
    (p : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X (a • p) =
      (algebraMap A (B : Type u) a) • Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X p :=
  Stacks.augDiff_smul (Stacks.CommAlgCat.smallSiteAug A B κ X) a p

/-- **The Leibniz defect of the conormal map** over an object is the product of two of its
values, which is why the conormal class map becomes a derivation modulo `𝒦²`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationDiff_mul (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (p q : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X (p * q) =
      Stacks.CommAlgCat.smallSiteAug A B κ X p • Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X q +
        Stacks.CommAlgCat.smallSiteAug A B κ X q • Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X p +
        Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X p *
          Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X q :=
  Stacks.augDiff_mul (Stacks.CommAlgCat.smallSiteAug A B κ X) p q

/-- The conormal map lands in the augmentation ideal. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationDiff_mem (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (p : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X p ∈
      Stacks.CommAlgCat.smallPolynomialAugmentationIdeal A B κ X :=
  Stacks.augDiff_mem_ker (Stacks.CommAlgCat.smallSiteAug A B κ X) (Stacks.CommAlgCat.smallPolynomialQuotientAug A B κ X)
    (Stacks.CommAlgCat.smallPolynomialQuotientAug_tmul A B κ X) p

/-- The conormal map is natural: the transition maps of `Ō` are ring maps over the
augmentations. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationDiff_naturality
    {X Y : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)} (f : X ⟶ Y)
    (p : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).map f).hom
        (Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X p) =
      Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ Y
        (((Stacks.CommAlgCat.smallSiteToOver A B κ).map f).left.hom p) :=
  Stacks.augDiff_map (Stacks.CommAlgCat.smallSiteAug A B κ X) (Stacks.CommAlgCat.smallSiteAug A B κ Y)
    (((Stacks.CommAlgCat.smallSiteToOver A B κ).map f).left.hom)
    (((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).map f).hom) (fun _ _ => rfl)
    (fun q => Stacks.CommAlgCat.smallSiteAug_naturality A B κ f q) p

/-- The conormal map, read as a map into the sections of `𝒦`. -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (p : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X) :=
  ⟨Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X p, by
    change Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X p ∈
      Stacks.CommAlgCat.smallPolynomialAugmentationIdeal A B κ X ^ 1
    rw [pow_one]
    exact Stacks.CommAlgCat.smallPolynomialAugmentationDiff_mem A B κ X p⟩

/-- The conormal section of `𝒦`, read in `Ō(U)`, is the conormal map. -/
@[simp]
lemma _root_.Stacks.CommAlgCat.coe_smallPolynomialAugmentationDiffSection
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (p : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X p :
        ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u)) =
      Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X p :=
  rfl

/-- The conormal map into the sections of `𝒦` is additive. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection_add
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (p q : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X (p + q) =
      Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X p +
        Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X q :=
  Subtype.ext (by
    rw [AddMemClass.coe_add, Stacks.CommAlgCat.coe_smallPolynomialAugmentationDiffSection,
      Stacks.CommAlgCat.coe_smallPolynomialAugmentationDiffSection,
      Stacks.CommAlgCat.coe_smallPolynomialAugmentationDiffSection,
      Stacks.CommAlgCat.smallPolynomialAugmentationDiff_add])

/-- The conormal map into the sections of `𝒦` is `A`-linear, `A` acting through `B`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection_smul
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) (a : A)
    (p : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X (a • p) =
      (algebraMap A (B : Type u) a) • Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X p :=
  Subtype.ext (by
    rw [SetLike.val_smul, Stacks.CommAlgCat.coe_smallPolynomialAugmentationDiffSection,
      Stacks.CommAlgCat.coe_smallPolynomialAugmentationDiffSection, Stacks.CommAlgCat.smallPolynomialAugmentationDiff_smul])

/-- The coercion of the Leibniz defect of the conormal class map to a section of `Ō`. -/
lemma _root_.Stacks.CommAlgCat.coe_smallPolynomialConormalDefect (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (p q : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    ((Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X (p * q) -
        (Stacks.CommAlgCat.smallSiteAug A B κ X p • Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X q +
          Stacks.CommAlgCat.smallSiteAug A B κ X q • Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X p) :
        ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X)) :
        ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u)) =
      Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X p *
        Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X q := by
  rw [AddSubgroupClass.coe_sub, AddMemClass.coe_add, SetLike.val_smul, SetLike.val_smul,
    Stacks.CommAlgCat.coe_smallPolynomialAugmentationDiffSection, Stacks.CommAlgCat.coe_smallPolynomialAugmentationDiffSection,
    Stacks.CommAlgCat.coe_smallPolynomialAugmentationDiffSection, Stacks.CommAlgCat.smallPolynomialAugmentationDiff_mul,
    add_sub_cancel_left]

/-- **The conormal class map modulo `𝒦²` satisfies the Leibniz rule**: the defect of the conormal
map is a product of two elements of `𝒦(U)`, hence lies in `𝒦²(U)`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialConormalClass_mul (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (p q : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
        (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X (p * q)) =
      Stacks.CommAlgCat.smallSiteAug A B κ X p • Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
          (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X q) +
        Stacks.CommAlgCat.smallSiteAug A B κ X q • Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
          (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X p) := by
  rw [← map_smul, ← map_smul, ← map_add]
  refine (Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 ?_)
  rw [Submodule.subtype_apply, Stacks.CommAlgCat.coe_smallPolynomialConormalDefect]
  change Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X p *
      Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X q ∈
    Stacks.CommAlgCat.smallPolynomialAugmentationIdeal A B κ X ^ 2
  rw [pow_two]
  exact Ideal.mul_mem_mul (Stacks.CommAlgCat.smallPolynomialAugmentationDiff_mem A B κ X p)
    (Stacks.CommAlgCat.smallPolynomialAugmentationDiff_mem A B κ X q)

/-- The conormal map into the sections of `𝒦` is natural: the transition map of `𝒦` carries the
conormal section of `p` to that of its image. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection_naturality
    {X Y : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)} (f : X ⟶ Y)
    (p : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowRestrict A B κ 1 f
        (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X p) =
      Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ Y
        (((Stacks.CommAlgCat.smallSiteToOver A B κ).map f).left.hom p) :=
  Subtype.ext (Stacks.CommAlgCat.smallPolynomialAugmentationDiff_naturality A B κ f p)

section Conormal

/-- The augmentation makes the sections of `𝒦/𝒦²` over an object a module over the polynomial
algebra naming that object: the module structure restricted along `α : P → B`. -/
local instance _root_.Stacks.CommAlgCat.moduleSiteOfAugmentation (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    Module (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)
      (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X) :=
  Module.compHom _ (Stacks.CommAlgCat.augmentationRingHom ((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X))

/-- The `A`-module structure on the sections of `𝒦/𝒦²` obtained from the previous one by
restriction along `A → P`. -/
local instance _root_.Stacks.CommAlgCat.moduleBaseOfAugmentation (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    Module A (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X) :=
  Module.compHom _ (algebraMap A (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u))

/-- The actions of `A` and of the polynomial algebra on the sections of `𝒦/𝒦²` form a scalar
tower. -/
local instance _root_.Stacks.CommAlgCat.isScalarTowerOfAugmentation (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    IsScalarTower A (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)
      (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The conormal class map `p ↦ [1 ⊗ p - α(p)]`, as an `A`-linear map `P → 𝒦(U)/𝒦²(U)`. -/
def _root_.Stacks.CommAlgCat.smallPolynomialConormalLinearMap (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u) →ₗ[A]
      Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X where
  toFun p := Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
    (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X p)
  map_add' p q := by
    rw [Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection_add, map_add]
  map_smul' a p := by
    change Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
        (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X (a • p)) =
      (Stacks.CommAlgCat.smallSiteAug A B κ X
          (algebraMap A (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u) a)) •
        Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
          (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X p)
    rw [AlgHom.commutes, Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection_smul, map_smul]

/-- **The conormal derivation** `p ↦ [1 ⊗ p - α(p)]` of `P` into `𝒦(U)/𝒦²(U)`, the latter read as
a `P`-module through the augmentation. The Leibniz rule holds because its defect is a product of
two elements of `𝒦(U)`, hence lies in `𝒦²(U)`
(`CommAlgCat.smallPolynomialConormalClass_mul`). -/
def _root_.Stacks.CommAlgCat.smallPolynomialConormalDerivation (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    Derivation A (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)
      (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X) :=
  Derivation.mk' (Stacks.CommAlgCat.smallPolynomialConormalLinearMap A B κ X)
    fun p q => Stacks.CommAlgCat.smallPolynomialConormalClass_mul A B κ X p q

/-- The `P`-linear map `Ω[P⁄A] → 𝒦(U)/𝒦²(U)` the conormal derivation lifts to, which is the
adjoint of the conormal map `Ω(U) → 𝒦(U)/𝒦²(U)`. -/
def _root_.Stacks.CommAlgCat.smallPolynomialConormalAdjoint (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    ModuleCat.of (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)
        (KaehlerDifferential A (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) ⟶
      (ModuleCat.restrictScalars
          (Stacks.CommAlgCat.augmentationRingHom ((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X))).obj
        ((Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ 1).obj X) :=
  ModuleCat.ofHom
    (Derivation.liftKaehlerDifferential (Stacks.CommAlgCat.smallPolynomialConormalDerivation A B κ X))

/-- The adjoint of the conormal map sends `d p` to the class of `1 ⊗ p - α(p)`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialConormalAdjoint_D (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (p : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    (Stacks.CommAlgCat.smallPolynomialConormalAdjoint A B κ X).hom
        (KaehlerDifferential.D A (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u) p) =
      Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
        (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X p) :=
  Derivation.liftKaehlerDifferential_comp_D (Stacks.CommAlgCat.smallPolynomialConormalDerivation A B κ X) p

end Conormal

/-- **The pure differential `1 ⊗ d p`** as a section of `Ω` over an object of the site. -/
def _root_.Stacks.CommAlgCat.smallPolynomialCotangentMk (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (p : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    ((Stacks.CommAlgCat.smallPolynomialCotangentModulePresheaf A B κ).obj X : Type u) :=
  Stacks.CommAlgCat.overDifferentialsMk ((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X) p

/-- Two maps out of `Ω(U)` agreeing on the pure differentials are equal. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialCotangent_hom_ext {X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)}
    {N : ModuleCat.{u} (B : Type u)}
    (a b : (Stacks.CommAlgCat.smallPolynomialCotangentModulePresheaf A B κ).obj X ⟶ N)
    (h : ∀ p, a (Stacks.CommAlgCat.smallPolynomialCotangentMk A B κ X p) =
      b (Stacks.CommAlgCat.smallPolynomialCotangentMk A B κ X p)) : a = b :=
  Stacks.CommAlgCat.overDifferentials_hom_ext a b h

/-- The transition maps of `Ω` on the pure differentials: `1 ⊗ d p ↦ 1 ⊗ d (g p)`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialCotangentModulePresheaf_map_mk
    {X Y : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)} (f : X ⟶ Y)
    (p : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    (Stacks.CommAlgCat.smallPolynomialCotangentModulePresheaf A B κ).map f
        (Stacks.CommAlgCat.smallPolynomialCotangentMk A B κ X p) =
      Stacks.CommAlgCat.smallPolynomialCotangentMk A B κ Y (((Stacks.CommAlgCat.smallSiteToOver A B κ).map f).left.hom p) :=
  Stacks.CommAlgCat.overDifferentialsPush_mk _
    (Stacks.CommAlgCat.augmentationRingHom_comp ((Stacks.CommAlgCat.smallSiteToOver A B κ).map f)) p

/-- **The conormal map `Ω(U) → 𝒦(U)/𝒦²(U)`** over an object of the site: the `B`-linear map
sending the pure differential `1 ⊗ d p` to the class of `1 ⊗ p - α(p)`. -/
def _root_.Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    (Stacks.CommAlgCat.smallPolynomialCotangentModulePresheaf A B κ).obj X ⟶
      (Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ 1).obj X :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (Stacks.CommAlgCat.augmentationRingHom ((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X))
    (Stacks.CommAlgCat.smallPolynomialConormalAdjoint A B κ X)

/-- **The characterising equation of the conormal map**: it sends the pure differential
`1 ⊗ d p` to the class of `1 ⊗ p - α(p)`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp_mk
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (p : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u)) :
    Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp A B κ X (Stacks.CommAlgCat.smallPolynomialCotangentMk A B κ X p) =
      Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
        (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X p) := by
  refine Eq.trans (Stacks.ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_tmul
    (Stacks.CommAlgCat.augmentationRingHom ((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X))
    (Stacks.CommAlgCat.smallPolynomialConormalAdjoint A B κ X) (1 : (B : Type u))
    (KaehlerDifferential.D A (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u) p)) ?_
  rw [one_smul]
  exact Stacks.CommAlgCat.smallPolynomialConormalAdjoint_D A B κ X p

/-- **The conormal map is natural.** Both sides send the pure differential `1 ⊗ d p` to the class
of `1 ⊗ g(p) - α(g(p))`, by `CommAlgCat.smallPolynomialAugmentationDiff_naturality`, and a map
out of `Ω(U)` is determined by its values on the pure differentials. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp_naturality
    {X Y : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)} (f : X ⟶ Y) :
    (Stacks.CommAlgCat.smallPolynomialCotangentModulePresheaf A B κ).map f ≫
        Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp A B κ Y =
      Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp A B κ X ≫
        (Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ 1).map f := by
  refine Stacks.CommAlgCat.smallPolynomialCotangent_hom_ext A B κ _ _ fun p => ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    Stacks.CommAlgCat.smallPolynomialCotangentModulePresheaf_map_mk,
    Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp_mk, Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp_mk,
    ← Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection_naturality]
  exact (DFunLike.congr_fun (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ_naturality A B κ f)
    (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X p)).symm

/-- **The conormal map `Ω ⟶ 𝒦/𝒦²`** of presheaves of `B`-modules on the small model of the
polynomial site. -/
def _root_.Stacks.CommAlgCat.smallPolynomialCotangentToGraded :
    Stacks.CommAlgCat.smallPolynomialCotangentModulePresheaf A B κ ⟶
      Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ 1 where
  app X := Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp A B κ X
  naturality _ _ f := Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp_naturality A B κ f

/-! ### The sections in coordinates, and bijectivity of the conormal map -/

/-- The `s`-th variable of the polynomial algebra naming an object of the small model. -/
def _root_.Stacks.CommAlgCat.smallSiteVar (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) (s : ↥(X.unop.unop.1)) :
    (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u) :=
  MvPolynomial.X s

/-- **The conormal map at a variable, in coordinates**: under `Ō(U) = B[S]` the section
`1 ⊗ X s - α(X s)` is the standard generator `X s - C (g s)` of the augmentation ideal. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialQuotientAlgEquiv_smallPolynomialAugmentationDiff_var
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) (s : ↥(X.unop.unop.1)) :
    Stacks.CommAlgCat.smallPolynomialQuotientAlgEquiv A B κ X
        (Stacks.CommAlgCat.smallPolynomialAugmentationDiff A B κ X (Stacks.CommAlgCat.smallSiteVar A B κ X s)) =
      MvPolynomial.X s - MvPolynomial.C (Stacks.CommAlgCat.smallSitePoint A B κ X s) :=
  Stacks.algebraTensorAlgEquiv_augDiff_X (Stacks.CommAlgCat.smallSitePoint A B κ X) s

/-- The identification of the sections of `𝒦ⁿ` with the `n`-th power of the augmentation ideal
of `B[S]` is the restriction of the identification `Ō(U) = B[S]`. -/
lemma _root_.Stacks.CommAlgCat.coe_smallPolynomialAugmentationIdealPowLinearEquiv (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (x : ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ n X)) :
    (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowLinearEquiv A B κ n X x :
        MvPolynomial ↥(X.unop.unop.1) (B : Type u)) =
      Stacks.CommAlgCat.smallPolynomialQuotientAlgEquiv A B κ X
        (x : ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u)) :=
  rfl

/-- The identification `Ō(U) = B[S]` carries the section of `𝒦ⁿ` corresponding to an element of
the `n`-th power of the augmentation ideal back to that element. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialQuotientAlgEquiv_coe_symm (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (z : ↥(Submodule.restrictScalars (B : Type u)
      (Stacks.MvPolynomial.augmentationIdeal (Stacks.CommAlgCat.smallSitePoint A B κ X) ^ n))) :
    Stacks.CommAlgCat.smallPolynomialQuotientAlgEquiv A B κ X
        (((Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowLinearEquiv A B κ n X).symm z :
          ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u))) =
      (z : MvPolynomial ↥(X.unop.unop.1) (B : Type u)) := by
  rw [← Stacks.CommAlgCat.coe_smallPolynomialAugmentationIdealPowLinearEquiv, LinearEquiv.apply_symm_apply]

/-- The identification of the sections of `𝒦ⁿ` with the `n`-th power of the augmentation ideal of
`B[S]` carries the sections of `𝒦ⁿ⁺¹` onto the next step of that filtration. -/
lemma _root_.Stacks.CommAlgCat.map_smallPolynomialAugmentationIdealPowLinearEquiv_step (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    Submodule.map (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowLinearEquiv A B κ n X).toLinearMap
        (Submodule.comap (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ n X).subtype
          (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ (n + 1) X)) =
      Stacks.MvPolynomial.augmentationFiltrationStep (Stacks.CommAlgCat.smallSitePoint A B κ X) n := by
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.mem_comap.2 ?_
    rw [Submodule.subtype_apply]
    change (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowLinearEquiv A B κ n X x :
        MvPolynomial ↥(X.unop.unop.1) (B : Type u)) ∈
      Stacks.MvPolynomial.augmentationIdeal (Stacks.CommAlgCat.smallSitePoint A B κ X) ^ (n + 1)
    rw [Stacks.CommAlgCat.coe_smallPolynomialAugmentationIdealPowLinearEquiv]
    have hx' : (x : ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u)) ∈
        Stacks.CommAlgCat.smallPolynomialAugmentationIdeal A B κ X ^ (n + 1) := hx
    rw [Stacks.CommAlgCat.smallPolynomialAugmentationIdeal_pow_eq_comap] at hx'
    exact hx'
  · refine ⟨(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowLinearEquiv A B κ n X).symm z, ?_,
      (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowLinearEquiv A B κ n X).apply_symm_apply z⟩
    refine Submodule.mem_comap.2 ?_
    rw [Submodule.subtype_apply]
    change ((Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowLinearEquiv A B κ n X).symm z :
        ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u)) ∈
      Stacks.CommAlgCat.smallPolynomialAugmentationIdeal A B κ X ^ (n + 1)
    rw [Stacks.CommAlgCat.smallPolynomialAugmentationIdeal_pow_eq_comap, Ideal.mem_comap,
      Stacks.CommAlgCat.smallPolynomialQuotientAlgEquiv_coe_symm]
    exact hz

/-- **The sections of `𝒦ⁿ/𝒦ⁿ⁺¹` in coordinates**: the `n`-th graded piece of the augmentation
filtration of the polynomial ring `B[S]` at the point naming the object. -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ n X ≃ₗ[(B : Type u)]
      Stacks.MvPolynomial.augmentationGraded (Stacks.CommAlgCat.smallSitePoint A B κ X) n :=
  Submodule.Quotient.equiv _ _ (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowLinearEquiv A B κ n X)
    (Stacks.CommAlgCat.map_smallPolynomialAugmentationIdealPowLinearEquiv_step A B κ n X)

/-- In coordinates, the class of a section of `𝒦ⁿ` is the class of the corresponding element of
the `n`-th power of the augmentation ideal of `B[S]`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv_mk (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (x : ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ n X)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv A B κ n X (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowLinearEquiv A B κ n X x) :=
  rfl

/-- **The sections of `𝒦/𝒦²` are free on the variables**: the conormal module of the polynomial
ring `B[S]` at the point naming the object. -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneSectionsEquiv
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X ≃ₗ[(B : Type u)]
      (↥(X.unop.unop.1) →₀ (B : Type u)) :=
  (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv A B κ 1 X).trans
    (Stacks.MvPolynomial.augmentationGradedOneEquiv (Stacks.CommAlgCat.smallSitePoint A B κ X))

/-- The class of the conormal section at a variable corresponds to the basis vector of that
variable. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneSectionsEquiv_diff_var
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) (s : ↥(X.unop.unop.1)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneSectionsEquiv A B κ X
        (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
          (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X (Stacks.CommAlgCat.smallSiteVar A B κ X s))) =
      Finsupp.single s 1 := by
  have hgen : (MvPolynomial.X s - MvPolynomial.C (Stacks.CommAlgCat.smallSitePoint A B κ X s) :
      MvPolynomial ↥(X.unop.unop.1) (B : Type u)) ∈
      Stacks.MvPolynomial.augmentationIdeal (Stacks.CommAlgCat.smallSitePoint A B κ X) ^ 1 :=
    (pow_one (Stacks.MvPolynomial.augmentationIdeal (Stacks.CommAlgCat.smallSitePoint A B κ X))).ge
      ((Stacks.MvPolynomial.mem_augmentationIdeal (Stacks.CommAlgCat.smallSitePoint A B κ X)).2 (by simp))
  have hstep : Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowLinearEquiv A B κ 1 X
      (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X (Stacks.CommAlgCat.smallSiteVar A B κ X s)) =
      ⟨MvPolynomial.X s - MvPolynomial.C (Stacks.CommAlgCat.smallSitePoint A B κ X s), hgen⟩ :=
    Subtype.ext ((Stacks.CommAlgCat.coe_smallPolynomialAugmentationIdealPowLinearEquiv A B κ 1 X
        (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X (Stacks.CommAlgCat.smallSiteVar A B κ X s))).trans
      (Stacks.CommAlgCat.smallPolynomialQuotientAlgEquiv_smallPolynomialAugmentationDiff_var A B κ X s))
  exact (congrArg (fun z => Stacks.MvPolynomial.augmentationGradedOneEquiv
        (Stacks.CommAlgCat.smallSitePoint A B κ X) z) (congrArg Submodule.Quotient.mk hstep)).trans
    (Stacks.MvPolynomial.augmentationGradedOneEquiv_mk (Stacks.CommAlgCat.smallSitePoint A B κ X) s hgen)

/-- The basis of `𝒦(U)/𝒦²(U)` given by the classes of the conormal sections of the variables. -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneBasis
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    Module.Basis ↥(X.unop.unop.1) (B : Type u)
      (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X) :=
  Finsupp.basisSingleOne.map (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneSectionsEquiv A B κ X).symm

/-- The basis vector of `𝒦(U)/𝒦²(U)` at a variable is the class of its conormal section. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneBasis_apply
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) (s : ↥(X.unop.unop.1)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneBasis A B κ X s =
      Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
        (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X (Stacks.CommAlgCat.smallSiteVar A B κ X s)) :=
  Stacks.basisSingleOne_map_symm_apply
    (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneSectionsEquiv A B κ X) s _
    (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneSectionsEquiv_diff_var A B κ X s)

/-- The basis of `Ω(U) = B ⊗_P Ω[P⁄A]` given by the differentials of the variables. -/
def _root_.Stacks.CommAlgCat.smallPolynomialCotangentBasis (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    Module.Basis ↥(X.unop.unop.1) (B : Type u)
      ↥((Stacks.CommAlgCat.smallPolynomialCotangentModulePresheaf A B κ).obj X) := by
  letI : Algebra (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u) (B : Type u) :=
    (Stacks.CommAlgCat.augmentationRingHom ((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X)).toAlgebra
  exact (Stacks.KaehlerDifferential.basisOfMvPolynomialAlgEquiv (A := A)
    (AlgEquiv.refl : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u) ≃ₐ[A]
      MvPolynomial ↥(X.unop.unop.1) A)).baseChange (B : Type u)

/-- The basis vector of `Ω(U)` at a variable is the pure differential `1 ⊗ d (X s)`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialCotangentBasis_apply (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (s : ↥(X.unop.unop.1)) :
    Stacks.CommAlgCat.smallPolynomialCotangentBasis A B κ X s =
      Stacks.CommAlgCat.smallPolynomialCotangentMk A B κ X (Stacks.CommAlgCat.smallSiteVar A B κ X s) := by
  let : Algebra (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u) (B : Type u) :=
    (Stacks.CommAlgCat.augmentationRingHom ((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X)).toAlgebra
  exact Stacks.baseChange_basisOfMvPolynomialAlgEquiv_apply (B : Type u)
    (AlgEquiv.refl : (((Stacks.CommAlgCat.smallSiteToOver A B κ).obj X).left : Type u) ≃ₐ[A]
      MvPolynomial ↥(X.unop.unop.1) A) s

/-- **The conormal map is bijective over every object.** It carries the basis of `Ω(U)` given by
the differentials of the variables to the basis of `𝒦(U)/𝒦²(U)` given by the classes of the
generators `X s - g(s)` of the augmentation ideal. -/
lemma _root_.Stacks.CommAlgCat.bijective_smallPolynomialCotangentToGradedApp
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    Function.Bijective (Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp A B κ X).hom :=
  Stacks.bijective_of_basis_eq (Stacks.CommAlgCat.smallPolynomialCotangentBasis A B κ X)
    (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneBasis A B κ X)
    (Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp A B κ X).hom fun s =>
      ((congrArg (fun z => (Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp A B κ X).hom z)
            (Stacks.CommAlgCat.smallPolynomialCotangentBasis_apply A B κ X s)).trans
          (Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp_mk A B κ X (Stacks.CommAlgCat.smallSiteVar A B κ X s))).trans
        (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneBasis_apply A B κ X s).symm

/-- **`Ω ≅ 𝒦/𝒦²`.** The conormal map `CommAlgCat.smallPolynomialCotangentToGraded` is an
isomorphism of presheaves of `B`-modules: it is natural, being the canonical conormal map, and
bijective over each object, both sides being free on the variables of that object. -/
def _root_.Stacks.CommAlgCat.smallPolynomialCotangentGradedIso :
    Stacks.CommAlgCat.smallPolynomialCotangentModulePresheaf A B κ ≅
      Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ 1 :=
  NatIso.ofComponents
    (fun X => (LinearEquiv.ofBijective _
      (Stacks.CommAlgCat.bijective_smallPolynomialCotangentToGradedApp A B κ X)).toModuleIso)
    (fun f => Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp_naturality A B κ f)

/-- The component of the isomorphism `Ω ≅ 𝒦/𝒦²` at an object is the conormal map. -/
@[simp]
lemma _root_.Stacks.CommAlgCat.smallPolynomialCotangentGradedIso_hom_app
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    (Stacks.CommAlgCat.smallPolynomialCotangentGradedIso A B κ).hom.app X =
      Stacks.CommAlgCat.smallPolynomialCotangentToGradedApp A B κ X :=
  rfl

/-! ### Multiplication is an isomorphism -/

/-- The map `Sym^n_B(𝒦(U)) → 𝒦ⁿ(U)` sends a product of `n` degree-one generators to the
product of the corresponding elements of `𝒦(U)`. -/
@[simp]
lemma _root_.Stacks.CommAlgCat.coe_smallPolynomialAugmentationSymPowToPow_prod_ι (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (y : Fin n → ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X)) :
    (Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToPow A B κ n X
        ⟨∏ i, SymmetricAlgebra.ι (B : Type u) _ (y i),
          Stacks.MvPolynomial.prod_ι_mem_symmetricPower n y⟩ :
        ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u)) =
      ∏ i, (y i : ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u)) := by
  rw [Stacks.CommAlgCat.coe_smallPolynomialAugmentationSymPowToPow]
  change Stacks.CommAlgCat.smallPolynomialAugmentationSymProd A B κ X
      (∏ i, SymmetricAlgebra.ι (B : Type u) _ (y i)) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => Stacks.CommAlgCat.smallPolynomialAugmentationSymProd_ι A B κ X (y i)

/-- **Multiplication on a product of `n` classes** is the class of the product of `n` lifts. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp_prod_ι (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (y : Fin n → ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp A B κ n X
        ⟨∏ i, SymmetricAlgebra.ι (B : Type u)
            (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X)
            (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X (y i)),
          Stacks.MvPolynomial.prod_ι_mem_symmetricPower n fun i =>
            Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X (y i)⟩ =
      Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToGraded A B κ n X
        ⟨∏ i, SymmetricAlgebra.ι (B : Type u) _ (y i),
          Stacks.MvPolynomial.prod_ι_mem_symmetricPower n y⟩ := by
  have hstep : (⟨∏ i, SymmetricAlgebra.ι (B : Type u)
        (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X)
        (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X (y i)),
      Stacks.MvPolynomial.prod_ι_mem_symmetricPower n fun i =>
        Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X (y i)⟩ :
      ↥(Stacks.SymPow.symmetricPower n (B : Type u)
        (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X))) =
      Stacks.SymPow.symMap n (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X)
        ⟨∏ i, SymmetricAlgebra.ι (B : Type u) _ (y i),
          Stacks.MvPolynomial.prod_ι_mem_symmetricPower n y⟩ := by
    refine Subtype.ext ?_
    rw [Stacks.SymPow.symMap_coe]
    change ∏ i, SymmetricAlgebra.ι (B : Type u)
          (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X)
          (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X (y i)) =
        Stacks.SymPow.symAlgMap (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X)
          (∏ i, SymmetricAlgebra.ι (B : Type u)
            ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X) (y i))
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ =>
      (Stacks.SymPow.symAlgMap_ι (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X) (y i)).symm
  rw [hstep, Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp_symMap]

/-- A product of `n` sections of `𝒦`, read in `B[S]`, lies in the `n`-th power of the
augmentation ideal. -/
lemma _root_.Stacks.CommAlgCat.prod_mem_augmentationIdeal_pow (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (y : Fin n → ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X)) :
    ∏ i, Stacks.CommAlgCat.smallPolynomialQuotientAlgEquiv A B κ X
        ((y i : ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u))) ∈
      Stacks.MvPolynomial.augmentationIdeal (Stacks.CommAlgCat.smallSitePoint A B κ X) ^ n := by
  refine Stacks.prod_mem_pow _ n _ fun i => ?_
  have h : (y i : ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u)) ∈
      Stacks.CommAlgCat.smallPolynomialAugmentationIdeal A B κ X ^ 1 := (y i).property
  rw [pow_one, Stacks.CommAlgCat.smallPolynomialAugmentationIdeal_eq_comap, Ideal.mem_comap] at h
  exact h

/-- **Multiplication in coordinates**: the product of the classes of `n` sections of `𝒦` is the
class of the product of those sections, read in the polynomial ring `B[S]`. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv_symMul_prod_ι (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (y : Fin n → ↥(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ 1 X)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv A B κ n X
        (Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp A B κ n X
          ⟨∏ i, SymmetricAlgebra.ι (B : Type u)
              (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X)
              (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X (y i)),
            Stacks.MvPolynomial.prod_ι_mem_symmetricPower n fun i =>
              Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X (y i)⟩) =
      Submodule.Quotient.mk ⟨∏ i, Stacks.CommAlgCat.smallPolynomialQuotientAlgEquiv A B κ X
        ((y i : ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u))),
        Stacks.CommAlgCat.prod_mem_augmentationIdeal_pow A B κ n X y⟩ := by
  rw [Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp_prod_ι]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  refine (Stacks.CommAlgCat.coe_smallPolynomialAugmentationIdealPowLinearEquiv A B κ n X
    (Stacks.CommAlgCat.smallPolynomialAugmentationSymPowToPow A B κ n X
      ⟨∏ i, SymmetricAlgebra.ι (B : Type u) _ (y i),
        Stacks.MvPolynomial.prod_ι_mem_symmetricPower n y⟩)).trans ?_
  refine (congrArg (fun z => Stacks.CommAlgCat.smallPolynomialQuotientAlgEquiv A B κ X z)
    (Stacks.CommAlgCat.coe_smallPolynomialAugmentationSymPowToPow_prod_ι A B κ n X y)).trans ?_
  exact map_prod (Stacks.CommAlgCat.smallPolynomialQuotientAlgEquiv A B κ X)
    (fun i => (y i : ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u))) Finset.univ

/-- **Multiplication on the product of the classes of `n` variables**, in coordinates: the class
of the product of the corresponding generators `X s - g(s)` of the augmentation ideal. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymMul_prod_var (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) (σ : Fin n → ↑(X.unop.unop.1))
    (hprod : ∏ i, (MvPolynomial.X (σ i) -
        MvPolynomial.C (Stacks.CommAlgCat.smallSitePoint A B κ X (σ i)) :
        MvPolynomial ↑(X.unop.unop.1) (B : Type u)) ∈
      Stacks.MvPolynomial.augmentationIdeal (Stacks.CommAlgCat.smallSitePoint A B κ X) ^ n) :
    Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv A B κ n X
        (Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp A B κ n X
          ⟨∏ i, SymmetricAlgebra.ι (B : Type u)
              (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X)
              (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
                (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X
                  (Stacks.CommAlgCat.smallSiteVar A B κ X (σ i)))),
            Stacks.MvPolynomial.prod_ι_mem_symmetricPower n fun i =>
              Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
                (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X
                  (Stacks.CommAlgCat.smallSiteVar A B κ X (σ i)))⟩) =
      Submodule.Quotient.mk ⟨∏ i, (MvPolynomial.X (σ i) -
        MvPolynomial.C (Stacks.CommAlgCat.smallSitePoint A B κ X (σ i))), hprod⟩ :=
  (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv_symMul_prod_ι A B κ n X
      fun i => Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X
        (Stacks.CommAlgCat.smallSiteVar A B κ X (σ i))).trans
    (congrArg Submodule.Quotient.mk (Subtype.ext
      (show ∏ i, Stacks.CommAlgCat.smallPolynomialQuotientAlgEquiv A B κ X
            ((Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X
              (Stacks.CommAlgCat.smallSiteVar A B κ X (σ i)) :
              ((Stacks.CommAlgCat.smallPolynomialQuotientAlgebra A B κ).obj X : Type u))) =
          ∏ i, (MvPolynomial.X (σ i) -
            MvPolynomial.C (Stacks.CommAlgCat.smallSitePoint A B κ X (σ i)) :
            MvPolynomial ↑(X.unop.unop.1) (B : Type u)) from
        Finset.prod_congr rfl fun i _ =>
          Stacks.CommAlgCat.smallPolynomialQuotientAlgEquiv_smallPolynomialAugmentationDiff_var A B κ X (σ i))))

/-- The monomial basis of `𝒦ⁿ(U)/𝒦ⁿ⁺¹(U)`: the classes of the monomials of degree `n` in the
generators `X s - g(s)` of the augmentation ideal of `B[S]`. -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationGradedBasis (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    Module.Basis {d : ↥(X.unop.unop.1) →₀ ℕ | d.degree = n} (B : Type u)
      (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ n X) :=
  (Stacks.SymPow.basisSymmetricPower
    (Finsupp.basisSingleOne : Module.Basis ↥(X.unop.unop.1) (B : Type u)
      (↥(X.unop.unop.1) →₀ (B : Type u))) n).map
    ((Stacks.MvPolynomial.symmetricPowerEquivAugmentationGraded (Stacks.CommAlgCat.smallSitePoint A B κ X) n).trans
      (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv A B κ n X).symm)

/-- The monomial basis of `𝒦ⁿ(U)/𝒦ⁿ⁺¹(U)`, read on a basis vector whose multidegree has been
enumerated by a tuple of variables. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationGradedBasis_apply_of_prod (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (d : {d : ↑(X.unop.unop.1) →₀ ℕ | d.degree = n}) (σ : Fin n → ↑(X.unop.unop.1))
    (hsym : ∏ i, SymmetricAlgebra.ι (B : Type u) (↑(X.unop.unop.1) →₀ (B : Type u))
        (Finsupp.single (σ i) 1) ∈
      Stacks.SymPow.symmetricPower n (B : Type u) (↑(X.unop.unop.1) →₀ (B : Type u)))
    (hprod : ∏ i, (MvPolynomial.X (σ i) -
        MvPolynomial.C (Stacks.CommAlgCat.smallSitePoint A B κ X (σ i)) :
        MvPolynomial ↑(X.unop.unop.1) (B : Type u)) ∈
      Stacks.MvPolynomial.augmentationIdeal (Stacks.CommAlgCat.smallSitePoint A B κ X) ^ n)
    (hb : ((Stacks.SymPow.basisSymmetricPower
          (Finsupp.basisSingleOne : Module.Basis ↑(X.unop.unop.1) (B : Type u)
            (↑(X.unop.unop.1) →₀ (B : Type u))) n) d :
        SymmetricAlgebra (B : Type u) (↑(X.unop.unop.1) →₀ (B : Type u))) =
      ∏ i, SymmetricAlgebra.ι (B : Type u) (↑(X.unop.unop.1) →₀ (B : Type u))
        (Finsupp.single (σ i) 1)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationGradedBasis A B κ n X d =
      (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv A B κ n X).symm
        (Submodule.Quotient.mk ⟨∏ i, (MvPolynomial.X (σ i) -
          MvPolynomial.C (Stacks.CommAlgCat.smallSitePoint A B κ X (σ i))), hprod⟩) :=
  congrArg (fun z => (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv A B κ n X).symm z)
    ((congrArg (fun z => Stacks.MvPolynomial.symmetricPowerEquivAugmentationGraded
          (Stacks.CommAlgCat.smallSitePoint A B κ X) n z)
        (Subtype.ext hb : _ = (⟨_, hsym⟩ : ↥(Stacks.SymPow.symmetricPower n (B : Type u)
          (↑(X.unop.unop.1) →₀ (B : Type u)))))).trans
      (Stacks.MvPolynomial.symmetricPowerEquivAugmentationGraded_prod_ι
        (Stacks.CommAlgCat.smallSitePoint A B κ X) n σ hsym hprod))

/-- Multiplication, read on a basis vector of `Sym^n_B(𝒦(U)/𝒦²(U))` whose multidegree has been
enumerated by a tuple of variables. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp_basis_of_prod (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (d : {d : ↑(X.unop.unop.1) →₀ ℕ | d.degree = n}) (σ : Fin n → ↑(X.unop.unop.1))
    (hprod : ∏ i, (MvPolynomial.X (σ i) -
        MvPolynomial.C (Stacks.CommAlgCat.smallSitePoint A B κ X (σ i)) :
        MvPolynomial ↑(X.unop.unop.1) (B : Type u)) ∈
      Stacks.MvPolynomial.augmentationIdeal (Stacks.CommAlgCat.smallSitePoint A B κ X) ^ n)
    (hb : ((Stacks.SymPow.basisSymmetricPower
          (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneBasis A B κ X) n) d :
        SymmetricAlgebra (B : Type u)
          (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X)) =
      ∏ i, SymmetricAlgebra.ι (B : Type u)
        (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X)
        (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
          (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X
            (Stacks.CommAlgCat.smallSiteVar A B κ X (σ i))))) :
    Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv A B κ n X
        (Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp A B κ n X
          ((Stacks.SymPow.basisSymmetricPower
            (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneBasis A B κ X) n) d)) =
      Submodule.Quotient.mk ⟨∏ i, (MvPolynomial.X (σ i) -
        MvPolynomial.C (Stacks.CommAlgCat.smallSitePoint A B κ X (σ i))), hprod⟩ :=
  (congrArg (fun z => Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv A B κ n X
        (Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp A B κ n X z))
      (Subtype.ext hb : _ = (⟨_, Stacks.MvPolynomial.prod_ι_mem_symmetricPower n fun i =>
        Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
          (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X
            (Stacks.CommAlgCat.smallSiteVar A B κ X (σ i)))⟩ : ↥(Stacks.SymPow.symmetricPower n (B : Type u)
        (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X))))).trans
    (Stacks.CommAlgCat.smallPolynomialAugmentationSymMul_prod_var A B κ n X σ hprod)

/-- The generator `X s - g(s)` of the augmentation ideal of `B[S]`. -/
lemma _root_.Stacks.CommAlgCat.smallSiteGen_mem_augmentationIdeal (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (s : ↑(X.unop.unop.1)) :
    (MvPolynomial.X s - MvPolynomial.C (Stacks.CommAlgCat.smallSitePoint A B κ X s) :
      MvPolynomial ↑(X.unop.unop.1) (B : Type u)) ∈
      Stacks.MvPolynomial.augmentationIdeal (Stacks.CommAlgCat.smallSitePoint A B κ X) :=
  (Stacks.MvPolynomial.mem_augmentationIdeal (Stacks.CommAlgCat.smallSitePoint A B κ X)).2 (by simp)

/-- **Multiplication carries the monomial basis of `Sym^n_B(𝒦(U)/𝒦²(U))` to the monomial basis
of `𝒦ⁿ(U)/𝒦ⁿ⁺¹(U)`**, given an enumeration of the multidegree by a tuple of variables which
computes the two basis vectors. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp_basis_aux (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (d : {d : ↑(X.unop.unop.1) →₀ ℕ | d.degree = n}) (σ : Fin n → ↑(X.unop.unop.1))
    (h₁ : ((Stacks.SymPow.basisSymmetricPower
          (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneBasis A B κ X) n) d :
        SymmetricAlgebra (B : Type u)
          (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X)) =
      ∏ i, SymmetricAlgebra.ι (B : Type u)
        (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSections A B κ 1 X)
        (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
          (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X
            (Stacks.CommAlgCat.smallSiteVar A B κ X (σ i)))))
    (h₂ : ((Stacks.SymPow.basisSymmetricPower
          (Finsupp.basisSingleOne : Module.Basis ↑(X.unop.unop.1) (B : Type u)
            (↑(X.unop.unop.1) →₀ (B : Type u))) n) d :
        SymmetricAlgebra (B : Type u) (↑(X.unop.unop.1) →₀ (B : Type u))) =
      ∏ i, SymmetricAlgebra.ι (B : Type u) (↑(X.unop.unop.1) →₀ (B : Type u))
        (Finsupp.single (σ i) 1)) :
    Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp A B κ n X
        ((Stacks.SymPow.basisSymmetricPower
          (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneBasis A B κ X) n) d) =
      Stacks.CommAlgCat.smallPolynomialAugmentationGradedBasis A B κ n X d := by
  have hprod : ∏ i, (MvPolynomial.X (σ i) -
      MvPolynomial.C (Stacks.CommAlgCat.smallSitePoint A B κ X (σ i)) :
      MvPolynomial ↑(X.unop.unop.1) (B : Type u)) ∈
      Stacks.MvPolynomial.augmentationIdeal (Stacks.CommAlgCat.smallSitePoint A B κ X) ^ n :=
    Stacks.prod_mem_pow _ n _ fun i => Stacks.CommAlgCat.smallSiteGen_mem_augmentationIdeal A B κ X (σ i)
  have hsym : ∏ i, SymmetricAlgebra.ι (B : Type u) (↑(X.unop.unop.1) →₀ (B : Type u))
      (Finsupp.single (σ i) 1) ∈
      Stacks.SymPow.symmetricPower n (B : Type u) (↑(X.unop.unop.1) →₀ (B : Type u)) :=
    Stacks.MvPolynomial.prod_ι_mem_symmetricPower n _
  have hlhs := Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp_basis_of_prod A B κ n X d σ hprod h₁
  have hrhs := Stacks.CommAlgCat.smallPolynomialAugmentationGradedBasis_apply_of_prod A B κ n X d σ hsym hprod h₂
  refine (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv A B κ n X).injective ?_
  refine hlhs.trans (Eq.symm ?_)
  exact (congrArg (fun z => Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv A B κ n X z)
    hrhs).trans
    ((Stacks.CommAlgCat.smallPolynomialAugmentationGradedSectionsEquiv A B κ n X).apply_symm_apply _)

/-- **Multiplication carries the monomial basis of `Sym^n_B(𝒦(U)/𝒦²(U))` to the monomial basis
of `𝒦ⁿ(U)/𝒦ⁿ⁺¹(U)`.** -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp_basis (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ))
    (d : {d : ↑(X.unop.unop.1) →₀ ℕ | d.degree = n}) :
    Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp A B κ n X
        ((Stacks.SymPow.basisSymmetricPower
          (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneBasis A B κ X) n) d) =
      Stacks.CommAlgCat.smallPolynomialAugmentationGradedBasis A B κ n X d := by
  obtain ⟨σ, hσ⟩ := Stacks.SymPow.exists_prod_ι_eq_coe_basisSymmetricPower_uniform n d
  have key : ∀ {M : Type u} [AddCommGroup M] [Module (B : Type u) M]
      (b : Module.Basis ↑(X.unop.unop.1) (B : Type u) M) (m : ↑(X.unop.unop.1) → M),
      (∀ s, b s = m s) →
      ((Stacks.SymPow.basisSymmetricPower b n d : Stacks.SymPow.symmetricPower n (B : Type u) M) :
        SymmetricAlgebra (B : Type u) M) =
      ∏ i, SymmetricAlgebra.ι (B : Type u) M (m (σ i)) := fun b m hm =>
    (hσ b).symm.trans (Finset.prod_congr rfl fun i _ => by rw [hm])
  exact Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp_basis_aux A B κ n X d σ
    (key _ (fun s => Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneπ A B κ X
      (Stacks.CommAlgCat.smallPolynomialAugmentationDiffSection A B κ X (Stacks.CommAlgCat.smallSiteVar A B κ X s)))
      (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneBasis_apply A B κ X))
    (key Finsupp.basisSingleOne (fun s => Finsupp.single s 1)
      fun s => congrFun Finsupp.coe_basisSingleOne s)

/-- **Multiplication is bijective over every object.** -/
lemma _root_.Stacks.CommAlgCat.bijective_smallPolynomialAugmentationSymMulApp (n : ℕ)
    (X : ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ)) :
    Function.Bijective (Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp A B κ n X) :=
  Stacks.bijective_of_basis_eq
    (Stacks.SymPow.basisSymmetricPower (Stacks.CommAlgCat.smallPolynomialAugmentationGradedOneBasis A B κ X) n)
    (Stacks.CommAlgCat.smallPolynomialAugmentationGradedBasis A B κ n X)
    (Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp A B κ n X)
    (Stacks.CommAlgCat.smallPolynomialAugmentationSymMulApp_basis A B κ n X)

/-- **`Sym^n_{B̲}(𝒦/𝒦²) ≅ 𝒦ⁿ/𝒦ⁿ⁺¹`**: multiplication in `Ō` is an isomorphism of presheaves of
`B`-modules. -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymMulIso (n : ℕ) :
    Stacks.ChaoticSite.symmetricPowerDiagram (Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ) (B : Type u)
        (Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ 1) n ≅
      Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ n :=
  NatIso.ofComponents
    (fun X => (LinearEquiv.ofBijective _
      (Stacks.CommAlgCat.bijective_smallPolynomialAugmentationSymMulApp A B κ n X)).toModuleIso)
    (fun f => (Stacks.CommAlgCat.smallPolynomialAugmentationSymMul A B κ n).naturality f)

/-- **`𝒦ⁿ/𝒦ⁿ⁺¹ ≅ Sym^n_{B̲}(Ω)`.** The graded pieces of the augmentation filtration of
`Ō = 𝒪 ⊗_A B̲` are the symmetric powers of `Ω = i^*Ω_{𝒪/A}`, as presheaves of `B`-modules on the
small model of the polynomial site. This is the identification the `E₁`-page of Quillen's
spectral sequence rests on in the proof of [Stacks, Tag 08RF].

No hypothesis on `A → B` is needed. -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationGradedSymmetricPowerIso (n : ℕ) :
    Stacks.CommAlgCat.smallPolynomialAugmentationGraded A B κ n ≅
      Stacks.ChaoticSite.symmetricPowerDiagram (Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ) (B : Type u)
        (Stacks.CommAlgCat.smallPolynomialCotangentModulePresheaf A B κ) n :=
  (Stacks.CommAlgCat.smallPolynomialAugmentationSymMulIso A B κ n).symm ≪≫
    (Stacks.symPowDiagramMapIso (Stacks.CommAlgCat.smallPolynomialCotangentGradedIso A B κ) n).symm

/-! ### The short exact sequence `0 → 𝒦ⁿ⁺¹ → 𝒦ⁿ → Sym^n_{B̲}(Ω) → 0` -/


/-- **The short complex `𝒦ⁿ⁺¹ → 𝒦ⁿ → Sym^n_{B̲}(Ω)`** of presheaves of `B`-modules: the inclusion
of the next step of the augmentation filtration, followed by the projection onto the graded piece
read through `CommAlgCat.smallPolynomialAugmentationGradedSymmetricPowerIso`. -/
def _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymmetricPowerShortComplex (n : ℕ) :
    ShortComplex ((Stacks.CommAlgCat.smallBoundedPolynomialSite A B κ)ᵒᵖ ⥤ ModuleCat.{u} (B : Type u)) :=
  ShortComplex.mk (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowIncl A B κ n)
    (Stacks.CommAlgCat.smallPolynomialAugmentationGradedπ A B κ n ≫
      (Stacks.CommAlgCat.smallPolynomialAugmentationGradedSymmetricPowerIso A B κ n).hom)
    (by rw [← Category.assoc, Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowIncl_comp_gradedπ, zero_comp])

/-- **`0 → 𝒦ⁿ⁺¹ → 𝒦ⁿ → Sym^n_{B̲}(Ω) → 0` is exact.** Exactness of a sequence of presheaves of
modules is objectwise; over an object the first map is the inclusion of one submodule of the
sections of `Ō` into another, and the second is the projection onto the quotient, whose kernel is
exactly the first submodule (`CommAlgCat.ker_smallPolynomialAugmentationGradedπ`), composed with
an isomorphism. -/
lemma _root_.Stacks.CommAlgCat.smallPolynomialAugmentationSymmetricPowerShortComplex_shortExact (n : ℕ) :
    (Stacks.CommAlgCat.smallPolynomialAugmentationSymmetricPowerShortComplex A B κ n).ShortExact :=
  Stacks.CategoryTheory.ShortComplex.shortExact_of_app _ fun X => by
    have hbij : Function.Bijective
        (((Stacks.CommAlgCat.smallPolynomialAugmentationGradedSymmetricPowerIso A B κ n).app X).hom) :=
      (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
    refine ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).2 ?_) ?_ ?_
    · intro x₂ hx₂
      have h1 : (Stacks.CommAlgCat.smallPolynomialAugmentationGradedπ A B κ n).app X x₂ = 0 :=
        hbij.1 (hx₂.trans (map_zero _).symm)
      have hker : x₂ ∈ LinearMap.ker
          ((Stacks.CommAlgCat.smallPolynomialAugmentationGradedπ A B κ n).app X).hom := h1
      rw [Stacks.CommAlgCat.ker_smallPolynomialAugmentationGradedπ] at hker
      exact ⟨⟨(Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule A B κ n X).subtype x₂,
        Submodule.mem_comap.1 hker⟩, rfl⟩
    · rw [ModuleCat.mono_iff_injective]
      exact Submodule.inclusion_injective
        (Stacks.CommAlgCat.smallPolynomialAugmentationIdealPowSubmodule_antitone A B κ (Nat.le_succ n) X)
    · rw [ModuleCat.epi_iff_surjective]
      exact hbij.2.comp (Stacks.CommAlgCat.surjective_smallPolynomialAugmentationGradedπ A B κ n X)

end CommAlgCat

end
