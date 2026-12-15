module

public import StacksFrontier.Cotangent.Biderivation
public import StacksFrontier.Cotangent.LichtenbaumSchlessingerRelations
public import StacksFrontier.Cotangent.NaiveComparisonChainMap
public import StacksFrontier.Cotangent.StandardResolutionConormalSquares
public import Mathlib.Tactic.Module

/-!
# The comparison map from the cotangent complex to the Lichtenbaum–Schlessinger complex

Let `P → B` be a polynomial presentation of an `A`-algebra `B` with chosen generators `f_t` of
its kernel `I`, and let `P_• → B` be the standard resolution. Following [Stacks, Tag 09CG] we
choose an `A`-algebra map `ψ : P₀ → P` over `B` and an `A`-linear map `λ : P₁ → F/TrivRel` with

`λ(x y) = ψ(d₀ x) λ(y) + ψ(d₁ y) λ(x)` and `ρ(λ(x)) = ψ(d₀ x) - ψ(d₁ x)`,

the biderivation of Tag 09CF for the bimodule structure on `F/TrivRel` given by
`(ψ ∘ d₀, ψ ∘ d₁)`. From these we obtain the three components

* `dψ ⊗ 1 : Ω_{P₀/A} ⊗ B → Ω_{P/A} ⊗ B`,
* `λ̄ : Ω_{P₁/A} ⊗ B → F ⊗ B`, `dx ↦ λ(x) ⊗ 1`,
* `q : Ω_{P₂/A} ⊗ B → Rel/TrivRel`, `dg ↦ λ(d₀ g - d₁ g + d₂ g)`,

and prove that they form a map of complexes.

## Main definitions

* `Algebra.Extension.cotangentSpaceLift`: the map out of the cotangent space of an extension
  attached to a derivation.
* `Algebra.Presentation.lsSection`: the map `ψ : P₀ → P`.
* `Algebra.Presentation.lsBiderivation`: the map `λ : P₁ → F/TrivRel`.
* `Algebra.Presentation.lsComponentZero`, `lsComponentOne`, `lsComponentTwo`: the three
  components, as linear maps out of the cotangent spaces of `P₀ → B`, `P₁ → B`, `P₂ → B`.

## Main results

* `Algebra.Presentation.lsBiderivation_mul` and
  `Algebra.Presentation.freeQuotientRelationMap_lsBiderivation`: the two properties of `λ`.
* `Algebra.Presentation.lsComponent_square_zero`, `lsComponent_square_one`,
  `lsComponent_square_two`: the three commuting squares of the diagram of the source.

## References

* [Stacks Project, Tag 09CG](https://stacks.math.columbia.edu/tag/09CG)
* [Stacks Project, Tag 09CF](https://stacks.math.columbia.edu/tag/09CF)
-/

@[expose] public section

open CategoryTheory Opposite Simplicial TensorProduct KaehlerDifferential

universe u v w

noncomputable section

/-! ### Maps out of the cotangent space of an extension -/

namespace Algebra.Extension

variable {R : Type*} {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  (E : Algebra.Extension R S) {N : Type*} [AddCommGroup N] [Module S N] [Module R N]
  [IsScalarTower R S N]

/-- The `S`-linear map `S ⊗_P Ω_{P/R} → N`, `s ⊗ dx ↦ s D(x)`, attached to a map `D : P → N`
which is an `R`-derivation for the `P`-module structure of `N` through `P → S`. -/
def _root_.Stacks.Algebra.Extension.cotangentSpaceLift (D : E.Ring → N) (hadd : ∀ x y, D (x + y) = D x + D y)
    (halg : ∀ r : R, D (algebraMap R E.Ring r) = 0)
    (hmul : ∀ x y, D (x * y) = algebraMap E.Ring S x • D y + algebraMap E.Ring S y • D x) :
    E.CotangentSpace →ₗ[S] N := by
  letI : Module E.Ring N := Module.compHom N (algebraMap E.Ring S)
  haveI : IsScalarTower E.Ring S N :=
    ⟨fun x s n => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  haveI : IsScalarTower R E.Ring N :=
    ⟨fun r x n => by
      change algebraMap E.Ring S (r • x) • n = r • (algebraMap E.Ring S x • n)
      rw [Algebra.smul_def, map_mul, mul_smul, ← IsScalarTower.algebraMap_apply,
        algebraMap_smul]⟩
  let δ : Derivation R E.Ring N :=
    { toFun := D
      map_add' := hadd
      map_smul' := fun r x => by
        rw [RingHom.id_apply, Algebra.smul_def, hmul, halg, smul_zero, add_zero]
        change algebraMap E.Ring S (algebraMap R E.Ring r) • D x = r • D x
        rw [← IsScalarTower.algebraMap_apply, algebraMap_smul]
      map_one_eq_zero' := by
        have := hmul 1 1
        rw [mul_one, map_one, one_smul] at this
        simpa using this
      leibniz' := fun x y => by
        change D (x * y) = _
        rw [hmul]
        rfl }
  exact LinearMap.liftBaseChange S δ.liftKaehlerDifferential

/-- `cotangentSpaceLift` sends `s ⊗ dx` to `s • D x`. -/
theorem _root_.Stacks.Algebra.Extension.cotangentSpaceLift_tmul (D : E.Ring → N) (hadd : ∀ x y, D (x + y) = D x + D y)
    (halg : ∀ r : R, D (algebraMap R E.Ring r) = 0)
    (hmul : ∀ x y, D (x * y) = algebraMap E.Ring S x • D y + algebraMap E.Ring S y • D x)
    (s : S) (x : E.Ring) :
    (Stacks.Algebra.Extension.cotangentSpaceLift E D hadd halg hmul (s ⊗ₜ KaehlerDifferential.D R E.Ring x)) = s • D x := by
  simp [Stacks.Algebra.Extension.cotangentSpaceLift]

end Algebra.Extension

namespace Algebra.Presentation

variable {A : Type u} {B : Type (max u v)} [CommRing A] [CommRing B] [Algebra A B]
variable {X T : Type w} (P : Algebra.Presentation A B X T)

/-- The standard resolution of `B` over `A`. -/
local notation "𝒫" => (Stacks.CommAlgCat.standardResolution A (CommAlgCat.of A B))

/-! ### The map `ψ : P₀ → P` -/

/-- **The choice `ψ : P₀ → P`** of [Stacks, Tag 09CG]: the `A`-algebra map `A[B] → P` sending
the variable `[b]` to the chosen preimage `σ(b)` of `b`. -/
def _root_.Stacks.Algebra.Presentation.lsSection : (𝒫).left.obj (op ⦋0⦌) →ₐ[A] P.Ring :=
  (MvPolynomial.aeval P.σ).comp
    (Stacks.CommAlgCat.standardResolutionZeroAlgEquiv A (CommAlgCat.of A B)).toAlgHom

/-- `ψ` lies over `B`. -/
theorem _root_.Stacks.Algebra.Presentation.algebraMap_lsSection (p : (𝒫).left.obj (op ⦋0⦌)) :
    algebraMap P.Ring B ((Stacks.Algebra.Presentation.lsSection P p)) = (𝒫).hom.app (op ⦋0⦌) p := by
  have h : ((IsScalarTower.toAlgHom A P.Ring B).comp (Stacks.Algebra.Presentation.lsSection P)).comp
      (Stacks.CommAlgCat.standardResolutionZeroAlgEquiv A (CommAlgCat.of A B)).symm.toAlgHom =
      ((𝒫).hom.app (op ⦋0⦌)).hom.comp
        (Stacks.CommAlgCat.standardResolutionZeroAlgEquiv A (CommAlgCat.of A B)).symm.toAlgHom := by
    refine MvPolynomial.algHom_ext fun b => ?_
    have e1 : ((IsScalarTower.toAlgHom A P.Ring B).comp (Stacks.Algebra.Presentation.lsSection P)).comp
        (Stacks.CommAlgCat.standardResolutionZeroAlgEquiv A (CommAlgCat.of A B)).symm.toAlgHom
          (MvPolynomial.X b) = algebraMap P.Ring B (P.σ b) := by
      simp [Stacks.Algebra.Presentation.lsSection]
    rw [e1]
    exact (P.toExtension.algebraMap_σ b).trans
      (Stacks.CommAlgCat.standardResolution_augmentation_X A (CommAlgCat.of A B) b).symm
  simpa using congrArg (fun f => f (Stacks.CommAlgCat.standardResolutionZeroAlgEquiv A
    (CommAlgCat.of A B) p)) h

/-! ### The biderivation `λ : P₁ → F/TrivRel` -/

/-- The identification `P₁ = A[P₀]`. -/
abbrev _root_.Stacks.Algebra.Presentation.lsOneEquiv : (𝒫).left.obj (op ⦋1⦌) ≃ₐ[A] MvPolynomial ((𝒫).left.obj (op ⦋0⦌)) A :=
  Stacks.CommAlgCat.standardResolutionSuccAlgEquiv A (CommAlgCat.of A B) 0

/-- The left action `ψ ∘ d₀`, read on `A[P₀]`. -/
def _root_.Stacks.Algebra.Presentation.lsLeft : MvPolynomial ((𝒫).left.obj (op ⦋0⦌)) A →ₐ[A] P.Ring :=
  ((Stacks.Algebra.Presentation.lsSection P).comp ((𝒫).left.δ (0 : Fin 2)).hom).comp (Stacks.Algebra.Presentation.lsOneEquiv (A := A) (B := B)).symm.toAlgHom

/-- The right action `ψ ∘ d₁`, read on `A[P₀]`. -/
def _root_.Stacks.Algebra.Presentation.lsRight : MvPolynomial ((𝒫).left.obj (op ⦋0⦌)) A →ₐ[A] P.Ring :=
  ((Stacks.Algebra.Presentation.lsSection P).comp ((𝒫).left.δ (1 : Fin 2)).hom).comp (Stacks.Algebra.Presentation.lsOneEquiv (A := A) (B := B)).symm.toAlgHom

/-- For `x ∈ P₁`, the difference `ψ(d₀ x) - ψ(d₁ x)` lies in the kernel `I` of `P → B`. -/
theorem _root_.Stacks.Algebra.Presentation.lsSection_δ_sub_mem (x : (𝒫).left.obj (op ⦋1⦌)) :
    (Stacks.Algebra.Presentation.lsSection P ((𝒫).left.δ (0 : Fin 2) x)) - (Stacks.Algebra.Presentation.lsSection P) ((𝒫).left.δ (1 : Fin 2) x) ∈ P.ker := by
  change algebraMap P.Ring B _ = 0
  rw [map_sub, Stacks.Algebra.Presentation.algebraMap_lsSection, Stacks.Algebra.Presentation.algebraMap_lsSection,
    Stacks.CommAlgCat.standardResolution_augmentation_δ, Stacks.CommAlgCat.standardResolution_augmentation_δ,
    sub_self]

/-- The value `λ([q])`: an element of `F` with `ρ = ψ(q) - ψ([ε q])`. -/
def _root_.Stacks.Algebra.Presentation.lsValue (q : (𝒫).left.obj (op ⦋0⦌)) : Stacks.Algebra.Presentation.freeQuotient P :=
  Submodule.Quotient.mk (Stacks.Algebra.Presentation.kerLift P ⟨_, (Stacks.Algebra.Presentation.lsSection_δ_sub_mem P
    (Stacks.CommAlgCat.standardResolutionX A (CommAlgCat.of A B) 0 q))⟩)

/-- `ρ(lsValue q) = lsLeft [q] - lsRight [q]`. -/
theorem _root_.Stacks.Algebra.Presentation.freeQuotientRelationMap_lsValue (q : (𝒫).left.obj (op ⦋0⦌)) :
    Stacks.Algebra.Presentation.freeQuotientRelationMap P ((Stacks.Algebra.Presentation.lsValue P q)) =
      (Stacks.Algebra.Presentation.lsLeft P (MvPolynomial.X q)) - (Stacks.Algebra.Presentation.lsRight P) (MvPolynomial.X q) := by
  rw [Stacks.Algebra.Presentation.lsValue, Stacks.Algebra.Presentation.freeQuotientRelationMap_mk, Stacks.Algebra.Presentation.relationMap_kerLift]
  rfl

/-- The biderivation of Tag 09CF on `A[P₀]`. -/
def _root_.Stacks.Algebra.Presentation.lsBiderivationPoly :
    Stacks.Biderivation A (MvPolynomial ((𝒫).left.obj (op ⦋0⦌)) A)
      (Stacks.Algebra.Presentation.TwistedFreeQuotient P (Stacks.Algebra.Presentation.lsLeft P) (Stacks.Algebra.Presentation.lsRight P)) :=
  (Stacks.Algebra.Presentation.exists_biderivation_twisted P (Stacks.Algebra.Presentation.lsLeft P) (Stacks.Algebra.Presentation.lsRight P) (Stacks.Algebra.Presentation.lsValue P)
    (Stacks.Algebra.Presentation.freeQuotientRelationMap_lsValue P)).choose

/-- **The choice `λ : P₁ → F/TrivRel`** of [Stacks, Tag 09CG]: the `A`-biderivation for the
bimodule structure `(ψ ∘ d₀, ψ ∘ d₁)` whose value on the variable `[q]` of `P₁ = A[P₀]` is an
element of `F` mapping to `ψ(d₀ [q]) - ψ(d₁ [q])`. -/
def _root_.Stacks.Algebra.Presentation.lsBiderivation (x : (𝒫).left.obj (op ⦋1⦌)) : Stacks.Algebra.Presentation.freeQuotient P :=
  Stacks.Algebra.Presentation.TwistedFreeQuotient.equiv P (Stacks.Algebra.Presentation.lsLeft P) (Stacks.Algebra.Presentation.lsRight P) ((Stacks.Algebra.Presentation.lsBiderivationPoly P (Stacks.Algebra.Presentation.lsOneEquiv x)))

/-- `λ` sends the variable `[q]` of `P₁ = A[P₀]` to `lsValue q`. -/
theorem _root_.Stacks.Algebra.Presentation.lsBiderivation_X (q : (𝒫).left.obj (op ⦋0⦌)) :
    (Stacks.Algebra.Presentation.lsBiderivation P (Stacks.CommAlgCat.standardResolutionX A (CommAlgCat.of A B) 0 q)) = (Stacks.Algebra.Presentation.lsValue P q) := by
  have h := (Stacks.Algebra.Presentation.exists_biderivation_twisted P (Stacks.Algebra.Presentation.lsLeft P) (Stacks.Algebra.Presentation.lsRight P) (Stacks.Algebra.Presentation.lsValue P)
    (Stacks.Algebra.Presentation.freeQuotientRelationMap_lsValue P)).choose_spec q
  rw [Stacks.Algebra.Presentation.lsBiderivation, Stacks.CommAlgCat.standardResolutionX, AlgEquiv.apply_symm_apply]
  exact (congrArg (Stacks.Algebra.Presentation.TwistedFreeQuotient.equiv P (Stacks.Algebra.Presentation.lsLeft P) (Stacks.Algebra.Presentation.lsRight P)) h).trans
    (AddEquiv.apply_symm_apply _ _)

/-- `λ` is additive. -/
theorem _root_.Stacks.Algebra.Presentation.lsBiderivation_add (x y : (𝒫).left.obj (op ⦋1⦌)) :
    (Stacks.Algebra.Presentation.lsBiderivation P (x + y)) = (Stacks.Algebra.Presentation.lsBiderivation P x) + (Stacks.Algebra.Presentation.lsBiderivation P y) := by
  simp only [Stacks.Algebra.Presentation.lsBiderivation, map_add]

/-- `λ` is `A`-linear. -/
theorem _root_.Stacks.Algebra.Presentation.lsBiderivation_smul (a : A) (x : (𝒫).left.obj (op ⦋1⦌)) :
    (Stacks.Algebra.Presentation.lsBiderivation P (a • x)) = a • (Stacks.Algebra.Presentation.lsBiderivation P) x := by
  rw [Stacks.Algebra.Presentation.lsBiderivation, map_smul]
  exact ((Stacks.Algebra.Presentation.lsBiderivationPoly P).toLinearMap.map_smul a _).symm ▸ rfl

/-- **The first property of `λ`**: `λ(x y) = ψ(d₀ x) λ(y) + ψ(d₁ y) λ(x)`. -/
theorem _root_.Stacks.Algebra.Presentation.lsBiderivation_mul (x y : (𝒫).left.obj (op ⦋1⦌)) :
    (Stacks.Algebra.Presentation.lsBiderivation P (x * y)) =
      (Stacks.Algebra.Presentation.lsSection P ((𝒫).left.δ (0 : Fin 2) x)) • (Stacks.Algebra.Presentation.lsBiderivation P) y +
        (Stacks.Algebra.Presentation.lsSection P ((𝒫).left.δ (1 : Fin 2) y)) • (Stacks.Algebra.Presentation.lsBiderivation P) x := by
  rw [Stacks.Algebra.Presentation.lsBiderivation, map_mul]
  have h := (Stacks.Algebra.Presentation.lsBiderivationPoly P).leibniz (Stacks.Algebra.Presentation.lsOneEquiv x) (Stacks.Algebra.Presentation.lsOneEquiv y)
  have h' : (Stacks.Algebra.Presentation.lsBiderivationPoly P (Stacks.Algebra.Presentation.lsOneEquiv x * Stacks.Algebra.Presentation.lsOneEquiv y)) =
      (Stacks.Algebra.Presentation.lsBiderivationPoly P).toLinearMap (Stacks.Algebra.Presentation.lsOneEquiv x * Stacks.Algebra.Presentation.lsOneEquiv y) := rfl
  rw [h', h, map_add, Stacks.Algebra.Presentation.TwistedFreeQuotient.equiv_smul, Stacks.Algebra.Presentation.TwistedFreeQuotient.equiv_op_smul]
  simp only [Stacks.Algebra.Presentation.lsLeft, Stacks.Algebra.Presentation.lsRight, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  rfl

/-- `λ(1) = 0`. -/
theorem _root_.Stacks.Algebra.Presentation.lsBiderivation_one : (Stacks.Algebra.Presentation.lsBiderivation P 1) = 0 := by
  have h := (Stacks.Algebra.Presentation.lsBiderivation_mul P 1 1)
  simp only [mul_one, map_one, one_smul] at h
  exact add_eq_left.1 h.symm

/-- `λ` vanishes on the image of `A`. -/
theorem _root_.Stacks.Algebra.Presentation.lsBiderivation_algebraMap (a : A) :
    (Stacks.Algebra.Presentation.lsBiderivation P (algebraMap A ((𝒫).left.obj (op ⦋1⦌)) a)) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, Stacks.Algebra.Presentation.lsBiderivation_smul, Stacks.Algebra.Presentation.lsBiderivation_one, smul_zero]

/-- **The second property of `λ`**: `ρ(λ(x)) = ψ(d₀ x) - ψ(d₁ x)`. -/
theorem _root_.Stacks.Algebra.Presentation.freeQuotientRelationMap_lsBiderivation (x : (𝒫).left.obj (op ⦋1⦌)) :
    Stacks.Algebra.Presentation.freeQuotientRelationMap P ((Stacks.Algebra.Presentation.lsBiderivation P x)) =
      (Stacks.Algebra.Presentation.lsSection P ((𝒫).left.δ (0 : Fin 2) x)) - (Stacks.Algebra.Presentation.lsSection P) ((𝒫).left.δ (1 : Fin 2) x) := by
  obtain ⟨y, rfl⟩ := (Stacks.Algebra.Presentation.lsOneEquiv (A := A) (B := B)).symm.surjective x
  induction y using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Stacks.Algebra.Presentation.lsBiderivation_algebraMap, map_zero]
    simp
  | add p q hp hq =>
    rw [map_add, Stacks.Algebra.Presentation.lsBiderivation_add, map_add, hp, hq, map_add, map_add, map_add, map_add]
    abel
  | mul_X p q hp =>
    have hw : (Stacks.Algebra.Presentation.lsOneEquiv (A := A) (B := B)).symm (MvPolynomial.X q) =
        Stacks.CommAlgCat.standardResolutionX A (CommAlgCat.of A B) 0 q := rfl
    have hl : (Stacks.Algebra.Presentation.lsLeft P (MvPolynomial.X q)) =
        (Stacks.Algebra.Presentation.lsSection P ((𝒫).left.δ (0 : Fin 2) (Stacks.CommAlgCat.standardResolutionX A
          (CommAlgCat.of A B) 0 q))) := rfl
    have hr : (Stacks.Algebra.Presentation.lsRight P (MvPolynomial.X q)) =
        (Stacks.Algebra.Presentation.lsSection P ((𝒫).left.δ (1 : Fin 2) (Stacks.CommAlgCat.standardResolutionX A
          (CommAlgCat.of A B) 0 q))) := rfl
    rw [map_mul, hw, Stacks.Algebra.Presentation.lsBiderivation_mul, map_add, map_smul, map_smul, hp, Stacks.Algebra.Presentation.lsBiderivation_X,
      Stacks.Algebra.Presentation.freeQuotientRelationMap_lsValue, hl, hr, map_mul, map_mul, map_mul, map_mul, smul_eq_mul,
      smul_eq_mul]
    ring

/-! ### The three components -/

/-- The presentation `P_n → B` given by a term of the standard resolution. -/
local notation "𝓔" n => (Stacks.CommAlgCat.standardResolutionExtension A (CommAlgCat.of A B) n)

omit P in
/-- The structure map `P_n → B` of the presentation `𝓔 n` is the augmentation of the standard
resolution in degree `n`. -/
theorem _root_.Stacks.Algebra.Presentation.lsExt_algebraMap (n : ℕ) (x : (𝓔 n).Ring) :
    algebraMap (𝓔 n).Ring B x = (𝒫).hom.app (op ⦋n⦌) x := rfl

/-- The derivation `x ↦ 1 ⊗ d ψ(x)` of `P₀`. -/
def _root_.Stacks.Algebra.Presentation.lsDerivZero (x : (𝒫).left.obj (op ⦋0⦌)) : B ⊗[P.Ring] Ω[P.Ring⁄A] :=
  (1 : B) ⊗ₜ D A P.Ring ((Stacks.Algebra.Presentation.lsSection P x))

/-- `lsDerivZero` is additive. -/
theorem _root_.Stacks.Algebra.Presentation.lsDerivZero_add (x y : (𝒫).left.obj (op ⦋0⦌)) :
    (Stacks.Algebra.Presentation.lsDerivZero P (x + y)) = (Stacks.Algebra.Presentation.lsDerivZero P x) + (Stacks.Algebra.Presentation.lsDerivZero P y) := by
  rw [Stacks.Algebra.Presentation.lsDerivZero, map_add, map_add, tmul_add]; rfl

/-- `lsDerivZero` vanishes on the image of `A`. -/
theorem _root_.Stacks.Algebra.Presentation.lsDerivZero_algebraMap (a : A) :
    (Stacks.Algebra.Presentation.lsDerivZero P (algebraMap A ((𝒫).left.obj (op ⦋0⦌)) a)) = 0 := by
  rw [Stacks.Algebra.Presentation.lsDerivZero, AlgHom.commutes, Derivation.map_algebraMap, tmul_zero]

/-- The Leibniz rule for `lsDerivZero`, for the `P₀`-module structure through `P₀ → B`. -/
theorem _root_.Stacks.Algebra.Presentation.lsDerivZero_mul (x y : (𝒫).left.obj (op ⦋0⦌)) :
    (Stacks.Algebra.Presentation.lsDerivZero P (x * y)) =
      Stacks.CommAlgCat.standardResolutionAugmentationHom A (CommAlgCat.of A B) (op ⦋0⦌) x •
      (Stacks.Algebra.Presentation.lsDerivZero P) y +
      Stacks.CommAlgCat.standardResolutionAugmentationHom A (CommAlgCat.of A B) (op ⦋0⦌) y •
        (Stacks.Algebra.Presentation.lsDerivZero P) x := by
  rw [Stacks.Algebra.Presentation.lsDerivZero, map_mul, Derivation.leibniz, tmul_add, Stacks.Algebra.Presentation.tmul_smul_eq_algebraMap_smul,
    Stacks.Algebra.Presentation.tmul_smul_eq_algebraMap_smul, Stacks.Algebra.Presentation.algebraMap_lsSection, Stacks.Algebra.Presentation.algebraMap_lsSection]
  rfl

/-- **The degree `0` component** `dψ ⊗ 1 : Ω_{P₀/A} ⊗ B → Ω_{P/A} ⊗ B`. -/
def _root_.Stacks.Algebra.Presentation.lsComponentZero : (𝓔 0).CotangentSpace →ₗ[B] B ⊗[P.Ring] Ω[P.Ring⁄A] :=
  (Stacks.Algebra.Extension.cotangentSpaceLift (𝓔 0) (Stacks.Algebra.Presentation.lsDerivZero P) (Stacks.Algebra.Presentation.lsDerivZero_add P) (Stacks.Algebra.Presentation.lsDerivZero_algebraMap P)
    (Stacks.Algebra.Presentation.lsDerivZero_mul P))

/-- `lsComponentZero` sends `1 ⊗ dx` to `1 ⊗ dψ(x)`. -/
theorem _root_.Stacks.Algebra.Presentation.lsComponentZero_tmul (x : (𝒫).left.obj (op ⦋0⦌)) :
    (Stacks.Algebra.Presentation.lsComponentZero P ((1 : B) ⊗ₜ[(𝓔 0).Ring] D A (𝓔 0).Ring x)) = (Stacks.Algebra.Presentation.lsDerivZero P x) :=
  (Stacks.Algebra.Extension.cotangentSpaceLift_tmul _ _ _ _ _ _ _).trans (one_smul _ _)

/-- The derivation `x ↦ λ(x) ⊗ 1` of `P₁`. -/
def _root_.Stacks.Algebra.Presentation.lsDerivOne (x : (𝒫).left.obj (op ⦋1⦌)) : B ⊗[P.Ring] (T →₀ P.Ring) :=
  Stacks.Algebra.Presentation.freeQuotientToTensor P ((Stacks.Algebra.Presentation.lsBiderivation P x))

/-- `lsDerivOne` is additive. -/
theorem _root_.Stacks.Algebra.Presentation.lsDerivOne_add (x y : (𝒫).left.obj (op ⦋1⦌)) :
    (Stacks.Algebra.Presentation.lsDerivOne P (x + y)) = (Stacks.Algebra.Presentation.lsDerivOne P x) + (Stacks.Algebra.Presentation.lsDerivOne P y) := by
  rw [Stacks.Algebra.Presentation.lsDerivOne, Stacks.Algebra.Presentation.lsBiderivation_add, map_add]; rfl

/-- `lsDerivOne` vanishes on the image of `A`. -/
theorem _root_.Stacks.Algebra.Presentation.lsDerivOne_algebraMap (a : A) :
    (Stacks.Algebra.Presentation.lsDerivOne P (algebraMap A ((𝒫).left.obj (op ⦋1⦌)) a)) = 0 := by
  rw [Stacks.Algebra.Presentation.lsDerivOne, Stacks.Algebra.Presentation.lsBiderivation_algebraMap, map_zero]

/-- The Leibniz rule for `lsDerivOne`, for the `P₁`-module structure through `P₁ → B`. -/
theorem _root_.Stacks.Algebra.Presentation.lsDerivOne_mul (x y : (𝒫).left.obj (op ⦋1⦌)) :
    (Stacks.Algebra.Presentation.lsDerivOne P (x * y)) =
      Stacks.CommAlgCat.standardResolutionAugmentationHom A (CommAlgCat.of A B) (op ⦋1⦌) x •
      (Stacks.Algebra.Presentation.lsDerivOne P) y +
      Stacks.CommAlgCat.standardResolutionAugmentationHom A (CommAlgCat.of A B) (op ⦋1⦌) y •
        (Stacks.Algebra.Presentation.lsDerivOne P) x := by
  rw [Stacks.Algebra.Presentation.lsDerivOne, Stacks.Algebra.Presentation.lsBiderivation_mul, map_add, Stacks.Algebra.Presentation.freeQuotientToTensor_smul,
    Stacks.Algebra.Presentation.freeQuotientToTensor_smul, Stacks.Algebra.Presentation.algebraMap_lsSection, Stacks.Algebra.Presentation.algebraMap_lsSection,
    Stacks.CommAlgCat.standardResolution_augmentation_δ, Stacks.CommAlgCat.standardResolution_augmentation_δ]
  rfl

/-- **The degree `-1` component** `λ̄ : Ω_{P₁/A} ⊗ B → F ⊗ B`, `dx ↦ λ(x) ⊗ 1`. -/
def _root_.Stacks.Algebra.Presentation.lsComponentOne : (𝓔 1).CotangentSpace →ₗ[B] B ⊗[P.Ring] (T →₀ P.Ring) :=
  (Stacks.Algebra.Extension.cotangentSpaceLift (𝓔 1) (Stacks.Algebra.Presentation.lsDerivOne P) (Stacks.Algebra.Presentation.lsDerivOne_add P) (Stacks.Algebra.Presentation.lsDerivOne_algebraMap P)
    (Stacks.Algebra.Presentation.lsDerivOne_mul P))

/-- `lsComponentOne` sends `1 ⊗ dx` to `λ(x) ⊗ 1`. -/
theorem _root_.Stacks.Algebra.Presentation.lsComponentOne_tmul (x : (𝒫).left.obj (op ⦋1⦌)) :
    (Stacks.Algebra.Presentation.lsComponentOne P ((1 : B) ⊗ₜ[(𝓔 1).Ring] D A (𝓔 1).Ring x)) = (Stacks.Algebra.Presentation.lsDerivOne P x) :=
  (Stacks.Algebra.Extension.cotangentSpaceLift_tmul _ _ _ _ _ _ _).trans (one_smul _ _)

/-! ### The degree `-2` component -/

omit P in
/-- The simplicial identities `d₀ d₁ = d₀ d₀`, `d₀ d₂ = d₁ d₀` and `d₁ d₂ = d₁ d₁` among the
faces `P₂ → P₁ → P₀`. -/
theorem _root_.Stacks.Algebra.Presentation.δ_δ_identities (g : (𝒫).left.obj (op ⦋2⦌)) :
    (𝒫).left.δ (0 : Fin 2) ((𝒫).left.δ (1 : Fin 3) g) =
        (𝒫).left.δ (0 : Fin 2) ((𝒫).left.δ (0 : Fin 3) g) ∧
      (𝒫).left.δ (0 : Fin 2) ((𝒫).left.δ (2 : Fin 3) g) =
        (𝒫).left.δ (1 : Fin 2) ((𝒫).left.δ (0 : Fin 3) g) ∧
      (𝒫).left.δ (1 : Fin 2) ((𝒫).left.δ (2 : Fin 3) g) =
        (𝒫).left.δ (1 : Fin 2) ((𝒫).left.δ (1 : Fin 3) g) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Stacks.CommAlgCat.apply_of_comp_eq
      ((𝒫).left.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl) g).trans
      (CommAlgCat.comp_apply _ _ _)
  · exact (Stacks.CommAlgCat.apply_of_comp_eq
      ((𝒫).left.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)) g).trans
      (CommAlgCat.comp_apply _ _ _)
  · exact (Stacks.CommAlgCat.apply_of_comp_eq
      ((𝒫).left.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl) g).trans
      (CommAlgCat.comp_apply _ _ _)

/-- `ρ(λ(d₀ g - d₁ g + d₂ g)) = 0`: the value of `λ` on a boundary is a relation. -/
theorem _root_.Stacks.Algebra.Presentation.freeQuotientRelationMap_lsBiderivation_faceSumTwo (g : (𝒫).left.obj (op ⦋2⦌)) :
    Stacks.Algebra.Presentation.freeQuotientRelationMap P ((Stacks.Algebra.Presentation.lsBiderivation P (Stacks.CommAlgCat.faceSumTwo A _ g))) = 0 := by
  obtain ⟨h1, h2, h3⟩ := Stacks.Algebra.Presentation.δ_δ_identities (A := A) (B := B) g
  rw [Stacks.Algebra.Presentation.freeQuotientRelationMap_lsBiderivation, Stacks.CommAlgCat.faceSumTwo_apply]
  simp only [map_add, map_sub, h1, h2, h3]
  abel

/-- The twisted Leibniz rule on boundaries:
`λ(∂(g h)) = ψ(d₀ d₀ g) λ(∂ h) + ψ(d₁ d₂ h) λ(∂ g)` for `∂ = d₀ - d₁ + d₂`. -/
theorem _root_.Stacks.Algebra.Presentation.lsBiderivation_faceSumTwo_mul (g h : (𝒫).left.obj (op ⦋2⦌)) :
    (Stacks.Algebra.Presentation.lsBiderivation P (Stacks.CommAlgCat.faceSumTwo A _ (g * h))) =
      (Stacks.Algebra.Presentation.lsSection P ((𝒫).left.δ (0 : Fin 2) ((𝒫).left.δ (0 : Fin 3) g))) •
          (Stacks.Algebra.Presentation.lsBiderivation P) (Stacks.CommAlgCat.faceSumTwo A _ h) +
        (Stacks.Algebra.Presentation.lsSection P ((𝒫).left.δ (1 : Fin 2) ((𝒫).left.δ (2 : Fin 3) h))) •
          (Stacks.Algebra.Presentation.lsBiderivation P) (Stacks.CommAlgCat.faceSumTwo A _ g) := by
  obtain ⟨g1, g2, g3⟩ := Stacks.Algebra.Presentation.δ_δ_identities (A := A) (B := B) g
  obtain ⟨k1, k2, k3⟩ := Stacks.Algebra.Presentation.δ_δ_identities (A := A) (B := B) h
  have hc := Stacks.Algebra.Presentation.freeQuotientRelationMap_smul_comm P
    ((Stacks.Algebra.Presentation.lsBiderivation P ((𝒫).left.δ (0 : Fin 3) g))) ((Stacks.Algebra.Presentation.lsBiderivation P ((𝒫).left.δ (2 : Fin 3) h)))
  rw [Stacks.Algebra.Presentation.freeQuotientRelationMap_lsBiderivation, Stacks.Algebra.Presentation.freeQuotientRelationMap_lsBiderivation, k2,
    sub_smul, sub_smul] at hc
  simp only [Stacks.CommAlgCat.faceSumTwo_apply, map_mul, Stacks.Algebra.Presentation.lsBiderivation_add, Stacks.Algebra.Presentation.lsBiderivation_mul,
    smul_add, g2, k3]
  have e : ∀ x y : (𝒫).left.obj (op ⦋1⦌),
      (Stacks.Algebra.Presentation.lsBiderivation P (x - y)) = (Stacks.Algebra.Presentation.lsBiderivation P x) - (Stacks.Algebra.Presentation.lsBiderivation P) y :=
    (AddMonoidHom.mk' _ (Stacks.Algebra.Presentation.lsBiderivation_add P)).map_sub
  simp only [e, Stacks.Algebra.Presentation.lsBiderivation_mul, smul_sub, g1]
  simp only [k3] at hc
  linear_combination (norm := module) hc

/-- The relation `λ(d₀ g - d₁ g + d₂ g)` modulo trivial relations. -/
def _root_.Stacks.Algebra.Presentation.lsRelation (g : (𝒫).left.obj (op ⦋2⦌)) : Stacks.Algebra.Presentation.relationQuotient P :=
  (Stacks.Algebra.Presentation.exists_relationQuotientToFree_eq P _
    ((Stacks.Algebra.Presentation.freeQuotientRelationMap_lsBiderivation_faceSumTwo P g))).choose

/-- The image of `lsRelation g` in `F/TrivRel` is `λ(d₀ g - d₁ g + d₂ g)`. -/
theorem _root_.Stacks.Algebra.Presentation.relationQuotientToFree_lsRelation (g : (𝒫).left.obj (op ⦋2⦌)) :
    Stacks.Algebra.Presentation.relationQuotientToFree P ((Stacks.Algebra.Presentation.lsRelation P g)) = (Stacks.Algebra.Presentation.lsBiderivation P (Stacks.CommAlgCat.faceSumTwo A _ g)) :=
  (Stacks.Algebra.Presentation.exists_relationQuotientToFree_eq P _
    ((Stacks.Algebra.Presentation.freeQuotientRelationMap_lsBiderivation_faceSumTwo P g))).choose_spec

/-- `lsRelation g` is the unique element of `Rel/TrivRel` whose image in `F/TrivRel` is
`λ(d₀ g - d₁ g + d₂ g)`. -/
theorem _root_.Stacks.Algebra.Presentation.lsRelation_eq_iff (g : (𝒫).left.obj (op ⦋2⦌)) (r : Stacks.Algebra.Presentation.relationQuotient P) :
    (Stacks.Algebra.Presentation.lsRelation P g) = r ↔
      Stacks.Algebra.Presentation.relationQuotientToFree P r = (Stacks.Algebra.Presentation.lsBiderivation P (Stacks.CommAlgCat.faceSumTwo A _ g)) := by
  rw [← Stacks.Algebra.Presentation.relationQuotientToFree_lsRelation]
  exact ⟨fun h => h ▸ rfl, fun h => Stacks.Algebra.Presentation.relationQuotientToFree_injective P h.symm⟩

/-- `lsRelation` is additive. -/
theorem _root_.Stacks.Algebra.Presentation.lsRelation_add (g h : (𝒫).left.obj (op ⦋2⦌)) :
    (Stacks.Algebra.Presentation.lsRelation P (g + h)) = (Stacks.Algebra.Presentation.lsRelation P g) + (Stacks.Algebra.Presentation.lsRelation P h) := by
  rw [Stacks.Algebra.Presentation.lsRelation_eq_iff, map_add, Stacks.Algebra.Presentation.relationQuotientToFree_lsRelation,
    Stacks.Algebra.Presentation.relationQuotientToFree_lsRelation, map_add, Stacks.Algebra.Presentation.lsBiderivation_add]

/-- `lsRelation` vanishes on the image of `A`. -/
theorem _root_.Stacks.Algebra.Presentation.lsRelation_algebraMap (a : A) :
    (Stacks.Algebra.Presentation.lsRelation P (algebraMap A ((𝒫).left.obj (op ⦋2⦌)) a)) = 0 := by
  rw [Stacks.Algebra.Presentation.lsRelation_eq_iff, map_zero, Stacks.CommAlgCat.faceSumTwo_apply]
  have hc : ∀ i : Fin 3, (𝒫).left.δ i (algebraMap A ((𝒫).left.obj (op ⦋2⦌)) a) =
      algebraMap A ((𝒫).left.obj (op ⦋1⦌)) a := fun i => ((𝒫).left.δ i).hom.commutes a
  rw [hc, hc, hc, sub_self, zero_add, Stacks.Algebra.Presentation.lsBiderivation_algebraMap]

/-- The twisted Leibniz rule for `lsRelation`:
`q(g h) = ψ(d₀ d₀ g) q(h) + ψ(d₁ d₂ h) q(g)`. -/
theorem _root_.Stacks.Algebra.Presentation.lsRelation_mul (g h : (𝒫).left.obj (op ⦋2⦌)) :
    (Stacks.Algebra.Presentation.lsRelation P (g * h)) =
      (Stacks.Algebra.Presentation.lsSection P ((𝒫).left.δ (0 : Fin 2) ((𝒫).left.δ (0 : Fin 3) g))) • (Stacks.Algebra.Presentation.lsRelation P) h +
        (Stacks.Algebra.Presentation.lsSection P ((𝒫).left.δ (1 : Fin 2) ((𝒫).left.δ (2 : Fin 3) h))) • (Stacks.Algebra.Presentation.lsRelation P) g := by
  rw [Stacks.Algebra.Presentation.lsRelation_eq_iff, map_add, map_smul, map_smul, Stacks.Algebra.Presentation.relationQuotientToFree_lsRelation,
    Stacks.Algebra.Presentation.relationQuotientToFree_lsRelation, Stacks.Algebra.Presentation.lsBiderivation_faceSumTwo_mul]

/-- The derivation `g ↦ 1 ⊗ λ(d₀ g - d₁ g + d₂ g)` of `P₂`. -/
def _root_.Stacks.Algebra.Presentation.lsDerivTwo (g : (𝒫).left.obj (op ⦋2⦌)) : B ⊗[P.Ring] Stacks.Algebra.Presentation.relationQuotient P :=
  (1 : B) ⊗ₜ (Stacks.Algebra.Presentation.lsRelation P) g

/-- `lsDerivTwo` is additive. -/
theorem _root_.Stacks.Algebra.Presentation.lsDerivTwo_add (x y : (𝒫).left.obj (op ⦋2⦌)) :
    (Stacks.Algebra.Presentation.lsDerivTwo P (x + y)) = (Stacks.Algebra.Presentation.lsDerivTwo P x) + (Stacks.Algebra.Presentation.lsDerivTwo P y) := by
  rw [Stacks.Algebra.Presentation.lsDerivTwo, Stacks.Algebra.Presentation.lsRelation_add, tmul_add]; rfl

/-- `lsDerivTwo` vanishes on the image of `A`. -/
theorem _root_.Stacks.Algebra.Presentation.lsDerivTwo_algebraMap (a : A) :
    (Stacks.Algebra.Presentation.lsDerivTwo P (algebraMap A ((𝒫).left.obj (op ⦋2⦌)) a)) = 0 := by
  rw [Stacks.Algebra.Presentation.lsDerivTwo, Stacks.Algebra.Presentation.lsRelation_algebraMap, tmul_zero]

/-- The Leibniz rule for `lsDerivTwo`, for the `P₂`-module structure through `P₂ → B`. -/
theorem _root_.Stacks.Algebra.Presentation.lsDerivTwo_mul (x y : (𝒫).left.obj (op ⦋2⦌)) :
    (Stacks.Algebra.Presentation.lsDerivTwo P (x * y)) =
      Stacks.CommAlgCat.standardResolutionAugmentationHom A (CommAlgCat.of A B) (op ⦋2⦌) x •
        (Stacks.Algebra.Presentation.lsDerivTwo P) y +
      Stacks.CommAlgCat.standardResolutionAugmentationHom A (CommAlgCat.of A B) (op ⦋2⦌) y •
        (Stacks.Algebra.Presentation.lsDerivTwo P) x := by
  rw [Stacks.Algebra.Presentation.lsDerivTwo, Stacks.Algebra.Presentation.lsRelation_mul, tmul_add, Stacks.Algebra.Presentation.tmul_smul_eq_algebraMap_smul,
    Stacks.Algebra.Presentation.tmul_smul_eq_algebraMap_smul, Stacks.Algebra.Presentation.algebraMap_lsSection, Stacks.Algebra.Presentation.algebraMap_lsSection,
    Stacks.CommAlgCat.standardResolution_augmentation_δ, Stacks.CommAlgCat.standardResolution_augmentation_δ,
    Stacks.CommAlgCat.standardResolution_augmentation_δ, Stacks.CommAlgCat.standardResolution_augmentation_δ]
  rfl

/-- **The degree `-2` component** `q : Ω_{P₂/A} ⊗ B → Rel/TrivRel`,
`dg ↦ λ(d₀ g - d₁ g + d₂ g)`. -/
def _root_.Stacks.Algebra.Presentation.lsComponentTwo : (𝓔 2).CotangentSpace →ₗ[B] B ⊗[P.Ring] Stacks.Algebra.Presentation.relationQuotient P :=
  (Stacks.Algebra.Extension.cotangentSpaceLift (𝓔 2) (Stacks.Algebra.Presentation.lsDerivTwo P) (Stacks.Algebra.Presentation.lsDerivTwo_add P) (Stacks.Algebra.Presentation.lsDerivTwo_algebraMap P)
    (Stacks.Algebra.Presentation.lsDerivTwo_mul P))

/-- `lsComponentTwo` sends `1 ⊗ dg` to `1 ⊗ lsRelation g`. -/
theorem _root_.Stacks.Algebra.Presentation.lsComponentTwo_tmul (x : (𝒫).left.obj (op ⦋2⦌)) :
    (Stacks.Algebra.Presentation.lsComponentTwo P ((1 : B) ⊗ₜ[(𝓔 2).Ring] D A (𝓔 2).Ring x)) = (Stacks.Algebra.Presentation.lsDerivTwo P x) :=
  (Stacks.Algebra.Extension.cotangentSpaceLift_tmul _ _ _ _ _ _ _).trans (one_smul _ _)

/-! ### The commuting squares -/

omit P in
/-- The map of cotangent spaces induced by the face `dᵢ : P_{n+1} → P_n` sends `1 ⊗ dx` to
`1 ⊗ d(dᵢ x)`. -/
theorem _root_.Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul (n : ℕ) (i : Fin (n + 2))
    (x : (𝒫).left.obj (op ⦋n + 1⦌)) :
    Algebra.Extension.CotangentSpace.map
        (Stacks.CommAlgCat.standardResolutionExtensionFace A (CommAlgCat.of A B) n i)
        ((1 : B) ⊗ₜ[(𝓔 (n + 1)).Ring] D A (𝓔 (n + 1)).Ring x) =
      (1 : B) ⊗ₜ[(𝓔 n).Ring] D A (𝓔 n).Ring ((𝒫).left.δ i x) :=
  (Algebra.Extension.CotangentSpace.map_tmul _ _ _).trans
    (congrArg (· ⊗ₜ[(𝓔 n).Ring] D A (𝓔 n).Ring ((𝒫).left.δ i x)) (map_one _))

/-- **The square in degrees `-1, 0`**: `d_L ∘ λ̄ = (dψ ⊗ 1) ∘ (d₀ - d₁)`. -/
theorem _root_.Stacks.Algebra.Presentation.lsComponent_square_zero :
    Stacks.Algebra.Presentation.relationDifferentialB P ∘ₗ (Stacks.Algebra.Presentation.lsComponentOne P) =
      (Stacks.Algebra.Presentation.lsComponentZero P) ∘ₗ
        (Algebra.Extension.CotangentSpace.map
            (Stacks.CommAlgCat.standardResolutionExtensionFace A (CommAlgCat.of A B) 0 0) -
          Algebra.Extension.CotangentSpace.map
            (Stacks.CommAlgCat.standardResolutionExtensionFace A (CommAlgCat.of A B) 0 1)) := by
  refine Stacks.Algebra.Extension.cotangentSpace_hom_ext _ _ _
    fun (x : (𝒫).left.obj (op ⦋1⦌)) => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply, Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul,
    Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul, map_sub, Stacks.Algebra.Presentation.lsComponentOne_tmul, Stacks.Algebra.Presentation.lsComponentZero_tmul,
    Stacks.Algebra.Presentation.lsComponentZero_tmul, Stacks.Algebra.Presentation.lsDerivOne, Stacks.Algebra.Presentation.relationDifferentialB_freeQuotientToTensor,
    Stacks.Algebra.Presentation.freeQuotientRelationMap_lsBiderivation, Stacks.Algebra.Presentation.lsDerivZero, Stacks.Algebra.Presentation.lsDerivZero, map_sub, tmul_sub]

/-- `λ(x - y) = λ(x) - λ(y)`. -/
theorem _root_.Stacks.Algebra.Presentation.lsBiderivation_sub (x y : (𝒫).left.obj (op ⦋1⦌)) :
    (Stacks.Algebra.Presentation.lsBiderivation P (x - y)) = (Stacks.Algebra.Presentation.lsBiderivation P x) - (Stacks.Algebra.Presentation.lsBiderivation P) y := by
  exact (AddMonoidHom.mk' _ (Stacks.Algebra.Presentation.lsBiderivation_add P)).map_sub x y

/-- **The square in degrees `-2, -1`**: `d_L ∘ q = λ̄ ∘ (d₀ - d₁ + d₂)`. -/
theorem _root_.Stacks.Algebra.Presentation.lsComponent_square_one :
    letI := Stacks.Algebra.Presentation.relationModule P
    Stacks.Algebra.Presentation.relationBoundary P ∘ₗ (Stacks.Algebra.Presentation.lsComponentTwo P) =
      (Stacks.Algebra.Presentation.lsComponentOne P) ∘ₗ
        (Algebra.Extension.CotangentSpace.map
            (Stacks.CommAlgCat.standardResolutionExtensionFace A (CommAlgCat.of A B) 1 0) -
          Algebra.Extension.CotangentSpace.map
            (Stacks.CommAlgCat.standardResolutionExtensionFace A (CommAlgCat.of A B) 1 1) +
          Algebra.Extension.CotangentSpace.map
            (Stacks.CommAlgCat.standardResolutionExtensionFace A (CommAlgCat.of A B) 1 2)) := by
  let := Stacks.Algebra.Presentation.relationModule P
  refine Stacks.Algebra.Extension.cotangentSpace_hom_ext _ _ _
    fun (x : (𝒫).left.obj (op ⦋2⦌)) => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul, Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul, Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul,
    map_add, map_sub, Stacks.Algebra.Presentation.lsComponentOne_tmul, Stacks.Algebra.Presentation.lsComponentOne_tmul, Stacks.Algebra.Presentation.lsComponentOne_tmul,
    Stacks.Algebra.Presentation.lsComponentTwo_tmul, Stacks.Algebra.Presentation.lsDerivTwo, Stacks.Algebra.Presentation.relationBoundary_tmul_one, Stacks.Algebra.Presentation.relationQuotientToFree_lsRelation,
    Stacks.Algebra.Presentation.lsDerivOne, Stacks.Algebra.Presentation.lsDerivOne, Stacks.Algebra.Presentation.lsDerivOne, ← map_sub, ← map_add, Stacks.CommAlgCat.faceSumTwo_apply,
    Stacks.Algebra.Presentation.lsBiderivation_add, Stacks.Algebra.Presentation.lsBiderivation_sub]

omit P in
/-- `d ∘ d = 0` from simplicial degree three to one. -/
theorem _root_.Stacks.Algebra.Presentation.faceSumTwo_faceSumThree (h : (𝒫).left.obj (op ⦋3⦌)) :
    Stacks.CommAlgCat.faceSumTwo A _ ((𝒫).left.δ (0 : Fin 4) h - (𝒫).left.δ (1 : Fin 4) h +
      (𝒫).left.δ (2 : Fin 4) h - (𝒫).left.δ (3 : Fin 4) h) = 0 := by
  have hdd := congrArg (fun f => f h)
    ((Stacks.CommAlgCat.standardResolutionMooreComplex.{u, v} A (CommAlgCat.of A B)).d_comp_d 3 2 1)
  simp only [CategoryTheory.comp_apply] at hdd
  have hd32 : (Stacks.CommAlgCat.standardResolutionMooreComplex.{u, v} A (CommAlgCat.of A B)).d 3 2 =
      (Stacks.CommAlgCat.standardResolutionSimplicialAddCommGrp.{u, v} A (CommAlgCat.of A B)).δ 0 -
          (Stacks.CommAlgCat.standardResolutionSimplicialAddCommGrp.{u, v} A (CommAlgCat.of A B)).δ 1 +
        (Stacks.CommAlgCat.standardResolutionSimplicialAddCommGrp.{u, v} A (CommAlgCat.of A B)).δ 2 -
          (Stacks.CommAlgCat.standardResolutionSimplicialAddCommGrp.{u, v} A (CommAlgCat.of A B)).δ 3 := by
    rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d,
      AlgebraicTopology.AlternatingFaceMapComplex.objD, Fin.sum_univ_four]
    simp [sub_eq_add_neg]
  rwa [hd32, Stacks.CommAlgCat.standardResolutionMooreComplex_d_two_one] at hdd

/-- `lsRelation (x - y) = lsRelation x - lsRelation y`. -/
theorem _root_.Stacks.Algebra.Presentation.lsRelation_sub (x y : (𝒫).left.obj (op ⦋2⦌)) :
    (Stacks.Algebra.Presentation.lsRelation P (x - y)) = (Stacks.Algebra.Presentation.lsRelation P x) - (Stacks.Algebra.Presentation.lsRelation P) y := by
  exact (AddMonoidHom.mk' _ (Stacks.Algebra.Presentation.lsRelation_add P)).map_sub x y

/-- **The square in degrees `-3, -2`**: `q ∘ (d₀ - d₁ + d₂ - d₃) = 0`. -/
theorem _root_.Stacks.Algebra.Presentation.lsComponent_square_two :
    (Stacks.Algebra.Presentation.lsComponentTwo P) ∘ₗ
        (Algebra.Extension.CotangentSpace.map
            (Stacks.CommAlgCat.standardResolutionExtensionFace A (CommAlgCat.of A B) 2 0) -
          Algebra.Extension.CotangentSpace.map
            (Stacks.CommAlgCat.standardResolutionExtensionFace A (CommAlgCat.of A B) 2 1) +
          Algebra.Extension.CotangentSpace.map
            (Stacks.CommAlgCat.standardResolutionExtensionFace A (CommAlgCat.of A B) 2 2) -
          Algebra.Extension.CotangentSpace.map
            (Stacks.CommAlgCat.standardResolutionExtensionFace A (CommAlgCat.of A B) 2 3)) = 0 := by
  refine Stacks.Algebra.Extension.cotangentSpace_hom_ext _ _ _
    fun (x : (𝒫).left.obj (op ⦋3⦌)) => ?_
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sub_apply,
    Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul, Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul, Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul,
    Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul, map_sub, map_add, map_sub, Stacks.Algebra.Presentation.lsComponentTwo_tmul,
    Stacks.Algebra.Presentation.lsComponentTwo_tmul, Stacks.Algebra.Presentation.lsComponentTwo_tmul, Stacks.Algebra.Presentation.lsComponentTwo_tmul, Stacks.Algebra.Presentation.lsDerivTwo, Stacks.Algebra.Presentation.lsDerivTwo,
    Stacks.Algebra.Presentation.lsDerivTwo, Stacks.Algebra.Presentation.lsDerivTwo, ← tmul_sub, ← tmul_add, ← tmul_sub, ← Stacks.Algebra.Presentation.lsRelation_sub,
    ← Stacks.Algebra.Presentation.lsRelation_add, ← Stacks.Algebra.Presentation.lsRelation_sub, LinearMap.zero_apply]
  have : (Stacks.Algebra.Presentation.lsRelation P ((𝒫).left.δ (0 : Fin 4) x - (𝒫).left.δ (1 : Fin 4) x +
      (𝒫).left.δ (2 : Fin 4) x - (𝒫).left.δ (3 : Fin 4) x)) = 0 := by
    rw [Stacks.Algebra.Presentation.lsRelation_eq_iff, map_zero, Stacks.Algebra.Presentation.faceSumTwo_faceSumThree, Stacks.Algebra.Presentation.lsBiderivation_algebraMap.{u, v} P 0
      |>.symm.trans (by rw [map_zero])]
  rw [this, tmul_zero]

end Algebra.Presentation

end
