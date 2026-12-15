module

public import StacksFrontier.Cotangent.LichtenbaumSchlessingerComparisonCanonical

/-!
# The comparison map `L_{B/A} → L` does not depend on the choices

The map of complexes `L_{B/A} → L` of [Stacks, Tag 09CG] is built from two choices: an
`A`-algebra map `ψ : P₀ → P` over `B`, and an `A`-biderivation `λ : P₁ → F/TrivRel` for the
bimodule structure `(ψ ∘ d₀, ψ ∘ d₁)` with `ρ ∘ λ = ψ ∘ d₀ - ψ ∘ d₁`. For every such choice, the
formulas `dψ ⊗ 1`, `λ̄` and `q` of the source define a map of complexes, and all of them give the
same morphism in `D(B)`.

## Main definitions

* `Algebra.Presentation.LichtenbaumSchlessingerChoice`: a permissible choice `(ψ, λ)`.
* `Algebra.Presentation.IsLichtenbaumSchlessingerComparison`: a map of complexes is given by the
  formulas of the source for a choice.

## Main results

* `Algebra.Presentation.exists_isLichtenbaumSchlessingerComparison`: every choice gives a map of
  complexes.
* `Algebra.Presentation.Q_map_eq_canonicalCotangentToLichtenbaumSchlessinger`: every such map
  represents the canonical map `L_{B/A} → L` in `D(B)`.

## Implementation notes

For a choice `(ψ', λ')` and the fixed choice `(ψ, λ)` of
`Algebra.Presentation.lsChainMap`, let `θ : P₀ → F/TrivRel` be the `(ψ', ψ)`-biderivation with
`ρ ∘ θ = ψ' - ψ`, and let `u = λ' - λ - θ ∘ d₀ + θ ∘ d₁ : P₁ → Rel/TrivRel`, a derivation over
`B`. Then `dx ↦ θ(x) ⊗ 1` and `dx ↦ u(x) ⊗ 1` form a homotopy from `lsChainMap` to a map of
complexes given by the formulas of the source for `(ψ', λ')`. Since the formulas determine a map
of complexes, every map of complexes given by them is homotopic to `lsChainMap`.

## References

* [Stacks Project, Tag 09CG](https://stacks.math.columbia.edu/tag/09CG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial TensorProduct KaehlerDifferential
open Stacks.Cotangent

universe u v w

noncomputable section

namespace Algebra.Presentation

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} {B : Type (max u v)} [CommRing A] [CommRing B] [Algebra A B]
variable {X T : Type w} (P : Algebra.Presentation A B X T)

local notation "𝒫" => (Stacks.CommAlgCat.standardResolution A (CommAlgCat.of A B))
local notation "𝓔" n => (Stacks.CommAlgCat.standardResolutionExtension A (CommAlgCat.of A B) n)
local notation "𝕂" => (Stacks.CommAlgCat.cotangentComplex A (CommAlgCat.of A B))

/-! ### Choices -/

/-- **A permissible choice for [Stacks, Tag 09CG]**: an `A`-algebra map `ψ : P₀ → P` compatible
with the maps to `B`, and an `A`-biderivation `λ : P₁ → F/TrivRel` for the bimodule structure
`(ψ ∘ d₀, ψ ∘ d₁)` with `ρ ∘ λ = ψ ∘ d₀ - ψ ∘ d₁`. -/
structure _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice where
  /-- The map `ψ : P₀ → P`. -/
  ψ : (𝒫).left.obj (op ⦋0⦌) →ₐ[A] P.Ring
  /-- `ψ` lies over `B`. -/
  algebraMap_ψ : ∀ p, algebraMap P.Ring B (ψ p) = (𝒫).hom.app (op ⦋0⦌) p
  /-- The biderivation `λ : P₁ → F/TrivRel`. -/
  lam : (𝒫).left.obj (op ⦋1⦌) →ₗ[A] Stacks.Algebra.Presentation.freeQuotient P
  /-- `λ` is a biderivation for the bimodule structure `(ψ ∘ d₀, ψ ∘ d₁)`. -/
  lam_mul : ∀ x y, lam (x * y) =
    ψ ((𝒫).left.δ (0 : Fin 2) x) • lam y + ψ ((𝒫).left.δ (1 : Fin 2) y) • lam x
  /-- `ρ ∘ λ = ψ ∘ d₀ - ψ ∘ d₁`. -/
  freeQuotientRelationMap_lam : ∀ x, Stacks.Algebra.Presentation.freeQuotientRelationMap P (lam x) =
    ψ ((𝒫).left.δ (0 : Fin 2) x) - ψ ((𝒫).left.δ (1 : Fin 2) x)

/-- The choice `(lsSection, lsBiderivation)` used by `Algebra.Presentation.lsChainMap`. -/
def _root_.Stacks.Algebra.Presentation.lsChoice : Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice P where
  ψ := (Stacks.Algebra.Presentation.lsSection P)
  algebraMap_ψ := (Stacks.Algebra.Presentation.algebraMap_lsSection P)
  lam :=
    { toFun := (Stacks.Algebra.Presentation.lsBiderivation P)
      map_add' := (Stacks.Algebra.Presentation.lsBiderivation_add P)
      map_smul' := (Stacks.Algebra.Presentation.lsBiderivation_smul P) }
  lam_mul := (Stacks.Algebra.Presentation.lsBiderivation_mul P)
  freeQuotientRelationMap_lam := (Stacks.Algebra.Presentation.freeQuotientRelationMap_lsBiderivation P)

namespace LichtenbaumSchlessingerChoice

variable {P} (c : Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice P)

/-- `ρ(λ(d₀ g - d₁ g + d₂ g)) = 0` for `g ∈ P₂`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.freeQuotientRelationMap_lam_faceSumTwo (g : (𝒫).left.obj (op ⦋2⦌)) :
    Stacks.Algebra.Presentation.freeQuotientRelationMap P (c.lam (Stacks.CommAlgCat.faceSumTwo A _ g)) = 0 := by
  rw [c.freeQuotientRelationMap_lam, Stacks.Algebra.Presentation.δ_faceSumTwo, sub_self]

/-- The class `q(dg) ∈ Rel/TrivRel` of `λ(d₀ g - d₁ g + d₂ g)`. -/
def _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.relation (g : (𝒫).left.obj (op ⦋2⦌)) : Stacks.Algebra.Presentation.relationQuotient P :=
  (Stacks.Algebra.Presentation.exists_relationQuotientToFree_eq P _ (c.freeQuotientRelationMap_lam_faceSumTwo g)).choose

/-- The image of `relation g` in `F/TrivRel` is `λ(d₀ g - d₁ g + d₂ g)`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.relationQuotientToFree_relation (g : (𝒫).left.obj (op ⦋2⦌)) :
    Stacks.Algebra.Presentation.relationQuotientToFree P (c.relation g) = c.lam (Stacks.CommAlgCat.faceSumTwo A _ g) :=
  (Stacks.Algebra.Presentation.exists_relationQuotientToFree_eq P _ (c.freeQuotientRelationMap_lam_faceSumTwo g)).choose_spec

end LichtenbaumSchlessingerChoice

/-! ### The formulas of the source -/

omit P in
/-- The generator `d x` of `L_{B/A}` in degree `0`. -/
def _root_.Stacks.Algebra.Presentation.generatorZero (x : (𝒫).left.obj (op ⦋0⦌)) : (Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).X 0 :=
  Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) 0 ((Stacks.Algebra.Presentation.cotangentDegreeIsoZero (A := A) (B := B)).inv
    ((1 : B) ⊗ₜ[(𝓔 0).Ring] D A (𝓔 0).Ring x))

omit P in
/-- The generator `d x` of `L_{B/A}` in degree `-1`. -/
def _root_.Stacks.Algebra.Presentation.generatorOne (x : (𝒫).left.obj (op ⦋1⦌)) : (Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).X (-1) :=
  Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) (-1) ((Stacks.Algebra.Presentation.cotangentDegreeIsoOne (A := A) (B := B)).inv
    ((1 : B) ⊗ₜ[(𝓔 1).Ring] D A (𝓔 1).Ring x))

omit P in
/-- The generator `d g` of `L_{B/A}` in degree `-2`. -/
def _root_.Stacks.Algebra.Presentation.generatorTwo (g : (𝒫).left.obj (op ⦋2⦌)) : (Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).X (-2) :=
  Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) (-2) ((Stacks.Algebra.Presentation.cotangentDegreeIsoTwo (A := A) (B := B)).inv
    ((1 : B) ⊗ₜ[(𝓔 2).Ring] D A (𝓔 2).Ring g))

/-- **A map of complexes `L_{B/A} → L` given by the formulas of [Stacks, Tag 09CG]** for the
choice `c = (ψ, λ)`: `dψ ⊗ 1` in degree `0`, `λ̄ : dx ↦ λ(x) ⊗ 1` in degree `-1`, and
`q : dg ↦ [λ(d₀ g - d₁ g + d₂ g)]` in degree `-2`. -/
structure _root_.Stacks.Algebra.Presentation.IsLichtenbaumSchlessingerComparison (c : Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice P)
    (f : Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B ⟶ (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).complex) :
    Prop where
  /-- In degree `0`, `dx ↦ dψ(x) ⊗ 1`. -/
  zero : ∀ x, (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).differentialIso.hom (f.f 0 (Stacks.Algebra.Presentation.generatorZero x)) =
    (1 : B) ⊗ₜ D A P.Ring (c.ψ x)
  /-- In degree `-1`, `dx ↦ λ(x) ⊗ 1`. -/
  negOne : ∀ x, (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).freeIso.hom (f.f (-1) (Stacks.Algebra.Presentation.generatorOne x)) =
    Stacks.Algebra.Presentation.freeQuotientToTensor P (c.lam x)
  /-- In degree `-2`, `dg ↦ [λ(d₀ g - d₁ g + d₂ g)]`. -/
  negTwo : ∀ g, (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).relationIso.hom (f.f (-2) (Stacks.Algebra.Presentation.generatorTwo g)) =
    (1 : B) ⊗ₜ c.relation g

/-- `Algebra.Presentation.lsChainMap` is given by the formulas of the source for the choice
`Algebra.Presentation.lsChoice`. -/
theorem _root_.Stacks.Algebra.Presentation.isLichtenbaumSchlessingerComparison_lsChainMap :
    Stacks.Algebra.Presentation.IsLichtenbaumSchlessingerComparison P (Stacks.Algebra.Presentation.lsChoice P) (Stacks.Algebra.Presentation.lsChainMap P) where
  zero x := by
    rw [Stacks.Algebra.Presentation.lsChainMap_f, Stacks.Algebra.Presentation.lsChainComponent_zero, Stacks.Algebra.Presentation.lsChainZero_apply, Stacks.Algebra.Presentation.generatorZero, Stacks.Algebra.Presentation.uliftUp_down,
      Iso.inv_hom_id_apply, Stacks.Algebra.Presentation.lsComponentZero_tmul]
    rfl
  negOne x := by
    rw [Stacks.Algebra.Presentation.lsChainMap_f, Stacks.Algebra.Presentation.lsChainComponent_negOne, Stacks.Algebra.Presentation.lsChainOne_apply, Stacks.Algebra.Presentation.generatorOne, Stacks.Algebra.Presentation.uliftUp_down,
      Iso.inv_hom_id_apply, Stacks.Algebra.Presentation.lsComponentOne_tmul]
    rfl
  negTwo g := by
    rw [Stacks.Algebra.Presentation.lsChainMap_f, Stacks.Algebra.Presentation.lsChainComponent_negTwo, Stacks.Algebra.Presentation.lsChainTwo_apply, Stacks.Algebra.Presentation.generatorTwo, Stacks.Algebra.Presentation.uliftUp_down,
      Iso.inv_hom_id_apply, Stacks.Algebra.Presentation.lsComponentTwo_tmul, Stacks.Algebra.Presentation.lsDerivTwo]
    congr 1

/-! ### The homotopy between two choices -/

namespace LichtenbaumSchlessingerChoice

variable {P} (c : Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice P)

local notation "e₀" => Stacks.CommAlgCat.standardResolutionZeroAlgEquiv A (CommAlgCat.of A B)

/-- `ψ'(p) - ψ(p)` lies in the kernel of `P → B`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.ψ_sub_lsSection_mem (p : (𝒫).left.obj (op ⦋0⦌)) : c.ψ p - (Stacks.Algebra.Presentation.lsSection P) p ∈ P.ker := by
  change algebraMap P.Ring B _ = 0
  rw [map_sub, c.algebraMap_ψ, (Stacks.Algebra.Presentation.algebraMap_lsSection P), sub_self]

/-- The biderivation `θ` read on `A[B]`. -/
def _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.differencePoly : MvPolynomial (CommAlgCat.of A B) A →ₗ[A] Stacks.Algebra.Presentation.freeQuotient P :=
  (Stacks.Algebra.Presentation.exists_biderivation_freeQuotient P (c.ψ.comp (e₀).symm.toAlgHom)
    ((Stacks.Algebra.Presentation.lsSection P).comp (e₀).symm.toAlgHom) fun _ => c.ψ_sub_lsSection_mem _).choose

/-- The defining properties of the biderivation `θ` read on `A[B]`. -/
private theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.differencePoly_spec :
    (∀ x y, c.differencePoly (x * y) = (c.ψ.comp (e₀).symm.toAlgHom) x • c.differencePoly y +
      ((Stacks.Algebra.Presentation.lsSection P).comp (e₀).symm.toAlgHom) y • c.differencePoly x) ∧
    ∀ x, Stacks.Algebra.Presentation.freeQuotientRelationMap P (c.differencePoly x) =
      (c.ψ.comp (e₀).symm.toAlgHom) x - ((Stacks.Algebra.Presentation.lsSection P).comp (e₀).symm.toAlgHom) x :=
  (Stacks.Algebra.Presentation.exists_biderivation_freeQuotient P (c.ψ.comp (e₀).symm.toAlgHom)
    ((Stacks.Algebra.Presentation.lsSection P).comp (e₀).symm.toAlgHom) fun _ => c.ψ_sub_lsSection_mem _).choose_spec

/-- **The biderivation `θ : P₀ → F/TrivRel`** for the bimodule structure `(ψ', ψ)`, with
`ρ ∘ θ = ψ' - ψ`, comparing the choice `c = (ψ', λ')` with `lsChoice = (ψ, λ)`. -/
def _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.difference : (𝒫).left.obj (op ⦋0⦌) →ₗ[A] Stacks.Algebra.Presentation.freeQuotient P :=
  c.differencePoly ∘ₗ (e₀).toLinearMap

/-- `θ` is a biderivation: `θ(xy) = ψ'(x) θ(y) + ψ(y) θ(x)`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.difference_mul (x y : (𝒫).left.obj (op ⦋0⦌)) :
    c.difference (x * y) = c.ψ x • c.difference y + (Stacks.Algebra.Presentation.lsSection P y) • c.difference x := by
  have h := c.differencePoly_spec.1 ((e₀) x) ((e₀) y)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, ← map_mul] at h
  exact h

/-- `ρ ∘ θ = ψ' - ψ`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.freeQuotientRelationMap_difference (x : (𝒫).left.obj (op ⦋0⦌)) :
    Stacks.Algebra.Presentation.freeQuotientRelationMap P (c.difference x) = c.ψ x - (Stacks.Algebra.Presentation.lsSection P) x := by
  have h := c.differencePoly_spec.2 ((e₀) x)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at h
  exact h

/-- `θ(1) = 0`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.difference_one : c.difference 1 = 0 := by
  have h := c.difference_mul 1 1
  simp only [mul_one, map_one, one_smul] at h
  exact add_eq_left.1 h.symm

/-- `θ` vanishes on the image of `A`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.difference_algebraMap (a : A) :
    c.difference (algebraMap A ((𝒫).left.obj (op ⦋0⦌)) a) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.difference_one, smul_zero]

/-- `λ'(x) - λ(x) - θ(d₀ x) + θ(d₁ x) ∈ F/TrivRel`, which lies in `Rel/TrivRel`. -/
def _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correctionFree (x : (𝒫).left.obj (op ⦋1⦌)) : Stacks.Algebra.Presentation.freeQuotient P :=
  c.lam x - (Stacks.Algebra.Presentation.lsBiderivation P) x - c.difference ((𝒫).left.δ (0 : Fin 2) x) +
    c.difference ((𝒫).left.δ (1 : Fin 2) x)

/-- `ρ(λ'(x) - λ(x) - θ(d₀ x) + θ(d₁ x)) = 0`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.freeQuotientRelationMap_correctionFree (x : (𝒫).left.obj (op ⦋1⦌)) :
    Stacks.Algebra.Presentation.freeQuotientRelationMap P (c.correctionFree x) = 0 := by
  rw [Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correctionFree, map_add, map_sub, map_sub, c.freeQuotientRelationMap_lam,
    Stacks.Algebra.Presentation.freeQuotientRelationMap_lsBiderivation, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.freeQuotientRelationMap_difference,
    Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.freeQuotientRelationMap_difference]
  abel

/-- **The derivation `u : P₁ → Rel/TrivRel`**, `u = λ' - λ - θ ∘ d₀ + θ ∘ d₁`. -/
def _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correction (x : (𝒫).left.obj (op ⦋1⦌)) : Stacks.Algebra.Presentation.relationQuotient P :=
  (Stacks.Algebra.Presentation.exists_relationQuotientToFree_eq P _ (c.freeQuotientRelationMap_correctionFree x)).choose

/-- The image of `u(x)` in `F/TrivRel` is `λ'(x) - λ(x) - θ(d₀ x) + θ(d₁ x)`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.relationQuotientToFree_correction (x : (𝒫).left.obj (op ⦋1⦌)) :
    Stacks.Algebra.Presentation.relationQuotientToFree P (c.correction x) = c.correctionFree x :=
  (Stacks.Algebra.Presentation.exists_relationQuotientToFree_eq P _ (c.freeQuotientRelationMap_correctionFree x)).choose_spec

/-- `u` is additive. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correction_add (x y : (𝒫).left.obj (op ⦋1⦌)) :
    c.correction (x + y) = c.correction x + c.correction y := by
  apply Stacks.Algebra.Presentation.relationQuotientToFree_injective P
  simp only [map_add, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.relationQuotientToFree_correction, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correctionFree, Stacks.Algebra.Presentation.lsBiderivation_add]
  abel

/-- The Leibniz rule `u(xy) = ψ'(d₀ x) u(y) + ψ(d₁ y) u(x)`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correction_mul (x y : (𝒫).left.obj (op ⦋1⦌)) :
    c.correction (x * y) = c.ψ ((𝒫).left.δ (0 : Fin 2) x) • c.correction y +
      (Stacks.Algebra.Presentation.lsSection P ((𝒫).left.δ (1 : Fin 2) y)) • c.correction x := by
  apply Stacks.Algebra.Presentation.relationQuotientToFree_injective P
  rw [map_add, map_smul, map_smul, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.relationQuotientToFree_correction,
    Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.relationQuotientToFree_correction, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.relationQuotientToFree_correction]
  exact Stacks.Algebra.Presentation.freeQuotient_sub_sub_add_mul P (fun x => c.ψ ((𝒫).left.δ (0 : Fin 2) x))
    (fun x => c.ψ ((𝒫).left.δ (1 : Fin 2) x)) (fun x => (Stacks.Algebra.Presentation.lsSection P ((𝒫).left.δ (0 : Fin 2) x)))
    (fun x => (Stacks.Algebra.Presentation.lsSection P ((𝒫).left.δ (1 : Fin 2) x))) c.lam (Stacks.Algebra.Presentation.lsBiderivation P)
    (fun x => c.difference ((𝒫).left.δ (0 : Fin 2) x))
    (fun x => c.difference ((𝒫).left.δ (1 : Fin 2) x)) x y (c.lam_mul x y)
    ((Stacks.Algebra.Presentation.lsBiderivation_mul P x y)) (by rw [map_mul, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.difference_mul]) (by rw [map_mul, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.difference_mul])
    (c.freeQuotientRelationMap_lam x) ((Stacks.Algebra.Presentation.freeQuotientRelationMap_lsBiderivation P y))
    (c.freeQuotientRelationMap_difference _) (c.freeQuotientRelationMap_difference _)

/-- `u` preserves subtraction. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correction_sub (x y : (𝒫).left.obj (op ⦋1⦌)) :
    c.correction (x - y) = c.correction x - c.correction y := by
  rw [eq_sub_iff_add_eq, ← Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correction_add, sub_add_cancel]

/-- `u(1) = 0`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correction_one : c.correction 1 = 0 := by
  have h := c.correction_mul 1 1
  simp only [mul_one, map_one, one_smul] at h
  exact add_eq_left.1 h.symm

/-- `u` is `A`-linear. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correction_smul (a : A) (x : (𝒫).left.obj (op ⦋1⦌)) :
    c.correction (a • x) = a • c.correction x := by
  apply Stacks.Algebra.Presentation.relationQuotientToFree_injective P
  rw [LinearMap.map_smul_of_tower, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.relationQuotientToFree_correction,
    Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.relationQuotientToFree_correction, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correctionFree, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correctionFree, map_smul,
    Stacks.Algebra.Presentation.lsBiderivation_smul, map_smul, map_smul, map_smul, map_smul]
  simp only [smul_sub, smul_add]

/-- `u` vanishes on the image of `A`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correction_algebraMap (a : A) :
    c.correction (algebraMap A ((𝒫).left.obj (op ⦋1⦌)) a) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correction_smul, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correction_one, smul_zero]

end LichtenbaumSchlessingerChoice

/-! ### The homotopy on cotangent spaces -/

namespace LichtenbaumSchlessingerChoice

variable {P} (c : Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice P)

/-- `x ↦ θ(x) ⊗ 1`. -/
def _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivZero (x : (𝒫).left.obj (op ⦋0⦌)) : B ⊗[P.Ring] (T →₀ P.Ring) :=
  Stacks.Algebra.Presentation.freeQuotientToTensor P (c.difference x)

/-- `x ↦ θ(x) ⊗ 1` is additive. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivZero_add (x y : (𝒫).left.obj (op ⦋0⦌)) :
    c.homotopyDerivZero (x + y) = c.homotopyDerivZero x + c.homotopyDerivZero y := by
  rw [Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivZero, map_add, map_add]
  rfl

/-- `x ↦ θ(x) ⊗ 1` vanishes on the image of `A`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivZero_algebraMap (a : A) :
    c.homotopyDerivZero (algebraMap A ((𝒫).left.obj (op ⦋0⦌)) a) = 0 := by
  rw [Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivZero, c.difference_algebraMap, map_zero]

/-- `x ↦ θ(x) ⊗ 1` is a derivation for the `P₀`-module structure through `P₀ → B`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivZero_mul (x y : (𝒫).left.obj (op ⦋0⦌)) :
    c.homotopyDerivZero (x * y) =
      Stacks.CommAlgCat.standardResolutionAugmentationHom A (CommAlgCat.of A B) (op ⦋0⦌) x •
        c.homotopyDerivZero y +
      Stacks.CommAlgCat.standardResolutionAugmentationHom A (CommAlgCat.of A B) (op ⦋0⦌) y •
        c.homotopyDerivZero x := by
  rw [Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivZero, c.difference_mul, map_add, Stacks.Algebra.Presentation.freeQuotientToTensor_smul,
    Stacks.Algebra.Presentation.freeQuotientToTensor_smul, c.algebraMap_ψ, (Stacks.Algebra.Presentation.algebraMap_lsSection P)]
  rfl

/-- The degree `0` part of the homotopy, `dx ↦ θ(x) ⊗ 1 : Ω_{P₀/A} ⊗ B → F ⊗ B`. -/
def _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyZero : (𝓔 0).CotangentSpace →ₗ[B] B ⊗[P.Ring] (T →₀ P.Ring) :=
  (Stacks.Algebra.Extension.cotangentSpaceLift (𝓔 0) c.homotopyDerivZero c.homotopyDerivZero_add
    c.homotopyDerivZero_algebraMap c.homotopyDerivZero_mul)

/-- `homotopyZero` sends `1 ⊗ dx` to `θ(x) ⊗ 1`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyZero_tmul (x : (𝒫).left.obj (op ⦋0⦌)) :
    c.homotopyZero ((1 : B) ⊗ₜ[(𝓔 0).Ring] D A (𝓔 0).Ring x) =
      c.homotopyDerivZero x :=
  (Stacks.Algebra.Extension.cotangentSpaceLift_tmul _ _ _ _ _ _ _).trans (one_smul _ _)

/-- `x ↦ u(x) ⊗ 1`. -/
def _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivOne (x : (𝒫).left.obj (op ⦋1⦌)) : B ⊗[P.Ring] Stacks.Algebra.Presentation.relationQuotient P :=
  (1 : B) ⊗ₜ c.correction x

/-- `x ↦ u(x) ⊗ 1` is additive. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivOne_add (x y : (𝒫).left.obj (op ⦋1⦌)) :
    c.homotopyDerivOne (x + y) = c.homotopyDerivOne x + c.homotopyDerivOne y := by
  rw [Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivOne, c.correction_add, tmul_add]
  rfl

/-- `x ↦ u(x) ⊗ 1` vanishes on the image of `A`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivOne_algebraMap (a : A) :
    c.homotopyDerivOne (algebraMap A ((𝒫).left.obj (op ⦋1⦌)) a) = 0 := by
  rw [Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivOne, c.correction_algebraMap, tmul_zero]

/-- `x ↦ u(x) ⊗ 1` is a derivation for the `P₁`-module structure through `P₁ → B`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivOne_mul (x y : (𝒫).left.obj (op ⦋1⦌)) :
    c.homotopyDerivOne (x * y) =
      Stacks.CommAlgCat.standardResolutionAugmentationHom A (CommAlgCat.of A B) (op ⦋1⦌) x •
        c.homotopyDerivOne y +
      Stacks.CommAlgCat.standardResolutionAugmentationHom A (CommAlgCat.of A B) (op ⦋1⦌) y •
        c.homotopyDerivOne x := by
  rw [Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivOne, c.correction_mul, tmul_add, Stacks.Algebra.Presentation.tmul_smul_eq_algebraMap_smul,
    Stacks.Algebra.Presentation.tmul_smul_eq_algebraMap_smul, c.algebraMap_ψ, (Stacks.Algebra.Presentation.algebraMap_lsSection P),
    Stacks.CommAlgCat.standardResolution_augmentation_δ, Stacks.CommAlgCat.standardResolution_augmentation_δ]
  rfl

/-- The degree `-1` part of the homotopy, `dx ↦ u(x) ⊗ 1 : Ω_{P₁/A} ⊗ B → Rel/TrivRel ⊗ B`. -/
def _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyOne : (𝓔 1).CotangentSpace →ₗ[B] B ⊗[P.Ring] Stacks.Algebra.Presentation.relationQuotient P :=
  (Stacks.Algebra.Extension.cotangentSpaceLift (𝓔 1) c.homotopyDerivOne c.homotopyDerivOne_add
    c.homotopyDerivOne_algebraMap c.homotopyDerivOne_mul)

/-- `homotopyOne` sends `1 ⊗ dx` to `u(x) ⊗ 1`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyOne_tmul (x : (𝒫).left.obj (op ⦋1⦌)) :
    c.homotopyOne ((1 : B) ⊗ₜ[(𝓔 1).Ring] D A (𝓔 1).Ring x) = c.homotopyDerivOne x :=
  (Stacks.Algebra.Extension.cotangentSpaceLift_tmul _ _ _ _ _ _ _).trans (one_smul _ _)

end LichtenbaumSchlessingerChoice

/-! ### The homotopy and the map of complexes of a choice -/

namespace LichtenbaumSchlessingerChoice

variable {P} (c : Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice P)

/-- The homotopy `L_{B/A}^0 → L^{-1}`. -/
def _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHomZero : (Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).X 0 ⟶
    (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).complex.X (-1) :=
  (ConcreteCategory.ofHom (C := ModuleCat B) (X := (Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).X 0)
    (c.homotopyZero ∘ₗ ((Stacks.Algebra.Presentation.cotangentDegreeIsoZero (A := A) (B := B)).hom.hom ∘ₗ
      Stacks.Algebra.Presentation.uliftDown (A := A) (B := B) 0))) ≫
    (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).freeIso.inv

/-- The value of `homotopyHomZero` on an element. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHomZero_apply (z : (Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).X 0) :
    c.homotopyHomZero z = (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).freeIso.inv
      (c.homotopyZero ((Stacks.Algebra.Presentation.cotangentDegreeIsoZero (A := A) (B := B)).hom z.down)) := rfl

/-- The homotopy `L_{B/A}^{-1} → L^{-2}`. -/
def _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHomOne : (Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).X (-1) ⟶
    (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).complex.X (-2) :=
  (ConcreteCategory.ofHom (C := ModuleCat B) (X := (Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).X (-1))
    (c.homotopyOne ∘ₗ ((Stacks.Algebra.Presentation.cotangentDegreeIsoOne (A := A) (B := B)).hom.hom ∘ₗ
      Stacks.Algebra.Presentation.uliftDown (A := A) (B := B) (-1)))) ≫
    (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).relationIso.inv

/-- The value of `homotopyHomOne` on an element. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHomOne_apply (z : (Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).X (-1)) :
    c.homotopyHomOne z = (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).relationIso.inv
      (c.homotopyOne ((Stacks.Algebra.Presentation.cotangentDegreeIsoOne (A := A) (B := B)).hom z.down)) := rfl

/-- The homotopy, as a family of maps `L_{B/A}^i → L^{i-1}`. -/
def _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHom (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel j i) :
    (Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).X i ⟶ (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).complex.X j :=
  if h : i = 0 then
    eqToHom (by rw [h]) ≫ c.homotopyHomZero ≫
      eqToHom (by rw [show j = -1 by change j + 1 = i at hij; omega])
  else if h' : i = -1 then
    eqToHom (by rw [h']) ≫ c.homotopyHomOne ≫
      eqToHom (by rw [show j = -2 by change j + 1 = i at hij; omega])
  else 0

/-- In degree `0`, the homotopy is `homotopyHomZero`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHom_zero (h : (ComplexShape.up ℤ).Rel (-1) 0) :
    c.homotopyHom 0 (-1) h = c.homotopyHomZero := by
  rw [Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHom, dite_eq_left rfl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- In degree `-1`, the homotopy is `homotopyHomOne`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHom_negOne (h : (ComplexShape.up ℤ).Rel (-2) (-1)) :
    c.homotopyHom (-1) (-2) h = c.homotopyHomOne := by
  rw [Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHom, dite_eq_right (by decide), dite_eq_left rfl, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- In degrees other than `0` and `-1`, the homotopy vanishes. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHom_eq_zero (i j : ℤ) (h : (ComplexShape.up ℤ).Rel j i) (h0 : i ≠ 0)
    (h1 : i ≠ -1) : c.homotopyHom i j h = 0 := by
  rw [Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHom, dite_eq_right h0, dite_eq_right h1]

/-- **The map of complexes `L_{B/A} → L` of the choice `c`**: `lsChainMap` corrected by the
null-homotopic map of the homotopy `(θ, u)`. -/
def _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.chainMap : Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B ⟶ (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).complex :=
  (Stacks.Algebra.Presentation.lsChainMap P) + Homotopy.nullHomotopicMap' c.homotopyHom

/-- The map of complexes of a choice is homotopic to `lsChainMap`. -/
def _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopy : Homotopy c.chainMap (Stacks.Algebra.Presentation.lsChainMap P) :=
  ((Homotopy.refl (Stacks.Algebra.Presentation.lsChainMap P)).add (Homotopy.nullHomotopy' c.homotopyHom)).trans
    (Homotopy.ofEq (add_zero _))

/-- The degree `0` component of `chainMap` is that of `lsChainMap` plus `d ∘ homotopyHomZero`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.chainMap_f_zero : c.chainMap.f 0 =
    (Stacks.Algebra.Presentation.lsChainMap P).f 0 + c.homotopyHomZero ≫ (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).complex.d (-1) 0 := by
  change (Stacks.Algebra.Presentation.lsChainMap P).f 0 + (Homotopy.nullHomotopicMap' c.homotopyHom).f 0 = _
  rw [Homotopy.nullHomotopicMap'_f (k₂ := -1) (k₀ := 1) (by simp) (by simp),
    c.homotopyHom_eq_zero 1 0 _ (by decide) (by decide), Limits.comp_zero, zero_add,
    Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHom_zero]

/-- The degree `-1` component of `chainMap` is that of `lsChainMap` plus
`homotopyHomZero ∘ d + d ∘ homotopyHomOne`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.chainMap_f_negOne : c.chainMap.f (-1) =
    (Stacks.Algebra.Presentation.lsChainMap P).f (-1) + ((Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).d (-1) 0 ≫ c.homotopyHomZero +
      c.homotopyHomOne ≫ (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).complex.d (-2) (-1)) := by
  change (Stacks.Algebra.Presentation.lsChainMap P).f (-1) + (Homotopy.nullHomotopicMap' c.homotopyHom).f (-1) = _
  rw [Homotopy.nullHomotopicMap'_f (k₂ := -2) (k₀ := 0) (by simp) (by simp), Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHom_zero,
    Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHom_negOne]

/-- The degree `-2` component of `chainMap` is that of `lsChainMap` plus `homotopyHomOne ∘ d`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.chainMap_f_negTwo : c.chainMap.f (-2) =
    (Stacks.Algebra.Presentation.lsChainMap P).f (-2) + (Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).d (-2) (-1) ≫ c.homotopyHomOne := by
  change (Stacks.Algebra.Presentation.lsChainMap P).f (-2) + (Homotopy.nullHomotopicMap' c.homotopyHom).f (-2) = _
  rw [Homotopy.nullHomotopicMap'_f (k₂ := -3) (k₀ := -1) (by simp) (by simp), Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHom_negOne,
    c.homotopyHom_eq_zero (-2) (-3) _ (by decide) (by decide), Limits.zero_comp, add_zero]

end LichtenbaumSchlessingerChoice

/-! ### The map of complexes of a choice is given by the formulas of the source -/

omit P in
/-- The sum of two morphisms of modules is evaluated pointwise. -/
theorem _root_.Stacks.Algebra.Presentation.moduleCat_add_apply {R : Type*} [Ring R] {M N : ModuleCat R} (f g : M ⟶ N) (z : M) :
    (f + g) z = f z + g z := rfl

namespace LichtenbaumSchlessingerChoice

variable {P} (c : Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice P)

/-- In degree `0`, `chainMap` sends `dx` to `dψ'(x) ⊗ 1`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.chainMap_zero (x : (𝒫).left.obj (op ⦋0⦌)) :
    (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).differentialIso.hom (c.chainMap.f 0 (Stacks.Algebra.Presentation.generatorZero x)) =
      (1 : B) ⊗ₜ D A P.Ring (c.ψ x) := by
  have e : (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).differentialIso.hom
      ((Stacks.Algebra.Presentation.lsChainMap P).f 0 (Stacks.Algebra.Presentation.generatorZero x)) = (1 : B) ⊗ₜ D A P.Ring ((Stacks.Algebra.Presentation.lsSection P x)) :=
    (Stacks.Algebra.Presentation.isLichtenbaumSchlessingerComparison_lsChainMap P).zero x
  rw [Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.chainMap_f_zero, Stacks.Algebra.Presentation.moduleCat_add_apply, map_add, e,
    ConcreteCategory.comp_apply, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHomZero_apply, Stacks.Algebra.Presentation.lsComplex_d_negOne_inv_apply,
    Stacks.Algebra.Presentation.generatorZero, Stacks.Algebra.Presentation.uliftUp_down, Iso.inv_hom_id_apply, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyZero_tmul, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivZero,
    Stacks.Algebra.Presentation.relationDifferentialB_freeQuotientToTensor, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.freeQuotientRelationMap_difference, map_sub,
    tmul_sub, add_sub_cancel]

/-- In degree `-1`, `chainMap` sends `dx` to `λ'(x) ⊗ 1`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.chainMap_negOne (x : (𝒫).left.obj (op ⦋1⦌)) :
    (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).freeIso.hom (c.chainMap.f (-1) (Stacks.Algebra.Presentation.generatorOne x)) =
      Stacks.Algebra.Presentation.freeQuotientToTensor P (c.lam x) := by
  let := Stacks.Algebra.Presentation.relationModule P
  have e : (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).freeIso.hom
      ((Stacks.Algebra.Presentation.lsChainMap P).f (-1) (Stacks.Algebra.Presentation.generatorOne x)) = Stacks.Algebra.Presentation.freeQuotientToTensor P ((Stacks.Algebra.Presentation.lsBiderivation P x)) :=
    (Stacks.Algebra.Presentation.isLichtenbaumSchlessingerComparison_lsChainMap P).negOne x
  have hd : (Stacks.Algebra.Presentation.cotangentDegreeIsoZero (A := A) (B := B)).hom
      ((Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).d (-1) 0 (Stacks.Algebra.Presentation.generatorOne x)).down =
      (1 : B) ⊗ₜ[(𝓔 0).Ring] D A (𝓔 0).Ring ((𝒫).left.δ (0 : Fin 2) x) -
        (1 : B) ⊗ₜ[(𝓔 0).Ring] D A (𝓔 0).Ring ((𝒫).left.δ (1 : Fin 2) x) := by
    rw [Stacks.Algebra.Presentation.cotangentComplexULift_d_apply, Stacks.Algebra.Presentation.cotangentComplex_d_negOne_zero_apply, Stacks.Algebra.Presentation.generatorOne,
      Stacks.Algebra.Presentation.uliftUp_down, Iso.inv_hom_id_apply, LinearMap.sub_apply, Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul,
      Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul]
  rw [Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.chainMap_f_negOne, Stacks.Algebra.Presentation.moduleCat_add_apply, Stacks.Algebra.Presentation.moduleCat_add_apply, map_add, map_add, e,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHomZero_apply,
    Iso.inv_hom_id_apply, hd, map_sub,
    Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyZero_tmul, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyZero_tmul, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHomOne_apply, Stacks.Algebra.Presentation.lsComplex_d_negTwo_inv_apply,
    Stacks.Algebra.Presentation.generatorOne, Stacks.Algebra.Presentation.uliftUp_down, Iso.inv_hom_id_apply, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyOne_tmul, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivOne,
    Stacks.Algebra.Presentation.relationBoundary_tmul_one, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.relationQuotientToFree_correction, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivZero,
    Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivZero, ← map_sub, ← map_add, ← map_add, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correctionFree]
  congr 1
  abel

/-- In degree `-2`, `chainMap` sends `dg` to `[λ'(d₀ g - d₁ g + d₂ g)]`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.chainMap_negTwo (g : (𝒫).left.obj (op ⦋2⦌)) :
    (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).relationIso.hom (c.chainMap.f (-2) (Stacks.Algebra.Presentation.generatorTwo g)) =
      (1 : B) ⊗ₜ c.relation g := by
  have e : (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).relationIso.hom
      ((Stacks.Algebra.Presentation.lsChainMap P).f (-2) (Stacks.Algebra.Presentation.generatorTwo g)) = (1 : B) ⊗ₜ (Stacks.Algebra.Presentation.lsRelation P) g :=
    (Stacks.Algebra.Presentation.isLichtenbaumSchlessingerComparison_lsChainMap P).negTwo g
  rw [Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.chainMap_f_negTwo, Stacks.Algebra.Presentation.moduleCat_add_apply, map_add, e,
    ConcreteCategory.comp_apply, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyHomOne_apply, Iso.inv_hom_id_apply,
    Stacks.Algebra.Presentation.cotangentComplexULift_d_apply, Stacks.Algebra.Presentation.generatorTwo, Stacks.Algebra.Presentation.uliftUp_down,
    Stacks.Algebra.Presentation.cotangentComplex_d_negTwo_negOne_inv, Iso.inv_hom_id_apply, LinearMap.add_apply,
    LinearMap.sub_apply, Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul, Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul,
    Stacks.Algebra.Presentation.cotangentSpaceMap_face_tmul, map_add, map_sub, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyOne_tmul, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyOne_tmul,
    Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyOne_tmul, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivOne, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivOne, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.homotopyDerivOne, ← tmul_sub,
    ← tmul_add, ← tmul_add, ← c.correction_sub, ← c.correction_add,
    ← Stacks.CommAlgCat.faceSumTwo_apply]
  congr 1
  apply Stacks.Algebra.Presentation.relationQuotientToFree_injective P
  rw [map_add, Stacks.Algebra.Presentation.relationQuotientToFree_lsRelation, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.relationQuotientToFree_correction,
    Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.relationQuotientToFree_relation, Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.correctionFree, Stacks.Algebra.Presentation.δ_faceSumTwo]
  abel

/-- `chainMap` is given by the formulas of the source for the choice `c`. -/
theorem _root_.Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice.isLichtenbaumSchlessingerComparison_chainMap :
    Stacks.Algebra.Presentation.IsLichtenbaumSchlessingerComparison P c c.chainMap where
  zero := c.chainMap_zero
  negOne := c.chainMap_negOne
  negTwo := c.chainMap_negTwo

end LichtenbaumSchlessingerChoice

/-! ### Independence of the choices -/

omit P in
/-- Maps out of a term of `L_{B/A}` agree once they agree on the generators `d x`. -/
theorem _root_.Stacks.Algebra.Presentation.cotangentComplexULift_hom_ext {i : ℤ} {n : ℕ}
    (e : (𝕂).X i ≅ ModuleCat.of B (𝓔 n).CotangentSpace) {M : ModuleCat.{max u v w} B}
    {φ φ' : (Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).X i ⟶ M}
    (h : ∀ x : (𝒫).left.obj (op ⦋n⦌),
      φ (Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) i (e.inv ((1 : B) ⊗ₜ[(𝓔 n).Ring] D A (𝓔 n).Ring x))) =
        φ' (Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) i
          (e.inv ((1 : B) ⊗ₜ[(𝓔 n).Ring] D A (𝓔 n).Ring x)))) : φ = φ' := by
  have key := Stacks.Algebra.Extension.cotangentSpace_hom_ext (𝓔 n)
    ((φ.hom ∘ₗ Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) i) ∘ₗ e.inv.hom)
    ((φ'.hom ∘ₗ Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) i) ∘ₗ e.inv.hom) h
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨m, rfl⟩ : ∃ m, z = Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) i m := ⟨z.down, rfl⟩
  have hz := LinearMap.congr_fun key (e.hom m)
  change φ (Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) i (e.inv (e.hom m))) =
    φ' (Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) i (e.inv (e.hom m))) at hz
  rwa [Iso.hom_inv_id_apply] at hz

/-- Maps out of a term of `L_{B/A}` agree once their composites with a monomorphism agree on the
generators `d x`. -/
private theorem _root_.Stacks.Algebra.Presentation.cotangentComplexULift_hom_ext_comp {i : ℤ} {n : ℕ}
    (e : (𝕂).X i ≅ ModuleCat.of B (𝓔 n).CotangentSpace) {M N : ModuleCat.{max u v w} B}
    (m : M ⟶ N) [Mono m] {φ φ' : (Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B).X i ⟶ M}
    (h : ∀ x : (𝒫).left.obj (op ⦋n⦌),
      m (φ (Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) i
          (e.inv ((1 : B) ⊗ₜ[(𝓔 n).Ring] D A (𝓔 n).Ring x)))) =
        m (φ' (Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) i
          (e.inv ((1 : B) ⊗ₜ[(𝓔 n).Ring] D A (𝓔 n).Ring x))))) : φ = φ' := by
  rw [← cancel_mono m]
  exact Stacks.Algebra.Presentation.cotangentComplexULift_hom_ext e fun x => by
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact h x

/-- **A map of complexes given by the formulas of the source is determined by the choice.** -/
theorem _root_.Stacks.Algebra.Presentation.eq_of_isLichtenbaumSchlessingerComparison {c : Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice P}
    {f g : Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B ⟶ (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).complex}
    (hf : Stacks.Algebra.Presentation.IsLichtenbaumSchlessingerComparison P c f)
    (hg : Stacks.Algebra.Presentation.IsLichtenbaumSchlessingerComparison P c g) : f = g := by
  ext i : 1
  by_cases h0 : i = 0
  · subst h0
    exact Stacks.Algebra.Presentation.cotangentComplexULift_hom_ext_comp (Stacks.Algebra.Presentation.cotangentDegreeIsoZero (A := A) (B := B))
      (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).differentialIso.hom fun x =>
        (hf.zero x).trans (hg.zero x).symm
  by_cases h1 : i = -1
  · subst h1
    exact Stacks.Algebra.Presentation.cotangentComplexULift_hom_ext_comp (Stacks.Algebra.Presentation.cotangentDegreeIsoOne (A := A) (B := B))
      (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).freeIso.hom fun x =>
        (hf.negOne x).trans (hg.negOne x).symm
  by_cases h2 : i = -2
  · subst h2
    exact Stacks.Algebra.Presentation.cotangentComplexULift_hom_ext_comp (Stacks.Algebra.Presentation.cotangentDegreeIsoTwo (A := A) (B := B))
      (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).relationIso.hom fun x =>
        (hf.negTwo x).trans (hg.negTwo x).symm
  exact ((Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).isZero_X i h2 h1 h0).eq_of_tgt _ _

/-- **Every choice gives a map of complexes `L_{B/A} → L` by the formulas of the source.** -/
theorem _root_.Stacks.Algebra.Presentation.exists_isLichtenbaumSchlessingerComparison (c : Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice P) :
    ∃ f : Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B ⟶ (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).complex,
      Stacks.Algebra.Presentation.IsLichtenbaumSchlessingerComparison P c f :=
  ⟨c.chainMap, c.isLichtenbaumSchlessingerComparison_chainMap⟩

/-- For every permissible choice `(ψ, λ)`, a map of complexes `L_{B/A} → L` given by the formulas
`dψ ⊗ 1`, `λ̄`, `q` of the source is homotopic to `Algebra.Presentation.lsChainMap`; in particular
it represents the canonical map `L_{B/A} → L` in `D(B)`. -/
def _root_.Stacks.Algebra.Presentation.homotopyOfIsLichtenbaumSchlessingerComparison (c : Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice P)
    {f : Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B ⟶ (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).complex}
    (hf : Stacks.Algebra.Presentation.IsLichtenbaumSchlessingerComparison P c f) : Homotopy f (Stacks.Algebra.Presentation.lsChainMap P) :=
  (Homotopy.ofEq (Stacks.Algebra.Presentation.eq_of_isLichtenbaumSchlessingerComparison P hf
    c.isLichtenbaumSchlessingerComparison_chainMap)).trans c.homotopy

/-- **Independence of the choices.** Every map of complexes `L_{B/A} → L` given by the formulas
`dψ ⊗ 1`, `λ̄`, `q` of the source, for any permissible choice of `ψ : P₀ → P` and of the
biderivation `λ : P₁ → F/TrivRel`, represents the canonical map
`Algebra.Presentation.canonicalCotangentToLichtenbaumSchlessinger` in `D(B)`. -/
@[stacks 09CG "the formulas dψ ⊗ 1, λ̄, q specify the comparison for every permissible choice of
ψ and λ, and changing these choices gives the same morphism in D(B)"]
theorem _root_.Stacks.Algebra.Presentation.Q_map_eq_canonicalCotangentToLichtenbaumSchlessinger (c : Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice P)
    (f : Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B ⟶ (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).complex)
    (hf : Stacks.Algebra.Presentation.IsLichtenbaumSchlessingerComparison P c f) :
    DerivedCategory.Q.map f = Stacks.Algebra.Presentation.canonicalCotangentToLichtenbaumSchlessinger P :=
  DerivedCategory.Q_map_eq_of_homotopy _ ((Stacks.Algebra.Presentation.homotopyOfIsLichtenbaumSchlessingerComparison P c hf))

/-- Two maps of complexes given by the formulas of the source, for any two permissible choices,
are equal in `D(B)`. -/
theorem _root_.Stacks.Algebra.Presentation.Q_map_eq_of_isLichtenbaumSchlessingerComparison {c c' : Stacks.Algebra.Presentation.LichtenbaumSchlessingerChoice P}
    {f f' : Stacks.Algebra.Presentation.cotangentComplexULift.{u, v, w} A B ⟶ (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).complex}
    (hf : Stacks.Algebra.Presentation.IsLichtenbaumSchlessingerComparison P c f)
    (hf' : Stacks.Algebra.Presentation.IsLichtenbaumSchlessingerComparison P c' f') :
    DerivedCategory.Q.map f = DerivedCategory.Q.map f' :=
  ((Stacks.Algebra.Presentation.Q_map_eq_canonicalCotangentToLichtenbaumSchlessinger P c f hf)).trans
    ((Stacks.Algebra.Presentation.Q_map_eq_canonicalCotangentToLichtenbaumSchlessinger P c' f' hf')).symm

end Algebra.Presentation

end
