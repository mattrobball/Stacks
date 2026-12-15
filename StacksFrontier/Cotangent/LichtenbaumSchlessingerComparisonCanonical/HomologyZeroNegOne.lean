module

public import StacksFrontier.Cotangent.LichtenbaumSchlessingerComparisonCanonical.HomologyNegTwo
import all StacksFrontier.Cotangent.StandardResolutionFrobeniusHomotopy

/-!
# The comparison map on `H⁰` and `H^{-1}`

This file proves that the comparison map of complexes `Algebra.Presentation.lsChainMap`
`L_{B/A} → L` is an isomorphism on `H⁰` and `H^{-1}` (Remark 08UP and Lemma 08RB of the
Stacks Project): the explicit map `L_{B/A} → NL(P₀ → B)` is an isomorphism there, and the
comparison followed by the surjection `F ⊗ B → I/I²` is the map induced by `ψ` on naive
cotangent complexes.

## Main results

* `Algebra.Presentation.isIso_homologyMap_lsChainMap_zero`,
  `Algebra.Presentation.isIso_homologyMap_lsChainMap_negOne`: `lsChainMap` is an isomorphism on
  `H⁰` and `H^{-1}`.

## References

* [Stacks Project, Tag 08UP](https://stacks.math.columbia.edu/tag/08UP)
* [Stacks Project, Tag 08RB](https://stacks.math.columbia.edu/tag/08RB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial TensorProduct KaehlerDifferential
open Stacks.Cotangent

universe u v w

namespace Algebra.Presentation

variable {A : Type u} {B : Type (max u v)} [CommRing A] [CommRing B] [Algebra A B]
variable {X T : Type w} (P : Algebra.Presentation A B X T)

local notation "𝒫" => (Stacks.CommAlgCat.standardResolution A (CommAlgCat.of A B))
local notation "𝓔" n => (Stacks.CommAlgCat.standardResolutionExtension A (CommAlgCat.of A B) n)

/-! ### `ψ` and `φ` as morphisms of extensions -/

/-- `ψ : P₀ → P` as a morphism of extensions of `B`. -/
def _root_.Stacks.Algebra.Presentation.lsSectionHom : (𝓔 0).Hom P.toExtension where
  toRingHom := (Stacks.Algebra.Presentation.lsSection P).toRingHom
  toRingHom_algebraMap x := (Stacks.Algebra.Presentation.lsSection P).commutes x
  algebraMap_toRingHom x := (Stacks.Algebra.Presentation.algebraMap_lsSection P x)

/-- `φ : P → P₀` as a morphism of extensions of `B`. -/
def _root_.Stacks.Algebra.Presentation.lsRetractionHom : P.toExtension.Hom (𝓔 0) where
  toRingHom := (Stacks.Algebra.Presentation.lsRetraction P).toRingHom
  toRingHom_algebraMap x := (Stacks.Algebra.Presentation.lsRetraction P).commutes x
  algebraMap_toRingHom x := (Stacks.Algebra.Presentation.augmentation_lsRetraction P x)

/-- `H¹` of the naive cotangent complex does not depend on the presentation: `ψ` induces a
bijection `H¹(NL(P₀ → B)) → H¹(NL(P → B))`. -/
theorem _root_.Stacks.Algebra.Presentation.bijective_h1Cotangent_map_lsSectionHom :
    Function.Bijective (Algebra.Extension.H1Cotangent.map (Stacks.Algebra.Presentation.lsSectionHom P)) :=
  (Algebra.Extension.H1Cotangent.equiv (Stacks.Algebra.Presentation.lsSectionHom P) (Stacks.Algebra.Presentation.lsRetractionHom P)).bijective

/-- `ψ` is injective on `H¹` of the naive cotangent complexes, on elements. -/
theorem _root_.Stacks.Algebra.Presentation.eq_zero_of_cotangentMap_lsSectionHom (v : (𝓔 0).Cotangent)
    (hv : (𝓔 0).cotangentComplex v = 0)
    (h0 : Algebra.Extension.Cotangent.map (Stacks.Algebra.Presentation.lsSectionHom P) v = 0) : v = 0 := by
  have h := (Stacks.Algebra.Presentation.bijective_h1Cotangent_map_lsSectionHom P).1
    (a₁ := (⟨v, hv⟩ : LinearMap.ker (𝓔 0).cotangentComplex)) (a₂ := 0) (by
      rw [map_zero]
      exact Subtype.ext h0)
  exact congrArg Subtype.val h

/-! ### `F ⊗ B → I/I²` -/

/-- The class of the generator `f_t` in `I/I²`. -/
def _root_.Stacks.Algebra.Presentation.relationCotangent (t : T) : P.toExtension.Cotangent :=
  Algebra.Extension.Cotangent.mk ⟨P.relation t, P.relation_mem_ker t⟩

open scoped Classical in
/-- The surjection `F ⊗_P B → I/I²`, `e_t ↦ f_t`. -/
def _root_.Stacks.Algebra.Presentation.freeTensorToCotangent : B ⊗[P.Ring] (T →₀ P.Ring) →ₗ[B] P.toExtension.Cotangent :=
  Finsupp.linearCombination B (Stacks.Algebra.Presentation.relationCotangent P) ∘ₗ
    (TensorProduct.finsuppScalarRight P.Ring B B T).toLinearMap

/-- The `B`-module structure of `I/I²` on the class of an element of `I`. -/
theorem _root_.Stacks.Algebra.Presentation.algebraMap_smul_cotangent_mk (p x : P.Ring) (hx : x ∈ P.toExtension.ker) :
    algebraMap P.Ring B p • Algebra.Extension.Cotangent.mk (P := P.toExtension) ⟨x, hx⟩ =
      Algebra.Extension.Cotangent.mk ⟨p * x, Ideal.mul_mem_left _ p hx⟩ :=
  (algebraMap_smul B (show P.toExtension.Ring from p)
    (Algebra.Extension.Cotangent.mk (P := P.toExtension) ⟨x, hx⟩)).trans
      (Algebra.Extension.Cotangent.mk.map_smul _ _).symm

open scoped Classical in
/-- `F ⊗ B → I/I²` sends `1 ⊗ u` to the class of `ρ(u)`. -/
theorem _root_.Stacks.Algebra.Presentation.freeTensorToCotangent_one_tmul (u : T →₀ P.Ring) :
    (Stacks.Algebra.Presentation.freeTensorToCotangent P ((1 : B) ⊗ₜ u)) =
      Algebra.Extension.Cotangent.mk ⟨Stacks.Algebra.Presentation.relationMap P u, Stacks.Algebra.Presentation.relationMap_mem_ker P u⟩ := by
  classical
  induction u using Finsupp.induction_linear with
  | zero =>
    rw [tmul_zero, map_zero, eq_comm, Algebra.Extension.Cotangent.mk_eq_zero_iff]
    exact Submodule.zero_mem _
  | add x y hx hy =>
    rw [tmul_add, map_add, hx, hy, ← map_add]
    congr 1
    exact Subtype.ext (map_add _ _ _).symm
  | single t c =>
    rw [Stacks.Algebra.Presentation.freeTensorToCotangent, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.finsuppScalarRight_apply_tmul, Finsupp.sum_single_index (by simp),
      Finsupp.linearCombination_single, Algebra.smul_def, mul_one, Stacks.Algebra.Presentation.relationCotangent]
    refine ((Stacks.Algebra.Presentation.algebraMap_smul_cotangent_mk P c _ (P.relation_mem_ker t))).trans ?_
    congr 1
    apply Subtype.ext
    change c * P.relation t = Stacks.Algebra.Presentation.relationMap P (Finsupp.single t c)
    rw [Stacks.Algebra.Presentation.relationMap_single]

/-- Since `P → B` is surjective, every element of `B ⊗_P M` is of the form `1 ⊗ m`. -/
theorem _root_.Stacks.Algebra.Presentation.tensor_eq_one_tmul {M : Type*} [AddCommGroup M] [Module P.Ring M]
    (c : B ⊗[P.Ring] M) : ∃ m : M, c = (1 : B) ⊗ₜ m := by
  induction c using TensorProduct.inductionOn with
  | tmul b m =>
    obtain ⟨p, rfl⟩ := P.algebraMap_surjective b
    exact ⟨p • m, by rw [tmul_smul, smul_tmul', Algebra.smul_def, mul_one]⟩
  | add x y hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨m', rfl⟩ := hy
    exact ⟨m + m', by rw [tmul_add]⟩

/-- `ρ : F/TrivRel → P` lands in `I`. -/
theorem _root_.Stacks.Algebra.Presentation.freeQuotientRelationMap_mem_ker (m : Stacks.Algebra.Presentation.freeQuotient P) :
    Stacks.Algebra.Presentation.freeQuotientRelationMap P m ∈ P.ker := by
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ m
  exact Stacks.Algebra.Presentation.relationMap_mem_ker P u

/-- `F/TrivRel → F ⊗ B → I/I²` is `ρ` followed by the projection. -/
theorem _root_.Stacks.Algebra.Presentation.freeTensorToCotangent_freeQuotientToTensor (m : Stacks.Algebra.Presentation.freeQuotient P) :
    (Stacks.Algebra.Presentation.freeTensorToCotangent P (Stacks.Algebra.Presentation.freeQuotientToTensor P m)) =
      Algebra.Extension.Cotangent.mk ⟨Stacks.Algebra.Presentation.freeQuotientRelationMap P m,
        (Stacks.Algebra.Presentation.freeQuotientRelationMap_mem_ker P m)⟩ := by
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ m
  exact (Stacks.Algebra.Presentation.freeTensorToCotangent_one_tmul P u)

/-- The surjection `F ⊗ B → I/I²` followed by `I/I² → Ω_{P/A} ⊗ B` is the differential of `L`. -/
theorem _root_.Stacks.Algebra.Presentation.cotangentComplex_freeTensorToCotangent (c : B ⊗[P.Ring] (T →₀ P.Ring)) :
    P.toExtension.cotangentComplex ((Stacks.Algebra.Presentation.freeTensorToCotangent P c)) = Stacks.Algebra.Presentation.relationDifferentialB P c := by
  obtain ⟨u, rfl⟩ := (Stacks.Algebra.Presentation.tensor_eq_one_tmul P c)
  rw [(Stacks.Algebra.Presentation.freeTensorToCotangent_one_tmul P), Algebra.Extension.cotangentComplex_mk]
  exact (Stacks.Algebra.Presentation.relationDifferentialB_freeQuotientToTensor P (Submodule.Quotient.mk u)).symm

/-- `F ⊗ B → I/I²` is surjective. -/
theorem _root_.Stacks.Algebra.Presentation.surjective_freeTensorToCotangent : Function.Surjective (Stacks.Algebra.Presentation.freeTensorToCotangent P) := by
  intro k
  obtain ⟨⟨a, ha⟩, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective k
  obtain ⟨u, rfl⟩ := Stacks.Algebra.Presentation.exists_relationMap_eq P a ha
  exact ⟨(1 : B) ⊗ₜ u, (Stacks.Algebra.Presentation.freeTensorToCotangent_one_tmul P u)⟩

/-- `1 ⊗ w = 0` in `B ⊗_P F` for `w ∈ I F`. -/
theorem _root_.Stacks.Algebra.Presentation.one_tmul_eq_zero_of_mem_smul {w : T →₀ P.Ring} (hw : w ∈ P.ker • (⊤ : Submodule P.Ring
    (T →₀ P.Ring))) : (1 : B) ⊗ₜ[P.Ring] w = 0 := by
  refine Submodule.smul_induction_on hw (fun a ha m _ => ?_) (fun x y hx hy => ?_)
  · rw [Stacks.Algebra.Presentation.tmul_smul_eq_algebraMap_smul, show algebraMap P.Ring B a = 0 from ha, zero_smul]
  · rw [tmul_add, hx, hy, add_zero]

/-- **The kernel of `F ⊗ B → I/I²` is the image of `Rel/TrivRel ⊗ B`.** -/
theorem _root_.Stacks.Algebra.Presentation.exists_relationBoundary_eq (c : B ⊗[P.Ring] (T →₀ P.Ring))
    (hc : (Stacks.Algebra.Presentation.freeTensorToCotangent P c) = 0) :
    letI := Stacks.Algebra.Presentation.relationModule P
    ∃ s : B ⊗[P.Ring] Stacks.Algebra.Presentation.relationQuotient P, Stacks.Algebra.Presentation.relationBoundary P s = c := by
  let _ := Stacks.Algebra.Presentation.relationModule P
  obtain ⟨u, rfl⟩ := (Stacks.Algebra.Presentation.tensor_eq_one_tmul P c)
  rw [(Stacks.Algebra.Presentation.freeTensorToCotangent_one_tmul P), Algebra.Extension.Cotangent.mk_eq_zero_iff] at hc
  have hrange : Submodule.map (Stacks.Algebra.Presentation.relationMap P) ⊤ = P.ker := by
    refine le_antisymm ?_ fun a ha => ?_
    · rintro _ ⟨u, -, rfl⟩
      exact Stacks.Algebra.Presentation.relationMap_mem_ker P u
    · obtain ⟨u, rfl⟩ := Stacks.Algebra.Presentation.exists_relationMap_eq P a ha
      exact ⟨u, trivial, rfl⟩
  have hsq : Stacks.Algebra.Presentation.relationMap P u ∈ Submodule.map (Stacks.Algebra.Presentation.relationMap P)
      (P.ker • (⊤ : Submodule P.Ring (T →₀ P.Ring))) := by
    rw [Submodule.map_smul'', hrange, smul_eq_mul, ← pow_two]
    exact hc
  obtain ⟨w, hw, hwu⟩ := hsq
  have hr : u - w ∈ Stacks.Algebra.Presentation.relations P := by
    change Stacks.Algebra.Presentation.relationMap P (u - w) = 0
    rw [map_sub, hwu, sub_self]
  refine ⟨(1 : B) ⊗ₜ Submodule.mkQ (Stacks.Algebra.Presentation.trivialRelations P) ⟨u - w, hr⟩,
    (Stacks.Algebra.Presentation.relationBoundary_tmul P ⟨u - w, hr⟩).trans ?_⟩
  change (1 : B) ⊗ₜ[P.Ring] (u - w) = _
  rw [tmul_sub, (Stacks.Algebra.Presentation.one_tmul_eq_zero_of_mem_smul P hw), sub_zero]

/-- `F ⊗ B → I/I²` kills the image of `Rel/TrivRel ⊗ B`. -/
theorem _root_.Stacks.Algebra.Presentation.freeTensorToCotangent_relationBoundary (s : B ⊗[P.Ring] Stacks.Algebra.Presentation.relationQuotient P) :
    letI := Stacks.Algebra.Presentation.relationModule P
    (Stacks.Algebra.Presentation.freeTensorToCotangent P (Stacks.Algebra.Presentation.relationBoundary P s)) = 0 := by
  let _ := Stacks.Algebra.Presentation.relationModule P
  induction s using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul b q =>
    rw [show b ⊗ₜ[P.Ring] q = b • ((1 : B) ⊗ₜ[P.Ring] q) by rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul, map_smul, Stacks.Algebra.Presentation.relationBoundary_tmul_one, Stacks.Algebra.Presentation.freeTensorToCotangent_freeQuotientToTensor]
    rw [show (⟨_, _⟩ : P.toExtension.ker) = 0 from
      Subtype.ext (Stacks.Algebra.Presentation.freeQuotientRelationMap_relationQuotientToFree P q), map_zero, smul_zero]

/-- **The degree `-1` component followed by `F ⊗ B → I/I²` is the arrow of Remark 08UP
followed by `ψ`.** -/
theorem _root_.Stacks.Algebra.Presentation.freeTensorToCotangent_lsComponentOne (c : (𝓔 1).CotangentSpace) :
    (Stacks.Algebra.Presentation.freeTensorToCotangent P ((Stacks.Algebra.Presentation.lsComponentOne P c))) =
      Algebra.Extension.Cotangent.map (Stacks.Algebra.Presentation.lsSectionHom P)
        (Stacks.CommAlgCat.naiveCotangentComparison A (CommAlgCat.of A B) c) := by
  have h := Stacks.Algebra.Extension.cotangentSpace_hom_ext (𝓔 1)
    ((Stacks.Algebra.Presentation.freeTensorToCotangent P) ∘ₗ (Stacks.Algebra.Presentation.lsComponentOne P))
    (Algebra.Extension.Cotangent.map (Stacks.Algebra.Presentation.lsSectionHom P) ∘ₗ
      Stacks.CommAlgCat.naiveCotangentComparison A (CommAlgCat.of A B))
    (fun (x : (𝒫).left.obj (op ⦋1⦌)) => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Stacks.Algebra.Presentation.lsComponentOne_tmul, Stacks.Algebra.Presentation.lsDerivOne,
        Stacks.Algebra.Presentation.freeTensorToCotangent_freeQuotientToTensor]
      refine Eq.trans ?_ (congrArg (Algebra.Extension.Cotangent.map (Stacks.Algebra.Presentation.lsSectionHom P))
        (Stacks.CommAlgCat.naiveCotangentComparison_tmul A (CommAlgCat.of A B) 1 x)).symm
      rw [one_smul, Algebra.Extension.Cotangent.map_mk]
      congr 1
      apply Subtype.ext
      refine ((Stacks.Algebra.Presentation.freeQuotientRelationMap_lsBiderivation P x)).trans ?_
      refine Eq.trans ?_ (congrArg (Stacks.Algebra.Presentation.lsSectionHom P).toAlgHom
        (Stacks.CommAlgCat.naiveCotangentComparison_subToKer_coe A (CommAlgCat.of A B) x)).symm
      exact (map_sub (Stacks.Algebra.Presentation.lsSection P) _ _).symm)
  exact LinearMap.congr_fun h c

/-- `Ω_{P₀/A} ⊗ B → Ω_{P/A} ⊗ B → Ω_{B/A}` is the canonical map. -/
theorem _root_.Stacks.Algebra.Presentation.toKaehler_lsComponentZero (c : (𝓔 0).CotangentSpace) :
    P.toExtension.toKaehler ((Stacks.Algebra.Presentation.lsComponentZero P c)) = (𝓔 0).toKaehler c := by
  have h := Stacks.Algebra.Extension.cotangentSpace_hom_ext (𝓔 0)
    (P.toExtension.toKaehler ∘ₗ (Stacks.Algebra.Presentation.lsComponentZero P)) (𝓔 0).toKaehler
    fun (x : (𝒫).left.obj (op ⦋0⦌)) => by
      refine (congrArg P.toExtension.toKaehler ((Stacks.Algebra.Presentation.lsComponentZero_tmul P x))).trans ?_
      refine (toKaehler_one_tmul_D P.toExtension ((Stacks.Algebra.Presentation.lsSection P x))).trans ?_
      refine Eq.trans ?_ (toKaehler_one_tmul_D (𝓔 0) x).symm
      exact congrArg (D A B) ((Stacks.Algebra.Presentation.algebraMap_lsSection P x))
  exact LinearMap.congr_fun h c

/-! ### The explicit map of Remark 08UP on elements -/

local notation "𝕂" => (Stacks.CommAlgCat.cotangentComplex A (CommAlgCat.of A B))
local notation "𝔼" => (Stacks.CommAlgCat.explicitNaiveComparison A (CommAlgCat.of A B))
local notation "ℕ𝕃" => (Stacks.Algebra.Extension.naiveComplex (𝓔 0))

omit P in
/-- In degree `-1`, the explicit map `L_{B/A} → NL(P₀ → B)` is `naiveCotangentComparison` on
the cotangent space of `P₁ → B`. -/
theorem _root_.Stacks.Algebra.Presentation.explicitNaiveComparison_f_negOne_apply (m : (𝕂).X (-1)) :
    (Stacks.Algebra.Extension.naiveComplexXNegOneIso (𝓔 0)).hom ((𝔼).f (-1) m) =
      Stacks.CommAlgCat.naiveCotangentComparison A (CommAlgCat.of A B)
        ((Stacks.Algebra.Presentation.cotangentDegreeIsoOne (A := A) (B := B)).hom m) := by
  rw [Stacks.CommAlgCat.explicitNaiveComparison_f, Stacks.CommAlgCat.comparisonComponent_negOne,
    Stacks.CommAlgCat.comparisonDegreeNegOne]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

omit P in
/-- In degree `0`, the explicit map `L_{B/A} → NL(P₀ → B)` is `cotangentDegreeIsoZero`. -/
theorem _root_.Stacks.Algebra.Presentation.explicitNaiveComparison_f_zero_apply (m : (𝕂).X 0) :
    (Stacks.Algebra.Extension.naiveComplexXZeroIso (𝓔 0)).hom ((𝔼).f 0 m) =
      (Stacks.Algebra.Presentation.cotangentDegreeIsoZero (A := A) (B := B)).hom m := by
  rw [Stacks.CommAlgCat.explicitNaiveComparison_f, Stacks.CommAlgCat.comparisonComponent_zero,
    Stacks.CommAlgCat.comparisonDegreeZero]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

omit P in
/-- The differential of `NL(P₀ → B)` is `I/I² → Ω_{P₀/A} ⊗ B` on elements. -/
theorem _root_.Stacks.Algebra.Presentation.naiveComplex_d_negOne_zero_apply (y : (ℕ𝕃).X (-1)) :
    (Stacks.Algebra.Extension.naiveComplexXZeroIso (𝓔 0)).hom ((ℕ𝕃).d (-1) 0 y) =
      (𝓔 0).cotangentComplex ((Stacks.Algebra.Extension.naiveComplexXNegOneIso (𝓔 0)).hom y) := by
  rw [Stacks.Algebra.Extension.naiveComplex_d]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

omit P in
/-- On elements, the differential of `L_{B/A}` from degree `-1` to degree `0` is `d₀ - d₁` on
cotangent spaces. -/
theorem _root_.Stacks.Algebra.Presentation.cotangentComplex_d_negOne_zero_apply (m : (𝕂).X (-1)) :
    (Stacks.Algebra.Presentation.cotangentDegreeIsoZero (A := A) (B := B)).hom ((𝕂).d (-1) 0 m) =
      (Algebra.Extension.CotangentSpace.map
          (Stacks.CommAlgCat.standardResolutionExtensionFace A (CommAlgCat.of A B) 0 0) -
        Algebra.Extension.CotangentSpace.map
          (Stacks.CommAlgCat.standardResolutionExtensionFace A (CommAlgCat.of A B) 0 1))
        ((Stacks.Algebra.Presentation.cotangentDegreeIsoOne (A := A) (B := B)).hom m) := by
  rw [Stacks.Algebra.Presentation.cotangentComplex_d_negOne_zero']
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

omit P in
/-- The differential of the lifted cotangent complex out of degree `0` vanishes. -/
theorem _root_.Stacks.Algebra.Presentation.cotangentComplexULift_d_zero_one (x : (Stacks.Algebra.Presentation.uliftCotangentComplex.{u, v, w} A B).X 0) :
    (Stacks.Algebra.Presentation.uliftCotangentComplex.{u, v, w} A B).d 0 1 x = 0 :=
  ULift.ext (((ModuleCat.isZero_iff_subsingleton).1
    (Stacks.CommAlgCat.cotangentComplex_isZero_pos A (CommAlgCat.of A B) 1 (by decide))).elim _ _)

/-! ### The isomorphisms on `H^{-1}` and `H⁰` -/

/-- **The comparison map is an isomorphism on `H^{-1}`.** -/
theorem _root_.Stacks.Algebra.Presentation.isIso_homologyMap_lsChainMap_negOne :
    IsIso (HomologicalComplex.homologyMap (Stacks.Algebra.Presentation.lsChainMap P) (-1)) := by
  have := Stacks.Cotangent.isIso_homologyMap_explicitNaiveComparison A (CommAlgCat.of A B) (-1)
    (Or.inl rfl)
  let _ := Stacks.Algebra.Presentation.relationModule P
  refine Stacks.HomologicalComplex.isIso_homologyMap_of_forall (Stacks.Algebra.Presentation.lsChainMap P) (-2) (-1) 0
    (by simp) (by simp) (fun y hy => ?_) (fun x hx y hy => ?_)
  · set t := (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).freeIso.hom y with ht
    have hdt : Stacks.Algebra.Presentation.relationDifferentialB P t = 0 := by
      rw [← Stacks.Algebra.Presentation.lsComplex_d_negOne_inv_apply, ht, Iso.hom_inv_id_apply, hy, map_zero]
    have hker : (Stacks.Algebra.Presentation.freeTensorToCotangent P t) ∈ LinearMap.ker P.toExtension.cotangentComplex := by
      rw [LinearMap.mem_ker, Stacks.Algebra.Presentation.cotangentComplex_freeTensorToCotangent, hdt]
      rfl
    obtain ⟨h, hh⟩ := (Stacks.Algebra.Presentation.bijective_h1Cotangent_map_lsSectionHom P).2 ⟨_, hker⟩
    have hy0 : (ℕ𝕃).d (-1) 0 ((Stacks.Algebra.Extension.naiveComplexXNegOneIso (𝓔 0)).inv h.val) = 0 := by
      apply ConcreteCategory.injective_of_mono_of_preservesPullback
        (Stacks.Algebra.Extension.naiveComplexXZeroIso (𝓔 0)).hom
      rw [Stacks.Algebra.Presentation.naiveComplex_d_negOne_zero_apply, Iso.inv_hom_id_apply, map_zero]
      exact h.property
    obtain ⟨x, hx, y', hy'⟩ := Stacks.HomologicalComplex.exists_of_epi_homologyMap (𝔼) (-2) (-1) 0
      (by simp) (by simp) _ hy0
    have hy'0 : y' = 0 := ((ModuleCat.isZero_iff_subsingleton).1
      (Stacks.Algebra.Extension.isZero_naiveComplex_X (𝓔 0) (-2) (by decide) (by decide))).elim _ _
    have hcomp : Stacks.CommAlgCat.naiveCotangentComparison A (CommAlgCat.of A B)
        ((Stacks.Algebra.Presentation.cotangentDegreeIsoOne (A := A) (B := B)).hom x) = h.val := by
      have e := congrArg (Stacks.Algebra.Extension.naiveComplexXNegOneIso (𝓔 0)).hom hy'
      rw [hy'0, map_zero, add_zero, Stacks.Algebra.Presentation.explicitNaiveComparison_f_negOne_apply,
        Iso.inv_hom_id_apply] at e
      exact e.symm
    have hν : (Stacks.Algebra.Presentation.freeTensorToCotangent P
        (t - (Stacks.Algebra.Presentation.lsComponentOne P) ((Stacks.Algebra.Presentation.cotangentDegreeIsoOne (A := A) (B := B)).hom x))) = 0 := by
      rw [map_sub, Stacks.Algebra.Presentation.freeTensorToCotangent_lsComponentOne, hcomp, sub_eq_zero]
      exact (congrArg Subtype.val hh).symm
    obtain ⟨s, hs⟩ := (Stacks.Algebra.Presentation.exists_relationBoundary_eq P _ hν)
    refine ⟨Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) (-1) x, ULift.ext hx,
      (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).relationIso.inv s, ?_⟩
    apply ConcreteCategory.injective_of_mono_of_preservesPullback
      (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).freeIso.hom
    rw [map_add, Stacks.Algebra.Presentation.lsChainMap_f, Stacks.Algebra.Presentation.lsChainComponent_negOne, Stacks.Algebra.Presentation.lsChainOne_apply, Stacks.Algebra.Presentation.uliftUp_down,
      Stacks.Algebra.Presentation.lsComplex_d_negTwo_inv_apply, hs, ← ht, add_sub_cancel]
  · have hm : (𝕂).d (-1) 0 x.down = 0 := by
      rw [← Stacks.Algebra.Presentation.cotangentComplexULift_d_apply, hx]
      rfl
    have hcyc : (𝓔 0).cotangentComplex (Stacks.CommAlgCat.naiveCotangentComparison A (CommAlgCat.of A B)
        ((Stacks.Algebra.Presentation.cotangentDegreeIsoOne (A := A) (B := B)).hom x.down)) = 0 := by
      rw [← LinearMap.comp_apply, Stacks.CommAlgCat.naiveCotangentComparison_cotangentComplex,
        ← Stacks.Algebra.Presentation.cotangentComplex_d_negOne_zero_apply, hm, map_zero]
    have hzero : Algebra.Extension.Cotangent.map (Stacks.Algebra.Presentation.lsSectionHom P)
        (Stacks.CommAlgCat.naiveCotangentComparison A (CommAlgCat.of A B)
          ((Stacks.Algebra.Presentation.cotangentDegreeIsoOne (A := A) (B := B)).hom x.down)) = 0 := by
      rw [← Stacks.Algebra.Presentation.freeTensorToCotangent_lsComponentOne]
      have e := congrArg (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).freeIso.hom hy
      rw [Stacks.Algebra.Presentation.lsChainMap_f, Stacks.Algebra.Presentation.lsChainComponent_negOne, Stacks.Algebra.Presentation.lsChainOne_apply,
        ← (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).relationIso.hom_inv_id_apply y,
        Stacks.Algebra.Presentation.lsComplex_d_negTwo_inv_apply] at e
      rw [e, Stacks.Algebra.Presentation.freeTensorToCotangent_relationBoundary]
    have hh := (Stacks.Algebra.Presentation.eq_zero_of_cotangentMap_lsSectionHom P _ hcyc hzero)
    have hE : (𝔼).f (-1) x.down = (ℕ𝕃).d (-2) (-1) 0 := by
      rw [map_zero]
      apply ConcreteCategory.injective_of_mono_of_preservesPullback
        (Stacks.Algebra.Extension.naiveComplexXNegOneIso (𝓔 0)).hom
      rw [Stacks.Algebra.Presentation.explicitNaiveComparison_f_negOne_apply, map_zero]
      exact hh
    obtain ⟨z, hz⟩ := Stacks.HomologicalComplex.exists_of_mono_homologyMap (𝔼) (-2) (-1) 0
      (by simp) (by simp) x.down hm 0 hE
    exact ⟨Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) (-2) z, ULift.ext hz⟩

/-- **The comparison map is an isomorphism on `H⁰`.** -/
theorem _root_.Stacks.Algebra.Presentation.isIso_homologyMap_lsChainMap_zero :
    IsIso (HomologicalComplex.homologyMap (Stacks.Algebra.Presentation.lsChainMap P) 0) := by
  have := Stacks.Cotangent.isIso_homologyMap_explicitNaiveComparison A (CommAlgCat.of A B) 0
    (Or.inr rfl)
  refine Stacks.HomologicalComplex.isIso_homologyMap_of_forall (Stacks.Algebra.Presentation.lsChainMap P) (-1) 0 1
    (by simp) (by simp) (fun y _ => ?_) (fun x _ y hy => ?_)
  · set t := (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).differentialIso.hom y with ht
    obtain ⟨c, hc⟩ := (𝓔 0).toKaehler_surjective (P.toExtension.toKaehler t)
    have hk : P.toExtension.toKaehler (t - (Stacks.Algebra.Presentation.lsComponentZero P) c) = 0 :=
      (map_sub P.toExtension.toKaehler _ _).trans (by
        rw [Stacks.Algebra.Presentation.toKaehler_lsComponentZero, hc, sub_self])
    obtain ⟨k, hk'⟩ := (P.toExtension.exact_cotangentComplex_toKaehler _).1 hk
    obtain ⟨s, rfl⟩ := (Stacks.Algebra.Presentation.surjective_freeTensorToCotangent P k)
    rw [Stacks.Algebra.Presentation.cotangentComplex_freeTensorToCotangent] at hk'
    refine ⟨Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) 0
      ((Stacks.Algebra.Presentation.cotangentDegreeIsoZero (A := A) (B := B)).inv c),
      Stacks.Algebra.Presentation.cotangentComplexULift_d_zero_one _, (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).freeIso.inv s, ?_⟩
    apply ConcreteCategory.injective_of_mono_of_preservesPullback
      (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).differentialIso.hom
    rw [map_add, Stacks.Algebra.Presentation.lsChainMap_f, Stacks.Algebra.Presentation.lsChainComponent_zero, Stacks.Algebra.Presentation.lsChainZero_apply, Stacks.Algebra.Presentation.uliftUp_down,
      Iso.inv_hom_id_apply, Stacks.Algebra.Presentation.lsComplex_d_negOne_inv_apply, hk', ← ht, add_sub_cancel]
  · have h1 : (Stacks.Algebra.Presentation.lsComponentZero P ((Stacks.Algebra.Presentation.cotangentDegreeIsoZero (A := A) (B := B)).hom x.down)) =
        Stacks.Algebra.Presentation.relationDifferentialB P ((Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).freeIso.hom y) := by
      have e := congrArg (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).differentialIso.hom hy
      rw [Stacks.Algebra.Presentation.lsChainMap_f, Stacks.Algebra.Presentation.lsChainComponent_zero, Stacks.Algebra.Presentation.lsChainZero_apply,
        ← (Stacks.Algebra.Presentation.lichtenbaumSchlessingerComplex P).freeIso.hom_inv_id_apply y,
        Stacks.Algebra.Presentation.lsComplex_d_negOne_inv_apply] at e
      exact e
    have h2 : (𝓔 0).toKaehler ((Stacks.Algebra.Presentation.cotangentDegreeIsoZero (A := A) (B := B)).hom x.down) = 0 := by
      rw [← Stacks.Algebra.Presentation.toKaehler_lsComponentZero, h1, ← Stacks.Algebra.Presentation.cotangentComplex_freeTensorToCotangent]
      exact P.toExtension.exact_cotangentComplex_toKaehler.apply_apply_eq_zero _
    obtain ⟨k, hk⟩ := ((𝓔 0).exact_cotangentComplex_toKaehler _).1 h2
    have hm : (𝕂).d 0 1 x.down = 0 := congrArg ULift.down (Stacks.Algebra.Presentation.cotangentComplexULift_d_zero_one x)
    have hE : (𝔼).f 0 x.down =
        (ℕ𝕃).d (-1) 0 ((Stacks.Algebra.Extension.naiveComplexXNegOneIso (𝓔 0)).inv k) := by
      apply ConcreteCategory.injective_of_mono_of_preservesPullback
        (Stacks.Algebra.Extension.naiveComplexXZeroIso (𝓔 0)).hom
      rw [Stacks.Algebra.Presentation.explicitNaiveComparison_f_zero_apply, Stacks.Algebra.Presentation.naiveComplex_d_negOne_zero_apply,
        Iso.inv_hom_id_apply, hk]
    obtain ⟨z, hz⟩ := Stacks.HomologicalComplex.exists_of_mono_homologyMap (𝔼) (-1) 0 1
      (by simp) (by simp) x.down hm _ hE
    exact ⟨Stacks.Algebra.Presentation.uliftUp.{u, v, w} (A := A) (B := B) (-1) z, ULift.ext hz⟩

end Algebra.Presentation

end
