module

public import StacksFrontier.AlgebraicGeometry.DeRham.HodgeCohomology.CanonicalCupProduct
public import StacksFrontier.AlgebraicGeometry.DeRham.HodgeFiltration.CanonicalPairingLaws
import StacksCore.Tactic.StacksAttribute

/-!
# Associativity and graded commutativity of the cup product on Hodge cohomology

Let `φ : A ⟶ 𝒪_X` be a morphism of sheaves of commutative rings on a ringed space `X` (for a
morphism of schemes `p : X ⟶ S`, `A = p^{-1}𝒪_S`) and let `Ω^p` be the exterior powers of its
sheaf of relative differentials. Section 50.5 of the source (Tag 0FM4) defines the Hodge
cohomology `H^n_{Hodge}(X/S) = ⨁_{p + q = n} H^q(X, Ω^p)` and the cup product

`∪ : H^i_{Hodge}(X/S) × H^j_{Hodge}(X/S) ⟶ H^{i + j}_{Hodge}(X/S)`

combining the wedge product of forms with the cup product of Cohomology, Section 0FKU. We
construct that cup product and show, as in Tag 0FM5, that it is associative and graded
commutative.

The grading is the total degree `p + q` of `H^q(X, Ω^p)`, and the sign of graded commutativity
is that of the total degrees. The cup product of pure bidegrees carries the Koszul sign
`(-1)^{qp'}` of reading `H^q(X, Ω^p)` as the degree-`p + q` cohomology of `Ω^p[-p]`.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.hodgeCohomologyCupProduct`: the cup product of Cohomology,
  Section 0FKU on the groups `H^q(X, Ω^p)`, as a
  `AlgebraicGeometry.SheafOfModules.HodgeCohomologyCupProduct`.
* `AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct`: the cup product on `H^*_{Hodge}(X/S)`,
  the biadditive extension to the direct sums of the cup product of pure bidegrees.

## Main results

* `AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct_assoc`: the cup product on
  `H^*_{Hodge}(X/S)` is associative.
* `AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct_comm`: the cup product on
  `H^*_{Hodge}(X/S)` is graded commutative, `x ∪ y = (-1)^{nm} y ∪ x` for `x` of total degree `n`
  and `y` of total degree `m`.

## References

* [Stacks Project, Tag 0FM5](https://stacks.math.columbia.edu/tag/0FM5)
* [Stacks Project, Tag 0FM4](https://stacks.math.columbia.edu/tag/0FM4)
* [Stacks Project, Tag 0FM3](https://stacks.math.columbia.edu/tag/0FM3)
* [Stacks Project, Section 0FKU](https://stacks.math.columbia.edu/tag/0FKU)
* [Stacks Project, Tag 0FP4](https://stacks.math.columbia.edu/tag/0FP4)
* [Stacks Project, Tag 0FP5](https://stacks.math.columbia.edu/tag/0FP5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape _root_.Stacks.CategoryTheory.ComplexShape Opposite
open TopologicalSpace
open Stacks.SheafOfModules.Tensor (sheafTensor)
open Stacks.Cohomology.DerivedGlobalCupProduct (cohomologyModule)
open scoped TensorProduct DirectSum Stacks.Topology.SheafTensorAdditiveOnOpens

universe u

attribute [local implicit_reducible] Stacks.SheafOfModules.Tensor.ringSheaf

namespace AlgebraicGeometry.SheafOfModules

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.AlgebraicGeometry.SheafOfModules.abelianModules Stacks.AlgebraicGeometry.SheafOfModules.hasSheafifyOpens Stacks.AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijectiveOpens

variable {X : RingedSpace.{u, u}} {A : TopCat.Sheaf CommRingCat.{u} X.carrier} {φ : A ⟶ X.sheaf}
  (B : Stacks.SheafOfModules.TensorExteriorSymmetricAlgebras
    (Opens.grothendieckTopology X.carrier) (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentials.{u, u, u} φ))

/-- Reading a class of `H^n(moduleDerived Ω^p[0])` in an equal degree `n'` is reindexing the
corresponding Hodge cohomology class. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentIso_eqToHom {p : ℕ} {n n' : ℤ} (h : n = n')
    (y : cohomologyModule (Stacks.AlgebraicGeometry.SheafOfModules.moduleDerived (Stacks.AlgebraicGeometry.SheafOfModules.singleNat (Stacks.AlgebraicGeometry.SheafOfModules.deRhamTerm B p))) n) :
    Stacks.AlgebraicGeometry.SheafOfModules.ofHodgeComponentBase B ((Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentIso B p n').hom.hom
        ((eqToHom (congrArg (cohomologyModule (Stacks.AlgebraicGeometry.SheafOfModules.moduleDerived (Stacks.AlgebraicGeometry.SheafOfModules.singleNat (Stacks.AlgebraicGeometry.SheafOfModules.deRhamTerm B p)))) h)).hom
          y)) =
      Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg B h (Stacks.AlgebraicGeometry.SheafOfModules.ofHodgeComponentBase B ((Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentIso B p n).hom.hom y)) := by
  subst h
  rfl

/-- A Hodge cohomology class through `hodgeComponentIso` and back. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentIso_inv_hom_apply {p : ℕ} {n : ℤ}
    (y : cohomologyModule (Stacks.AlgebraicGeometry.SheafOfModules.moduleDerived (Stacks.AlgebraicGeometry.SheafOfModules.singleNat (Stacks.AlgebraicGeometry.SheafOfModules.deRhamTerm B p))) n) :
    (Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentIso B p n).inv.hom (Stacks.AlgebraicGeometry.SheafOfModules.toHodgeComponentBase B
      (Stacks.AlgebraicGeometry.SheafOfModules.ofHodgeComponentBase B ((Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentIso B p n).hom.hom y))) = y :=
  ModuleCat.inv_hom_apply _ y

section Monoidal

attribute [local instance] Stacks.SheafOfModules.monoidalCategorySheafTensor
  Stacks.SheafOfModules.symmetricCategorySheafTensor
  Stacks.SheafOfModules.monoidalPreadditiveSheafTensor
  Stacks.Cohomology.MonoidalComplexesOfModules.cochainComplexMonoidalCategory

/-- The cup product of Cohomology, Section 0FKU on the groups `H^q(X, Ω^p)` is associative
whenever the multiplications of forms are, as in Cohomology, Lemma 0FP4. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup_assoc {p p' p'' r s s' t : ℕ} (hs : s = s')
    (m₁ : Stacks.AlgebraicGeometry.SheafOfModules.FormsMultiplication B p p' r) (m₂ : Stacks.AlgebraicGeometry.SheafOfModules.FormsMultiplication B r p'' s)
    (m₃ : Stacks.AlgebraicGeometry.SheafOfModules.FormsMultiplication B p' p'' t) (m₄ : Stacks.AlgebraicGeometry.SheafOfModules.FormsMultiplication B p t s')
    (h : Stacks.AlgebraicGeometry.SheafOfModules.IsAssociativeTriple B m₁ m₂ m₃ m₄) (q q' q'' : ℤ)
    (ξ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p q) (ζ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p' q')
    (θ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p'' q'') :
    Stacks.AlgebraicGeometry.SheafOfModules.reindexHodge B hs (add_assoc q q' q'')
        (Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup B m₂ (q + q') q'' (Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup B m₁ q q' ξ ζ) θ) =
      Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup B m₄ q (q' + q'') ξ (Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup B m₃ q' q'' ζ θ) := by
  subst hs
  have hcx := Stacks.AlgebraicGeometry.SheafOfModules.multiplicationInt_assoc (Stacks.AlgebraicGeometry.SheafOfModules.singleMultiplication m₁) (Stacks.AlgebraicGeometry.SheafOfModules.singleMultiplication m₂)
    (Stacks.AlgebraicGeometry.SheafOfModules.singleMultiplication m₃) (Stacks.AlgebraicGeometry.SheafOfModules.singleMultiplication m₄)
    (Stacks.AlgebraicGeometry.SheafOfModules.singleMultiplication_assoc_value m₁ m₂ m₃ m₄ (Stacks.AlgebraicGeometry.SheafOfModules.isAssociativeTriple_tmul B h))
  have he := Stacks.AlgebraicGeometry.SheafOfModules.canonicalPairingModule_assoc _ _ _ _ hcx q q' q''
    ((Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentIso B p q).inv.hom (Stacks.AlgebraicGeometry.SheafOfModules.toHodgeComponentBase B ξ))
    ((Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentIso B p' q').inv.hom (Stacks.AlgebraicGeometry.SheafOfModules.toHodgeComponentBase B ζ))
    ((Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentIso B p'' q'').inv.hom (Stacks.AlgebraicGeometry.SheafOfModules.toHodgeComponentBase B θ))
  rw [Stacks.Cohomology.DerivedGlobalCupProduct.cohomologyCast] at he
  simp only [Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup, Stacks.AlgebraicGeometry.SheafOfModules.reindexHodge, Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeForm_rfl, Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentIso_inv_hom_apply]
  rw [← Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentIso_eqToHom, he]

end Monoidal

section Symmetric

attribute [local instance] Stacks.SheafOfModules.monoidalCategorySheafTensor
  Stacks.SheafOfModules.symmetricCategorySheafTensor
  Stacks.SheafOfModules.monoidalPreadditiveSheafTensor
  Stacks.SheafOfModules.monoidalClosedSheafTensor
  Stacks.SheafOfModules.preservesColimit_tensorRight_sheafTensor
  Stacks.Cohomology.MonoidalComplexesOfModules.cochainComplexMonoidalCategory
  Stacks.Cohomology.MonoidalComplexesOfModules.cochainComplexSymmetricCategory

/-- The cup product of Cohomology, Section 0FKU on the groups `H^q(X, Ω^p)`: transposing the
multiplication of forms transposes the pairing, with the sign `(-1)^{qq'}`, as in Cohomology,
Lemma 0FP5. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup_comm
    {p p' r r' : ℕ} (hr : r' = r) (m : Stacks.AlgebraicGeometry.SheafOfModules.FormsMultiplication B p p' r)
    (m' : Stacks.AlgebraicGeometry.SheafOfModules.FormsMultiplication B p' p r') (k : ℤ) (h : Stacks.AlgebraicGeometry.SheafOfModules.IsScaledTranspose B m m' k) (q q' : ℤ)
    (ξ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p q) (ζ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p' q') :
    Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup B m q q' ξ ζ =
      (k * ((q * q').negOnePow : ℤ)) • Stacks.AlgebraicGeometry.SheafOfModules.reindexHodge B hr (add_comm q' q)
        (Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup B m' q' q ζ ξ) := by
  subst hr
  have hcx := Stacks.AlgebraicGeometry.SheafOfModules.multiplicationInt_braiding (Stacks.AlgebraicGeometry.SheafOfModules.singleMultiplication m)
    (Stacks.AlgebraicGeometry.SheafOfModules.singleMultiplication (k • m'))
    (Stacks.AlgebraicGeometry.SheafOfModules.singleMultiplication_comm_value m (k • m') (Stacks.AlgebraicGeometry.SheafOfModules.isScaledTranspose_tmul B h))
  have he := Stacks.AlgebraicGeometry.SheafOfModules.canonicalPairingModule_comm _ _ hcx q q'
    ((Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentIso B p q).inv.hom (Stacks.AlgebraicGeometry.SheafOfModules.toHodgeComponentBase B ξ))
    ((Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentIso B p' q').inv.hom (Stacks.AlgebraicGeometry.SheafOfModules.toHodgeComponentBase B ζ))
  rw [Stacks.AlgebraicGeometry.SheafOfModules.singleMultiplication_zsmul, Stacks.AlgebraicGeometry.SheafOfModules.canonicalPairingModule_zsmul,
    Stacks.Cohomology.DerivedGlobalCupProduct.cohomologyCast] at he
  simp only [Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup, Stacks.AlgebraicGeometry.SheafOfModules.reindexHodge, Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeForm_rfl]
  rw [he, ← Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentIso_eqToHom, ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul,
    map_zsmul, map_zsmul, smul_smul, mul_comm]
  rfl

end Symmetric

/-- The cup product of Cohomology, Section 0FKU on the groups `H^q(X, Ω^p)`, with its
bilinearity, associativity and graded commutativity. -/
def _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCupProduct : Stacks.AlgebraicGeometry.SheafOfModules.HodgeCohomologyCupProduct B where
  cup m q q' := Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup B m q q'
  cup_add_left m q q' := Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup_add_left B m q q'
  cup_add_right m q q' := Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup_add_right B m q q'
  cup_smul_left m q q' := Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup_smul_left B m q q'
  cup_smul_right m q q' := Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup_smul_right B m q q'
  cup_assoc hs m₁ m₂ m₃ m₄ h q q' q'' ξ ζ θ :=
    Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup_assoc B hs m₁ m₂ m₃ m₄ h q q' q'' ξ ζ θ
  cup_comm hr m m' k h q q' ξ ζ := Stacks.AlgebraicGeometry.SheafOfModules.hodgeComponentCup_comm B hr m m' k h q q' ξ ζ

/-- The cup product on Hodge cohomology in pure bidegrees

`∪ : H^q(X, Ω^p) × H^{q'}(X, Ω^{p'}) ⟶ H^{q + q'}(X, Ω^{p + p'})`

of Section 50.5: the cup product of Cohomology, Section 0FKU along the wedge product of
Tag 0FM2, with the Koszul sign `(-1)^{qp'}` (`AlgebraicGeometry.SheafOfModules.hodgeCupProduct`),
for the constructed cup product `hodgeCohomologyCupProduct`. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCup (p p' : ℕ) (q q' : ℤ) (ξ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p q)
    (ζ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p' q') : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B (p + p') (q + q') :=
  Stacks.AlgebraicGeometry.SheafOfModules.hodgeCupProduct B (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCupProduct B) p p' q q' ξ ζ

/-! ### Transport along equalities of degrees -/

/-- Reindexing a Hodge cohomology class does not change it up to heterogeneous equality. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.reindexHodge_heq {p p' : ℕ} {q q' : ℤ} (hp : p = p') (hq : q = q')
    (x : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p q) : HEq (Stacks.AlgebraicGeometry.SheafOfModules.reindexHodge B hp hq x) x := by
  subst hp hq; rfl

/-- Reindexing the cohomological degree does not change a class up to heterogeneous equality. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg_heq {p : ℕ} {q q' : ℤ} (hq : q = q')
    (x : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p q) : HEq (Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg B hq x) x := by
  subst hq; rfl

/-- Reindexing the cohomological degree is additive. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg_add {p : ℕ} {q q' : ℤ} (hq : q = q')
    (x y : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p q) :
    Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg B hq (x + y) = Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg B hq x + Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg B hq y := by
  subst hq; rfl

/-- Reindexing the cohomological degree commutes with integer multiples. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg_zsmul {p : ℕ} {q q' : ℤ} (hq : q = q') (k : ℤ)
    (x : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p q) :
    Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg B hq (k • x) = k • Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg B hq x := by
  subst hq; rfl

/-- Integer multiples of heterogeneously equal Hodge classes are heterogeneously equal. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.zsmul_hodge_heq {p p' : ℕ} {q q' : ℤ} (hp : p = p') (hq : q = q') (k : ℤ)
    {x : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p q} {y : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p' q'}
    (h : HEq x y) : HEq (k • x) (k • y) := by
  subst hp hq; cases h; rfl

/-- The index set of the summands of `H^n_{Hodge}`: the bidegrees `(p, q)` with `p + q = n`. -/
abbrev _root_.Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree (n : ℕ) := {i : ℕ × ℕ // i.1 + i.2 = n}

/-- A total Hodge cohomology class read in another, equal, total degree. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeTotal {n n' : ℕ} (h : n = n') :
    Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomology B n →+ Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomology B n' := by
  subst h
  exact AddMonoidHom.id _

/-- Reindexing the total degree on a class of pure bidegree. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeTotal_of {n n' : ℕ} (h : n = n') (i : Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree n)
    (x : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B i.val.1 (i.val.2 : ℤ)) :
    Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeTotal B h (DirectSum.of (fun i : Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree n =>
        (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B i.val.1 (i.val.2 : ℤ) : Type u)) i x) =
      DirectSum.of (fun i : Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree n' =>
        (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B i.val.1 (i.val.2 : ℤ) : Type u)) ⟨i.val,
            i.property.trans h⟩ x := by
  subst h; rfl

/-- Two summand inclusions agree on heterogeneously equal classes in equal bidegrees. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeOf_congr {n : ℕ} {i j : Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree n} (h : i.val = j.val)
    {x : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B i.val.1 (i.val.2 : ℤ)}
    {y : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B j.val.1 (j.val.2 : ℤ)} (hxy : HEq x y) :
    DirectSum.of (fun i : Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree n =>
        (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B i.val.1 (i.val.2 : ℤ) : Type u)) i x =
      DirectSum.of (fun i : Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree n =>
        (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B i.val.1 (i.val.2 : ℤ) : Type u)) j y := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  subst h
  cases hxy
  rfl

/-! ### The cup product of pure bidegrees as a biadditive map -/

/-- The cup product of pure bidegrees is additive in its first variable. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeCupProduct_add_left (p p' : ℕ) (q q' : ℤ)
    (ξ ξ' : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p q) (ζ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p' q') :
    Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCup B p p' q q' (ξ + ξ') ζ =
      Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCup B p p' q q' ξ ζ + Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCup B p p' q q' ξ' ζ := by
  simp only [Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCup, Stacks.AlgebraicGeometry.SheafOfModules.hodgeCupProduct, (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCupProduct B).cup_add_left,
    smul_add]

/-- The cup product of pure bidegrees is additive in its second variable. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeCupProduct_add_right (p p' : ℕ) (q q' : ℤ)
    (ξ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p q) (ζ ζ' : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p' q') :
    Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCup B p p' q q' ξ (ζ + ζ') =
      Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCup B p p' q q' ξ ζ + Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCup B p p' q q' ξ ζ' := by
  simp only [Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCup, Stacks.AlgebraicGeometry.SheafOfModules.hodgeCupProduct, (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCupProduct B).cup_add_right,
    smul_add]

/-- The cup product of pure bidegrees respects equalities of cohomological degrees. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeCupProduct_heq {p p' : ℕ} {q₁ q₂ q₁' q₂' : ℤ} (hq : q₁ = q₂) (hq' : q₁' = q₂')
    {ξ₁ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p q₁} {ξ₂ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p q₂}
    {ζ₁ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p' q₁'} {ζ₂ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B p' q₂'}
    (hξ : HEq ξ₁ ξ₂) (hζ : HEq ζ₁ ζ₂) :
    HEq (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCup B p p' q₁ q₁' ξ₁ ζ₁) (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCup B p p' q₂ q₂' ξ₂ ζ₂) := by
  subst hq hq'; cases hξ; cases hζ; rfl

/-- The summand of the total cup product at a pair of bidegrees. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeCupSummand {n m : ℕ} (i : Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree n) (j : Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree m) :
    (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B i.val.1 (i.val.2 : ℤ) : Type u) →+
      (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B j.val.1 (j.val.2 : ℤ) : Type u) →+ Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomology B (n + m) :=
  AddMonoidHom.mk' (fun ξ => AddMonoidHom.mk' (fun ζ =>
      DirectSum.of (fun k : Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree (n + m) =>
          (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B k.val.1 (k.val.2 : ℤ) : Type u))
        ⟨(i.val.1 + j.val.1, i.val.2 + j.val.2),
            by have := i.property; have := j.property; dsimp only; omega⟩
        (Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg B (Nat.cast_add i.val.2 j.val.2).symm
          (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCup B i.val.1 j.val.1 (i.val.2 : ℤ) (j.val.2 : ℤ) ξ ζ)))
      (fun ζ ζ' => by
        rw [Stacks.AlgebraicGeometry.SheafOfModules.hodgeCupProduct_add_right, Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg_add, map_add]))
    (fun ξ ξ' => by
      ext ζ
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      rw [Stacks.AlgebraicGeometry.SheafOfModules.hodgeCupProduct_add_left, Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg_add, map_add])

/-- The cup product on Hodge cohomology

`∪ : H^n_{Hodge}(X/S) × H^m_{Hodge}(X/S) ⟶ H^{n + m}_{Hodge}(X/S)`,

the biadditive extension of the cup product of pure bidegrees. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct (n m : ℕ) :
    Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomology B n →+ Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomology B m →+ Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomology B (n + m) :=
  DirectSum.toAddMonoid fun i =>
    (DirectSum.toAddMonoid fun j => (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCupSummand B i j).flip).flip

/-- On classes of pure bidegree the total cup product is the cup product of pure bidegrees:
`ξ ∪ ξ' ∈ H^{q + q'}(X, Ω^{p + p'})` for `ξ ∈ H^q(X, Ω^p)` and `ξ' ∈ H^{q'}(X, Ω^{p'})`. -/
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct_of {n m : ℕ} (i : Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree n) (j : Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree m)
    (ξ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B i.val.1 (i.val.2 : ℤ))
    (ζ : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B j.val.1 (j.val.2 : ℤ)) :
    Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct B n m
        (DirectSum.of (fun i : Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree n =>
          (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B i.val.1 (i.val.2 : ℤ) : Type u)) i ξ)
        (DirectSum.of (fun j : Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree m =>
          (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B j.val.1 (j.val.2 : ℤ) : Type u)) j ζ) =
      DirectSum.of (fun k : Stacks.AlgebraicGeometry.SheafOfModules.HodgeBidegree (n + m) =>
          (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyComponent B k.val.1 (k.val.2 : ℤ) : Type u))
        ⟨(i.val.1 + j.val.1, i.val.2 + j.val.2),
            by have := i.property; have := j.property; dsimp only; omega⟩
        (Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg B (Nat.cast_add i.val.2 j.val.2).symm
          (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCup B i.val.1 j.val.1 (i.val.2 : ℤ) (j.val.2 : ℤ) ξ ζ)) := by
  simp only [Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct, DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply]
  rfl

/-- The cup product on `H^*_{Hodge}(X/S)` is associative: `(x ∪ y) ∪ z = x ∪ (y ∪ z)` for `x`,
`y`, `z` of total degrees `n`, `m`, `l`, the two sides read in the same group
`H^{n + m + l}_{Hodge}(X/S)`. -/
@[stacks 0FM5 "the cup product on H^*_Hodge(X/S) = ⨁_{p+q=n} H^q(X, Ω^p) is associative; the cup \
product is constructed (hodgeCohomologyCupProduct: the 0FKU pairing of the ringed space \
(X, A) along the wedge product), nothing assumed"]
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct_assoc (n m l : ℕ) (x : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomology B n)
    (y : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomology B m) (z : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomology B l) :
    Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeTotal B (add_assoc n m l)
        (Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct B (n + m) l (Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct B n m x y) z) =
      Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct B n (m + l) x (Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct B m l y z) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | of i ξ =>
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y y' hy hy' => simp [hy, hy']
  | of j ζ =>
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' => simp [hz, hz']
  | of k θ =>
  rw [Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct_of, Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct_of, Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct_of,
    Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct_of, Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeTotal_of]
  refine Stacks.AlgebraicGeometry.SheafOfModules.hodgeOf_congr B (Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)) ?_
  refine (Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg_heq B _ _).trans (HEq.trans ?_ (Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg_heq B _ _).symm)
  refine (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCupProduct_heq B (Nat.cast_add i.val.2 j.val.2) rfl
    (Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg_heq B _ _) HEq.rfl).trans (HEq.trans ?_
      (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCupProduct_heq B rfl (Nat.cast_add j.val.2 k.val.2) HEq.rfl
        (Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg_heq B _ _)).symm)
  exact (Stacks.AlgebraicGeometry.SheafOfModules.reindexHodge_heq B _ _ _).symm.trans
    (heq_of_eq (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCupProduct_assoc B (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCupProduct B) _ _ _ _ _ _ ξ ζ θ))

/-- The cup product on `H^*_{Hodge}(X/S)` is graded commutative: `x ∪ y = (-1)^{nm} y ∪ x` for
`x` of degree `n` and `y` of degree `m`. -/
@[stacks 0FM5 "the cup product on H^*_Hodge(X/S) is graded commutative, x ∪ y = (-1)^(nm) y ∪ x \
for x, y of total degrees n, m; the cup product is constructed (hodgeCohomologyCupProduct), \
nothing assumed"]
theorem _root_.Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct_comm (n m : ℕ) (x : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomology B n)
    (y : Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomology B m) :
    Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct B n m x y =
      ((((n : ℤ) * m).negOnePow : ℤ)) •
        Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeTotal B (add_comm m n) (Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct B m n y x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx', smul_add]
  | of i ξ =>
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y y' hy hy' => simp [hy, hy', smul_add]
  | of j ζ =>
  rw [Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct_of, Stacks.AlgebraicGeometry.SheafOfModules.hodgeTotalCupProduct_of, Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeTotal_of, ← map_zsmul]
  refine Stacks.AlgebraicGeometry.SheafOfModules.hodgeOf_congr B (Prod.ext (add_comm _ _) (add_comm _ _)) ?_
  have hs : ((((i.val.1 : ℤ) + (i.val.2 : ℤ)) * ((j.val.1 : ℤ) + (j.val.2 : ℤ))).negOnePow : ℤ) =
      ((((n : ℤ) * m).negOnePow : ℤ)) := by
    rw [show ((i.val.1 : ℤ) + (i.val.2 : ℤ)) = n by exact_mod_cast i.property,
      show ((j.val.1 : ℤ) + (j.val.2 : ℤ)) = m by exact_mod_cast j.property]
  refine (Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg_heq B _ _).trans ?_
  rw [Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCup, Stacks.AlgebraicGeometry.SheafOfModules.hodgeCupProduct_comm B (Stacks.AlgebraicGeometry.SheafOfModules.hodgeCohomologyCupProduct B), hs]
  refine (Stacks.AlgebraicGeometry.SheafOfModules.zsmul_hodge_heq B (Nat.add_comm _ _) (add_comm _ _) _
    (Stacks.AlgebraicGeometry.SheafOfModules.reindexHodge_heq B _ _ _)).trans ?_
  exact Stacks.AlgebraicGeometry.SheafOfModules.zsmul_hodge_heq B rfl (Nat.cast_add _ _).symm _ (Stacks.AlgebraicGeometry.SheafOfModules.reindexHodgeDeg_heq B _ _).symm

end AlgebraicGeometry.SheafOfModules

end
