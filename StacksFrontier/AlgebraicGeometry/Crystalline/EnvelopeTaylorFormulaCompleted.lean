module

public import StacksFrontier.AlgebraicGeometry.Crystalline.EnvelopeTaylorFormula
public import StacksFrontier.AlgebraicGeometry.Crystalline.ThetaMonomialFamily

/-!
# Taylor's formula on the completed divided power envelope

Let `E = D_{P,γ}(J)` be the divided power envelope of a polynomial presentation
`P = A[x_i : i ∈ ι] ⊇ J`, with `ι` finite, and let `D` be its `p`-adic completion, the ring of
[Stacks, Lemma 60.17.5, Tag 07L5], with universal differential `d : D → Ω̂^1_D`.
`StacksFrontier/AlgebraicGeometry/Crystalline/EnvelopeTaylorFormula.lean` proves Taylor's formula
for `E` with the Taylor operators `θ_K` and `δ_i = θ_{e_i}`.  This file carries it to `D`.

## Main results

* `Crystalline.envelopeCompletionFormsDifferential_inclusion` — `d(a) = ∑_i δ_i(a) d x_i` for
  `a ∈ E`, read in `D`.
* `Crystalline.envelopeCompletionDelta` — for a basis of `Ω̂^1_D` on the `d x_i`, the
  coordinates `δ̂_i(x)` of `d x`; they extend the `δ_i` of `E`
  (`Crystalline.envelopeCompletionDelta_inclusion`), are additive divided power derivations
  killing `A` (`..._mul`, `..._algebraMap`, `..._dpow`) and commute
  (`Crystalline.envelopeCompletionDelta_comm`).
* `Crystalline.envelopeCompletionDeltaPow` — their composites `δ̂_K`, extending the `θ_K`
  (`Crystalline.envelopeCompletionDeltaPow_inclusion`).
* `Crystalline.envelopeCompletion_taylor_levels` — **Taylor's formula at the levels**: for a
  divided power endomorphism `ρ` of `D` over `A` compatible with the augmentation, with
  `ξ_i = x_i - ρ(x_i)`, every `a ∈ D` satisfies, modulo `p^n D`,
  `a ≡ ∑_K ρ(δ̂_K a) ξ^{[K]}` and `ρ(a) ≡ ∑_K δ̂_K(a) (-ξ)^{[K]}`, over a finite set outside which
  `δ̂_K a ∈ p^n D`.

## References

* [Stacks Project, Tag 07L5](https://stacks.math.columbia.edu/tag/07L5)
-/

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

attribute [local instance high]
  Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.instHasSheafifyAddCommGrpCat

@[expose] public noncomputable section

namespace Crystalline

open DividedPowers

universe u

attribute [local instance] Stacks.Crystalline.dpMorphismRingHomClass

/-! ### The `p`-adic filtration -/

section PAdic

/-- **An additive map preserves the `p`-adic filtration**: `f(p^n z) = p^n f(z)`. -/
theorem _root_.Stacks.Crystalline.map_mem_pAdicIdeal_pow {R S : Type*} [CommRing R] [CommRing S] (p n : ℕ) (f : R →+ S)
    {x : R} (hx : x ∈ Stacks.DividedPowers.pAdicIdeal (A := R) p ^ n) : f x ∈ Stacks.DividedPowers.pAdicIdeal (A := S) p ^ n := by
  rw [Stacks.DividedPowers.pAdicIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx ⊢
  obtain ⟨a, rfl⟩ := hx
  refine ⟨f a, ?_⟩
  have h1 : a * (p : R) ^ n = (p ^ n : ℕ) • a := by rw [nsmul_eq_mul, Nat.cast_pow, mul_comm]
  rw [h1, map_nsmul, nsmul_eq_mul, Nat.cast_pow, mul_comm]

/-- **A `p`-adically separated ring has no nonzero element in every `p^n R`.** -/
theorem _root_.Stacks.Crystalline.eq_zero_of_forall_mem_pAdicIdeal_pow {R : Type*} [CommRing R] (p : ℕ)
    [IsHausdorff (Stacks.DividedPowers.pAdicIdeal (A := R) p) R] {x : R} (h : ∀ n, x ∈ Stacks.DividedPowers.pAdicIdeal (A := R) p ^ n) :
    x = 0 :=
  IsHausdorff.haus' (I := Stacks.DividedPowers.pAdicIdeal (A := R) p) x fun n => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact h n

end PAdic

/-- An induction principle for multi-indices, adding one unit at a time. -/
theorem _root_.Stacks.Crystalline.finsupp_induction_single {ι : Type*} {P : (ι →₀ ℕ) → Prop}
    (h0 : P 0) (hstep : ∀ K i, P K → P (K + Finsupp.single i 1)) (K : ι →₀ ℕ) : P K := by
  classical
  refine Finsupp.induction K h0 fun i n K _ _ ih => ?_
  have key : ∀ m : ℕ, P (Finsupp.single i m + K) := by
    intro m
    induction m with
    | zero => simpa using ih
    | succ m ihm =>
      have h := hstep _ i ihm
      rwa [add_right_comm, ← Finsupp.single_add] at h
  exact key n

section Completed

variable {A : Stacks.DividedPowerRing.{u}} {ι : Type u} [Fintype ι]
  {J : Ideal (MvPolynomial ι A)} {hJ : A.ideal.map (algebraMap A (MvPolynomial ι A)) ≤ J}
  (E : Stacks.Crystalline.DividedPowerEnvelope A (algebraMap A (MvPolynomial ι A)) J hJ) (p : ℕ)
  (hp : IsNilpotent (Ideal.Quotient.mk E.object.ideal (p : E.object)))

/-! ### `E` is dense in `D` -/

omit [Fintype ι] in
/-- **Every element of `D` agrees with an element of `E` modulo `p^n D`.** -/
theorem _root_.Stacks.Crystalline.exists_sub_envelopeCompletionInclusion_mem (x : Stacks.Crystalline.envelopeCompletion E p hp) (n : ℕ) :
    ∃ a₀ : E.object, x - Stacks.Crystalline.envelopeCompletionInclusion E p hp a₀ ∈
      Stacks.DividedPowers.pAdicIdeal (A := (Stacks.Crystalline.envelopeCompletion E p hp : Type u)) p ^ n := by
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Stacks.DividedPowers.pAdicIdeal (A := (E.object : Type u)) p) (E.object : Type u) n x)
  refine ⟨r, ?_⟩
  have hker : (show AdicCompletion (Stacks.DividedPowers.pAdicIdeal (A := (E.object : Type u)) p) (E.object : Type u)
      from x) - AdicCompletion.of (Stacks.DividedPowers.pAdicIdeal (A := (E.object : Type u)) p)
      (E.object : Type u) r ∈
      (AdicCompletion.eval (Stacks.DividedPowers.pAdicIdeal (A := (E.object : Type u)) p) (E.object : Type u)
        n).ker := by
    rw [LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, ← hr, Submodule.mkQ_apply, sub_self]
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (Stacks.DividedPowers.pAdicIdeal_fg p), Ideal.smul_top_eq_map,
    Ideal.map_pow, Stacks.DividedPowers.pAdicIdeal_map] at hker
  exact hker

omit [Fintype ι] in
/-- **Two additive self-maps of `D` agreeing on `E` are equal**, since `E` is dense in the
`p`-adically separated ring `D` and additive maps preserve the `p`-adic filtration. -/
theorem _root_.Stacks.Crystalline.envelopeCompletion_addMonoidHom_ext
    (f g : Stacks.Crystalline.envelopeCompletion E p hp →+ Stacks.Crystalline.envelopeCompletion E p hp)
    (h : ∀ a, f (Stacks.Crystalline.envelopeCompletionInclusion E p hp a) = g (Stacks.Crystalline.envelopeCompletionInclusion E p hp a)) :
    f = g := by
  refine AddMonoidHom.ext fun x => sub_eq_zero.mp ?_
  refine Stacks.Crystalline.eq_zero_of_forall_mem_pAdicIdeal_pow p fun n => ?_
  obtain ⟨a₀, ha₀⟩ := Stacks.Crystalline.exists_sub_envelopeCompletionInclusion_mem E p hp x n
  have hx : x = Stacks.Crystalline.envelopeCompletionInclusion E p hp a₀ +
      (x - Stacks.Crystalline.envelopeCompletionInclusion E p hp a₀) := (add_sub_cancel _ _).symm
  have key : f x - g x = (f - g) (x - Stacks.Crystalline.envelopeCompletionInclusion E p hp a₀) := by
    conv_lhs => rw [hx]
    rw [map_add, map_add, h, AddMonoidHom.sub_apply]
    abel
  rw [key]
  exact Stacks.Crystalline.map_mem_pAdicIdeal_pow p n (f - g) ha₀

/-! ### The universal differential of `D` as a divided power derivation -/

omit [Fintype ι] in
/-- `d` kills the image of `A`. -/
theorem _root_.Stacks.Crystalline.envelopeCompletionFormsDifferential_algebraMap (r : A) :
    Stacks.Crystalline.envelopeCompletionFormsDifferential E p hp
      (algebraMap (A : Type u) (Stacks.Crystalline.envelopeCompletion E p hp) r) = 0 := by
  change Stacks.Crystalline.completedDividedPowerDifferentialOnRing p (A : Type u) _ _ = 0
  rw [Stacks.Crystalline.completedDividedPowerDifferentialOnRing_eq, Stacks.Crystalline.dividedPowerOneForm_apply]
  have h : Stacks.Crystalline.dividedPowerDifferential (A := (A : Type u)) (Stacks.Crystalline.envelopeCompletion E p hp).dividedPowers
      (algebraMap (A : Type u) (Stacks.Crystalline.envelopeCompletion E p hp) r) = 0 := by
    rw [Stacks.Crystalline.dividedPowerDifferential, Derivation.map_algebraMap, map_zero]
  rw [h, LinearEquiv.map_zero, map_zero]

omit [Fintype ι] in
/-- **The divided power chain rule for `d`**: `d(γ_n x) = γ_{n-1}(x) d x` for `x` in the divided
power ideal of `D` and `n > 0`. -/
theorem _root_.Stacks.Crystalline.envelopeCompletionFormsDifferential_dpow {n : ℕ} (hn : 0 < n)
    {x : Stacks.Crystalline.envelopeCompletion E p hp} (hx : x ∈ (Stacks.Crystalline.envelopeCompletion E p hp).ideal) :
    Stacks.Crystalline.envelopeCompletionFormsDifferential E p hp
        ((Stacks.Crystalline.envelopeCompletion E p hp).dividedPowers.dpow n x) =
      (Stacks.Crystalline.envelopeCompletion E p hp).dividedPowers.dpow (n - 1) x •
        Stacks.Crystalline.envelopeCompletionFormsDifferential E p hp x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  change Stacks.Crystalline.completedDividedPowerDifferentialOnRing p (A : Type u) _ _ =
    _ • Stacks.Crystalline.completedDividedPowerDifferentialOnRing p (A : Type u) _ _
  rw [Stacks.Crystalline.completedDividedPowerDifferentialOnRing_eq, Stacks.Crystalline.completedDividedPowerDifferentialOnRing_eq,
    Stacks.Crystalline.dividedPowerOneForm_apply, Stacks.Crystalline.dividedPowerOneForm_apply, Nat.add_sub_cancel]
  have h : Stacks.Crystalline.dividedPowerDifferential (A := (A : Type u)) (Stacks.Crystalline.envelopeCompletion E p hp).dividedPowers
      ((Stacks.Crystalline.envelopeCompletion E p hp).dividedPowers.dpow (k + 1) x) =
      (Stacks.Crystalline.envelopeCompletion E p hp).dividedPowers.dpow k x •
        Stacks.Crystalline.dividedPowerDifferential (A := (A : Type u)) (Stacks.Crystalline.envelopeCompletion E p hp).dividedPowers x :=
    Stacks.Crystalline.dividedPowerDifferential_dpow (A := (A : Type u)) _ ⟨x, hx⟩ k
  rw [h, map_smul, map_smul]

omit [Fintype ι] in
/-- **`d : D → Ω̂^1_D` as a divided power derivation over `A`.** -/
def _root_.Stacks.Crystalline.envelopeCompletionFormsDerivation :
    Stacks.Crystalline.DividedPowerDerivation (A : Type u) (Stacks.Crystalline.envelopeCompletion E p hp)
      (Stacks.Crystalline.envelopeCompletionStructureMap E p hp).toRingHom (Stacks.Crystalline.envelopeCompletionForms E p hp 1) where
  toDerivation := Derivation.mk'
    (AddMonoidHom.mk' (Stacks.Crystalline.envelopeCompletionFormsDifferential E p hp)
      (Stacks.Crystalline.envelopeCompletionFormsDifferential_add E p hp)).toIntLinearMap
    (Stacks.Crystalline.envelopeCompletionFormsDifferential_mul E p hp)
  map_ringHom' r := Stacks.Crystalline.envelopeCompletionFormsDifferential_algebraMap E p hp r
  map_dpow' _ hn _ hx := Stacks.Crystalline.envelopeCompletionFormsDifferential_dpow E p hp hn hx

/-- **`d a = ∑_i δ_i(a) d x_i` for `a ∈ E`**, read in `D`: the derivation
`Crystalline.envelopeTaylor_derivation` of the envelope applied to `d` composed with `E → D`. -/
theorem _root_.Stacks.Crystalline.envelopeCompletionFormsDifferential_inclusion (a : E.object) :
    Stacks.Crystalline.envelopeCompletionFormsDifferential E p hp (Stacks.Crystalline.envelopeCompletionInclusion E p hp a) =
      ∑ i, Stacks.Crystalline.envelopeCompletionInclusion E p hp (Stacks.Crystalline.envelopeDelta E i a) •
        Stacks.Crystalline.envelopeCompletionFormsDifferential E p hp (Stacks.Crystalline.envelopeCompletionCoord E p hp i) :=
  Stacks.Crystalline.envelopeTaylor_derivation E (Stacks.Crystalline.envelopeCompletion E p hp) (Stacks.Crystalline.envelopeCompletionInclusion E p hp)
    (Stacks.Crystalline.envelopeCompletionForms E p hp 1) (Stacks.Crystalline.envelopeCompletionFormsDerivation E p hp) a

/-! ### The coordinate derivations `δ̂_i` of `D` -/

variable (bas : Module.Basis ι (Stacks.Crystalline.envelopeCompletion E p hp) (Stacks.Crystalline.envelopeCompletionForms E p hp 1))

/-- **The coordinate derivation `δ̂_i : D → D`** of a basis of `Ω̂^1_D`: `δ̂_i(x)` is the `i`-th
coordinate of `d x`. -/
def _root_.Stacks.Crystalline.envelopeCompletionDelta (i : ι) : Stacks.Crystalline.envelopeCompletion E p hp →+ Stacks.Crystalline.envelopeCompletion E p hp :=
  (Finsupp.lapply (R := (Stacks.Crystalline.envelopeCompletion E p hp : Type u)) i).toAddMonoidHom.comp
    (bas.repr.toAddMonoidHom.comp (AddMonoidHom.mk' (Stacks.Crystalline.envelopeCompletionFormsDifferential E p hp)
      (Stacks.Crystalline.envelopeCompletionFormsDifferential_add E p hp)))

omit [Fintype ι] in
/-- `δ̂_i(x)` is the `i`-th coordinate of `d x`. -/
theorem _root_.Stacks.Crystalline.envelopeCompletionDelta_apply (i : ι) (x : Stacks.Crystalline.envelopeCompletion E p hp) :
    Stacks.Crystalline.envelopeCompletionDelta E p hp bas i x =
      bas.repr (Stacks.Crystalline.envelopeCompletionFormsDifferential E p hp x) i :=
  rfl

omit [Fintype ι] in
/-- **`δ̂_i` extends `δ_i`**, for a basis on the `d x_i`. -/
theorem _root_.Stacks.Crystalline.envelopeCompletionDelta_inclusion [Finite ι]
    (hbas : ∀ i, bas i =
      Stacks.Crystalline.envelopeCompletionFormsDifferential E p hp (Stacks.Crystalline.envelopeCompletionCoord E p hp i))
    (i : ι) (a : E.object) :
    Stacks.Crystalline.envelopeCompletionDelta E p hp bas i (Stacks.Crystalline.envelopeCompletionInclusion E p hp a) =
      Stacks.Crystalline.envelopeCompletionInclusion E p hp (Stacks.Crystalline.envelopeDelta E i a) := by
  classical
  have := Fintype.ofFinite ι
  rw [Stacks.Crystalline.envelopeCompletionDelta_apply, Stacks.Crystalline.envelopeCompletionFormsDifferential_inclusion]
  simp_rw [← hbas]
  simp [map_sum, Finsupp.single_apply]

omit [Fintype ι] in
/-- **The Leibniz rule** `δ̂_i(x y) = x δ̂_i(y) + y δ̂_i(x)`. -/
theorem _root_.Stacks.Crystalline.envelopeCompletionDelta_mul (i : ι) (x y : Stacks.Crystalline.envelopeCompletion E p hp) :
    Stacks.Crystalline.envelopeCompletionDelta E p hp bas i (x * y) =
      x * Stacks.Crystalline.envelopeCompletionDelta E p hp bas i y + y * Stacks.Crystalline.envelopeCompletionDelta E p hp bas i x := by
  rw [Stacks.Crystalline.envelopeCompletionDelta_apply, Stacks.Crystalline.envelopeCompletionFormsDifferential_mul, map_add,
    LinearEquiv.map_smul, LinearEquiv.map_smul]
  rfl

omit [Fintype ι] in
/-- `δ̂_i` kills the image of `A`. -/
theorem _root_.Stacks.Crystalline.envelopeCompletionDelta_algebraMap (i : ι) (r : A) :
    Stacks.Crystalline.envelopeCompletionDelta E p hp bas i (algebraMap (A : Type u) (Stacks.Crystalline.envelopeCompletion E p hp) r) =
      0 := by
  rw [Stacks.Crystalline.envelopeCompletionDelta_apply, Stacks.Crystalline.envelopeCompletionFormsDifferential_algebraMap, map_zero]
  rfl

omit [Fintype ι] in
/-- **The divided power chain rule** `δ̂_i(γ_n x) = γ_{n-1}(x) δ̂_i(x)`. -/
theorem _root_.Stacks.Crystalline.envelopeCompletionDelta_dpow (i : ι) {n : ℕ} (hn : 0 < n)
    {x : Stacks.Crystalline.envelopeCompletion E p hp} (hx : x ∈ (Stacks.Crystalline.envelopeCompletion E p hp).ideal) :
    Stacks.Crystalline.envelopeCompletionDelta E p hp bas i ((Stacks.Crystalline.envelopeCompletion E p hp).dividedPowers.dpow n x) =
      (Stacks.Crystalline.envelopeCompletion E p hp).dividedPowers.dpow (n - 1) x *
        Stacks.Crystalline.envelopeCompletionDelta E p hp bas i x := by
  rw [Stacks.Crystalline.envelopeCompletionDelta_apply, Stacks.Crystalline.envelopeCompletionFormsDifferential_dpow E p hp hn hx,
    LinearEquiv.map_smul]
  rfl

variable (hbas : ∀ i, bas i =
  Stacks.Crystalline.envelopeCompletionFormsDifferential E p hp (Stacks.Crystalline.envelopeCompletionCoord E p hp i))

omit [Fintype ι] in
include hbas in
/-- **The `δ̂_i` commute**: they extend the commuting `δ_i` of the dense subring `E`. -/
theorem _root_.Stacks.Crystalline.envelopeCompletionDelta_comm [Finite ι] (i j : ι) :
    ⇑(Stacks.Crystalline.envelopeCompletionDelta E p hp bas i) ∘ ⇑(Stacks.Crystalline.envelopeCompletionDelta E p hp bas j) =
      ⇑(Stacks.Crystalline.envelopeCompletionDelta E p hp bas j) ∘ ⇑(Stacks.Crystalline.envelopeCompletionDelta E p hp bas i) := by
  have h := Stacks.Crystalline.envelopeCompletion_addMonoidHom_ext E p hp
    ((Stacks.Crystalline.envelopeCompletionDelta E p hp bas i).comp (Stacks.Crystalline.envelopeCompletionDelta E p hp bas j))
    ((Stacks.Crystalline.envelopeCompletionDelta E p hp bas j).comp (Stacks.Crystalline.envelopeCompletionDelta E p hp bas i))
    fun a => by
      simp only [AddMonoidHom.comp_apply, Stacks.Crystalline.envelopeCompletionDelta_inclusion E p hp bas hbas]
      exact congrArg (Stacks.Crystalline.envelopeCompletionInclusion E p hp)
        (congrFun (Stacks.Crystalline.envelopeDelta_comm E i j) a)
  exact congrArg DFunLike.coe h

/-- **The composite coordinate operators `δ̂_K = ∏_i δ̂_i^{k_i}`** of `D`. -/
def _root_.Stacks.Crystalline.envelopeCompletionDeltaPow : (ι →₀ ℕ) → Stacks.Crystalline.envelopeCompletion E p hp → Stacks.Crystalline.envelopeCompletion E p hp :=
  (Stacks.Crystalline.exists_isThetaMonomialFamily (fun i => ⇑(Stacks.Crystalline.envelopeCompletionDelta E p hp bas i))
    (Stacks.Crystalline.envelopeCompletionDelta_comm E p hp bas hbas)).choose

/-- The `δ̂_K` are the composites of the `δ̂_i`. -/
theorem _root_.Stacks.Crystalline.isThetaMonomialFamily_envelopeCompletionDeltaPow :
    Stacks.Crystalline.IsThetaMonomialFamily (Stacks.Crystalline.envelopeCompletion E p hp : Type u)
      (fun i => ⇑(Stacks.Crystalline.envelopeCompletionDelta E p hp bas i))
      (Stacks.Crystalline.envelopeCompletionDeltaPow E p hp bas hbas) :=
  (Stacks.Crystalline.exists_isThetaMonomialFamily (fun i => ⇑(Stacks.Crystalline.envelopeCompletionDelta E p hp bas i))
    (Stacks.Crystalline.envelopeCompletionDelta_comm E p hp bas hbas)).choose_spec

/-- The `δ̂_K` are additive. -/
theorem _root_.Stacks.Crystalline.envelopeCompletionDeltaPow_add (K : ι →₀ ℕ) (x y : Stacks.Crystalline.envelopeCompletion E p hp) :
    Stacks.Crystalline.envelopeCompletionDeltaPow E p hp bas hbas K (x + y) =
      Stacks.Crystalline.envelopeCompletionDeltaPow E p hp bas hbas K x +
        Stacks.Crystalline.envelopeCompletionDeltaPow E p hp bas hbas K y := by
  have hfam := Stacks.Crystalline.isThetaMonomialFamily_envelopeCompletionDeltaPow E p hp bas hbas
  induction K using Stacks.Crystalline.finsupp_induction_single with
  | h0 => rw [hfam.1]; rfl
  | hstep K i ih =>
    rw [hfam.2 i K]
    simp only [Function.comp_apply]
    rw [ih, map_add]

/-- `δ̂_K` as an additive map. -/
def _root_.Stacks.Crystalline.envelopeCompletionDeltaPowHom (K : ι →₀ ℕ) :
    Stacks.Crystalline.envelopeCompletion E p hp →+ Stacks.Crystalline.envelopeCompletion E p hp :=
  AddMonoidHom.mk' (Stacks.Crystalline.envelopeCompletionDeltaPow E p hp bas hbas K)
    (Stacks.Crystalline.envelopeCompletionDeltaPow_add E p hp bas hbas K)

/-- **`δ̂_K` extends the Taylor coefficient `θ_K` of `E`.** -/
theorem _root_.Stacks.Crystalline.envelopeCompletionDeltaPow_inclusion (K : ι →₀ ℕ) (a : E.object) :
    Stacks.Crystalline.envelopeCompletionDeltaPow E p hp bas hbas K (Stacks.Crystalline.envelopeCompletionInclusion E p hp a) =
      Stacks.Crystalline.envelopeCompletionInclusion E p hp (Stacks.Crystalline.presentationTaylorCoeff E K a) := by
  have hfam := Stacks.Crystalline.isThetaMonomialFamily_envelopeCompletionDeltaPow E p hp bas hbas
  have hfamE := Stacks.Crystalline.isThetaMonomialFamily_presentationTaylorCoeff E
  induction K using Stacks.Crystalline.finsupp_induction_single generalizing a with
  | h0 => rw [hfam.1, Stacks.Crystalline.presentationTaylorCoeff_zero]; rfl
  | hstep K i ih =>
    rw [hfam.2 i K]
    simp only [Function.comp_apply]
    rw [ih, Stacks.Crystalline.envelopeCompletionDelta_inclusion E p hp bas hbas]
    exact congrArg (Stacks.Crystalline.envelopeCompletionInclusion E p hp) (congrFun (hfamE.2 i K) a).symm

/-! ### Taylor's formula at the levels -/

/-- The structure map `E → D`, in the proof below. -/
local notation "ιD" => Stacks.Crystalline.envelopeCompletionInclusion E p hp

/-- The composite coordinate operators `δ̂_K`, in the proof below. -/
local notation "δK" => Stacks.Crystalline.envelopeCompletionDeltaPow E p hp bas hbas

/-- The ideal `(p) ⊆ D`, in the proof below. -/
local notation "𝔭" => Stacks.DividedPowers.pAdicIdeal (A := Stacks.DividedPowerRing.carrier (Stacks.Crystalline.envelopeCompletion E p hp)) p

/-- **Taylor's formula at the levels.**  Let `ρ : D → D` be a divided power endomorphism over `A`
compatible with the augmentation, i.e. `ρ(x) - x` lies in the divided power ideal for every `x`,
and put `ξ_i = x_i - ρ(x_i)`.  Then for every `a ∈ D` and every `n` there is a finite set `S` of
multi-indices with

* `δ̂_K a ∈ p^n D` for `K ∉ S`,
* `a ≡ ∑_{K ∈ S} ρ(δ̂_K a) ξ^{[K]} mod p^n D`, and
* `ρ(a) ≡ ∑_{K ∈ S} δ̂_K(a) (-ξ)^{[K]} mod p^n D`.

The proof approximates `a` by an element `a₀ ∈ E` modulo `p^n D` and applies Taylor's formula
`Crystalline.envelopeTaylor_formula` of the envelope to `E → D` and `ρ ∘ (E → D)`, in both
orders; `S` is the support of the Taylor expansion of `a₀`. -/
theorem _root_.Stacks.Crystalline.envelopeCompletion_taylor_levels
    (ρ : DPMorphism (Stacks.Crystalline.envelopeCompletion E p hp).dividedPowers
      (Stacks.Crystalline.envelopeCompletion E p hp).dividedPowers)
    (hρA : ρ.comp (Stacks.Crystalline.envelopeCompletionStructureMap E p hp) = Stacks.Crystalline.envelopeCompletionStructureMap E p hp)
    (hρ : ∀ x, ρ x - x ∈ (Stacks.Crystalline.envelopeCompletion E p hp).ideal) (a : Stacks.Crystalline.envelopeCompletion E p hp)
    (n : ℕ) :
    ∃ S : Finset (ι →₀ ℕ),
      (∀ K ∉ S, Stacks.Crystalline.envelopeCompletionDeltaPow E p hp bas hbas K a ∈
        Stacks.DividedPowers.pAdicIdeal (A := (Stacks.Crystalline.envelopeCompletion E p hp : Type u)) p ^ n) ∧
      a - ∑ K ∈ S, ρ (Stacks.Crystalline.envelopeCompletionDeltaPow E p hp bas hbas K a) *
          Stacks.Crystalline.taylorMonomial (Stacks.Crystalline.envelopeCompletion E p hp)
            (fun i => Stacks.Crystalline.envelopeCompletionCoord E p hp i - ρ (Stacks.Crystalline.envelopeCompletionCoord E p hp i)) K ∈
        Stacks.DividedPowers.pAdicIdeal (A := (Stacks.Crystalline.envelopeCompletion E p hp : Type u)) p ^ n ∧
      ρ a - ∑ K ∈ S, Stacks.Crystalline.envelopeCompletionDeltaPow E p hp bas hbas K a *
          Stacks.Crystalline.taylorMonomial (Stacks.Crystalline.envelopeCompletion E p hp)
            (-fun i => Stacks.Crystalline.envelopeCompletionCoord E p hp i - ρ (Stacks.Crystalline.envelopeCompletionCoord E p hp i)) K ∈
        Stacks.DividedPowers.pAdicIdeal (A := (Stacks.Crystalline.envelopeCompletion E p hp : Type u)) p ^ n := by
  obtain ⟨a₀, ha₀⟩ := Stacks.Crystalline.exists_sub_envelopeCompletionInclusion_mem E p hp a n
  set z := a - ιD a₀ with hz
  have hδ : ∀ K, δK K a = ιD (Stacks.Crystalline.presentationTaylorCoeff E K a₀) + δK K z := fun K => by
    rw [← Stacks.Crystalline.envelopeCompletionDeltaPow_inclusion E p hp bas hbas K a₀,
      ← Stacks.Crystalline.envelopeCompletionDeltaPow_add, hz, add_sub_cancel]
  have hδz : ∀ K, δK K z ∈ 𝔭 ^ n := fun K =>
    Stacks.Crystalline.map_mem_pAdicIdeal_pow p n (Stacks.Crystalline.envelopeCompletionDeltaPowHom E p hp bas hbas K) ha₀
  have hρP : ∀ x ∈ 𝔭 ^ n, ρ x ∈ 𝔭 ^ n := fun x hx =>
    Stacks.Crystalline.map_mem_pAdicIdeal_pow p n ρ.toRingHom.toAddMonoidHom hx
  have hFG : (ιD).comp E.structureMap = (ρ.comp ιD).comp E.structureMap :=
    DFunLike.ext _ _ fun r =>
      (congrArg (fun f : DPMorphism A.dividedPowers (Stacks.Crystalline.envelopeCompletion E p hp).dividedPowers =>
        f r) hρA).symm
  set ξ : ι → Stacks.Crystalline.envelopeCompletion E p hp :=
    fun i => Stacks.Crystalline.envelopeCompletionCoord E p hp i - ρ (Stacks.Crystalline.envelopeCompletionCoord E p hp i) with hξ
  have hneg : -ξ = fun i =>
      ρ (Stacks.Crystalline.envelopeCompletionCoord E p hp i) - Stacks.Crystalline.envelopeCompletionCoord E p hp i :=
    funext fun i => neg_sub _ _
  set S := Stacks.Crystalline.envelopeTaylorSupport E a₀ with hS
  have key : ∀ (ψ φ : Stacks.Crystalline.envelopeCompletion E p hp →+ Stacks.Crystalline.envelopeCompletion E p hp)
      (mon : (ι →₀ ℕ) → Stacks.Crystalline.envelopeCompletion E p hp), (∀ x ∈ 𝔭 ^ n, φ x ∈ 𝔭 ^ n) → ψ z ∈ 𝔭 ^ n →
      ψ (ιD a₀) = ∑ K ∈ S, φ (ιD (Stacks.Crystalline.presentationTaylorCoeff E K a₀)) * mon K →
      ψ a - ∑ K ∈ S, φ (δK K a) * mon K ∈ 𝔭 ^ n := fun ψ φ mon hφ hψ hT => by
    have hψa : ψ a = ψ (ιD a₀) + ψ z := by rw [← map_add, hz, add_sub_cancel]
    simp only [hδ, map_add, add_mul, Finset.sum_add_distrib, ← hT]
    rw [hψa, add_sub_add_left_eq_sub]
    exact Ideal.sub_mem _ hψ (Ideal.sum_mem _ fun K _ => Ideal.mul_mem_right _ _ (hφ _ (hδz K)))
  refine ⟨S, fun K hK => ?_, ?_, ?_⟩
  · rw [hδ, Stacks.Crystalline.presentationTaylorCoeff_eq_zero_of_notMem E hK, map_zero, zero_add]
    exact hδz K
  · exact key (AddMonoidHom.id _) ρ.toRingHom.toAddMonoidHom _ hρP ha₀
      (Stacks.Crystalline.envelopeTaylor_formula E (Stacks.Crystalline.envelopeCompletion E p hp) ιD (ρ.comp ιD) hFG
        (fun i => by
          change Stacks.Crystalline.envelopeCompletionCoord E p hp i - ρ (Stacks.Crystalline.envelopeCompletionCoord E p hp i) ∈ _
          rw [← neg_sub]
          exact Submodule.neg_mem _ (hρ _)) a₀)
  · refine key ρ.toRingHom.toAddMonoidHom (AddMonoidHom.id _) _ (fun _ h => h) (hρP _ ha₀) ?_
    rw [hneg]
    exact Stacks.Crystalline.envelopeTaylor_formula E (Stacks.Crystalline.envelopeCompletion E p hp) (ρ.comp ιD) ιD hFG.symm
      (fun i => hρ _) a₀

end Completed

end Crystalline
