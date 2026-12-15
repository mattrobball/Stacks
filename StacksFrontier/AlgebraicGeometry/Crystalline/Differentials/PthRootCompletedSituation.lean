module

public import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.PthRootCompletedTheorem
public import StacksFrontier.AlgebraicGeometry.Crystalline.EnvelopeRetractEquivalence

/-!
# Tag 07N1 in Situation 07MD

This module states [Stacks, Lemma 60.25.3, Tag 07N1] in its own setting: Situation 07MD, with `D`
the `p`-adically completed divided power envelope (07J8) of the kernel of a polynomial
presentation `P = A[x_i] → C`, with its divided powers `γ̄` of [Stacks, Tag 07KG], and `Ω_D` the
`p`-adic completion of its divided power differentials (07J9).  It is the specialisation of
`Crystalline.PthRootExtension.exists_homotopyInverse_completedPthRootExtension`, which proves the
lemma for every divided power ring in which `p` is nilpotent modulo the divided power ideal.

## Main results

* `Crystalline.PthRootExtension.exists_homotopyInverse_completedPthRootExtension_situation` —
  **[Stacks, Lemma 60.25.3, Tag 07N1].**

## References

* [Stacks Project, Lemma 60.25.3, Tag 07N1](https://stacks.math.columbia.edu/tag/07N1)
-/

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

attribute [local instance high]
  Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.instHasSheafifyAddCommGrpCat

@[expose] public noncomputable section

open DividedPowers Stacks.DeRham.DifferentialDescent

universe u v

namespace Crystalline

namespace PthRootExtension

open _root_.Stacks.Crystalline.CompletedLevels

variable (s : Stacks.Crystalline.AffineCrystallineSituation.{u, v}) {ι : Type u}
  (f : MvPolynomial ι s.A →ₐ[s.A] s.C) (hf : Function.Surjective f)

/-- In Situation 07MD the prime `p` is nilpotent modulo the divided power ideal `J̄` of the
completed divided power envelope `D` of (07J8). -/
theorem _root_.Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent :
    IsNilpotent (Ideal.Quotient.mk (Stacks.Crystalline.completedEnvelopeOfPresentation s f hf).ideal
      (s.p : (Stacks.Crystalline.completedEnvelopeOfPresentation s f hf : Type u))) :=
  Stacks.Crystalline.completionIdeal_prime_nilpotent _ s.p (Stacks.Crystalline.presentationEnvelope_prime_nilpotent s f hf)

/-- The completed divided power envelope `D` of (07J8). -/
local notation "𝒟" => Stacks.Crystalline.completedEnvelopeOfPresentation s f hf

/-- **[Stacks, Lemma 60.25.3, Tag 07N1].**

In Situation 07MD (`s`), let `P = A[x_i] → C` be a surjective polynomial presentation (`f`, `hf`),
let `D` be the `p`-adic completion of the divided power envelope `D_{P,γ}(ker f)` with its divided
powers `γ̄` (07J8, [Stacks, Tag 07KG]), and let `Ω^q_D` be the `p`-adic completion of the divided
power forms of `D` over `A` (07J9, in its second form `Ω_D = lim_e Ω_{D/A,γ̄}/p^e`).  Let `λ ∈ D`,
let `D'` be the `p`-adic completion of `D[z]⟨ξ⟩/(ξ - (z^p - λ))` with the divided powers of
[Stacks, Tag 07KD], and let `Ω^q_{D'}` be the `p`-adic completion of the divided power forms of
`D'` over `A`.  Let `M` be a `D`-module with a connection `∇ : M → M ⊗̂_D Ω_D` (07JC), integrable
(07JD) in the sense of [Stacks, Remark 60.6.1, Tag 07I0]: the composite `M → M ⊗̂ Ω¹ → M ⊗̂ Ω²`
vanishes.  Then:

* `M ⊗^∧_D Ω^•_D` and `M ⊗^∧_D Ω^•_{D'}` are complexes;
* the canonical map `c_M^• : M ⊗^∧_D Ω^•_D → M ⊗^∧_D Ω^•_{D'}` of (07PY) is a map of complexes;
* there is a map of complexes `e_M^•` in the opposite direction with `e_M^• ∘ c_M^• = p`, so that
  `e_M^• ∘ c_M^•` is homotopic to `p` (by the zero homotopy), and a homotopy `h` with
  `h d = p - c_M^• ∘ e_M^•` in degree `0` and `d h + h d = p - c_M^• ∘ e_M^•` in positive degrees,
  so that `c_M^• ∘ e_M^•` is homotopic to `p`; moreover `h ∘ c_M^• = 0`.

The hypotheses (07JB), completeness of `M`, and (07JE), quasi-nilpotence of `∇`, are not needed
and are not assumed. -/
@[stacks 07N1 "in Situation 07MD with D the completed divided power envelope of 07J8 and the \
completed forms of 07J9; for every completed connection integrable in the sense of 07I0"]
theorem _root_.Stacks.Crystalline.PthRootExtension.exists_homotopyInverse_completedPthRootExtension_situation
    (lam : (𝒟 : Type u)) (M : Type u) [AddCommGroup M] [Module (𝒟 : Type u) M]
    (nabla : Stacks.Crystalline.CompletedConnection s.p (𝒟 : Type u)
      (Stacks.Crystalline.completedDividedPowerForms s.p (s.A : Type u) (𝒟).dividedPowers 1)
      (Stacks.Crystalline.completedDividedPowerDifferentialOnRing s.p (s.A : Type u) (𝒟).dividedPowers) M)
    (hint : IsCompletedIntegrable s.p (s.A : Type u) (𝒟 : Type u) (𝒟).dividedPowers M nabla) :
    Stacks.Crystalline.CompletedDeRham.IsSquareZero s.p (𝒟 : Type u) (Stacks.Crystalline.completedDividedPowerForms s.p (s.A : Type u)
        (𝒟).dividedPowers)
        (Stacks.Crystalline.completedDividedPowerWedgeOnRing s.p (s.A : Type u) (𝒟).dividedPowers)
        (Stacks.Crystalline.completedDividedPowerDeRham s.p (s.A : Type u) (𝒟).dividedPowers) M nabla
        (Stacks.Crystalline.isGradedLeibniz_completedDividedPowerOnRing s.p (s.A : Type u) (𝒟).dividedPowers) ∧
      Stacks.Crystalline.CompletedDeRham.IsSquareZero s.p (Stacks.Crystalline.PthRootExtension.completedPrimeRingSelf 𝒟 s.p lam)
        (Stacks.Crystalline.completedDividedPowerForms s.p (s.A : Type u)
          (Stacks.Crystalline.PthRootExtension.completedPrimeDividedPowers 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
              (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf)))
        (Stacks.Crystalline.completedDividedPowerWedgeOnRing s.p (s.A : Type u)
          (Stacks.Crystalline.PthRootExtension.completedPrimeDividedPowers 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
              (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf)))
        (Stacks.Crystalline.completedDividedPowerDeRham s.p (s.A : Type u)
          (Stacks.Crystalline.PthRootExtension.completedPrimeDividedPowers 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
              (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf)))
        (Stacks.Crystalline.PthRootExtension.genuineCarrier 𝒟 s.p lam M)
        (Stacks.Crystalline.PthRootExtension.genuineCompletedConnection (s.A : Type u) 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
            (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M nabla)
        (Stacks.Crystalline.isGradedLeibniz_completedDividedPowerOnRing s.p (s.A : Type u) _) ∧
      (∀ q : ℕ, (Stacks.Crystalline.PthRootExtension.genuineCompletedDifferential (s.A : Type u) 𝒟 s.p lam (Fact.out :
          s.p.Prime).ne_zero
          (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M nabla
          q).comp (Stacks.Crystalline.PthRootExtension.genuineCompletedComparison (s.A : Type u) 𝒟 s.p lam (Fact.out :
              s.p.Prime).ne_zero
              (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M q) =
        (Stacks.Crystalline.PthRootExtension.genuineCompletedComparison (s.A : Type u) 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
            (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M (q + 1)).comp
          (Stacks.Crystalline.PthRootExtension.baseCompletedDifferential (s.A : Type u) 𝒟 s.p M nabla q)) ∧
      ∃ (e : ∀ q : ℕ, Stacks.Crystalline.PthRootExtension.genuineCompletedTerm (s.A : Type u) 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
          (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M q →+
          Stacks.Crystalline.PthRootExtension.baseCompletedTerm (s.A : Type u) 𝒟 s.p M q)
        (h : ∀ q : ℕ, Stacks.Crystalline.PthRootExtension.genuineCompletedTerm (s.A : Type u) 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
            (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M (q + 1) →+
          Stacks.Crystalline.PthRootExtension.genuineCompletedTerm (s.A : Type u) 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
              (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M q),
        (∀ (q : ℕ) (y : Stacks.Crystalline.PthRootExtension.genuineCompletedTerm (s.A : Type u) 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
            (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M q),
          e (q + 1) (Stacks.Crystalline.PthRootExtension.genuineCompletedDifferential (s.A : Type u) 𝒟 s.p lam (Fact.out :
              s.p.Prime).ne_zero
              (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M
            nabla q y) = Stacks.Crystalline.PthRootExtension.baseCompletedDifferential (s.A : Type u) 𝒟 s.p M nabla q (e q y)) ∧
        (∀ (q : ℕ) (x : Stacks.Crystalline.PthRootExtension.baseCompletedTerm (s.A : Type u) 𝒟 s.p M q),
          e q (Stacks.Crystalline.PthRootExtension.genuineCompletedComparison (s.A : Type u) 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
              (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M q x) =
            s.p • x) ∧
        (∀ y : Stacks.Crystalline.PthRootExtension.genuineCompletedTerm (s.A : Type u) 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
            (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M 0,
          h 0 (Stacks.Crystalline.PthRootExtension.genuineCompletedDifferential (s.A : Type u) 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
              (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M nabla 0
            y) = s.p • y - Stacks.Crystalline.PthRootExtension.genuineCompletedComparison (s.A : Type u) 𝒟 s.p lam (Fact.out :
                s.p.Prime).ne_zero
                (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M 0
              (e 0 y)) ∧
        (∀ (q : ℕ) (y : Stacks.Crystalline.PthRootExtension.genuineCompletedTerm (s.A : Type u) 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
            (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M
            (q + 1)),
          Stacks.Crystalline.PthRootExtension.genuineCompletedDifferential (s.A : Type u) 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
              (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M nabla q
              (h q y) +
            h (q + 1) (Stacks.Crystalline.PthRootExtension.genuineCompletedDifferential (s.A : Type u) 𝒟 s.p lam (Fact.out :
                s.p.Prime).ne_zero
                (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M
              nabla (q + 1) y) =
            s.p • y - Stacks.Crystalline.PthRootExtension.genuineCompletedComparison (s.A : Type u) 𝒟 s.p lam (Fact.out :
                s.p.Prime).ne_zero
                (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M
              (q + 1) (e (q + 1) y)) ∧
        (∀ (q : ℕ) (x : Stacks.Crystalline.PthRootExtension.baseCompletedTerm (s.A : Type u) 𝒟 s.p M (q + 1)),
          h q (Stacks.Crystalline.PthRootExtension.genuineCompletedComparison (s.A : Type u) 𝒟 s.p lam (Fact.out : s.p.Prime).ne_zero
              (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) M (q + 1)
            x) = 0) :=
  Stacks.Crystalline.PthRootExtension.exists_homotopyInverse_completedPthRootExtension (s.A : Type u) s.p 𝒟
    (Stacks.Crystalline.PthRootExtension.completedEnvelopeOfPresentation_prime_nilpotent s f hf) lam M nabla hint

end PthRootExtension

end Crystalline
