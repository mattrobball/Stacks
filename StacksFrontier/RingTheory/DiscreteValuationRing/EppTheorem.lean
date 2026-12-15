module

public import StacksFrontier.RingTheory.DiscreteValuationRing.EppPerfectCoreReduction
public import StacksFrontier.RingTheory.DiscreteValuationRing.EppUniverseLayer

/-!
# Epp's theorem

This file assembles the complete perfect-core reduction and the two completion-descent routes into
the unconditional provider for Tag 09F9.  The theorem is first proved with all four rings and
fields in one universe; `eppTheorem_of_monomorphic` supplies the independent-universe form used by
downstream statements.
-/

@[expose] public section

namespace Stacks.EppTheorem

open _root_.IsLocalRing _root_.IsDiscreteValuationRing

universe u

/-- Epp's theorem when all input types lie in one universe. -/
@[stacks 09F9]
theorem exists_finite_extension_isWeakSolution
    (A B K L : Type u)
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
    [Field K] [Field L]
    [Algebra A B] [Algebra A K] [Algebra A L] [Algebra B L] [Algebra K L]
    [IsScalarTower A B L] [IsScalarTower A K L]
    [IsDiscreteValuationRing.IsExtension A B] [IsFractionRing A K] [IsFractionRing B L]
    (hEpp : ∀ p : ℕ, p.Prime → CharP (ResidueField A) p →
      ∀ [ExpChar (ResidueField B) p], EppCondition A B p) :
    ∃ (K₁ : Type u) (_ : Field K₁) (_ : Algebra K K₁) (_ : Algebra A K₁)
      (_ : IsScalarTower A K K₁) (_ : Module.Finite K K₁),
      ∃ D : IsDiscreteValuationRing.IntegralClosureBaseChange.{u, u, u, u, u, u, u, u} A B K L K₁,
        D.IsWeakSolution := by
  classical
  by_cases hchar : ringChar (ResidueField A) = 0
  · obtain ⟨K₁, _, _, _, _, _, _, D, hD⟩ :=
      IsDiscreteValuationRing.exists_finite_extension_isWeakSolution_of_tame_or_charZero_of_isDVR
        A B K L (Or.inl hchar)
    exact ⟨K₁, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, D, hD⟩
  · let p := ringChar (ResidueField A)
    have hp : p.Prime :=
      (CharP.char_is_prime_or_zero (ResidueField A) p).resolve_right hchar
    let : Fact p.Prime := ⟨hp⟩
    let : CharP (ResidueField A) p := ringChar.charP _
    let : CharP (ResidueField B) p := CharP.of_ringHom_of_ne_zero
      (algebraMap (ResidueField A) (ResidueField B)) p hp.ne_zero
    have hepp : EppCondition A B p := hEpp p hp inferInstance
    let := IsDiscreteValuationRing.algebraAdicCompletion A B
    let := IsDiscreteValuationRing.isExtension_adicCompletionMap A B
    let := IsDiscreteValuationRing.algebraAdicCompletionFractionFieldMap A B
    let := IsDiscreteValuationRing.isScalarTower_adicCompletionFractionFieldMap A B
    let := IsDiscreteValuationRing.isScalarTower_adicCompletion A B
    let := IsDiscreteValuationRing.isScalarTower_algebraMap_adicCompletion A B
    let : IsLocalHom
        (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal B) B)) := by
      rw [IsScalarTower.algebraMap_eq A B (AdicCompletion (IsLocalRing.maximalIdeal B) B)]
      infer_instance
    let := IsDiscreteValuationRing.charP_residueField_adicCompletion A p
    let := IsDiscreteValuationRing.expChar_residueField_adicCompletion B p
    have heppc : EppCondition
        (AdicCompletion (IsLocalRing.maximalIdeal A) A)
        (AdicCompletion (IsLocalRing.maximalIdeal B) B) p :=
      EppCondition.of_residueField_surjective
        (A := A) (A' := AdicCompletion (IsLocalRing.maximalIdeal A) A)
        (B := B) (B' := AdicCompletion (IsLocalRing.maximalIdeal B) B)
        (AdicCompletion.residueField_map_bijective B).surjective hepp
    by_cases hpA : (p : A) = 0
    · -- Equal characteristic: retain condition (b), then use the Kummer completion descent.
      let := IsDiscreteValuationRing.algebraAdicCompletionFractionField A K
      let := IsDiscreteValuationRing.isScalarTower_adicCompletionFractionField A K
      obtain ⟨π, hπprime⟩ := exists_prime A
      have hπ : Irreducible π := hπprime.irreducible
      let πc : AdicCompletion (IsLocalRing.maximalIdeal A) A :=
        algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A) π
      have hπc : Irreducible πc := IsDiscreteValuationRing.irreducible_algebraMap_adicCompletion A hπ
      have hpAc : (p : AdicCompletion (IsLocalRing.maximalIdeal A) A) = 0 := by
        simpa only [map_natCast, map_zero] using
          congrArg (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)) hpA
      obtain ⟨M, _, _, _, _, _, D, hD, n, ρ, hρpow, hρmin, hρsep⟩ :=
        exists_finite_extension_isWeakSolution_of_complete_equalCharacteristic_proved
          p (AdicCompletion (IsLocalRing.maximalIdeal A) A)
            (AdicCompletion (IsLocalRing.maximalIdeal B) B)
            (IsDiscreteValuationRing.AdicCompletionFractionField A) (IsDiscreteValuationRing.AdicCompletionFractionField B)
            hpAc πc hπc heppc
      have hρpow' : ρ ^ p ^ n =
          algebraMap (IsDiscreteValuationRing.AdicCompletionFractionField A) M
            (algebraMap A (IsDiscreteValuationRing.AdicCompletionFractionField A) π) := by
        simpa only [πc, ← IsScalarTower.algebraMap_apply A
          (AdicCompletion (IsLocalRing.maximalIdeal A) A) (IsDiscreteValuationRing.AdicCompletionFractionField A)] using hρpow
      have hρmin' : minpoly (IsDiscreteValuationRing.AdicCompletionFractionField A) ρ =
          Polynomial.X ^ p ^ n -
            Polynomial.C (algebraMap A (IsDiscreteValuationRing.AdicCompletionFractionField A) π) := by
        simpa only [πc, ← IsScalarTower.algebraMap_apply A
          (AdicCompletion (IsLocalRing.maximalIdeal A) A) (IsDiscreteValuationRing.AdicCompletionFractionField A)] using hρmin
      obtain ⟨K₁, _, _, _, _, _, ⟨e⟩⟩ :=
        exists_finite_extension_nonempty_tensorProduct_algEquiv_of_conditionB
          A K M p π hπ (fun _ ↦ ⟨n, ρ, hρpow', hρmin', hρsep⟩)
      exact ⟨K₁, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, IsDiscreteValuationRing.canonicalBaseChange A B K L K₁,
        IsDiscreteValuationRing.isWeakSolution_canonicalBaseChange_of_tensorProduct_algEquiv A B K L K₁ M
          ⟨D, hD⟩ e⟩
    · -- Mixed characteristic: the complete solution is separable, so ordinary descent applies.
      obtain ⟨K₁, _, _, _, _, _, _, D, hD⟩ :=
        IsDiscreteValuationRing.exists_finite_extension_isWeakSolution_of_isSeparable_adicCompletion.{u, u, u, u,
          u, u, u} A B K L (by
          have hpAc : (p : AdicCompletion (IsLocalRing.maximalIdeal A) A) ≠ 0 := fun h ↦
            hpA (AdicCompletion.of_injective (IsLocalRing.maximalIdeal A) A h)
          obtain ⟨M, _, _, _, _, _, D, hD⟩ :=
            exists_finite_extension_isWeakSolution_of_complete_mixedCharacteristic_proved
              p (AdicCompletion (IsLocalRing.maximalIdeal A) A)
                (AdicCompletion (IsLocalRing.maximalIdeal B) B)
                (IsDiscreteValuationRing.AdicCompletionFractionField A) (IsDiscreteValuationRing.AdicCompletionFractionField B)
                hpAc heppc
          have : CharZero A := IsDiscreteValuationRing.charZero_of_ne_zero_of_charP_residueField A p hpA
          let := IsDiscreteValuationRing.charZero_adicCompletionFractionField A
          exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
            inferInstance, inferInstance, D, hD⟩)
      exact ⟨K₁, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, D, hD⟩

/-- The monomorphic provider consumed by the universe layer. -/
theorem eppTheorem_monomorphic : Stacks.EliminateRamification.EppTheorem.{u, u, u, u} :=
  exists_finite_extension_isWeakSolution

end Stacks.EppTheorem

end
