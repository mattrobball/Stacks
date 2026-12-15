module

public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.SpecializationTrdeg

/-!
# A uniform bound on the transcendence degrees of the residue fields

Let `X` be a scheme of finite type over a field `K`. Then the transcendence degrees
`trdeg_K κ(x)` of the residue fields of `X` are bounded: there is `d` with
`trdeg_K κ(x) ≤ d` for every point `x`.

Every point specializes from a generic point of an irreducible component of `X`, there are
finitely many of those because `X` is Noetherian, transcendence degree does not increase along
specialization ([Stacks, Tag 0A21]), and each residue field has finite transcendence degree.

In the notation of [Stacks, Tag 0F0X], this says `E_d(X) = X`. That is how it enters the proof
of [Stacks, Tag 0F10]: a sheaf on `X` always has support in `E_d(X)`.

## Main results

* `AlgebraicGeometry.exists_trdeg_residueField_le`: the uniform bound.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 0F0X](https://stacks.math.columbia.edu/tag/0F0X)
-/

namespace Stacks
@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- **The transcendence degrees of the residue fields of a scheme of finite type over a field are
uniformly bounded.** -/
theorem exists_trdeg_residueField_le (K : Type u) [Field K] {X : AlgebraicGeometry.Scheme.{u}}
    (g : X ⟶ AlgebraicGeometry.Spec (.of K)) [AlgebraicGeometry.LocallyOfFiniteType g] [AlgebraicGeometry.QuasiCompact g] :
    ∃ d : ℕ, ∀ x : X,
      letI : Algebra K (X.residueField x) :=
        ((AlgebraicGeometry.Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop ≫ X.Γevaluation x).hom.toAlgebra
      Algebra.trdeg K (X.residueField x) ≤ d := by
  classical
  have : CompactSpace X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace g
  have : AlgebraicGeometry.IsLocallyNoetherian X := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian g
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have : Finite (genericPoints X) :=
    genericPoints.finite AlgebraicGeometry.finite_irreducibleComponents_of_isNoetherian
  have : Fintype (genericPoints X) := Fintype.ofFinite _
  let : ∀ y : X, Algebra K (X.residueField y) := fun y =>
    ((AlgebraicGeometry.Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop ≫ X.Γevaluation y).hom.toAlgebra
  let trdegNat : genericPoints X → ℕ := fun η =>
    Cardinal.toNat (Algebra.trdeg K (X.residueField η.val))
  refine ⟨Finset.univ.sup trdegNat, fun x => ?_⟩
  obtain ⟨η, hηx⟩ : ∃ η : genericPoints X, η.val ⤳ x := by
    let C : irreducibleComponents X :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    exact ⟨genericPoints.ofComponent C,
      (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent⟩
  have : FinTrdeg K (X.residueField η.val) := residueField_finTrdeg K g η.val
  have hηlt : Algebra.trdeg K (X.residueField η.val) < Cardinal.aleph0 :=
    trdeg_lt_aleph0 K (X.residueField η.val)
  have hle : Algebra.trdeg K (X.residueField x) ≤ Algebra.trdeg K (X.residueField η.val) := by
    by_cases hne : η.val = x
    · subst x
      exact le_rfl
    · exact (trdeg_residueField_lt_of_specialization K X g hηx hne).le
  have hs : (Cardinal.toNat (Algebra.trdeg K (X.residueField η.val)) : Cardinal) ≤
      (Finset.univ.sup trdegNat : ℕ) := by
    exact_mod_cast (Finset.le_sup (f := trdegNat) (Finset.mem_univ η))
  rw [Cardinal.cast_toNat_of_lt_aleph0 hηlt] at hs
  exact hle.trans hs

end AlgebraicGeometry

end
end Stacks
