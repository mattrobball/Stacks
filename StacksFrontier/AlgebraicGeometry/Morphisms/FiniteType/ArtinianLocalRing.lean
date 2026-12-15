module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.RingTheory.HopkinsLevitzki
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.RingTheory.EssentialFiniteness.ArtinianTarget

/-!
# Finite type morphisms from spectra of Artinian local rings

For a morphism from the spectrum of an Artinian local ring, being of finite type can be
checked after restricting the morphism to the spectrum of the residue field.

## Main results

* `AlgebraicGeometry.finiteType_iff_residueField_comp_finiteType` characterizes finite type for
  a morphism from the spectrum of an Artinian local ring in terms of its residue-field point.

## Implementation notes

A finite type morphism is expressed by the conjunction of Mathlib's
`AlgebraicGeometry.LocallyOfFiniteType` and `AlgebraicGeometry.QuasiCompact` predicates.
The residue field and residue map are the canonical `IsLocalRing.ResidueField A` and
`IsLocalRing.residue A`.

## References

* [Stacks Project, Tag 02HV](https://stacks.math.columbia.edu/tag/02HV)
-/

@[expose] public section

namespace Stacks
namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

open CategoryTheory

universe u

/-- A morphism from the spectrum of an Artinian local ring is of finite type if and only if
its composite with the spectrum of the residue field is of finite type. -/
@[stacks 02HV]
theorem finiteType_iff_residueField_comp_finiteType
    (S : AlgebraicGeometry.Scheme.{u}) (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (f : AlgebraicGeometry.Spec (CommRingCat.of A) ⟶ S) :
    (AlgebraicGeometry.LocallyOfFiniteType f ∧ AlgebraicGeometry.QuasiCompact f) ↔
      (AlgebraicGeometry.LocallyOfFiniteType
          (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) ≫ f) ∧
        AlgebraicGeometry.QuasiCompact
          (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) ≫ f)) := by
  let g : AlgebraicGeometry.Spec (CommRingCat.of (IsLocalRing.ResidueField A)) ⟶
      AlgebraicGeometry.Spec (CommRingCat.of A) := AlgebraicGeometry.Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  change (AlgebraicGeometry.LocallyOfFiniteType f ∧ AlgebraicGeometry.QuasiCompact f) ↔
    (AlgebraicGeometry.LocallyOfFiniteType (g ≫ f) ∧ AlgebraicGeometry.QuasiCompact (g ≫ f))
  constructor
  · rintro ⟨hf, hfc⟩
    have hg : AlgebraicGeometry.LocallyOfFiniteType g := AlgebraicGeometry.HasRingHomProperty.Spec_iff.mpr
      (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).to_finiteType
    have hgc : AlgebraicGeometry.QuasiCompact g := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨hgf, -⟩
    have : Ring.KrullDimLE 0 A := isArtinianRing_iff_krullDimLE_zero.mp inferInstance
    have : Subsingleton (AlgebraicGeometry.Spec (CommRingCat.of A)) :=
      Ring.KrullDimLE.subsingleton_primeSpectrum A
    have hgf' : ∀ x : AlgebraicGeometry.Spec (CommRingCat.of (IsLocalRing.ResidueField A)), _ :=
      (AlgebraicGeometry.HasRingHomProperty.iff_exists_appLE (P := @AlgebraicGeometry.LocallyOfFiniteType)
        (RingHom.finiteType_stableUnderComposition.stableUnderCompositionWithLocalizationAway
          RingHom.finiteType_holdsForLocalizationAway).left).mp hgf
    have hlf : AlgebraicGeometry.LocallyOfFiniteType f := by
      rcases hgf' (IsLocalRing.closedPoint (IsLocalRing.ResidueField A)) with
        ⟨U, V, hxV, hVU, h⟩
      have hVtop : V = ⟨⊤, AlgebraicGeometry.isAffineOpen_top _⟩ := by
        apply Subtype.ext
        apply le_antisymm le_top
        intro y hy
        have : y = IsLocalRing.closedPoint (IsLocalRing.ResidueField A) := Subsingleton.elim _ _
        simpa [this] using hxV
      subst V
      have hVUf : (⊤ : (AlgebraicGeometry.Spec (CommRingCat.of A)).Opens) ≤ f ⁻¹ᵁ U := by
        intro y _
        have hy : y = g (IsLocalRing.closedPoint (IsLocalRing.ResidueField A)) :=
          Subsingleton.elim _ _
        change f y ∈ U.val
        rw [hy]
        exact hVU hxV
      set W : (AlgebraicGeometry.Spec (CommRingCat.of A)).Opens := f ⁻¹ᵁ U
      have hpre : W = ⊤ := le_antisymm le_top hVUf
      have hVUf' : (⊤ : (AlgebraicGeometry.Spec (CommRingCat.of A)).Opens) ≤ W := hVUf
      have hVUκ' : (⊤ : (AlgebraicGeometry.Spec (CommRingCat.of (IsLocalRing.ResidueField A))).Opens) ≤
          (g ≫ f) ⁻¹ᵁ U := hVU
      have hVUcomp : (⊤ : (AlgebraicGeometry.Spec (CommRingCat.of (IsLocalRing.ResidueField A))).Opens) ≤
          g ⁻¹ᵁ W := by simp [hpre]
      have hpreG : g ⁻¹ᵁ W = ⊤ := by
        simpa using congrArg (fun O : (AlgebraicGeometry.Spec (CommRingCat.of A)).Opens => g ⁻¹ᵁ O) hpre
      have hIA : homOfLE hVUf' = eqToHom hpre.symm := Subsingleton.elim _ _
      have hIK : homOfLE hVUcomp = eqToHom hpreG.symm := Subsingleton.elim _ _
      have hIG : (TopologicalSpace.Opens.map g.base).map (eqToHom hpre.symm) =
          eqToHom hpreG.symm := Subsingleton.elim _ _
      let Vtop : (AlgebraicGeometry.Spec (CommRingCat.of A)).affineOpens := ⟨⊤, AlgebraicGeometry.isAffineOpen_top _⟩
      have hcomp : (f.appLE U Vtop hVUf).hom.FiniteType := by
        dsimp [Vtop]
        let eA := (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv
        let eκ := (AlgebraicGeometry.Scheme.ΓSpecIso
          (CommRingCat.of (IsLocalRing.ResidueField A))).commRingCatIsoToRingEquiv
        let φA := eA.toRingHom.comp (f.appLE U ⊤ hVUf').hom
        have hκ : (eκ.toRingHom.comp ((g ≫ f).appLE U ⊤ hVUκ').hom).FiniteType :=
          (RingHom.Finite.of_surjective _ eκ.surjective).to_finiteType.comp
            (by simpa using h)
        have hcompMap : (g ≫ f).appLE U ⊤ hVUκ' = f.appLE U ⊤ hVUf' ≫ g.appTop := by
          rw [← AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE g f U W ⊤ le_rfl hVUcomp, AlgebraicGeometry.Scheme.Hom.appLE_eq_app]
          simp only [AlgebraicGeometry.Scheme.Hom.appLE, AlgebraicGeometry.Scheme.Hom.appTop, hIA, hIK]
          have hn := g.naturality (eqToHom hpre.symm).op
          simp only [Quiver.Hom.unop_op] at hn
          rw [hIG] at hn
          exact (Category.assoc _ _ _).trans
            ((congrArg (fun k => f.app U ≫ k) hn.symm).trans
              (Category.assoc _ _ _).symm)
        have hnat : eκ.toRingHom.comp ((g ≫ f).appLE U ⊤ hVUκ').hom =
            (IsLocalRing.residue A).comp φA := by
          ext x
          rw [hcompMap]
          change eκ (g.appTop (f.appLE U ⊤ hVUf' x)) =
            IsLocalRing.residue A (eA (f.appLE U ⊤ hVUf' x))
          exact congrArg
            (fun k : Γ(AlgebraicGeometry.Spec (CommRingCat.of A), ⊤) ⟶
                CommRingCat.of (IsLocalRing.ResidueField A) =>
              k (f.appLE U ⊤ hVUf' x))
            (AlgebraicGeometry.Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (IsLocalRing.residue A)))
        exact (RingHom.finiteType_respectsIso.cancel_right_isIso
          (f.appLE U ⊤ hVUf') (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of A)).hom).mp
            ((finiteType_iff_residue_finiteType φA).mpr (by rwa [← hnat]))
      rw [AlgebraicGeometry.HasRingHomProperty.iff_exists_appLE (P := @AlgebraicGeometry.LocallyOfFiniteType)
        (RingHom.finiteType_stableUnderComposition.stableUnderCompositionWithLocalizationAway
          RingHom.finiteType_holdsForLocalizationAway).left]
      intro x
      exact ⟨U, Vtop, (by change x ∈ (⊤ : (AlgebraicGeometry.Spec (CommRingCat.of A)).Opens); trivial),
        hVUf, hcomp⟩
    exact ⟨hlf, ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩⟩

end AlgebraicGeometry
end Stacks
