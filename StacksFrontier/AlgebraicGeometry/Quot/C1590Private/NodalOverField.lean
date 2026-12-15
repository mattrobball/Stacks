module

public import StacksFrontier.AlgebraicGeometry.Curves.Models.SemistableReduction.NodalSpecialFibre
public import StacksFrontier.Topology.Dimension.Equidimensional

/-!
# At-worst-nodal morphisms to the spectrum of a field

A morphism of schemes `f : X ⟶ Spec k`, locally of finite presentation, from a nonempty scheme, is
at-worst-nodal of relative dimension one (Stacks 0C5A) exactly when `X` is equidimensional of
dimension one with at-worst-nodal singularities over `k` (Stacks 0C47). This is the criterion of
Stacks 0C59 over a field: the only fibre of `f` is `X` itself, over the residue field of the
point of `Spec k`, which is `k`.

## Main results

* `AlgebraicGeometry.C1590Private.isAtWorstNodalOfRelativeDimensionOne_iff_of_field`.

## References

* [Stacks Project, Tag 0C59](https://stacks.math.columbia.edu/tag/0C59)
* [Stacks Project, Tag 0C5A](https://stacks.math.columbia.edu/tag/0C5A)
* [Stacks Project, Tag 0C47](https://stacks.math.columbia.edu/tag/0C47)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.C1590Private
open scoped _root_.AlgebraicGeometry

/-- **Stacks 0C59 over a field.** A morphism `f : X ⟶ Spec k` from a nonempty scheme, locally of
finite presentation, is at-worst-nodal of relative dimension one exactly when `X` is
equidimensional of dimension one and has at-worst-nodal singularities over `k`. -/
theorem isAtWorstNodalOfRelativeDimensionOne_iff_of_field (k : Type u) [Field k]
    {X : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ AlgebraicGeometry.Spec (.of k)) [AlgebraicGeometry.LocallyOfFinitePresentation f] [Nonempty X] :
    IsAtWorstNodalOfRelativeDimensionOne f ↔
      TopologicalSpace.Equidimensional X ∧ topologicalKrullDim X = 1 ∧
        (letI : X.Over (AlgebraicGeometry.Spec (.of k)) := ⟨f⟩; Stacks.Curves.HasAtWorstNodalSingularities k X) := by
  let : X.Over (AlgebraicGeometry.Spec (.of k)) := ⟨f⟩
  have hg1 : AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (AlgebraicGeometry.Spec (.of k)) := by
    rw [show CommRingCat.ofHom (algebraMap k k) = 𝟙 _ from rfl, AlgebraicGeometry.Spec.map_id]
  have : IsIso ((AlgebraicGeometry.Spec (.of k)).descResidueField
      (AlgebraicGeometry.Scheme.stalkClosedPointTo (𝟙 (AlgebraicGeometry.Spec (.of k))))) := by
    have := isIso_descResidueField_of_surjective (algebraMap k k) Function.surjective_id
    rwa [hg1] at this
  obtain ⟨s, φ, hφ, E, hE₂⟩ : ∃ (s : AlgebraicGeometry.Spec (.of k))
      (φ : CommRingCat.of ((AlgebraicGeometry.Spec (.of k)).residueField s) ⟶ CommRingCat.of k)
      (_ : IsIso φ) (E : f.fiber s ≅ Limits.pullback f (𝟙 (AlgebraicGeometry.Spec (.of k)))),
      E.hom ≫ pullback.snd f (𝟙 _) ≫ AlgebraicGeometry.Spec.map φ = f.fiberToSpecResidueField s := by
    obtain ⟨E, -, hE₂⟩ := exists_iso_fiber_pullback_of_isIso_descResidueField f (𝟙 _)
    exact ⟨_, _, inferInstance, E, hE₂⟩
  have := hφ
  have : AlgebraicGeometry.LocallyOfFiniteType f := inferInstance
  let e : f.fiber s ≅ X := E ≪≫ asIso (pullback.fst f (𝟙 _))
  have hsnd : pullback.snd f (𝟙 (AlgebraicGeometry.Spec (.of k))) = pullback.fst f (𝟙 _) ≫ f := by
    simpa using (pullback.condition (f := f) (g := 𝟙 (AlgebraicGeometry.Spec (.of k)))).symm
  have he : e.hom ≫ f ≫ AlgebraicGeometry.Spec.map φ = f.fiberToSpecResidueField s := by
    rw [← hE₂, hsnd]
    simp [e]
  have he' : e.inv ≫ f.fiberToSpecResidueField s ≫ AlgebraicGeometry.Spec.map (inv φ) = f := by
    rw [← he]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← AlgebraicGeometry.Spec.map_comp, IsIso.inv_hom_id,
      AlgebraicGeometry.Spec.map_id, Category.comp_id]
  let : (f.fiber s).Over (AlgebraicGeometry.Spec (.of ((AlgebraicGeometry.Spec (.of k)).residueField s))) :=
    ⟨f.fiberToSpecResidueField s⟩
  have : AlgebraicGeometry.LocallyOfFiniteType (f.fiber s ↘ AlgebraicGeometry.Spec (.of ((AlgebraicGeometry.Spec (.of k)).residueField s))) :=
    inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType (f.fiberToSpecResidueField s))
  have hX : (TopologicalSpace.Equidimensional X ∧ topologicalKrullDim X = 1 ∧
      Stacks.Curves.HasAtWorstNodalSingularities k X) ↔
      (TopologicalSpace.Equidimensional (f.fiber s) ∧
          topologicalKrullDim (f.fiber s) = (1 : WithBot ℕ∞) ∧
            Stacks.Curves.HasAtWorstNodalSingularities ((AlgebraicGeometry.Spec (.of k)).residueField s)
              (f.fiber s)) := by
    have hdimeq : topologicalKrullDim (f.fiber s) = topologicalKrullDim X :=
      IsHomeomorph.topologicalKrullDim_eq _ (AlgebraicGeometry.Scheme.homeoOfIso e).isHomeomorph
    exact ⟨fun ⟨heq, hdim, hnod⟩ => ⟨heq.of_homeomorph (AlgebraicGeometry.Scheme.homeoOfIso e), hdimeq.trans hdim,
        @Stacks.Curves.hasAtWorstNodalSingularities_of_isIso _ _ _ _ _ _ f
          (f.fiberToSpecResidueField s) _ hdim e.hom _ φ hφ he hnod⟩,
      fun ⟨heq, hdim, hnod⟩ => ⟨heq.of_homeomorph (AlgebraicGeometry.Scheme.homeoOfIso e).symm,
        hdimeq.symm.trans hdim,
        @Stacks.Curves.hasAtWorstNodalSingularities_of_isIso _ _ _ _ _ _ (f.fiber s ↘ _) f
          _ hdim e.inv _ (inv φ) inferInstance he' hnod⟩⟩
  rw [← Stacks.Curves.hasAtWorstNodalFibresOfDimensionOne_iff, hX]
  have hne : Nonempty (f.fiber s) := ⟨e.inv (Classical.arbitrary X)⟩
  refine ⟨fun ⟨_, _, h⟩ => h s hne, fun h => ⟨inferInstance, inferInstance, fun t _ => ?_⟩⟩
  obtain rfl : t = s := Subsingleton.elim _ _
  exact h

end AlgebraicGeometry.C1590Private

end
end Stacks
