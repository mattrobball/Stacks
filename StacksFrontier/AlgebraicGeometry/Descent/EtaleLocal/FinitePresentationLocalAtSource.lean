module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.FaithfullyFlatRing
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleSourceLocality

/-!
# Local finite presentation is étale local on the source

Being locally of finite presentation is local on the source for the étale topology, and hence
étale local on the source and target: the case of Tag 04R3 for morphisms locally of finite
presentation.

## Main results

* `AlgebraicGeometry.LocallyOfFinitePresentation.isLocalAtSource_etalePrecoverage`: being
  locally of finite presentation is local on the source for the étale topology.
* `AlgebraicGeometry.LocallyOfFinitePresentation.respectsRight_etale`: postcomposition with an
  étale morphism preserves local finite presentation.
* `AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget`: being locally of
  finite presentation is étale local on the source and target.

## References

* [Stacks Project, Tag 02KK](https://stacks.math.columbia.edu/tag/02KK)
* [Stacks Project, Tag 036H](https://stacks.math.columbia.edu/tag/036H)
* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
-/

namespace Stacks
@[expose] public section

open _root_.CategoryTheory

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- Being locally of finite presentation is local on the source for the étale topology. -/
instance LocallyOfFinitePresentation.isLocalAtSource_etalePrecoverage :
    MorphismProperty.IsLocalAtSource
      (@AlgebraicGeometry.LocallyOfFinitePresentation : MorphismProperty AlgebraicGeometry.Scheme.{u}) AlgebraicGeometry.Scheme.etalePrecoverage :=
  letI : MorphismProperty.RespectsLeft
      (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty AlgebraicGeometry.Scheme.{u})
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty AlgebraicGeometry.Scheme.{u}) :=
    { precomp := fun i hi f hf => by
        have : AlgebraicGeometry.Etale i := hi
        have : AlgebraicGeometry.LocallyOfFinitePresentation f := hf
        exact inferInstance }
  letI : AlgebraicGeometry.IsZariskiLocalAtSource (@AlgebraicGeometry.LocallyOfFinitePresentation.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  letI : AlgebraicGeometry.IsZariskiLocalAtTarget (@AlgebraicGeometry.LocallyOfFinitePresentation.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtTarget
      (P := @AlgebraicGeometry.LocallyOfFinitePresentation.{u}) (Q := RingHom.FinitePresentation)
  isLocalAtSource_etale_of_affine_descent (@AlgebraicGeometry.LocallyOfFinitePresentation.{u})
    fun {_X' _X _Y} _ _ _ g f hg hg' hcomp => by
      have : AlgebraicGeometry.Surjective g := hg
      have : AlgebraicGeometry.Etale g := hg'
      have : AlgebraicGeometry.LocallyOfFinitePresentation (g ≫ f) := hcomp
      rw [AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.LocallyOfFinitePresentation)]
      refine RingHom.finitePresentation_of_comp_of_faithfullyFlat
        f.appTop.hom g.appTop.hom ?_ ?_ (AlgebraicGeometry.Scheme.Hom.finitePresentation_appTop g)
      · simpa only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
          AlgebraicGeometry.Scheme.Hom.finitePresentation_appTop (g ≫ f)
      · exact (AlgebraicGeometry.Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp
          ⟨inferInstance, inferInstance⟩

/-- Postcomposition with an étale morphism preserves local finite presentation. -/
@[ega "IV 1.4.3" "(ii)"]
theorem LocallyOfFinitePresentation.respectsRight_etale :
    MorphismProperty.RespectsRight
      (@AlgebraicGeometry.LocallyOfFinitePresentation : MorphismProperty AlgebraicGeometry.Scheme.{u})
      (@AlgebraicGeometry.Etale : MorphismProperty AlgebraicGeometry.Scheme.{u}) where
  postcomp i hi f hf := by
    have : AlgebraicGeometry.Etale i := hi
    have : AlgebraicGeometry.LocallyOfFinitePresentation f := hf
    exact inferInstance

/-- Being a morphism of schemes locally of finite presentation is étale local on the source and
target. -/
@[stacks 04R3 "locally_finite_presentation"]
theorem LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget :
    IsEtaleLocalOnSourceAndTarget
      (@AlgebraicGeometry.LocallyOfFinitePresentation : MorphismProperty AlgebraicGeometry.Scheme.{u}) :=
  let := LocallyOfFinitePresentation.respectsRight_etale.{u}
  IsEtaleLocalOnSourceAndTarget.of_isLocalAtSource _

end AlgebraicGeometry

end
end Stacks
