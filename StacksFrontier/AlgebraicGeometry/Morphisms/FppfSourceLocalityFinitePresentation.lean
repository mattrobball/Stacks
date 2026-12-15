module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.FaithfullyFlatRing
public import StacksFrontier.AlgebraicGeometry.Morphisms.FppfSourceLocality
import StacksCore.Tactic.EgaSgaAttribute

/-!
# Local finite presentation is local on the source for the fppf topology of schemes

## Main results

* `AlgebraicGeometry.LocallyOfFinitePresentation.isLocalAtSource_fppfPrecoverage`: being locally
  of finite presentation is local on the source for the fppf topology of schemes.

## References

* [Stacks Project, Tag 036H](https://stacks.math.columbia.edu/tag/036H)
* [Stacks Project, Tag 036N](https://stacks.math.columbia.edu/tag/036N)
* [Stacks Project, Tag 02KK](https://stacks.math.columbia.edu/tag/02KK)
-/

namespace Stacks
@[expose] public section

open _root_.CategoryTheory

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- Being locally of finite presentation is local on the source for the fppf topology of
schemes. -/
@[ega "IV 11.3.16" "partial",
  sga "3 V 9.1" "partial",
  sga "3 VIB 10.8" "partial",
  sga "4 IV 8.5.5" "partial"]
instance LocallyOfFinitePresentation.isLocalAtSource_fppfPrecoverage :
    MorphismProperty.IsLocalAtSource
      (@AlgebraicGeometry.LocallyOfFinitePresentation : MorphismProperty AlgebraicGeometry.Scheme.{u}) AlgebraicGeometry.Scheme.fppfPrecoverage :=
  let : MorphismProperty.RespectsLeft
      (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty AlgebraicGeometry.Scheme.{u})
      (@AlgebraicGeometry.Flat.{u} ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation.{u}) :=
    { precomp := fun i hi f hf => by
        have : AlgebraicGeometry.LocallyOfFinitePresentation i := hi.2
        have : AlgebraicGeometry.LocallyOfFinitePresentation f := hf
        exact inferInstance }
  let : AlgebraicGeometry.IsZariskiLocalAtSource (@AlgebraicGeometry.LocallyOfFinitePresentation.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  let : AlgebraicGeometry.IsZariskiLocalAtTarget (@AlgebraicGeometry.LocallyOfFinitePresentation.{u}) :=
    AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtTarget
      (P := @AlgebraicGeometry.LocallyOfFinitePresentation.{u}) (Q := RingHom.FinitePresentation)
  isLocalAtSource_fppf_of_affine_descent (@AlgebraicGeometry.LocallyOfFinitePresentation.{u})
    fun {_X' _X _Y} _ _ _ g f hg hgflat hglfp hcomp => by
      have : AlgebraicGeometry.Surjective g := hg
      have : AlgebraicGeometry.Flat g := hgflat
      have : AlgebraicGeometry.LocallyOfFinitePresentation g := hglfp
      have : AlgebraicGeometry.LocallyOfFinitePresentation (g ≫ f) := hcomp
      rw [AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.LocallyOfFinitePresentation)]
      refine RingHom.finitePresentation_of_comp_of_faithfullyFlat
        f.appTop.hom g.appTop.hom ?_ ?_ (AlgebraicGeometry.Scheme.Hom.finitePresentation_appTop g)
      · simpa only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
          AlgebraicGeometry.Scheme.Hom.finitePresentation_appTop (g ≫ f)
      · exact (AlgebraicGeometry.Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp
          ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry

end
end Stacks
