module

public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSourceTopologies.AffineCriteria
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.Flat
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.SyntomicDescent
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PseudoCoherentMorphism.FppfDescent

/-!
# Perfectness is local on the source for the fppf topology

Perfectness of morphisms of schemes is local on the source for the fppf topology. The affine
case is descent of perfectness along a surjective flat morphism locally of finite presentation of
affine schemes.

## Main results

* `AlgebraicGeometry.Perfect.respectsLeft_flat_inf_locallyOfFinitePresentation`: precomposition
  with a flat morphism locally of finite presentation preserves perfectness.
* `AlgebraicGeometry.perfect_of_comp_surjective_flat_of_isAffine`: the affine case, that a
  perfect composite `g ≫ f` with `g` a surjective flat morphism locally of finite presentation
  of affine schemes forces `f` perfect.
* `AlgebraicGeometry.Perfect.isLocalAtSource_fppfPrecoverage`: perfectness is local on the source
  for the fppf topology.

## References

* [The Stacks Project, Lemma 37.61.14 (069D)](https://stacks.math.columbia.edu/tag/069D)
* [The Stacks Project, Lemma 35.26.4 (036H)](https://stacks.math.columbia.edu/tag/036H)
* [The Stacks Project, Lemma 37.60.14 (0699)](https://stacks.math.columbia.edu/tag/0699)
* [The Stacks Project, Lemma 37.61.4 (068A)](https://stacks.math.columbia.edu/tag/068A)
* [The Stacks Project, Lemma 37.61.3 (0689)](https://stacks.math.columbia.edu/tag/0689)
-/

namespace Stacks
@[expose] public section

open _root_.CategoryTheory

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- Precomposition with a flat morphism locally of finite presentation preserves perfectness of
morphisms of schemes. -/
theorem Perfect.respectsLeft_flat_inf_locallyOfFinitePresentation :
    MorphismProperty.RespectsLeft (@Perfect.{u} : MorphismProperty AlgebraicGeometry.Scheme.{u})
      (@AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation : MorphismProperty AlgebraicGeometry.Scheme.{u}) where
  precomp i hi f hf := by
    have : AlgebraicGeometry.Flat i := hi.1
    have : AlgebraicGeometry.LocallyOfFinitePresentation i := hi.2
    have : Perfect f := hf
    infer_instance

/-- If `g : X' ⟶ X` is a surjective flat morphism locally of finite presentation of affine
schemes and `g ≫ f : X' ⟶ Y` is perfect, then `f : X ⟶ Y` is perfect. -/
@[ega "IV 17.7.5" "special case"]
theorem perfect_of_comp_surjective_flat_of_isAffine {X' X Y : AlgebraicGeometry.Scheme.{u}}
    [AlgebraicGeometry.IsAffine X'] [AlgebraicGeometry.IsAffine X] [AlgebraicGeometry.IsAffine Y] (g : X' ⟶ X) (f : X ⟶ Y)
    (hgsurj : AlgebraicGeometry.Surjective g) (hgflat : AlgebraicGeometry.Flat g) (hglfp : AlgebraicGeometry.LocallyOfFinitePresentation g)
    (hcomp : Perfect (g ≫ f)) : Perfect f := by
  have hpc : PseudoCoherent f := by
    have : AlgebraicGeometry.Surjective g := hgsurj
    have : AlgebraicGeometry.Flat g := hgflat
    have : AlgebraicGeometry.LocallyOfFinitePresentation g := hglfp
    refine MorphismProperty.IsLocalAtSource.of_forall_comp (P := @PseudoCoherent.{u})
      g.singleton_mem_fppfPrecoverage ?_
    rintro U h ⟨⟩
    have : Perfect (g ≫ f) := hcomp
    exact inferInstance
  have hff : (g.appTop).hom.FaithfullyFlat :=
    (AlgebraicGeometry.Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine g).mp ⟨hgflat, hgsurj⟩
  have hcomp' : (RingHom.Perfect (g.appTop.hom.comp f.appTop.hom)) := by
    simpa only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
      AlgebraicGeometry.HasRingHomProperty.appTop (P := @Perfect) (g ≫ f) hcomp
  rw [AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine (P := @Perfect) (Q := @RingHom.Perfect)]
  exact .of_comp_of_faithfullyFlat _ _ hff (AlgebraicGeometry.HasRingHomProperty.appTop (P := @PseudoCoherent) f hpc)
    hcomp'

/-- Perfectness of morphisms of schemes is local on the source for the fppf topology: a morphism
is perfect exactly when its composites with the members of an fppf covering of its source are. -/
@[stacks 069D]
instance Perfect.isLocalAtSource_fppfPrecoverage :
    MorphismProperty.IsLocalAtSource (@Perfect.{u} : MorphismProperty AlgebraicGeometry.Scheme.{u})
      AlgebraicGeometry.Scheme.fppfPrecoverage :=
  let := Perfect.respectsLeft_flat_inf_locallyOfFinitePresentation.{u}
  isLocalAtSource_fppf_of_affine_descent (@Perfect.{u}) perfect_of_comp_surjective_flat_of_isAffine

end AlgebraicGeometry

end
end Stacks
