module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import StacksCore.Tactic.StacksAttribute

/-!
# Morphisms between spectra of product rings

The spectrum of a product of two rings is the disjoint union of the two spectra, and the
spectrum of a componentwise product of ring maps is the disjoint union of the two induced
morphisms. Consequently any property of morphisms of schemes that is Zariski-local at the
target — being detected on the members of an open cover of the target — may be checked on the
two factors.

## Main results

* `AlgebraicGeometry.coprodMap_specMap_comp_coprodSpec`: the naturality square identifying
  `Spec` of a componentwise product of ring maps with the coproduct of the two induced
  morphisms.
* `AlgebraicGeometry.IsZariskiLocalAtTarget.specMap_prodMap`: a property of morphisms of
  schemes which is Zariski-local at the target holds for `Spec` of a componentwise product of
  two ring maps as soon as it holds for each factor.

## Implementation notes

`AlgebraicGeometry.coprodSpec` is the comparison morphism from the coproduct of the two spectra
to the spectrum of the product ring, and it is an isomorphism. The naturality square is checked
on the two coproduct inclusions, where both sides become `Spec` of a composite of a projection
with a factor map, and the two composites agree because
`RingHom.fst _ _ ∘ RingHom.prodMap f₁ f₂ = f₁ ∘ RingHom.fst _ _` definitionally.

The hypothesis is Zariski-locality at the target rather than stability under coproducts because
that is the hypothesis `AlgebraicGeometry.IsZariskiLocalAtTarget.coprodMap` carries, and no
morphism property in Mathlib is registered as stable under coproducts. A property of the form
`AlgebraicGeometry.geometrically P` for `P` closed under isomorphisms is Zariski-local at the
target, so the result applies in particular to `AlgebraicGeometry.GeometricallyIrreducible`
after rewriting with `AlgebraicGeometry.GeometricallyIrreducible.eq_geometrically`; the
geometric conditions of a disjoint-union base are detected on its pieces because a field-valued
point of the base lands in exactly one of them.
-/

namespace Stacks
@[expose] public section

open CategoryTheory CategoryTheory.Limits CommRingCat

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- **The spectrum of a componentwise product of ring maps is the coproduct of the two induced
morphisms.** The square formed by the two comparison isomorphisms
`AlgebraicGeometry.coprodSpec` commutes. -/
public theorem coprodMap_specMap_comp_coprodSpec {R₁ R₂ A₁ A₂ : Type u} [CommRing R₁]
    [CommRing R₂] [CommRing A₁] [CommRing A₂] (f₁ : R₁ →+* A₁) (f₂ : R₂ →+* A₂) :
    coprod.map (AlgebraicGeometry.Spec.map (ofHom f₁)) (AlgebraicGeometry.Spec.map (ofHom f₂)) ≫ AlgebraicGeometry.coprodSpec R₁ R₂ =
      AlgebraicGeometry.coprodSpec A₁ A₂ ≫ AlgebraicGeometry.Spec.map (ofHom (f₁.prodMap f₂)) := by
  ext1
  · rw [coprod.inl_map_assoc, AlgebraicGeometry.coprodSpec_inl, ← Category.assoc, AlgebraicGeometry.coprodSpec_inl,
      ← AlgebraicGeometry.Spec.map_comp, ← AlgebraicGeometry.Spec.map_comp, ← ofHom_comp, ← ofHom_comp]
    rfl
  · rw [coprod.inr_map_assoc, AlgebraicGeometry.coprodSpec_inr, ← Category.assoc, AlgebraicGeometry.coprodSpec_inr,
      ← AlgebraicGeometry.Spec.map_comp, ← AlgebraicGeometry.Spec.map_comp, ← ofHom_comp, ← ofHom_comp]
    rfl

/-- **A property of morphisms of schemes that is Zariski-local at the target is detected on the
pieces of a disjoint-union base.** If `P` holds for `Spec A₁ ⟶ Spec R₁` and for
`Spec A₂ ⟶ Spec R₂`, then it holds for `Spec (A₁ × A₂) ⟶ Spec (R₁ × R₂)`. -/
public theorem IsZariskiLocalAtTarget.specMap_prodMap {P : MorphismProperty AlgebraicGeometry.Scheme.{u}}
    [AlgebraicGeometry.IsZariskiLocalAtTarget P] {R₁ R₂ A₁ A₂ : Type u} [CommRing R₁] [CommRing R₂] [CommRing A₁]
    [CommRing A₂] (f₁ : R₁ →+* A₁) (f₂ : R₂ →+* A₂) (h₁ : P (AlgebraicGeometry.Spec.map (ofHom f₁)))
    (h₂ : P (AlgebraicGeometry.Spec.map (ofHom f₂))) : P (AlgebraicGeometry.Spec.map (ofHom (f₁.prodMap f₂))) := by
  have hfac : AlgebraicGeometry.Spec.map (ofHom (f₁.prodMap f₂)) =
      inv (AlgebraicGeometry.coprodSpec A₁ A₂) ≫
        coprod.map (AlgebraicGeometry.Spec.map (ofHom f₁)) (AlgebraicGeometry.Spec.map (ofHom f₂)) ≫ AlgebraicGeometry.coprodSpec R₁ R₂ := by
    rw [coprodMap_specMap_comp_coprodSpec, IsIso.inv_hom_id_assoc]
  rw [hfac]
  exact MorphismProperty.RespectsIso.precomp _ (inv (AlgebraicGeometry.coprodSpec A₁ A₂)) _
    (MorphismProperty.RespectsIso.postcomp _ (AlgebraicGeometry.coprodSpec R₁ R₂) _
      (AlgebraicGeometry.IsZariskiLocalAtTarget.coprodMap _ _ h₁ h₂))

end AlgebraicGeometry

end
end Stacks
