module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Morphisms of affine schemes from ring maps on global sections

A morphism between affine schemes is determined by, and can be built from, the ring map it
induces on global sections: conjugating `Spec` of a ring map `Γ(X, ⊤) →+* Γ(Y, ⊤)` by the
canonical isomorphisms `Y ≅ Spec Γ(Y, ⊤)` and `X ≅ Spec Γ(X, ⊤)` gives a morphism `Y ⟶ X`
whose action on global sections is the given ring map.

## Main definitions

* `AlgebraicGeometry.affineHomOfRingHom` is the morphism of affine schemes induced by a ring
  map on global sections.

## Main results

* `AlgebraicGeometry.affineHomOfRingHom_appTop`: `affineHomOfRingHom φ` acts on global sections
  as `φ`.
-/

namespace Stacks
@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- The morphism of affine schemes induced by a ring map on global sections. -/
def affineHomOfRingHom {Y X : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine X]
    (φ : Γ(X, ⊤) →+* Γ(Y, ⊤)) : Y ⟶ X :=
  Y.isoSpec.hom ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ) ≫ X.isoSpec.inv

/-- `affineHomOfRingHom φ` acts on global sections as `φ`. -/
lemma affineHomOfRingHom_appTop {Y X : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine X]
    (φ : Γ(X, ⊤) →+* Γ(Y, ⊤)) :
    (affineHomOfRingHom φ).appTop.hom = φ := by
  have h : affineHomOfRingHom φ ≫ X.toSpecΓ =
      Y.toSpecΓ ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ) := by
    simp [affineHomOfRingHom, AlgebraicGeometry.Scheme.isoSpec]
  rw [AlgebraicGeometry.Scheme.toSpecΓ_naturality, cancel_epi] at h
  simpa using congrArg CommRingCat.Hom.hom (AlgebraicGeometry.Spec.map_injective h)

end AlgebraicGeometry

end
end Stacks
