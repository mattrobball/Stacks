module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The canonical morphism from the spectrum of a residue field is an isomorphism on residue fields

For a scheme `X` and a point `x`, the morphism `Spec κ(x) ⟶ X` induces an isomorphism on the
residue field at the unique point of `Spec κ(x)`.

For a local ring `B`, `AlgebraicGeometry.residueFieldAtClosedPointEquiv` identifies the residue
field of the scheme `Spec B` at its closed point with the residue field of `B`.
-/

@[expose] public section

namespace Stacks
open CategoryTheory

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- A morphism of schemes whose stalk map at `x` is surjective induces an isomorphism on
residue fields at `x`. -/
private theorem isIso_residueFieldMap_of_surjective_stalkMap {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
    (x : X) (hf : Function.Surjective (f.stalkMap x)) : IsIso (f.residueFieldMap x) := by
  have hs : Function.Surjective (f.residueFieldMap x).hom := by
    intro y
    obtain ⟨z, hz⟩ := X.residue_surjective x y
    obtain ⟨w, hw⟩ := hf z
    refine ⟨Y.residue (f x) w, ?_⟩
    have heq := congrArg (fun φ => φ w)
      (congrArg CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.residue_residueFieldMap f x))
    change (f.residueFieldMap x).hom (Y.residue (f x) w) = X.residue x (f.stalkMap x w) at heq
    rw [hw, hz] at heq
    exact heq
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨RingHom.injective _, hs⟩

/-- The canonical morphism from the spectrum of a residue field induces isomorphisms on
residue fields. -/
lemma isIso_residueFieldMap_fromSpecResidueField
    (X : AlgebraicGeometry.Scheme.{u}) (x : X) (p : AlgebraicGeometry.Spec (X.residueField x)) :
    IsIso ((X.fromSpecResidueField x).residueFieldMap p) := by
  let q : AlgebraicGeometry.Spec (X.residueField x) := by
    rw [AlgebraicGeometry.Spec_carrier]
    exact IsLocalRing.closedPoint (X.residueField x)
  have hp : p = q := Subsingleton.elim _ _
  subst p
  have : AlgebraicGeometry.IsPreimmersion (X.fromSpecResidueField x) := by
    dsimp only [AlgebraicGeometry.Scheme.fromSpecResidueField]
    rw [AlgebraicGeometry.IsPreimmersion.comp_iff]
    infer_instance
  exact isIso_residueFieldMap_of_surjective_stalkMap _ _
    ((X.fromSpecResidueField x).stalkMap_surjective q)

/-- **A morphism admitting a section induces an isomorphism on residue fields at every point of
the image of that section.** The residue field map of `f` at `s y` is split by the residue field
map of `s` at `y`, because `s ≫ f` is the identity; a split map of residue fields whose composite
with its splitting is bijective is itself bijective, the splitting being injective as a map of
fields. -/
theorem isIso_residueFieldMap_of_mem_range_section {X Y : AlgebraicGeometry.Scheme.{u}}
    (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (y : Y) :
    IsIso (f.residueFieldMap (s y)) := by
  have key : ∀ g : Y ⟶ Y, g = 𝟙 Y → IsIso (g.residueFieldMap y) := by
    intro g hg
    subst hg
    rw [AlgebraicGeometry.Scheme.residueFieldMap_id]
    exact IsIso.id _
  have hcomp : IsIso (f.residueFieldMap (s y) ≫ s.residueFieldMap y) :=
    AlgebraicGeometry.Scheme.residueFieldMap_comp s f y ▸ key _ hs
  have hbij := ConcreteCategory.bijective_of_isIso
    (f.residueFieldMap (s y) ≫ s.residueFieldMap y)
  apply (ConcreteCategory.isIso_iff_bijective (f.residueFieldMap (s y))).mpr
  refine ⟨fun a b hab => hbij.injective ?_, fun b => ?_⟩
  · simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using
      congrArg (s.residueFieldMap y).hom hab
  · obtain ⟨a, ha⟩ := hbij.surjective ((s.residueFieldMap y).hom b)
    exact ⟨a, (s.residueFieldMap y).hom.injective (by
      simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using ha)⟩

/-- A morphism from the spectrum of a local ring induces an isomorphism on residue fields at
the closed point as soon as it is surjective on stalks there. -/
lemma isIso_residueFieldMap_of_surjective_stalkClosedPointTo
    {X : AlgebraicGeometry.Scheme.{u}} {B : CommRingCat.{u}} [IsLocalRing B]
    (α : AlgebraicGeometry.Spec B ⟶ X)
    (hsurj : Function.Surjective (AlgebraicGeometry.Scheme.stalkClosedPointTo α).hom) :
    IsIso (α.residueFieldMap (IsLocalRing.closedPoint B)) := by
  let cp : AlgebraicGeometry.Spec B := by
    rw [AlgebraicGeometry.Spec_carrier]
    exact IsLocalRing.closedPoint B
  have : IsLocalRing ((AlgebraicGeometry.Spec B).presheaf.stalk cp) := (AlgebraicGeometry.Spec B).toLocallyRingedSpace.isLocalRing cp
  have hrel : AlgebraicGeometry.Scheme.stalkClosedPointTo α =
      AlgebraicGeometry.Scheme.Hom.stalkMap α cp ≫ (AlgebraicGeometry.stalkClosedPointIso B).hom := CommRingCat.hom_ext rfl
  have hstalkMapSurj : Function.Surjective (AlgebraicGeometry.Scheme.Hom.stalkMap α cp).hom := by
    have hiso : Function.Bijective (AlgebraicGeometry.stalkClosedPointIso B).hom.hom :=
      (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
    have hcomp : (AlgebraicGeometry.Scheme.stalkClosedPointTo α).hom =
        (AlgebraicGeometry.stalkClosedPointIso B).hom.hom.comp (AlgebraicGeometry.Scheme.Hom.stalkMap α cp).hom := by
      rw [hrel]
      rfl
    intro y
    obtain ⟨z, hz⟩ := hsurj ((AlgebraicGeometry.stalkClosedPointIso B).hom.hom y)
    rw [hcomp] at hz
    exact ⟨z, hiso.injective hz⟩
  exact isIso_residueFieldMap_of_surjective_stalkMap α cp hstalkMapSurj

/-- A morphism of schemes whose stalk map at `x` is surjective induces an isomorphism on
residue fields at `x`. -/
public theorem isIso_residueFieldMap_of_stalkMap_surjective {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) (x : X)
    (hf : Function.Surjective (f.stalkMap x)) : IsIso (f.residueFieldMap x) :=
    isIso_residueFieldMap_of_surjective_stalkMap f x hf

end AlgebraicGeometry
end Stacks
