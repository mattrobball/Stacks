module

public import StacksFrontier.AlgebraicGeometry.Scheme.BaseChange.Points
public import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldMapFromSpec

/-!
# Inducing an isomorphism on residue fields is preserved by base change

If `f : X ⟶ Y` induces an isomorphism on the residue field at the first projection of a point of
`X ×_Y Y'`, then the second projection induces an isomorphism on the residue field at that point.
-/

@[expose] public section

namespace Stacks
open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

/-- Inducing isomorphisms on residue fields is preserved by base change. -/
lemma pullback_snd_residueFieldMap_isIso
    {X Y Y' : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (z : (pullback f g : AlgebraicGeometry.Scheme).carrier)
    (hfx : IsIso (f.residueFieldMap (pullback.fst f g z))) :
    IsIso ((pullback.snd f g).residueFieldMap z) := by
  let T : AlgebraicGeometry.Scheme.Pullback.Triplet f g := AlgebraicGeometry.Scheme.Pullback.Triplet.ofPoint z
  let p := AlgebraicGeometry.Scheme.Pullback.SpecOfPoint z
  have : IsIso (f.residueFieldMap T.x) := hfx
  have : IsIso (Y.residueFieldCongr T.hx).hom := (Y.residueFieldCongr T.hx).isIso_hom
  have : IsIso ((Y.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x) := by infer_instance
  have : IsIso T.tensorInr := by
    change IsIso (pushout.inr
      ((Y.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)
      ((Y.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y))
    apply CategoryTheory.Limits.pushout_inr_iso_of_left_iso
  let _ : Field T.tensor :=
    (MulEquiv.isField (Field.toIsField (Y'.residueField T.y))
      (asIso T.tensorInr).symm.commRingCatIsoToRingEquiv.toMulEquiv).toField
  have : AlgebraicGeometry.IsOpenImmersion (AlgebraicGeometry.Spec.map T.tensorInr) := by infer_instance
  let q := T.SpecTensorTo
  have hp := Scheme.Pullback.isIso_residueFieldMap_specTensorTo_comp_residueFieldIso T p
  have := hp
  have : IsIso (q.residueFieldMap p) :=
    IsIso.of_isIso_comp_right _ (AlgebraicGeometry.Scheme.Spec.residueFieldIso T.tensor p).hom
  have hptComp : (q ≫ pullback.snd f g) p =
      (AlgebraicGeometry.Spec.map T.tensorInr ≫ Y'.fromSpecResidueField T.y) p := by
    rw [T.specTensorTo_snd]
  have : IsIso (Y'.residueFieldCongr hptComp).hom := (Y'.residueFieldCongr hptComp).isIso_hom
  have hcomp : IsIso ((pullback.snd f g).residueFieldMap (q p) ≫ q.residueFieldMap p) := by
    rw [← AlgebraicGeometry.Scheme.residueFieldMap_comp]
    rw [AlgebraicGeometry.Scheme.Hom.residueFieldMap_congr T.specTensorTo_snd p]
    rw [AlgebraicGeometry.Scheme.residueFieldMap_comp]
    have hIsoFrom := isIso_residueFieldMap_fromSpecResidueField Y' T.y (AlgebraicGeometry.Spec.map T.tensorInr p)
    have : IsIso ((Y'.fromSpecResidueField T.y).residueFieldMap ((AlgebraicGeometry.Spec.map T.tensorInr) p)) :=
      hIsoFrom
    have : IsIso ((AlgebraicGeometry.Spec.map T.tensorInr).residueFieldMap p) := by infer_instance
    change IsIso ((Y'.residueFieldCongr hptComp).hom ≫
      (Y'.fromSpecResidueField T.y).residueFieldMap ((AlgebraicGeometry.Spec.map T.tensorInr) p) ≫
      (AlgebraicGeometry.Spec.map T.tensorInr).residueFieldMap p)
    have htail : IsIso
        ((Y'.fromSpecResidueField T.y).residueFieldMap ((AlgebraicGeometry.Spec.map T.tensorInr) p) ≫
          (AlgebraicGeometry.Spec.map T.tensorInr).residueFieldMap p) :=
      IsIso.comp_isIso' hIsoFrom (by infer_instance)
    exact IsIso.comp_isIso' (Y'.residueFieldCongr hptComp).isIso_hom htail
  have hIsoAtPoint : IsIso ((pullback.snd f g).residueFieldMap (q p)) :=
    IsIso.of_isIso_comp_right ((pullback.snd f g).residueFieldMap (q p)) (q.residueFieldMap p)
  rw [AlgebraicGeometry.Scheme.Pullback.SpecTensorTo_SpecOfPoint z] at hIsoAtPoint
  exact hIsoAtPoint

end AlgebraicGeometry
end Stacks
