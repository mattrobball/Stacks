module

public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.FieldTheory.PurelyInseparable.AdjoinPthRoots
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Frobenius
public import StacksFrontier.AlgebraicGeometry.Variety.Frobenius.Twist
public import StacksFrontier.AlgebraicGeometry.Variety.Geometric.ReducedTFAE

/-!
# Geometric reducedness and the Frobenius twist

For a scheme over a field of positive characteristic, geometric reducedness is equivalent to
reducedness of its Frobenius twist.

## Main results

* `AlgebraicGeometry.geometricallyReduced_iff_isReduced_frobeniusTwist` characterizes geometric
  reducedness by reducedness after Frobenius base change.

## Implementation notes

The Frobenius twist is the base change functor along the absolute Frobenius of `Spec k`. The
characteristic of `Spec k` follows from the characteristic of `k` via its identity structure
morphism.

## References

* [Stacks Project, Tag 0CCE](https://stacks.math.columbia.edu/tag/0CCE)
-/

@[expose] public section

namespace Stacks
open CategoryTheory CategoryTheory.Limits CommRingCat
open Stacks.Frobenius

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

universe u

/-- The absolute Frobenius of the spectrum of a field of characteristic `p` is the spectrum of
the `p`-th power map of that field. -/
private theorem absoluteFrobenius_spec_eq {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (hS : IsInCharacteristic (AlgebraicGeometry.Spec (.of k)) p) :
    absoluteFrobenius (AlgebraicGeometry.Spec (.of k)) p hS =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (frobenius k p)) := by
  let F := absoluteFrobenius (AlgebraicGeometry.Spec (.of k)) p hS
  have hF : F = AlgebraicGeometry.Spec.map (AlgebraicGeometry.Spec.preimage F) := by simp
  change F = AlgebraicGeometry.Spec.map (CommRingCat.ofHom (frobenius k p))
  rw [hF, AlgebraicGeometry.Spec.map_inj]
  calc
    AlgebraicGeometry.Spec.preimage F = AlgebraicGeometry.Spec.preimage F ≫ (AlgebraicGeometry.Scheme.ΓSpecIso (.of k)).inv ≫
        (AlgebraicGeometry.Scheme.ΓSpecIso (.of k)).hom := by simp
    _ = (AlgebraicGeometry.Scheme.ΓSpecIso (.of k)).inv ≫ F.appTop ≫ (AlgebraicGeometry.Scheme.ΓSpecIso (.of k)).hom := by
      rw [← Category.assoc, AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality, ← hF]
      simp [Category.assoc]
    _ = CommRingCat.ofHom (frobenius k p) := by
      ext x
      change (AlgebraicGeometry.Scheme.ΓSpecIso (.of k)).hom.hom
        ((absoluteFrobenius (AlgebraicGeometry.Spec (.of k)) p hS).appLE ⊤ ⊤ (by simp)
          ((AlgebraicGeometry.Scheme.ΓSpecIso (.of k)).inv.hom x)) = x ^ p
      rw [absoluteFrobenius_appLE_apply]
      simp

/-- **Stacks Project, Tag 0CCE.** A scheme over a field of characteristic `p > 0` is
geometrically reduced if and only if its Frobenius twist is reduced. -/
@[stacks 0CCE]
public theorem geometricallyReduced_iff_isReduced_frobeniusTwist
    {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {X : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ AlgebraicGeometry.Spec (.of k)) :
    let hS : IsInCharacteristic (AlgebraicGeometry.Spec (.of k)) p :=
      Stacks.Frobenius.isInCharacteristic_of_over (Over.mk (𝟙 (AlgebraicGeometry.Spec (.of k))))
    AlgebraicGeometry.GeometricallyReduced f ↔
      AlgebraicGeometry.IsReduced (((frobeniusTwist (AlgebraicGeometry.Spec (.of k)) p hS).obj (Over.mk f)).left) := by
  let hS := Stacks.Frobenius.isInCharacteristic_of_over (Over.mk (𝟙 (AlgebraicGeometry.Spec (.of k))))
  change AlgebraicGeometry.GeometricallyReduced f ↔
    AlgebraicGeometry.IsReduced (((frobeniusTwist (AlgebraicGeometry.Spec (.of k)) p hS).obj (Over.mk f)).left)
  let : ExpChar k p := inferInstance
  let kperf : Type u := PerfectClosure k p
  let : Algebra k kperf := (PerfectClosure.of k p).toAlgebra
  let : IsPerfectClosure (algebraMap k kperf) p := PerfectClosure.isPRadical k p
  have ht := geometricallyReduced_tfae k p f kperf (AlgebraicClosure k)
  let A : Type u := AdjoinPthRoots k
  let g : AlgebraicGeometry.Spec (.of A) ⟶ AlgebraicGeometry.Spec (.of k) :=
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k A))
  let r := (AdjoinPthRoots.root k).toCommRingCatIso
  let e : AlgebraicGeometry.Spec (.of k) ≅ AlgebraicGeometry.Spec (.of A) :=
    (AlgebraicGeometry.Scheme.Spec.mapIso r.op).symm
  let F := absoluteFrobenius (AlgebraicGeometry.Spec (.of k)) p hS
  have hcomp : e.hom ≫ g = F := by
    dsimp [e, r, g, F]
    rw [absoluteFrobenius_spec_eq, ← AlgebraicGeometry.Spec.map_comp]
    apply congrArg AlgebraicGeometry.Spec.map
    ext x
    change (AdjoinPthRoots.root k).symm (algebraMap k A x) = x ^ p
    rw [← AdjoinPthRoots.root_pow p x, map_pow, RingEquiv.symm_apply_apply]
  have h₂ : g = e.inv ≫ F := by rw [← hcomp]; simp
  have hred : AlgebraicGeometry.IsReduced (pullback f g) ↔ AlgebraicGeometry.IsReduced (pullback f F) :=
    CategoryTheory.ObjectProperty.prop_iff_of_iso (AlgebraicGeometry.IsReduced ·)
      (asIso (pullback.map f g f F (𝟙 X) e.inv (𝟙 _) (by simp) (by simpa using h₂)))
  simpa only [frobeniusTwist_obj_left, Over.mk_hom] using
    (show AlgebraicGeometry.GeometricallyReduced f ↔ AlgebraicGeometry.IsReduced (pullback f g) from by
      simpa [g] using ht.out 1 4).trans hred

end AlgebraicGeometry
end Stacks
