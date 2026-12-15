module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Restrict
public import StacksCore.Tactic.StacksAttribute
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowUp
public import StacksFrontier.AlgebraicGeometry.RelativeProj.Charts.Descent
public import StacksFrontier.RingTheory.Blowup.Basic
public import StacksFrontier.RingTheory.Blowup.Defs

/-!
# Affine charts of a blowup

Over an affine open `U` of the base, the blowup of `X` in a quasi-coherent ideal `I` is the
projective spectrum of the graded ring `⨁_{n ≥ 0} (I.ideal U)ⁿ` of local sections of the Rees
algebra. This file identifies the standard open of that spectrum attached to a section
`a ∈ I.ideal U` with the spectrum of the affine blowup algebra `Γ(X, U)[I/a]`, as a scheme over
`U`, and shows that those standard opens cover the part of the blowup lying over `U`.

## Main definitions

* `AlgebraicGeometry.reesDegreeOne` is a section of the ideal, viewed as a homogeneous element
  of degree one in the graded ring of local sections.
* `AlgebraicGeometry.reesToBase` is the ring map from that graded ring to the sections of the
  structure sheaf, given on each homogeneous piece by the affine identification with a power of
  the ideal.
* `AlgebraicGeometry.reesToAffineBlowupEquiv` identifies the degree-zero homogeneous
  localization away from `reesDegreeOne I U a` with the affine blowup algebra at `a`.
* `AlgebraicGeometry.affineBlowupStandardOpenIso` is the resulting affine chart isomorphism.

## Main results

* `Stacks.RelativeProj.Situation.relativeProjChart_isPullback` identifies the inverse image of
  an affine open of the base with the projective spectrum of the graded ring of sections there.
* `AlgebraicGeometry.affineBlowupStandardOpenIso_over`: the chart's structure morphism to the
  base is `Spec` of the canonical map from `Γ(X, U)` into its blowup algebra.
* `AlgebraicGeometry.affineBlowupStandardOpenIso_fraction`: on the chart at `a`, the
  degree-one section coming from `b` divided by the one coming from `a` is the generating
  fraction `b / a` of the blowup algebra.
* `AlgebraicGeometry.blownUpAffine_chart_cover`: these charts cover the inverse image of the
  affine open.

## References

* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace DirectSum

universe u

add_to_stacks 0804 "canonical local projective-spectrum identification"
  Stacks.RelativeProj.Situation.relativeProjChart_isPullback

/-- An element of the ideal, viewed as a homogeneous element of degree one in
the local Rees algebra. -/
public noncomputable def _root_.Stacks.AlgebraicGeometry.reesDegreeOne {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (a : I.ideal U) :
    {f : (Stacks.AlgebraicGeometry.reesSituation I).sectionRing U.val //
      f ∈ (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val 1} :=
  ⟨DirectSum.of ((Stacks.AlgebraicGeometry.reesSituation I).sectionPieces U.val) 1
      (((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv 1 (by omega) U).symm
        ⟨(a : X.presheaf.obj (.op U.val)), by simp⟩),
    ⟨_, rfl⟩⟩

/-- The degree `n` part of the map from the graded ring of local sections of the Rees algebra to
the sections of the structure sheaf: the affine identification of the degree `n` piece with
`Iⁿ`, followed by the inclusion of `Iⁿ` into `Γ(X, U)`. -/
public noncomputable def _root_.Stacks.AlgebraicGeometry.reesToBaseComponent {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) :
    (n : ℕ) → (Stacks.AlgebraicGeometry.reesSituation I).sectionPieces U.val n →+
      X.presheaf.obj (.op U.val) := fun n => by
    change ((Stacks.AlgebraicGeometry.reesAlgebraData I).algebra.piece (n : ℤ)).val.obj
        (Opposite.op U.val) →+ X.presheaf.obj (.op U.val)
    exact {
      toFun := fun z => (Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv n (by omega) U z
      map_zero' := by simp
      map_add' := by
        intro x y
        have h := ((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv n (by omega) U).map_add x y
        exact congrArg (fun z : ↥((I.ideal U) ^ n) =>
          (z : X.presheaf.obj (.op U.val))) h }

/-- The ring map from the graded ring of local sections of the Rees algebra over an affine open to
the sections of the structure sheaf there, given on each homogeneous piece by the affine
identification with a power of the ideal. -/
public noncomputable def _root_.Stacks.AlgebraicGeometry.reesToBase {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
    (Stacks.AlgebraicGeometry.reesSituation I).sectionRing U.val →+*
      X.presheaf.obj (.op U.val) := by
  let data := Stacks.RelativeProj.Situation.sectionRingStructure
    (Stacks.AlgebraicGeometry.reesSituation I)
  let _ : DirectSum.GCommRing ((Stacks.AlgebraicGeometry.reesSituation I).sectionPieces U.val) :=
    data.gradedRing U.val
  let f : ∀ {n : ℕ}, (Stacks.AlgebraicGeometry.reesSituation I).sectionPieces U.val n →+
      X.presheaf.obj (.op U.val) := fun {n} => Stacks.AlgebraicGeometry.reesToBaseComponent I U n
  refine DirectSum.liftRingHom ⟨f, ?_, ?_⟩
  · change f (n := 0)
      (GradedMonoid.GOne.one : (Stacks.AlgebraicGeometry.reesSituation I).sectionPieces U.val 0) = 1
    rw [data.one_homogeneous U.val]
    change ((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv 0 (le_refl 0) U
      ((Stacks.AlgebraicGeometry.reesSituation I).algebra.one.eval (Opposite.op U.val)) :
        X.presheaf.obj (Opposite.op U.val)) = 1
    exact (Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv_one U
  · intro n m a b
    change f (GradedMonoid.GMul.mul a b) = f a * f b
    have hm := eq_of_heq (data.mul_homogeneous U.val n m a b)
    rw [hm]
    change ((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv (n + m) (by omega) U
        (((Stacks.AlgebraicGeometry.reesAlgebraData I).algebra.mul (n : ℤ) (m : ℤ)).app
          (Opposite.op U.val) a b) : X.presheaf.obj (Opposite.op U.val)) =
      ((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv n (by omega) U a :
        X.presheaf.obj (Opposite.op U.val)) *
      ((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv m (by omega) U b :
        X.presheaf.obj (Opposite.op U.val))
    exact (Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv_mul (n : ℤ) (m : ℤ)
      (by omega) (by omega) U a b

/-- The affine blowup algebra of `J` at `a`, computed inside the localization away from `a`, is the
affine blowup subalgebra generated by the fractions `x / a` for `x ∈ J`. -/
public lemma _root_.Stacks.AlgebraicGeometry.affineBlowupAlgebra_eq_basicBlowup {R : Type*} [CommRing R]
    (J : Ideal R) (a : R) :
    Stacks.affineBlowupAlgebra J a (Localization.Away a) =
      Stacks.affineBlowup J a := by
  unfold Stacks.affineBlowupAlgebra Stacks.affineBlowup
  congr 1
  ext z
  simp only [Stacks.affineBlowupGenSet, Set.mem_image]
  rw [Localization.mk_eq_mk']
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hxz⟩
    exact ⟨x, hx, hxz.symm⟩

/-- The map to the base sends the degree-one element coming from `a` to `a`. -/
public lemma _root_.Stacks.AlgebraicGeometry.reesToBase_degreeOne {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (a : I.ideal U) :
    Stacks.AlgebraicGeometry.reesToBase I U (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val =
      (a : X.presheaf.obj (.op U.val)) := by
  let data := Stacks.RelativeProj.Situation.sectionRingStructure
    (Stacks.AlgebraicGeometry.reesSituation I)
  let := data.gradedRing U.val
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
  rw [Stacks.AlgebraicGeometry.reesToBase, DirectSum.liftRingHom_apply]
  dsimp only [Stacks.AlgebraicGeometry.reesDegreeOne]
  simp only [DirectSum.toSemiring_of]
  change ((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv 1 (by omega) U
    (((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv 1 (by omega) U).symm
      ⟨(a : X.presheaf.obj (.op U.val)), by simp⟩) :
        X.presheaf.obj (.op U.val)) = (a : X.presheaf.obj (.op U.val))
  exact congrArg Subtype.val <|
    (Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv 1 (by omega) U |>.apply_symm_apply _

/-- The map to the base on a homogeneous element in the image of the degree `n` inclusion is the
affine identification of the degree `n` piece with `Iⁿ`. -/
public lemma _root_.Stacks.AlgebraicGeometry.reesToBase_of {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (n : ℕ)
    (x : (Stacks.AlgebraicGeometry.reesSituation I).sectionPieces U.val n) :
    Stacks.AlgebraicGeometry.reesToBase I U (DirectSum.of ((Stacks.AlgebraicGeometry.reesSituation I).sectionPieces U.val)
      n x) =
      ((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv n (by omega) U x :
        X.presheaf.obj (.op U.val)) := by
  let data := Stacks.RelativeProj.Situation.sectionRingStructure
    (Stacks.AlgebraicGeometry.reesSituation I)
  let := data.gradedRing U.val
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
  rw [Stacks.AlgebraicGeometry.reesToBase, DirectSum.liftRingHom_apply, DirectSum.toSemiring_of]
  rfl

/-- Every element of the `n`-th power of the ideal is the image of a homogeneous element of degree
`n`. -/
private lemma _root_.Stacks.AlgebraicGeometry.exists_mem_sectionRingGrading_reesToBase_eq {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (n : ℕ)
    (x : X.presheaf.obj (.op U.val)) (hx : x ∈ I.ideal U ^ n) :
    ∃ y ∈ (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val n,
      Stacks.AlgebraicGeometry.reesToBase I U y = x := by
  let e := (Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv n (by omega) U
  refine ⟨DirectSum.of ((Stacks.AlgebraicGeometry.reesSituation I).sectionPieces U.val) n
    (e.symm ⟨x, hx⟩), ⟨_, rfl⟩, ?_⟩
  rw [Stacks.AlgebraicGeometry.reesToBase_of]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

/-- The map to the base sends a homogeneous element of degree `n` into the `n`-th power of the
ideal. -/
public lemma _root_.Stacks.AlgebraicGeometry.reesToBase_mem_pow {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (n : ℕ) (x : (Stacks.AlgebraicGeometry.reesSituation I).sectionRing U.val)
    (hx : x ∈ (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val n) :
    Stacks.AlgebraicGeometry.reesToBase I U x ∈ (I.ideal U) ^ n := by
  let s := Stacks.AlgebraicGeometry.reesSituation I
  let data := Stacks.RelativeProj.Situation.sectionRingStructure s
  let := data.gradedRing U.val
  let := s.sectionRingGradingGradedRing U.val
  change x ∈ Set.range (DirectSum.of (s.sectionPieces U.val) n) at hx
  obtain ⟨y, hy⟩ := hx
  rw [← hy, Stacks.AlgebraicGeometry.reesToBase_of]
  exact ((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv n (by omega) U y).property

/-- The map to the base is injective on each homogeneous piece. -/
public lemma _root_.Stacks.AlgebraicGeometry.reesToBase_injective_on_grade {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (n : ℕ)
    (x : (Stacks.AlgebraicGeometry.reesSituation I).sectionRing U.val)
    (hx : x ∈ (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val n)
    (h0 : Stacks.AlgebraicGeometry.reesToBase I U x = 0) : x = 0 := by
  let s := Stacks.AlgebraicGeometry.reesSituation I
  let data := Stacks.RelativeProj.Situation.sectionRingStructure s
  let := data.gradedRing U.val
  let := s.sectionRingGradingGradedRing U.val
  change x ∈ Set.range (DirectSum.of (s.sectionPieces U.val) n) at hx
  obtain ⟨y, rfl⟩ := hx
  rw [Stacks.AlgebraicGeometry.reesToBase_of] at h0
  have hy0 : y = 0 := ((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv n (by omega) U).injective
    ((Subtype.ext h0).trans (map_zero _).symm)
  simp [hy0]

/-- The ring map from the degree-zero homogeneous localization of the local Rees algebra away
from the degree-one element of `a` to the localization of `Γ(X, U)` away from `a`. -/
@[irreducible] public noncomputable def _root_.Stacks.AlgebraicGeometry.reesToLocalization {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U) :
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
    HomogeneousLocalization.Away
      ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
      (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val →+*
      Localization.Away (a : X.presheaf.obj (.op U.val)) := by
  let s := Stacks.AlgebraicGeometry.reesSituation I
  let data := Stacks.RelativeProj.Situation.sectionRingStructure s
  let := data.gradedRing U.val
  let := s.sectionRingGradingGradedRing U.val
  let f := (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val
  let φ := (algebraMap (X.presheaf.obj (.op U.val))
      (Localization.Away (a : X.presheaf.obj (.op U.val)))).comp (Stacks.AlgebraicGeometry.reesToBase I U)
  have hφ : φ f = algebraMap (X.presheaf.obj (.op U.val))
      (Localization.Away (a : X.presheaf.obj (.op U.val))) a := by
    change algebraMap _ _ (Stacks.AlgebraicGeometry.reesToBase I U (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val) = _
    rw [Stacks.AlgebraicGeometry.reesToBase_degreeOne]
  have hmul : algebraMap (X.presheaf.obj (.op U.val))
      (Localization.Away (a : X.presheaf.obj (.op U.val))) a *
      IsLocalization.Away.invSelf (a : X.presheaf.obj (.op U.val)) = 1 :=
    IsLocalization.Away.mul_invSelf (R := X.presheaf.obj (.op U.val))
      (S := Localization.Away (a : X.presheaf.obj (.op U.val))) a
  have hunit : IsUnit (φ f) := isUnit_iff_exists_inv.mpr
    ⟨IsLocalization.Away.invSelf (a : X.presheaf.obj (.op U.val)), by rw [hφ]; exact hmul⟩
  let lift : Localization.Away f →+*
      Localization.Away (a : X.presheaf.obj (.op U.val)) :=
    IsLocalization.Away.lift (R := (Stacks.AlgebraicGeometry.reesSituation I).sectionRing U.val)
      (S := Localization.Away f) (P := Localization.Away (a : X.presheaf.obj (.op U.val)))
      f (g := φ) hunit
  exact lift.comp (algebraMap
    (HomogeneousLocalization.Away (s.sectionRingGrading U.val) f)
    (Localization.Away f))

/-- That map sends the homogeneous fraction `x / fⁿ` to `reesToBase x / aⁿ`. -/
public lemma _root_.Stacks.AlgebraicGeometry.reesToLocalization_mk {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U)
    (n : ℕ) (x : (Stacks.AlgebraicGeometry.reesSituation I).sectionRing U.val)
    (hx : x ∈ (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val (n • 1)) :
    Stacks.AlgebraicGeometry.reesToLocalization I U a
      (HomogeneousLocalization.Away.mk
        ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
        (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property n x hx) =
      Localization.mk (Stacks.AlgebraicGeometry.reesToBase I U x)
        (⟨(a : X.presheaf.obj (.op U.val)) ^ n, n, rfl⟩ :
          Submonoid.powers (a : X.presheaf.obj (.op U.val))) := by
  let data := Stacks.RelativeProj.Situation.sectionRingStructure
    (Stacks.AlgebraicGeometry.reesSituation I)
  let := data.gradedRing U.val
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
  let φ := (algebraMap (X.presheaf.obj (.op U.val))
      (Localization.Away (a : X.presheaf.obj (.op U.val)))).comp (Stacks.AlgebraicGeometry.reesToBase I U)
  have hφ : φ (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val =
      algebraMap (X.presheaf.obj (.op U.val))
        (Localization.Away (a : X.presheaf.obj (.op U.val))) a := by
    change algebraMap _ _ (Stacks.AlgebraicGeometry.reesToBase I U (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val) = _
    rw [Stacks.AlgebraicGeometry.reesToBase_degreeOne]
  have hmul : algebraMap (X.presheaf.obj (.op U.val))
      (Localization.Away (a : X.presheaf.obj (.op U.val))) a *
      IsLocalization.Away.invSelf (a : X.presheaf.obj (.op U.val)) = 1 :=
    IsLocalization.Away.mul_invSelf (R := X.presheaf.obj (.op U.val))
      (S := Localization.Away (a : X.presheaf.obj (.op U.val))) a
  have hunit : IsUnit (φ (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val) := isUnit_iff_exists_inv.mpr
    ⟨IsLocalization.Away.invSelf (a : X.presheaf.obj (.op U.val)), by rw [hφ]; exact hmul⟩
  unfold Stacks.AlgebraicGeometry.reesToLocalization
  change Localization.awayLift φ (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val hunit
      (Localization.mk x ⟨(Stacks.AlgebraicGeometry.reesDegreeOne I U a).val ^ n, n, rfl⟩) = _
  rw [Localization.awayLift_mk φ (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val x
    (IsLocalization.Away.invSelf (a : X.presheaf.obj (.op U.val)))
    (by rw [hφ]; exact hmul) n]
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  have hpow : IsLocalization.Away.invSelf (a : X.presheaf.obj (.op U.val)) ^ n =
      IsLocalization.mk' (Localization.Away (a : X.presheaf.obj (.op U.val))) 1
        (⟨(a : X.presheaf.obj (.op U.val)) ^ n,
          ⟨n, rfl⟩⟩ : Submonoid.powers (a : X.presheaf.obj (.op U.val))) := by
    rw [IsLocalization.Away.invSelf, ← IsLocalization.mk'_pow]
    (congr 1; simp)
  rw [← hpow]
  rfl

/-- The ring map from the degree-zero homogeneous localization of the local Rees algebra away from
the degree-one element of `a` to the affine blowup algebra of `I.ideal U` at `a`: the map to the
localization lands in the blowup subalgebra. -/
public noncomputable def _root_.Stacks.AlgebraicGeometry.reesToAffineBlowup {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U) :
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
    HomogeneousLocalization.Away
      ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
      (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val →+*
      Stacks.affineBlowupAlgebra (I.ideal U) (a : X.presheaf.obj (.op U.val))
        (Localization.Away (a : X.presheaf.obj (.op U.val))) := by
  let s := Stacks.AlgebraicGeometry.reesSituation I
  let data := Stacks.RelativeProj.Situation.sectionRingStructure s
  let := data.gradedRing U.val
  let := s.sectionRingGradingGradedRing U.val
  let φ := Stacks.AlgebraicGeometry.reesToLocalization I U a
  refine φ.codRestrict _ ?_
  intro z
  obtain ⟨n, x, hx, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (s.sectionRingGrading U.val) (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property z
  have hx' : x ∈ s.sectionRingGrading U.val (n • 1) := hx
  rw [Stacks.AlgebraicGeometry.reesToLocalization_mk I U a n x hx']
  rw [Stacks.AlgebraicGeometry.affineBlowupAlgebra_eq_basicBlowup]
  rw [Stacks.affineBlowup_mem_iff (I.ideal U) (a : X.presheaf.obj (.op U.val)) a.property]
  exact ⟨n, Stacks.AlgebraicGeometry.reesToBase I U x, Stacks.AlgebraicGeometry.reesToBase_mem_pow I U n x (by simpa using hx'), rfl⟩

/-- The map to the affine blowup algebra is the map to the localization, followed by the inclusion
of the blowup subalgebra. -/
private lemma _root_.Stacks.AlgebraicGeometry.reesToAffineBlowup_val {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U)
    : letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
      letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
      ∀ z : HomogeneousLocalization.Away
      ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
      (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val,
      ((Stacks.AlgebraicGeometry.reesToAffineBlowup I U a z : Stacks.affineBlowupAlgebra (I.ideal U)
      (a : X.presheaf.obj (.op U.val))
      (Localization.Away (a : X.presheaf.obj (.op U.val)))) :
      Localization.Away (a : X.presheaf.obj (.op U.val))) =
      Stacks.AlgebraicGeometry.reesToLocalization I U a z := by
  intro z
  rfl

/-- That map is injective. -/
public lemma _root_.Stacks.AlgebraicGeometry.reesToAffineBlowup_injective {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U) :
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
    Function.Injective (Stacks.AlgebraicGeometry.reesToAffineBlowup I U a) := by
  let s := Stacks.AlgebraicGeometry.reesSituation I
  let data := Stacks.RelativeProj.Situation.sectionRingStructure s
  let := data.gradedRing U.val
  let := s.sectionRingGradingGradedRing U.val
  let f := (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val
  intro z w h
  obtain ⟨n, x, hx, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (s.sectionRingGrading U.val) (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property z
  obtain ⟨m, y, hy, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (s.sectionRingGrading U.val) (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property w
  have hloc : Stacks.AlgebraicGeometry.reesToLocalization I U a
      (HomogeneousLocalization.Away.mk (s.sectionRingGrading U.val)
        (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property n x hx) =
      Stacks.AlgebraicGeometry.reesToLocalization I U a
      (HomogeneousLocalization.Away.mk (s.sectionRingGrading U.val)
        (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property m y hy) :=
    congrArg Subtype.val h
  rw [Stacks.AlgebraicGeometry.reesToLocalization_mk I U a n x hx,
    Stacks.AlgebraicGeometry.reesToLocalization_mk I U a m y hy] at hloc
  have hfrac : (Localization.mk (Stacks.AlgebraicGeometry.reesToBase I U x)
        (⟨(a : X.presheaf.obj (.op U.val)) ^ n,
          ⟨n, rfl⟩⟩ : Submonoid.powers (a : X.presheaf.obj (.op U.val))) :
          Localization.Away (a : X.presheaf.obj (.op U.val))) =
      Localization.mk (Stacks.AlgebraicGeometry.reesToBase I U y)
        (⟨(a : X.presheaf.obj (.op U.val)) ^ m,
          ⟨m, rfl⟩⟩ : Submonoid.powers (a : X.presheaf.obj (.op U.val))) := hloc
  obtain ⟨k, hk⟩ := (Stacks.affineBlowup_repr_eq_iff
    (a : X.presheaf.obj (.op U.val)) n m
    (Stacks.AlgebraicGeometry.reesToBase I U x) (Stacks.AlgebraicGeometry.reesToBase I U y)).mp hfrac
  have hxg : x ∈ s.sectionRingGrading U.val n := by simpa using hx
  have hyg : y ∈ s.sectionRingGrading U.val m := by simpa using hy
  have hfpow : ∀ j, f ^ j ∈ s.sectionRingGrading U.val j := fun j => by
    simpa using SetLike.pow_mem_graded j (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property
  have h1 : f ^ m * x ∈ s.sectionRingGrading U.val (m + n) :=
    SetLike.mul_mem_graded (hfpow m) hxg
  have h2 : f ^ n * y ∈ s.sectionRingGrading U.val (m + n) := by
    simpa [Nat.add_comm] using SetLike.mul_mem_graded (hfpow n) hyg
  have hsub : f ^ m * x - f ^ n * y ∈ s.sectionRingGrading U.val (m + n) :=
    (s.sectionRingGrading U.val (m + n)).sub_mem h1 h2
  have ht : f ^ k * (f ^ m * x - f ^ n * y) ∈
      s.sectionRingGrading U.val (k + (m + n)) := by
    simpa using SetLike.mul_mem_graded (hfpow k) hsub
  have hzero : Stacks.AlgebraicGeometry.reesToBase I U (f ^ k * (f ^ m * x - f ^ n * y)) = 0 := by
    simp only [map_mul, map_pow, map_sub]
    have hfbase : Stacks.AlgebraicGeometry.reesToBase I U f = (a : X.presheaf.obj (.op U.val)) :=
      Stacks.AlgebraicGeometry.reesToBase_degreeOne I U a
    simpa [hfbase] using hk
  have hprod : f ^ k * (f ^ m * x - f ^ n * y) = 0 :=
    Stacks.AlgebraicGeometry.reesToBase_injective_on_grade I U (k + (m + n)) _ ht hzero
  apply HomogeneousLocalization.val_injective (Submonoid.powers f)
  change (Localization.mk x (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f) :
      Localization.Away f) =
    Localization.mk y (⟨f ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers f)
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨(⟨f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers f), ?_⟩
  linear_combination hprod

/-- That map is surjective. -/
public lemma _root_.Stacks.AlgebraicGeometry.reesToAffineBlowup_surjective {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U) :
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
    Function.Surjective (Stacks.AlgebraicGeometry.reesToAffineBlowup I U a) := by
  let s := Stacks.AlgebraicGeometry.reesSituation I
  let data := Stacks.RelativeProj.Situation.sectionRingStructure s
  let := data.gradedRing U.val
  let := s.sectionRingGradingGradedRing U.val
  intro z
  have hz : z.val ∈ Stacks.affineBlowup (I.ideal U) (a : X.presheaf.obj (.op U.val)) := by
    rw [← Stacks.AlgebraicGeometry.affineBlowupAlgebra_eq_basicBlowup]
    exact z.property
  obtain ⟨n, x, hx, hval⟩ := (Stacks.affineBlowup_mem_iff (I.ideal U)
    (a : X.presheaf.obj (.op U.val)) a.property z.val).mp hz
  obtain ⟨r, hr, hrx⟩ := Stacks.AlgebraicGeometry.exists_mem_sectionRingGrading_reesToBase_eq I U n x hx
  have hr' : r ∈ s.sectionRingGrading U.val (n • 1) := by simpa using hr
  refine ⟨HomogeneousLocalization.Away.mk (s.sectionRingGrading U.val)
    (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property n r hr', ?_⟩
  apply Subtype.ext
  change Stacks.AlgebraicGeometry.reesToLocalization I U a
    (HomogeneousLocalization.Away.mk (s.sectionRingGrading U.val)
      (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property n r hr') = _
  rw [Stacks.AlgebraicGeometry.reesToLocalization_mk, hrx]
  exact hval.symm

/-- The standard affine chart of the Rees projective spectrum at `a` has coordinate ring the affine
blowup algebra of `I.ideal U` at `a`. -/
public noncomputable def _root_.Stacks.AlgebraicGeometry.reesToAffineBlowupEquiv {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U) :
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
    HomogeneousLocalization.Away
      ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
      (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val ≃+*
      Stacks.affineBlowupAlgebra (I.ideal U) (a : X.presheaf.obj (.op U.val))
        (Localization.Away (a : X.presheaf.obj (.op U.val))) := by
  let := Stacks.RelativeProj.Situation.sectionRingStructure
    (Stacks.AlgebraicGeometry.reesSituation I) |>.gradedRing U.val
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
  exact RingEquiv.ofBijective (Stacks.AlgebraicGeometry.reesToAffineBlowup I U a)
    ⟨Stacks.AlgebraicGeometry.reesToAffineBlowup_injective I U a, Stacks.AlgebraicGeometry.reesToAffineBlowup_surjective I U a⟩

/-- The canonical map from the sections of the structure sheaf to the graded ring of homogeneous
local sections multiplies the unit section by the given function. -/
public lemma _root_.Stacks.AlgebraicGeometry.relativeProj_sectionRingBaseMap_apply
    (s : Stacks.RelativeProj.Situation.{u}) (U : s.base.Opens)
    (r : s.base.ringCatSheaf.obj.obj (Opposite.op U)) :
    s.sectionRingBaseMap U r = DirectSum.of (s.sectionPieces U) 0
      (r • s.algebra.one.eval (Opposite.op U)) := by
  let data := Stacks.RelativeProj.Situation.sectionRingStructure s
  let := data.gradedRing U
  change data.baseMap U r = _
  exact data.baseMap_apply U r

/-- The map to the affine blowup algebra carries the degree-zero part of the structure-sheaf map to
the structure map of the blowup algebra. -/
private lemma _root_.Stacks.AlgebraicGeometry.reesToAffineBlowup_baseMap {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U)
    (r : X.presheaf.obj (.op U.val)) :
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
    Stacks.AlgebraicGeometry.reesToAffineBlowup I U a
      (HomogeneousLocalization.fromZeroRingHom
        ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
        (Submonoid.powers (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val)
        (GradedRing.projZeroRingHom'
          ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
          ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingBaseMap U.val r))) =
      algebraMap (X.presheaf.obj (.op U.val))
        (Stacks.affineBlowupAlgebra (I.ideal U) (a : X.presheaf.obj (.op U.val))
          (Localization.Away (a : X.presheaf.obj (.op U.val)))) r := by
  let s := Stacks.AlgebraicGeometry.reesSituation I
  let data := Stacks.RelativeProj.Situation.sectionRingStructure s
  let := data.gradedRing U.val
  let := s.sectionRingGradingGradedRing U.val
  let e := s.sectionRingBaseMap U.val r
  have he : e ∈ s.sectionRingGrading U.val 0 := by
    change (Stacks.AlgebraicGeometry.reesSituation I).sectionRingBaseMap U.val r ∈
      Set.range (DirectSum.of ((Stacks.AlgebraicGeometry.reesSituation I).sectionPieces U.val) 0)
    rw [Stacks.AlgebraicGeometry.relativeProj_sectionRingBaseMap_apply
      (Stacks.AlgebraicGeometry.reesSituation I) U.val r]
    exact ⟨_, rfl⟩
  let e0 : s.sectionRingGrading U.val 0 := ⟨e, he⟩
  have he0' : e ∈ s.sectionRingGrading U.val (0 • (1 : ℕ)) := by
    simpa only [zero_smul] using he
  have hp : GradedRing.projZeroRingHom' (s.sectionRingGrading U.val) e = e0 := by
    simpa [e0] using
      (GradedRing.projZeroRingHom'_apply_coe (s.sectionRingGrading U.val) e0)
  apply Subtype.ext
  rw [Stacks.AlgebraicGeometry.reesToAffineBlowup_val]
  change Stacks.AlgebraicGeometry.reesToLocalization I U a
      (HomogeneousLocalization.fromZeroRingHom
        (s.sectionRingGrading U.val)
        (Submonoid.powers (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val)
        (GradedRing.projZeroRingHom' (s.sectionRingGrading U.val) e)) = _
  rw [hp]
  have hfrom : HomogeneousLocalization.fromZeroRingHom
      (s.sectionRingGrading U.val) (Submonoid.powers (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val) e0 =
      HomogeneousLocalization.Away.mk (s.sectionRingGrading U.val)
        (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property 0 e he0' :=
    rfl
  rw [hfrom, Stacks.AlgebraicGeometry.reesToLocalization_mk I U a 0 e he0']
  let r' : X.ringCatSheaf.obj.obj (Opposite.op U.val) := r
  have hbase : Stacks.AlgebraicGeometry.reesToBase I U e = r := by
    change Stacks.AlgebraicGeometry.reesToBase I U
      ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingBaseMap U.val r') = r
    let P := (Stacks.AlgebraicGeometry.reesAlgebraData I).algebra.piece 0
    let M := P.val.obj (Opposite.op U.val)
    let : Module (X.ringCatSheaf.obj.obj
      (Opposite.op U.val)) M := M.isModule
    rw [Stacks.AlgebraicGeometry.relativeProj_sectionRingBaseMap_apply
      (Stacks.AlgebraicGeometry.reesSituation I) U.val r', Stacks.AlgebraicGeometry.reesToBase_of]
    change ((Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv (0 : ℤ) (by omega) U
      (r' • (Stacks.AlgebraicGeometry.reesAlgebraData I).algebra.one.eval (Opposite.op U.val)) :
      X.presheaf.obj (.op U.val)) = r
    rw [(Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv_smul,
      (Stacks.AlgebraicGeometry.reesAlgebraData I).pieceEquiv_one]
    simp [r']
  rw [hbase]
  simp only [pow_zero, Subalgebra.coe_algebraMap]
  rfl

/-- The standard affine chart of the Rees projective spectrum is canonically the
spectrum of the affine blowup algebra. -/
@[stacks 0804 "affine blowup algebra chart"]
public noncomputable def _root_.Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U) :
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
    Spec (.of <| Stacks.affineBlowupAlgebra (I.ideal U) (a : X.presheaf.obj (.op U.val))
      (Localization.Away (a : X.presheaf.obj (.op U.val)))) ≅
      (Proj.basicOpen ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
        (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val).toScheme := by
  let s := Stacks.AlgebraicGeometry.reesSituation I
  let data := Stacks.RelativeProj.Situation.sectionRingStructure s
  let := data.gradedRing U.val
  let := s.sectionRingGradingGradedRing U.val
  exact Scheme.Spec.mapIso (Stacks.AlgebraicGeometry.reesToAffineBlowupEquiv I U a).toCommRingCatIso.op ≪≫
    (Proj.basicOpenIsoSpec (s.sectionRingGrading U.val) (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val
      (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property Nat.zero_lt_one).symm

/-- The affine blowup chart is an isomorphism over the affine base: its structure
map is induced by the canonical inclusion of the ring into its blowup algebra. -/
@[stacks 0804 "affine blowup chart over the base"]
public theorem _root_.Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso_over {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (a : I.ideal U) :
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
    (Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso I U a).hom ≫
        (Proj.basicOpen ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
          (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val).ι ≫
        Stacks.RelativeProj.Situation.projInclusionToOpen (Stacks.AlgebraicGeometry.reesSituation I) U.val U.property =
    Spec.map (CommRingCat.ofHom
        (algebraMap (X.presheaf.obj (.op U.val))
          (Stacks.affineBlowupAlgebra (I.ideal U) (a : X.presheaf.obj (.op U.val))
            (Localization.Away (a : X.presheaf.obj (.op U.val)))))) ≫
        U.property.isoSpec.inv := by
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
  simp only [Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.op_hom, Iso.symm_hom, Scheme.Spec_map, Category.assoc,
    Stacks.RelativeProj.Situation.projInclusionToOpen]
  rw [← Category.assoc (Proj.basicOpenIsoSpec _ _ _ _).inv,
    Proj.basicOpenIsoSpec_inv_ι, Proj.awayι_toSpecZero_assoc]
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 1
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (Stacks.AlgebraicGeometry.reesToAffineBlowup_baseMap I U a)))

/-- On the standard chart at `a`, a degree-one section `b` divided by `a`
corresponds to the generating fraction `b/a` in the affine blowup algebra. -/
@[stacks 0804 "canonical affine blowup fractions"]
public theorem _root_.Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso_fraction {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (a b : I.ideal U) :
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
    (((Spec.preimage
      ((Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso I U a).hom ≫
        (Proj.basicOpenIsoSpec
          ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
          (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property (by omega)).hom)).hom
      (HomogeneousLocalization.Away.mk
        ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
        (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property 1 (Stacks.AlgebraicGeometry.reesDegreeOne I U b).val
        (by simp)) :
      Stacks.affineBlowupAlgebra (I.ideal U) (a : X.presheaf.obj (.op U.val))
        (Localization.Away (a : X.presheaf.obj (.op U.val)))) :
      Localization.Away (a : X.presheaf.obj (.op U.val))) =
      IsLocalization.mk' (Localization.Away (a : X.presheaf.obj (.op U.val)))
        (b : X.presheaf.obj (.op U.val))
        ⟨(a : X.presheaf.obj (.op U.val)), Submonoid.mem_powers _⟩ := by
  let := Stacks.RelativeProj.Situation.sectionRingStructure
    (Stacks.AlgebraicGeometry.reesSituation I) |>.gradedRing U.val
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
  simp only [Stacks.AlgebraicGeometry.affineBlowupStandardOpenIso, Iso.trans_hom, Category.assoc,
    Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
  change (((Spec.preimage (Spec.map
      (Stacks.AlgebraicGeometry.reesToAffineBlowupEquiv I U a).toCommRingCatIso.hom)).hom
        (HomogeneousLocalization.Away.mk
          ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
          (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property 1 (Stacks.AlgebraicGeometry.reesDegreeOne I U b).val
          (by simp)) :
      Stacks.affineBlowupAlgebra (I.ideal U) (a : X.presheaf.obj (.op U.val))
        (Localization.Away (a : X.presheaf.obj (.op U.val)))) :
      Localization.Away (a : X.presheaf.obj (.op U.val))) = _
  simp only [Spec.preimage_map, RingEquiv.toCommRingCatIso_hom, CommRingCat.hom_ofHom]
  delta Stacks.AlgebraicGeometry.reesToAffineBlowupEquiv
  change ((Stacks.AlgebraicGeometry.reesToAffineBlowup I U a
      (HomogeneousLocalization.Away.mk
        ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
        (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property 1 (Stacks.AlgebraicGeometry.reesDegreeOne I U b).val
        (by simp)) :
      Stacks.affineBlowupAlgebra (I.ideal U) (a : X.presheaf.obj (.op U.val))
        (Localization.Away (a : X.presheaf.obj (.op U.val)))) :
      Localization.Away (a : X.presheaf.obj (.op U.val))) = _
  delta Stacks.AlgebraicGeometry.reesToAffineBlowup
  simp only [RingHom.codRestrict_apply]
  change Stacks.AlgebraicGeometry.reesToLocalization I U a
      (HomogeneousLocalization.Away.mk
        ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
        (Stacks.AlgebraicGeometry.reesDegreeOne I U a).property 1 (Stacks.AlgebraicGeometry.reesDegreeOne I U b).val
        (by simp)) = _
  rw [Stacks.AlgebraicGeometry.reesToLocalization_mk, Stacks.AlgebraicGeometry.reesToBase_degreeOne, ← Localization.mk_eq_mk'_apply]
  congr 1
  apply Subtype.ext
  simp

/-- Every element of the `n`-th power of the ideal is the image of a homogeneous element of degree
`n`. -/
public lemma _root_.Stacks.AlgebraicGeometry.reesToBase_surjective_on_grade {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (n : ℕ)
    (x : X.presheaf.obj (.op U.val)) (hx : x ∈ I.ideal U ^ n) :
    ∃ y ∈ (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val n,
      Stacks.AlgebraicGeometry.reesToBase I U y = x := by
  exact Stacks.AlgebraicGeometry.exists_mem_sectionRingGrading_reesToBase_eq I U n x hx

/-- An ideal of the local Rees algebra containing every degree-one element contains every
homogeneous element of positive degree. -/
public lemma _root_.Stacks.AlgebraicGeometry.rees_homogeneous_mem_ideal {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens)
    (J : Ideal ((Stacks.AlgebraicGeometry.reesSituation I).sectionRing U.val))
    (hJ : ∀ a : I.ideal U, (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val ∈ J)
    (n : ℕ) (hn : 0 < n)
    (x : (Stacks.AlgebraicGeometry.reesSituation I).sectionRing U.val)
    (hx : x ∈ (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val n) : x ∈ J := by
  let s := Stacks.AlgebraicGeometry.reesSituation I
  let := s.sectionRingGradedRing U.val
  let := s.sectionRingGradingGradedRing U.val
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hpow := Stacks.AlgebraicGeometry.reesToBase_mem_pow I U (n + 1) x hx
  rw [pow_succ'] at hpow
  have hlift : ∀ z ∈ I.ideal U * I.ideal U ^ n,
      ∃ y ∈ s.sectionRingGrading U.val (n + 1), Stacks.AlgebraicGeometry.reesToBase I U y = z ∧ y ∈ J := by
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      obtain ⟨v, hv, he⟩ := Stacks.AlgebraicGeometry.reesToBase_surjective_on_grade I U n b hb
      refine ⟨(Stacks.AlgebraicGeometry.reesDegreeOne I U ⟨a, ha⟩).val * v, ?_, ?_, ?_⟩
      · simpa [Nat.add_comm] using SetLike.mul_mem_graded (Stacks.AlgebraicGeometry.reesDegreeOne I U ⟨a, ha⟩).property hv
      · rw [map_mul, Stacks.AlgebraicGeometry.reesToBase_degreeOne, he]
      · exact J.mul_mem_right v (hJ ⟨a, ha⟩)
    · intro a b ha hb
      obtain ⟨v, hv, he, hj⟩ := ha
      obtain ⟨w, hw, hf, hk⟩ := hb
      exact ⟨v + w, (s.sectionRingGrading U.val (n + 1)).add_mem hv hw,
        by rw [map_add, he, hf], J.add_mem hj hk⟩
  obtain ⟨y, hy, he, hj⟩ := hlift _ hpow
  have hxy : x - y = 0 := Stacks.AlgebraicGeometry.reesToBase_injective_on_grade I U (n + 1) _
    ((s.sectionRingGrading U.val (n + 1)).sub_mem hx hy) (by rw [map_sub, he, sub_self])
  exact sub_eq_zero.mp hxy ▸ hj

/-- Every point of the Rees projective spectrum lies on the standard chart of some element of the
ideal: its homogeneous prime cannot contain all the degree-one elements, since it does not
contain the irrelevant ideal. -/
private lemma _root_.Stacks.AlgebraicGeometry.exists_reesDegreeOne_not_mem {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens)
    (x : AlgebraicGeometry.Proj ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)) :
    ∃ a : I.ideal U, (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val ∉ x.asHomogeneousIdeal := by
  classical
  by_contra! h
  exact x.not_irrelevant_le <| (HomogeneousIdeal.irrelevant_le _).mpr
    (Stacks.AlgebraicGeometry.rees_homogeneous_mem_ideal I U x.asHomogeneousIdeal.toIdeal h)

/-- Degree-one Rees elements give an affine open cover of the inverse image of
an affine open under the blowup morphism. -/
@[stacks 0804 "affine chart covering"]
public theorem _root_.Stacks.AlgebraicGeometry.blownUpAffine_chart_cover {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) :
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
    letI := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
    (⋃ a : I.ideal U,
      Set.range ((Proj.basicOpen ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
        (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val).ι ≫
        Stacks.RelativeProj.Situation.relativeProjChart (Stacks.AlgebraicGeometry.reesSituation I) U)) =
      (Stacks.AlgebraicGeometry.blowUpToBase I ⁻¹ᵁ U.val).carrier := by
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradedRing U.val
  let := (Stacks.AlgebraicGeometry.reesSituation I).sectionRingGradingGradedRing U.val
  have hp := Stacks.RelativeProj.Situation.relativeProjChart_isPullback (Stacks.AlgebraicGeometry.reesSituation I) U
  ext x
  constructor
  · intro hx
    obtain ⟨a, y, rfl⟩ := Set.mem_iUnion.mp hx
    have he := congrArg (fun f => f ((Proj.basicOpen
      ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
      (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val).ι y)) hp.w
    change Stacks.AlgebraicGeometry.blowUpToBase I
      (Stacks.RelativeProj.Situation.relativeProjChart (Stacks.AlgebraicGeometry.reesSituation I) U
        ((Proj.basicOpen ((Stacks.AlgebraicGeometry.reesSituation I).sectionRingGrading U.val)
          (Stacks.AlgebraicGeometry.reesDegreeOne I U a).val).ι y)) ∈ U.val
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at he
    rw [he]
    exact (Stacks.RelativeProj.Situation.projInclusionToOpen (Stacks.AlgebraicGeometry.reesSituation I) U.val U.property
        _).property
  · intro hx
    obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback hp x
      ⟨Stacks.AlgebraicGeometry.blowUpToBase I x, hx⟩ rfl
    obtain ⟨a, ha⟩ := Stacks.AlgebraicGeometry.exists_reesDegreeOne_not_mem I U y
    exact Set.mem_iUnion.mpr ⟨a, ⟨y, (Proj.mem_basicOpen _ _ _).mpr ha⟩, hy⟩

end AlgebraicGeometry

end
