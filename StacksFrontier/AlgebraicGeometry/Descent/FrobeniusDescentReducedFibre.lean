module

public import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusColimitThickeningInvariance
public import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusDescentTransfer

/-!
# From freeness on a reduced fibre to freeness after a Frobenius power

Let `p` be a prime and `f : T ⟶ B` a morphism of schemes in characteristic `p` whose target `B`
has a single point `b`, for instance the spectrum of a field or of an Artinian local ring. Then
`T_red` is the reduced fibre `(T_b)_red`, so the fibre condition of Stacks Tag 0EXH at `b` says
that some Frobenius power pullback `F^{m,*}ℰ` is free on `T_red`. When `T` is Noetherian a
further Frobenius power kills the nilradical of `T`, so that `F^{N,*}ℰ` is free on `T` itself.

## Main results

* `AlgebraicGeometry.Scheme.exists_reduction_lift_of_surjective`: the reduction of the target of
  a surjective closed immersion factors through the reduction of its source.
* `AlgebraicGeometry.Scheme.Vect.IsFreeOnReducedFibresAfterFrobenius.exists_free_reduction`:
  over a one-point base the fibre condition gives freeness on `T_red`.
* `AlgebraicGeometry.Scheme.Vect.exists_free_of_free_reduction`: on a Noetherian scheme freeness
  on the reduction becomes freeness after a Frobenius power.
* `AlgebraicGeometry.Scheme.Vect.IsFreeOnReducedFibresAfterFrobenius.exists_free`: the two
  together.

## References

* [Stacks Project, Tag 0EXH](https://stacks.math.columbia.edu/tag/0EXH)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits Stacks.Frobenius

universe u

namespace AlgebraicGeometry
open scoped _root_.AlgebraicGeometry

variable {p : ℕ} [Fact p.Prime]

/-- **The reduction of the target of a surjective closed immersion factors through the reduction
of its source.** -/
theorem Scheme.exists_reduction_lift_of_surjective {F T : AlgebraicGeometry.Scheme.{u}} (i : F ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.Surjective i] :
    ∃ r : (reduction T) ⟶ (reduction F), r ≫ (reductionι F) ≫ i = (reductionι T) := by
  have hker : i.ker ≤ (reductionι T).ker := by
    change i.ker ≤ T.nilradical.subschemeι.ker
    rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, ← AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal_top,
      ← AlgebraicGeometry.Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    intro x _
    change x ∈ (i.ker.support : Set T)
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
    exact subset_closure (i.surjective x)
  obtain ⟨r, hr, -⟩ :=
    Scheme.existsUnique_lift_nilradical_subschemeι (AlgebraicGeometry.IsClosedImmersion.lift i (reductionι T) hker)
  refine ⟨(r : (reduction T) ⟶ (reduction F)), ?_⟩
  change r ≫ F.nilradical.subschemeι ≫ i = _
  rw [← Category.assoc, hr]
  exact AlgebraicGeometry.IsClosedImmersion.lift_fac i (reductionι T) hker

namespace Scheme.Vect
open scoped _root_.AlgebraicGeometry.Scheme

/-- **Over a one-point base the fibre condition of Stacks Tag 0EXH gives freeness on the
reduction of the source.** -/
theorem IsFreeOnReducedFibresAfterFrobenius.exists_free_reduction {T B : AlgebraicGeometry.Scheme.{u}}
    {f : T ⟶ B} [Subsingleton B] (b : B) (hT : IsInCharacteristic T p) {E : (Vect T)}
    (h : IsFreeOnReducedFibresAfterFrobenius f p hT E) :
    ∃ m r : ℕ, Nonempty ((AlgebraicGeometry.Scheme.Modules.pullback (reductionι T)).obj
      ((frobeniusPullbackIter T p hT m).obj E).obj ≅ SheafOfModules.free (ULift.{u} (Fin r))) := by
  obtain ⟨m, r, ⟨e⟩⟩ := h b
  have : AlgebraicGeometry.IsClosedImmersion (B.fromSpecResidueField b) :=
    AlgebraicGeometry.isClosed_singleton_iff_isClosedImmersion.mp (by
      rw [show ({b} : Set B) = Set.univ from Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x b]
      exact isClosed_univ)
  have : AlgebraicGeometry.IsClosedImmersion (f.fiberι b) := by
    rw [AlgebraicGeometry.Scheme.Hom.fiberι]
    exact AlgebraicGeometry.IsClosedImmersion.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (B.fromSpecResidueField b)).flip inferInstance
  have : AlgebraicGeometry.Surjective (f.fiberι b) := ⟨fun x ↦ show x ∈ Set.range (f.fiberι b) by
    rw [AlgebraicGeometry.Scheme.Hom.range_fiberι]
    exact Subsingleton.elim _ _⟩
  obtain ⟨ρ, hρ⟩ := Scheme.exists_reduction_lift_of_surjective (f.fiberι b)
  exact ⟨m, r, ⟨(AlgebraicGeometry.Scheme.Modules.pullbackCongr hρ.symm).app _ ≪≫
    ((AlgebraicGeometry.Scheme.Modules.pullbackComp ρ _).app _).symm ≪≫
      (AlgebraicGeometry.Scheme.Modules.pullback ρ).mapIso e ≪≫ Scheme.Modules.pullbackFreeIso ρ _⟩⟩

/-- **On a Noetherian scheme in characteristic `p`, a vector bundle free on the reduction is free
after a Frobenius power pullback.** -/
theorem exists_free_of_free_reduction {T : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsNoetherian T]
    (hT : IsInCharacteristic T p) (E : (Vect T)) (r : ℕ)
    (e : (AlgebraicGeometry.Scheme.Modules.pullback (reductionι T)).obj E.obj ≅
      SheafOfModules.free (ULift.{u} (Fin r))) :
    ∃ N : ℕ, Nonempty (((frobeniusPullbackIter T p hT N).obj E).obj ≅
      SheafOfModules.free (ULift.{u} (Fin r))) := by
  obtain ⟨n, hn⟩ := exists_le_ker_frobPow_of_isFiniteType_of_le_nilradical p hT T.nilradical
    (fun U ↦ by
      have : IsNoetherianRing Γ(T, U) := AlgebraicGeometry.IsLocallyNoetherian.component_noetherian U
      exact IsNoetherian.noetherian _) le_rfl
  let g : T ⟶ (reduction T) := Scheme.IdealSheafData.subschemeLift _ hn
  have hg : g ≫ (reductionι T) = frobPow p hT (𝟙 T) n :=
    Scheme.IdealSheafData.subschemeLift_subschemeι _ hn
  exact ⟨n, ⟨(ObjectProperty.ι _).mapIso
      (vectPullbackPullbackIsoEndoIter g (reductionι T) p hT n hg E).symm ≪≫
    (AlgebraicGeometry.Scheme.Modules.pullback g).mapIso e ≪≫ Scheme.Modules.pullbackFreeIso g _⟩⟩

/-- Frobenius power pullbacks compose: `F^{a,*} F^{b,*} ℰ ≅ F^{a + b,*} ℰ`, up to the order of
the exponents. -/
def frobeniusPullbackIterAddIso (T : AlgebraicGeometry.Scheme.{u}) (hT : IsInCharacteristic T p) (a b : ℕ)
    (E : (Vect T)) :
    (frobeniusPullbackIter T p hT a).obj ((frobeniusPullbackIter T p hT b).obj E) ≅
      (frobeniusPullbackIter T p hT (b + a)).obj E :=
  match a with
  | 0 => Iso.refl _
  | a + 1 => (frobeniusPullback T p hT).mapIso (frobeniusPullbackIterAddIso T hT a b E)

/-- **Over a one-point base with Noetherian source the fibre condition of Stacks Tag 0EXH gives
freeness after a Frobenius power.** -/
theorem IsFreeOnReducedFibresAfterFrobenius.exists_free {T B : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsNoetherian T]
    {f : T ⟶ B} [Subsingleton B] (b : B) (hT : IsInCharacteristic T p) {E : (Vect T)}
    (h : IsFreeOnReducedFibresAfterFrobenius f p hT E) :
    ∃ N r : ℕ, Nonempty (((frobeniusPullbackIter T p hT N).obj E).obj ≅
      SheafOfModules.free (ULift.{u} (Fin r))) := by
  obtain ⟨m, r, ⟨e⟩⟩ := h.exists_free_reduction b
  obtain ⟨N, ⟨e'⟩⟩ := exists_free_of_free_reduction hT _ r e
  exact ⟨m + N, r, ⟨(ObjectProperty.ι _).mapIso
    (frobeniusPullbackIterAddIso T hT N m E).symm ≪≫ e'⟩⟩

end Scheme.Vect

end AlgebraicGeometry

end
end Stacks
