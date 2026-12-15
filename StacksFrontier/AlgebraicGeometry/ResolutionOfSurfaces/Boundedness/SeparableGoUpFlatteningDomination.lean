module

public import StacksFrontier.RingTheory.Flat.LocalizationDedekind
public import StacksFrontier.AlgebraicGeometry.Flatness.Applications.FiniteLocallyFreeStrictTransformNoetherian
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Vanishing.PuncturedSpectrumIsomorphism
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PuncturedSpectrum.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.ModificationNormalization
public import StacksFrontier.AlgebraicGeometry.BirationalDenseOpenIso.Basic
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Birational
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalProperty
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.IntegralClosureBaseChange
public import StacksFrontier.AlgebraicGeometry.Surfaces.BlowUpNormality
public import StacksFrontier.AlgebraicGeometry.Blowup.RegularSurfaceBlowupGlobal
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ToProjectiveLine
public import StacksFrontier.AlgebraicGeometry.Morphisms.DimensionFormula.FunctionField
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.ModificationGlobalSections
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.NormalBase
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.SeparableGoUpFirstCohomologyInjective
public import Mathlib.RingTheory.LocalRing.Length

/-!
# Dominating a modification by one finite over a modification of the base

Let `A ⟶ B` be a finite injective local map of two-dimensional local normal domains with `A`
Nagata. This file proves that every modification `Y ⟶ Spec B` is dominated by a normal
modification of `Spec B` which is finite and surjective over a normal modification of `Spec A`.
It also proves that `Spec B ⟶ Spec A` is finite locally free over the punctured spectrum of `A`,
and that a modification of a normal integral scheme pushes the structure sheaf forward to the
structure sheaf.

## Main results

* `AlgebraicGeometry.SeparableGoUp.isFiniteLocallyFree_morphismRestrict_puncturedSpectrum`:
  `Spec B ⟶ Spec A` is finite locally free over the punctured spectrum of `A`.
* `AlgebraicGeometry.SeparableGoUp.exists_isFinite_dominating_of_isModification`: every
  modification of `Spec B` is dominated by a normal modification finite over a normal
  modification of `Spec A`.
* `AlgebraicGeometry.SeparableGoUp.isIso_c_of_isModification_of_isNormal`: a modification of a
  normal integral scheme pushes the structure sheaf forward to the structure sheaf.

## References

* [Stacks Project, Tag 0AXL](https://stacks.math.columbia.edu/tag/0AXL)
* [Stacks Project, Tag 0B49](https://stacks.math.columbia.edu/tag/0B49)
* [Stacks Project, Tag 080E](https://stacks.math.columbia.edu/tag/080E)
* [Stacks Project, Tag 0AXF](https://stacks.math.columbia.edu/tag/0AXF)
* [Stacks Project, Tag 0AY8](https://stacks.math.columbia.edu/tag/0AY8)
-/

namespace Stacks
@[expose] public noncomputable section

open _root_.CategoryTheory Limits _root_.IsLocalRing _root_.TopologicalSpace

universe u

namespace AlgebraicGeometry.SeparableGoUp
open scoped _root_.AlgebraicGeometry

variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]

/-- The inverse image of the punctured spectrum along a local homomorphism lies in the punctured
spectrum. -/
theorem preimage_puncturedSpectrum_le (φ : A →+* B) [IsLocalHom φ] :
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ Stacks.puncturedSpectrum A ≤
      Stacks.puncturedSpectrum B := by
  intro q hq hqB
  apply hq
  change PrimeSpectrum.comap φ q = closedPoint A
  rw [show q = closedPoint B from hqB]
  exact IsLocalRing.comap_closedPoint φ

omit [IsLocalRing B] in
/-- **A finite injective local map of a two-dimensional Noetherian normal local domain is finite
locally free over the punctured spectrum.** -/
theorem isFiniteLocallyFree_morphismRestrict_puncturedSpectrum [IsNoetherianRing A]
    [IsNormalDomain A] [IsDomain B] (hdim : ringKrullDim A = 2) (φ : A →+* B) [IsLocalHom φ]
    (hφ : Function.Injective φ) (hfin : φ.Finite) :
    Stacks.Morphisms.IsFiniteLocallyFree
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ) ∣_ Stacks.puncturedSpectrum A) := by
  have : AlgebraicGeometry.IsFinite (AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ)) := (AlgebraicGeometry.IsFinite.SpecMap_iff _).mpr hfin
  have : IsNoetherianRing (CommRingCat.of A) := ‹IsNoetherianRing A›
  have : AlgebraicGeometry.LocallyOfFinitePresentation (AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ)) := inferInstance
  refine (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    _).mpr ⟨inferInstance, ?_, inferInstance⟩
  rw [AlgebraicGeometry.Flat.iff_flat_stalkMap]
  intro x
  refine (RingHom.Flat.respectsIso.arrow_mk_iso_iff
    ((AlgebraicGeometry.morphismRestrictStalkMap _ _ x).trans
      (AlgebraicGeometry.Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom φ) x.val))).mpr ?_
  have : x.val.asIdeal.IsPrime := x.val.isPrime
  have hx : x.val.asIdeal.comap φ ≠ maximalIdeal A := fun h =>
    x.property (PrimeSpectrum.ext h)
  have := Stacks.Flat.isDedekindDomain_localization_atPrime _
    (Stacks.Flat.height_le_one_of_ne_maximalIdeal hdim _ hx)
  exact Stacks.Flat.flat_localRingHom_of_isDedekindDomain φ hφ x.val.asIdeal

/-- A point of the source of a birational morphism of integral schemes mapping to the generic
point of the target is the generic point. -/
private theorem eq_genericPoint_of_isBirational {X Y : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) (hf : IsBirational f) {z : X} (hz : f z = genericPoint Y) :
    z = genericPoint X := by
  have : Finite (irreducibleComponents X) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  have : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]; infer_instance
  have hz' : z ∈ f ⁻¹' genericPoints Y := by
    rw [genericPoints_eq_singleton]; exact hz
  rwa [preimage_genericPoints_eq_genericPoints_of_isBirational f hf, genericPoints_eq_singleton]
    at hz'

/-- Let `A ⟶ B` be a finite injective local map of two-dimensional local domains with `A`
Noetherian, normal and Nagata and `B` normal. Every modification `Y ⟶ Spec B` is dominated by a
normal modification `Y' ⟶ Spec B` which is finite and surjective over a normal modification
`X' ⟶ Spec A`, compatibly with `Spec B ⟶ Spec A`. -/
theorem exists_isFinite_dominating_of_isModification {A B : Type u} [CommRing A] [IsLocalRing A]
    [IsNormalDomain A] [IsNagataRing A] [CommRing B] [IsLocalRing B] [IsNormalDomain B]
    [Algebra A B] [Module.Finite A B] [IsLocalHom (algebraMap A B)]
    (hdimA : ringKrullDim A = 2) (hdimB : ringKrullDim B = 2)
    (hinj : Function.Injective (algebraMap A B)) {Y : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsIntegral Y]
    (g : Y ⟶ AlgebraicGeometry.Spec (.of B)) (hg : IsModification g) :
    ∃ (Y' X' : AlgebraicGeometry.Scheme.{u}) (g' : Y' ⟶ AlgebraicGeometry.Spec (.of B)) (f' : X' ⟶ AlgebraicGeometry.Spec (.of A)) (π : Y' ⟶ X')
      (q : Y' ⟶ Y), IsNormal Y' ∧ IsNormal X' ∧ IsModification g' ∧ IsModification f' ∧
        IsModification q ∧ AlgebraicGeometry.IsFinite π ∧ AlgebraicGeometry.Surjective π ∧
          π ≫ f' = g' ≫ AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap A B)) ∧ q ≫ g = g' := by
  classical
  have : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  have : IsNoetherianRing (CommRingCat.of A) := inferInstanceAs (IsNoetherianRing A)
  have : IsNoetherianRing (CommRingCat.of B) := inferInstanceAs (IsNoetherianRing B)
  have : IsDomain (CommRingCat.of A) := inferInstanceAs (IsDomain A)
  have : IsDomain (CommRingCat.of B) := inferInstanceAs (IsDomain B)
  set φ := algebraMap A B
  set sB : AlgebraicGeometry.Spec (.of B) ⟶ AlgebraicGeometry.Spec (.of A) := AlgebraicGeometry.Spec.map (CommRingCat.ofHom φ)
  set h : Y ⟶ AlgebraicGeometry.Spec (.of A) := g ≫ sB with hh
  have : AlgebraicGeometry.IsProper g := hg.isProper
  have hfin : φ.Finite := RingHom.finite_algebraMap.mpr inferInstance
  have : AlgebraicGeometry.IsFinite sB := (AlgebraicGeometry.IsFinite.SpecMap_iff _).mpr hfin
  have : AlgebraicGeometry.IsProper h := inferInstance
  have : AlgebraicGeometry.IsLocallyNoetherian Y := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian g
  have hsBdom : AlgebraicGeometry.IsDominant sB := isDominant_Spec_map_of_injective (CommRingCat.ofHom φ) hinj
  have hhgen : h (genericPoint Y) = genericPoint (AlgebraicGeometry.Spec (.of A)) := by
    rw [hh, AlgebraicGeometry.Scheme.Hom.comp_apply, IsBirational.genericPoint_eq g hg.isBirational]
    exact genericPoint_eq_of_isDominant sB
  have hgU : IsIso (g ∣_ Stacks.puncturedSpectrum B) := by
    have := finite_irreducibleComponents_fiber_closedPoint B g
    exact VanishingSituation.isIso_morphismRestrict_puncturedSpectrumOpen
      { A := B, dimension_two := hdimB, X := Y, f := g, modification := hg,
        numberOfComponents := Nat.card {Z : Set (g.fiber (IsLocalRing.closedPoint B)) //
          Z ∈ irreducibleComponents (g.fiber (IsLocalRing.closedPoint B))}
        components := (Finite.equivFin _).symm }
  have : IsIso (g ∣_ (sB ⁻¹ᵁ Stacks.puncturedSpectrum A)) :=
    isIso_morphismRestrict_of_le g (preimage_puncturedSpectrum_le φ) hgU
  have hsBU : Stacks.Morphisms.IsFiniteLocallyFree (sB ∣_ Stacks.puncturedSpectrum A) :=
    isFiniteLocallyFree_morphismRestrict_puncturedSpectrum hdimA φ hinj hfin
  obtain ⟨hsBUfin, hsBUflat, hsBUlfp⟩ :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mp
      hsBU
  have : AlgebraicGeometry.IsFinite (g ∣_ (sB ⁻¹ᵁ Stacks.puncturedSpectrum A)) := inferInstance
  have : AlgebraicGeometry.Flat (g ∣_ (sB ⁻¹ᵁ Stacks.puncturedSpectrum A)) := inferInstance
  have : AlgebraicGeometry.LocallyOfFinitePresentation (g ∣_ (sB ⁻¹ᵁ Stacks.puncturedSpectrum A)) :=
    inferInstance
  have hflf : Stacks.Morphisms.IsFiniteLocallyFree
      (pullback.snd h (Stacks.puncturedSpectrum A).ι) := by
    rw [Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation,
      ← AlgebraicGeometry.pullbackRestrictIsoRestrict_hom_morphismRestrict h, hh, AlgebraicGeometry.morphismRestrict_comp]
    set e := (AlgebraicGeometry.pullbackRestrictIsoRestrict (g ≫ sB) (Stacks.puncturedSpectrum A)).hom
    set k := g ∣_ sB ⁻¹ᵁ Stacks.puncturedSpectrum A ≫ sB ∣_ Stacks.puncturedSpectrum A
    have h₁ : AlgebraicGeometry.IsFinite k := inferInstance
    have h₂ : AlgebraicGeometry.Flat k := inferInstance
    have h₃ : AlgebraicGeometry.LocallyOfFinitePresentation k := inferInstance
    exact ⟨MorphismProperty.comp_mem (W := @AlgebraicGeometry.IsFinite) e k inferInstance h₁,
      MorphismProperty.comp_mem (W := @AlgebraicGeometry.Flat) e k inferInstance h₂,
      MorphismProperty.comp_mem (W := @AlgebraicGeometry.LocallyOfFinitePresentation) e k inferInstance h₃⟩
  have : NoetherianSpace (AlgebraicGeometry.Spec (.of A)) := inferInstanceAs (NoetherianSpace (PrimeSpectrum A))
  have hU : IsCompact (Stacks.puncturedSpectrum A : Set (AlgebraicGeometry.Spec (.of A))) :=
    NoetherianSpace.isCompact _
  obtain ⟨I, hadm, hIflf⟩ :=
    exists_isAdmissibleBlowup_isFiniteLocallyFree_strictTransform_of_isLocallyNoetherian h
      (Stacks.puncturedSpectrum A) hU
  have hUne : genericPoint (AlgebraicGeometry.Spec (.of A)) ∈ Stacks.puncturedSpectrum A := by
    intro hgen
    have hbot : (⊥ : Ideal A) = IsLocalRing.maximalIdeal A := by
      have := congrArg PrimeSpectrum.asIdeal hgen
      rwa [AlgebraicGeometry.genericPoint_eq_bot_of_affine] at this
    have := ringKrullDim_eq_zero_of_isField
      ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr hbot.symm)
    rw [hdimA] at this
    exact absurd this (by decide)
  obtain ⟨J, -, hJdisj, e, -⟩ := (Stacks.Blowup.isAdmissibleBlowup_iff _ _).mp hadm
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    have : genericPoint (AlgebraicGeometry.Spec (.of A)) ∈ ((⊥ : (AlgebraicGeometry.Spec (.of A)).IdealSheafData).support :
        Set (AlgebraicGeometry.Spec (.of A))) := by
      rw [AlgebraicGeometry.Scheme.IdealSheafData.support_bot]; trivial
    exact Set.disjoint_left.mp hJdisj hUne this
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    have := isIntegral_blowUp J hJ0
    have := isEmpty_blowUp_bot (AlgebraicGeometry.Spec (.of A))
    exact IsEmpty.false (e.inv (Nonempty.some inferInstance))
  have : AlgebraicGeometry.IsIntegral (blowUp I) := isIntegral_blowUp I hI0
  have hmodX : IsModification (blowUpToBase I) :=
    ⟨isBirational_blowUpToBase I hI0, inferInstance, inferInstance⟩
  have hIY0 : I.comap h ≠ ⊥ := by
    intro hbot
    have hmem : genericPoint Y ∈ ((I.comap h).support : Set Y) := by
      rw [hbot, AlgebraicGeometry.Scheme.IdealSheafData.support_bot]; trivial
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hmem
    exact genericPoint_notMem_supportSet I hI0 (hhgen ▸ hmem)
  set bY := blowUpToBase (I.comap h)
  have : AlgebraicGeometry.IsIntegral (blowUp (I.comap h)) := isIntegral_blowUp (I.comap h) hIY0
  have hmodbY : IsModification bY :=
    ⟨isBirational_blowUpToBase (I.comap h) hIY0, inferInstance, inferInstance⟩
  set π₁ : blowUp (I.comap h) ⟶ blowUp I :=
    inv (pullback.snd (𝟙 Y) bY) ≫ strictTransformBlowUpι h I ≫
      pullback.snd h (blowUpToBase I) with hπ₁
  have hπ₁fin : AlgebraicGeometry.IsFinite π₁ := by
    have : AlgebraicGeometry.IsFinite (strictTransformToBlowUp h I) :=
      ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
        _).mp hIflf).1
    rw [hπ₁, strictTransformBlowUpι_comp_snd]
    infer_instance
  have hπ₁comm : π₁ ≫ blowUpToBase I = bY ≫ h := by
    have hfst : inv (pullback.snd (𝟙 Y) bY) ≫ pullback.fst (𝟙 Y) bY = bY := by
      rw [IsIso.inv_comp_eq, ← pullback.condition, Category.comp_id]
    rw [hπ₁, Category.assoc, Category.assoc, ← pullback.condition,
      ← Category.assoc (strictTransformBlowUpι h I), strictTransformBlowUpι_fst,
      ← Category.assoc, hfst]
  have hX₁N : IsNagataScheme (blowUp I) := isNagataScheme_of_isNagataRing (blowUpToBase I) ‹_›
  have hX₁ := Stacks.AlgebraicGeometry.Normalization.finite_irreducibleComponents_of_isNagataScheme
    _ hX₁N
  have hY₁N : IsNagataScheme (blowUp (I.comap h)) :=
    isNagataScheme_of_isNagataRing (bY ≫ h) ‹_›
  have hY₁ := Stacks.AlgebraicGeometry.Normalization.finite_irreducibleComponents_of_isNagataScheme
    _ hY₁N
  set νX := (AlgebraicGeometry.Scheme.normalization (blowUp I) hX₁)
  set νY := (AlgebraicGeometry.Scheme.normalization (blowUp (I.comap h)) hY₁)
  have : AlgebraicGeometry.IsFinite νX := Scheme.isFinite_normalization hX₁N hX₁
  have : IsNormal ((AlgebraicGeometry.Scheme.normalizationScheme (blowUp (I.comap h)) hY₁)) :=
    Scheme.isNormal_normalizationScheme _ hY₁
  have hf' : IsModification (νX ≫ blowUpToBase I) :=
    isModification_normalization_comp_of_isNagataScheme _ hmodX hX₁N hX₁
  have hq : IsModification (νY ≫ bY) :=
    isModification_normalization_comp_of_isNagataScheme _ hmodbY hY₁N hY₁
  have : AlgebraicGeometry.IsProper (νY ≫ bY) := hq.isProper
  have hg' : IsModification ((νY ≫ bY) ≫ g) :=
    ⟨IsBirational.comp hq.isBirational hg.isBirational, inferInstance, inferInstance⟩
  have : AlgebraicGeometry.IsFinite νY := Scheme.isFinite_normalization hY₁N hY₁
  have hgenY' : (νY ≫ π₁) (genericPoint _) = genericPoint (blowUp I) := by
    refine eq_genericPoint_of_isBirational (blowUpToBase I) hmodX.isBirational ?_
    have hk : (νY ≫ π₁) ≫ blowUpToBase I = (νY ≫ bY) ≫ h := by
      rw [Category.assoc, hπ₁comm, Category.assoc]
    have e1 : ∀ x, blowUpToBase I ((νY ≫ π₁) x) = h ((νY ≫ bY) x) := fun x => by
      rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, ← AlgebraicGeometry.Scheme.Hom.comp_apply, hk]
    rw [e1, IsBirational.genericPoint_eq _ hq.isBirational]
    exact hhgen
  obtain ⟨π, hπ, -⟩ := Scheme.existsUnique_lift_normalization hX₁ (νY ≫ π₁) fun η => by
    obtain ⟨η, hη⟩ := η
    have hη' : η = genericPoint _ := by simpa [genericPoints_eq_singleton] using hη
    change (νY ≫ π₁) η ∈ _
    rw [hη', hgenY', genericPoints_eq_singleton]
    rfl
  have hπfin : AlgebraicGeometry.IsFinite π := by
    have : AlgebraicGeometry.IsFinite (π ≫ νX) := by rw [hπ]; infer_instance
    exact AlgebraicGeometry.IsFinite.of_comp π νX
  have hπdom : AlgebraicGeometry.IsDominant π := by
    refine ((tfae_isDominant_of_isIntegral π).out 1 2).mpr ?_
    refine eq_genericPoint_of_isBirational νX ((AlgebraicGeometry.Scheme.isBirational_normalization (blowUp I) hX₁)) ?_
    rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, hπ, hgenY']
  refine ⟨_, _, (νY ≫ bY) ≫ g, νX ≫ blowUpToBase I, π, νY ≫ bY, inferInstance,
    Scheme.isNormal_normalizationScheme _ hX₁, hg', hf', hq, hπfin,
    AlgebraicGeometry.surjective_of_isDominant_of_isClosed_range π π.isClosedMap.isClosed_range, ?_, rfl⟩
  rw [← Category.assoc, hπ, Category.assoc, hπ₁comm]
  simp only [Category.assoc]
  rfl

/-- **The structure sheaf pushes forward to the structure sheaf along a modification of a normal
integral scheme**: for a modification `q : Y' ⟶ Y` with `Y` normal and integral, the map
`𝒪_Y ⟶ q_* 𝒪_{Y'}` is an isomorphism. -/
theorem isIso_c_of_isModification_of_isNormal {Y Y' : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsIntegral Y] [IsNormal Y]
    (q : Y' ⟶ Y) (hq : IsModification q) : IsIso q.c := by
  have : AlgebraicGeometry.IsProper q := hq.isProper
  have : AlgebraicGeometry.IsIntegral Y' := hq.source_isIntegral
  have hfib : IsIso (q.fiberToSpecResidueField (genericPoint Y)) :=
    isIso_fiberToSpecResidueField_genericPoint_of_isBirational q hq.isBirational
  have : IsIso (q.fiberToSpecResidueField (genericPoint Y)).appTop := by
    have : IsIso (q.fiberToSpecResidueField (genericPoint Y)).c :=
      AlgebraicGeometry.PresheafedSpace.c_isIso_of_iso (q.fiberToSpecResidueField (genericPoint Y)).toPshHom
    exact NatIso.isIso_app_of_isIso _ (Opposite.op ⊤)
  refine Stacks.SteinFactorization.isIso_c_of_isNormal q (fun x hx => ?_) inferInstance
  have hmem := hq.isBirational.bijOn.mapsTo hx
  rwa [genericPoints_eq_singleton, Set.mem_singleton_iff] at hmem

end AlgebraicGeometry.SeparableGoUp

end
end Stacks
