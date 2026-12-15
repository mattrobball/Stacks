module

public import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierDenseAffineOpen
public import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierDivisorSumEffective
public import StacksFrontier.AlgebraicGeometry.Spaces.RegularSectionEffectiveCartier
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentHomColimitBijective
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentStructureSheaf
public import StacksFrontier.AlgebraicGeometry.Spaces.FittingGeneratorOpenSubspace
public import StacksFrontier.AlgebraicGeometry.Spaces.IdealPowerAffineChartSections
public import StacksFrontier.AlgebraicGeometry.Spaces.InvertibleCoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.InvertibleDenseAffineTrivialization

/-!
# An invertible module on a regular Noetherian space is a difference of divisors

Let `S` be a scheme and let `X` be a regular Noetherian separated algebraic space over `S`.
Every invertible `𝒪_X`-module `L` is then isomorphic to `𝒪_X(D - D')` for a pair of effective
Cartier divisors `D, D' ⊆ X`.  This is Stacks 0DMM.

## Main definitions

* `AlgebraicGeometry.Space.succMultipleClosedSubspaces` is the multiple `(n + 1) D` of a closed
  subspace, the `(n + 1)`-fold sum of `D` with itself in the sense of Stacks 083U.
* `Stacks.SheafOfModules.Invertible.tensorInverseCancel` cancels an invertible tensor factor
  against its inverse: `(Q ⊗ P) ⊗ P^{⊗ -1} ≅ Q`.

## Main results

* `AlgebraicGeometry.Space.isEffectiveCartierDivisor_succMultipleClosedSubspaces`: a positive
  multiple of an effective Cartier divisor is an effective Cartier divisor.
* `AlgebraicGeometry.Space.definingIdealSheaf_succMultipleClosedSubspaces`: the ideal sheaf of
  `(k + 1) D` is `𝓘_D^{k + 1}`.
* `Stacks.SheafOfModules.Invertible.exists_mono_unit_tensorSheaf`: a monomorphism out of a
  module paired with an invertible module `P` is, after twisting by `P`, a regular global
  section.
* `AlgebraicGeometry.Space.exists_isEffectiveCartierDivisor_iso_differenceDivisorSheaf_of_mono`:
  a monomorphism from the ideal sheaf of an effective Cartier divisor `E` into an invertible
  module `L` exhibits `L` as `𝒪_X(D - E)` for an effective Cartier divisor `D`.
* `AlgebraicGeometry.Space.exists_mono_idealPowModule_of_iso`: on a Noetherian algebraic space a
  trivialization `𝒪_U ≅ L|_U` of a coherent module over the complement `U` of a quasi-coherent
  sheaf of ideals `ℐ` extends to a monomorphism `ℐ^{N + 1} ⟶ L`.
* `AlgebraicGeometry.Space.exists_isEffectiveCartierDivisor_iso_differenceDivisorSheaf`:
  **Stacks 0DMM**.

## The argument

The argument is the source's.  A regular Noetherian separated algebraic space `X` has a dense
affine open subspace `U` on which `L` is trivial
(`AlgebraicGeometry.Space.exists_denseAffineOpenChart_bijective_smul`), and the complement of
`U` carries an effective Cartier divisor `D₀` by Stacks 0DML.  The trivialization `𝒪_U ≅ L|_U`
extends, for some `n > 0`, to a morphism `𝒪_X(-n D₀) = 𝓘_{D₀}^n ⟶ L` by Stacks 07UM; and so does
its inverse, to `𝓘_{D₀}^m L ⟶ 𝒪_X`.  Composing the two and comparing with the inclusion
`𝓘_{D₀}^{n + m} ⊆ 𝒪_X` by the injectivity half of Stacks 07UM shows that the extension is a
monomorphism on a deeper power of `𝓘_{D₀}`.  That power is the ideal sheaf of a positive
multiple `n D₀`, an effective Cartier divisor by Stacks 083V.

The monomorphism is then twisted by `𝒪_X(n D₀)` into a global section of `L ⊗ 𝒪_X(n D₀)`, which
is a regular section; Stacks 0847, part (2) produces an effective Cartier divisor `D` with
`𝒪_X(D) ≅ L ⊗ 𝒪_X(n D₀)`, and cancelling `𝒪_X(n D₀)` gives `L ≅ 𝒪_X(D - n D₀)`.  The twist is
the composite

`𝒪_X ≅ 𝒪_X(n D₀) ⊗ 𝓘_{n D₀} ≅ 𝓘_{n D₀} ⊗ 𝒪_X(n D₀) ⟶ L ⊗ 𝒪_X(n D₀)`,

whose first isomorphism is the evaluation pairing of Stacks 0841 for the divisor `n D₀`, whose
second is the braiding, and whose last arrow is the monomorphism tensored with the invertible
module `𝒪_X(n D₀)`, hence again a monomorphism.

## References

* [Stacks Project, Tag 0DMM](https://stacks.math.columbia.edu/tag/0DMM)
* [Stacks Project, Tag 0DML](https://stacks.math.columbia.edu/tag/0DML)
* [Stacks Project, Tag 07UM](https://stacks.math.columbia.edu/tag/07UM)
* [Stacks Project, Tag 0847](https://stacks.math.columbia.edu/tag/0847)
* [Stacks Project, Tag 0841](https://stacks.math.columbia.edu/tag/0841)
* [Stacks Project, Tag 083U](https://stacks.math.columbia.edu/tag/083U)
* [Stacks Project, Tag 083V](https://stacks.math.columbia.edu/tag/083V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.SheafOfModules.Invertible
open Stacks.SheafOfModules.TensorSheafification

universe w v u

/-! ### Twisting a monomorphism by an invertible module -/

namespace Stacks.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

noncomputable section

/-- **A monomorphism out of a tensor inverse is a regular global section of the twist.**  Let
`P` be an invertible module, let `I` be a module paired with it by an isomorphism
`P ⊗ I ≅ 𝒪`, and let `φ : I ⟶ M` be a monomorphism.  Tensoring `φ` by `P` is again a
monomorphism, because tensoring by an invertible module is an equivalence, so the composite

`𝒪 ≅ P ⊗ I ≅ I ⊗ P ⟶ M ⊗ P`

is a monomorphism `𝒪 ⟶ M ⊗ P`, that is, a regular global section of `M ⊗ P`. -/
theorem exists_mono_unit_tensorSheaf
    (P I M : SheafOfModules.{w} (Stacks.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [AlgebraicGeometry.SheafOfModules.IsInvertible O hO P]
    (ev : (((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
          (P)).obj (I)) ≅
      SheafOfModules.unit (Stacks.SheafOfModules.TensorSheafification.structureSheaf O hO))
    (φ : I ⟶ M) (hφ : Mono φ) :
    ∃ g : SheafOfModules.unit
        (Stacks.SheafOfModules.TensorSheafification.structureSheaf O hO) ⟶
      (((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
          (M)).obj (P)), Mono g := by
  have h1 : Mono (((Stacks.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O
      (forget₂ CommRingCat RingCat) hO⟩).flip.obj P).map φ) :=
    mono_tensorRightFunctor_map O hO P φ hφ
  have hev : Mono ev.inv := @IsIso.mono_of_iso _ _ _ _ ev.inv (Iso.isIso_inv ev)
  have hb : Mono (tensorProductBraiding O hO P I).hom := inferInstance
  exact ⟨ev.inv ≫ (tensorProductBraiding O hO P I).hom ≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj P).map φ,
    mono_comp' hev (mono_comp' hb h1)⟩

/-- **Cancelling an invertible tensor factor against its inverse**: `(Q ⊗ P) ⊗ P^{⊗ -1} ≅ Q`,
by associativity, the braiding, the evaluation pairing `P^{⊗ -1} ⊗ P ≅ 𝒪` and the right unit
constraint. -/
def tensorInverseCancel
    (P Q : SheafOfModules.{w} (Stacks.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [AlgebraicGeometry.SheafOfModules.IsInvertible O hO P] :
    (((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        (((((Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
            (Q)).obj (P))))).obj ((inverseSheaf O hO P))) ≅ Q :=
  tensorProductAssociator O hO Q P (inverseSheaf O hO P) ≪≫
    tensorProductIso O hO (Iso.refl Q) (tensorProductBraiding O hO P (inverseSheaf O hO P)) ≪≫
    tensorProductIso O hO (Iso.refl Q) (inverseSheafEvaluation O hO P) ≪≫
    tensorProductRightUnitor O hO Q

end

end Stacks.SheafOfModules.Invertible

namespace AlgebraicGeometry.Space

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (hZ : B.Contains (⊤_ Scheme.{u}))

/-! ### Positive multiples of a closed subspace -/

/-- **The multiple `(n + 1) D` of a closed subspace of an algebraic space**, formed by
iterating the sum of closed subspaces of Stacks 083U.  The offset by one is there because that
sum has no neutral element in the development: `succMultipleClosedSubspaces B S hS X D n` is
`(n + 1) D`, so that the multiples it produces are exactly the positive ones. -/
noncomputable def _root_.Stacks.AlgebraicGeometry.Space.succMultipleClosedSubspaces (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (D : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj) : ℕ → Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj
  | 0 => D
  | n + 1 => Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X (Stacks.AlgebraicGeometry.Space.succMultipleClosedSubspaces X D n) D

/-- **A positive multiple of an effective Cartier divisor is an effective Cartier divisor.**
Induction on the multiple, the inductive step being Stacks 083V. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isEffectiveCartierDivisor_succMultipleClosedSubspaces (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (D : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj) (hD : Stacks.AlgebraicGeometry.Space.IsEffectiveCartierDivisor B S hS X D) (n : ℕ) :
    Stacks.AlgebraicGeometry.Space.IsEffectiveCartierDivisor B S hS X (Stacks.AlgebraicGeometry.Space.succMultipleClosedSubspaces B S hS X D n) := by
  induction n with
  | zero => exact hD
  | succ n ih => exact Stacks.AlgebraicGeometry.Space.isEffectiveCartierDivisor_sumClosedSubspaces B S hS X _ D ih hD

/-! ### Twisting a monomorphism out of an ideal sheaf into a divisor difference -/

/-- **A monomorphism from the ideal sheaf of an effective Cartier divisor into an invertible
module exhibits that module as a difference of two effective Cartier divisors.**  Tensoring the
monomorphism `𝓘_E ⟶ L` by the invertible module `𝒪_X(E)` and composing with the evaluation
pairing `𝒪_X(E) ⊗ 𝓘_E ≅ 𝒪_X` of Stacks 0841 gives a monomorphism `𝒪_X ⟶ L ⊗ 𝒪_X(E)`, that is,
a regular global section of the invertible module `L ⊗ 𝒪_X(E)`.  Stacks 0847, part (2) turns
that section into an effective Cartier divisor `D` with `𝒪_X(D) ≅ L ⊗ 𝒪_X(E)`, and cancelling
`𝒪_X(E)` against `𝒪_X(-E)` gives `L ≅ 𝒪_X(D - E)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_isEffectiveCartierDivisor_iso_differenceDivisorSheaf_of_mono
    (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (L : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
    (hL : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
      (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property L)
    (E : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj) (hE : Stacks.AlgebraicGeometry.Space.IsEffectiveCartierDivisor B S hS X E)
    (φ : Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X E ⟶ L) (hφ : Mono φ) :
    ∃ (D : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj) (hD : Stacks.AlgebraicGeometry.Space.IsEffectiveCartierDivisor B S hS X D),
      Nonempty (L ≅ Stacks.AlgebraicGeometry.Space.differenceDivisorSheaf B S hS X D E hD hE) := by
  have hAinv : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
      (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X E hE) :=
    Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf_isInvertible B S hS X E hE
  obtain ⟨g, hg⟩ := exists_mono_unit_tensorSheaf (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
    (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X E hE)
    (Stacks.AlgebraicGeometry.Space.idealSheafOfModules B S hS X E) L (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheafEvaluation B S hS X E hE) φ hφ
  have hMinv : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
      (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
      ((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
          ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
          ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj (L)).obj
            ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X E hE)))) := by
    have hLB : Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
        (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property L :=
      Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry.{u, u + 1, u} _ _ _ hL
    have hAB : Stacks.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
        (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X E hE) :=
      Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry.{u, u + 1, u} _ _ _ hAinv
    exact Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry.{u, u + 1, u} _ _ _
      (Stacks.SheafOfModules.isInvertible_tensorSheaf.{u, u + 1, u} (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
        (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property _ _)
  have hs : Stacks.AlgebraicGeometry.IsRegularSection (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
      (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
      (((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
          ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
          ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj (L)).obj
            ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X E hE)))).unitHomEquiv g) := by
    let twist := ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ⟨Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X, Presheaf.isSheaf_of_isSheaf_comp _
        (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (forget₂ CommRingCat RingCat)
        (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property⟩).obj L).obj
          (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X E hE)
    change Mono (twist.unitHomEquiv.symm (twist.unitHomEquiv g))
    exact (congrArg (fun morphism => Mono morphism)
      (twist.unitHomEquiv.symm_apply_apply g)).mpr hg
  obtain ⟨D, hD, ⟨e⟩⟩ :=
    Stacks.AlgebraicGeometry.Space.exists_isEffectiveCartierDivisor_associatedInvertibleSheaf_iso B S hS X _ hMinv _ hs
  refine ⟨D, hD, ⟨?_⟩⟩
  have hcancel : (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
        ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
        ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj
      (((((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ⟨(Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X), Presheaf.isSheaf_of_isSheaf_comp _
          ((Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)) (forget₂ CommRingCat RingCat)
          ((Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property)⟩).obj (L)).obj
            ((Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X E hE)))))).obj
      ((Stacks.AlgebraicGeometry.Space.negativeDivisorSheaf B S hS X E hE))) ≅ L :=
    tensorInverseCancel (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property
      (Stacks.AlgebraicGeometry.Space.associatedInvertibleSheaf B S hS X E hE) L
  exact (tensorProductIso (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X) (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property e
    (Iso.refl (Stacks.AlgebraicGeometry.Space.negativeDivisorSheaf B S hS X E hE)) ≪≫ hcancel).symm

/-! ### The ideal sheaf of a positive multiple -/

/-- **The defining ideal sheaf of `(k + 1) D` is `𝓘_D^{k + 1}`**, the `(k + 1)`-st power of the
ideal sheaf of `D` acting on `𝒪_X`, for `𝓘_D` quasi-coherent.  On an affine chart lying over the
chart on which sums are formed the ideal of a sum is the product of the ideals (Stacks 083U), and
on an affine chart the sections of `𝓘_D^{k + 1} 𝒪_X` are `𝓘_D(V)^{k + 1}`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.definingIdealSheaf_succMultipleClosedSubspaces (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (D : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj)
    (hD : (Stacks.SheafOfModules.IsQuasicoherentOnSite (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X D).toSheafOfModules)) (k : ℕ) :
    Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X (Stacks.AlgebraicGeometry.Space.succMultipleClosedSubspaces B S hS X D k) =
      Stacks.AlgebraicGeometry.Space.idealPowSubmodule (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X D) (k + 1)
        (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)) := by
  have hO : (Stacks.SheafOfModules.IsQuasicoherentOnSite (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))) :=
    Stacks.Root.SheafOfModules.isQuasicoherentOnSite_unit _
  have hpow : ∀ (n : ℕ) (A : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj),
      IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj A) →
      (Stacks.AlgebraicGeometry.Space.idealPowSubmodule (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X D) n
        (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))).obj (op A) =
        Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS X D (op A) ^ n := by
    intro n A hA
    refine (Stacks.AlgebraicGeometry.Space.chartSubmodule_idealPowSubmodule_eq_of_isQuasicoherentOnSite B S hS X.obj X.property
      (Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X D) n _ hO hD A hA).trans ?_
    exact Ideal.mul_top _
  induction k with
  | zero =>
    refine Stacks.AlgebraicGeometry.Space.structureSubmodule_ext_of_forall_isAffine B S hS X _ _ fun A hA => ?_
    exact ((hpow 1 A hA).trans (Submodule.pow_one _)).symm
  | succ k ih =>
    refine Stacks.AlgebraicGeometry.Space.structureSubmodule_ext_of_forall_isAffine_hom B S hS X
      ⟨CostructuredArrow.mk (Stacks.AlgebraicGeometry.Space.atlasHom B S hS X), Stacks.AlgebraicGeometry.Space.atlasHom_etale B S hS X⟩
      ((Stacks.AlgebraicGeometry.Space.presheafSurjective_iff_isSurjective_yoneda B S hS X.obj X.property _ _).1
        (Stacks.AlgebraicGeometry.Space.atlasHom_surjective B S hS X)) _ _ fun A hA m => ?_
    have : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj A.obj.left) := hA
    change Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS X (Stacks.AlgebraicGeometry.Space.sumClosedSubspaces B S hS X
      (Stacks.AlgebraicGeometry.Space.succMultipleClosedSubspaces B S hS X D k) D) (op A) = _
    refine (Stacks.AlgebraicGeometry.Space.definingIdealAt_sumClosedSubspaces_of_isAffine B S hS X _ D A m).trans ?_
    refine Eq.trans ?_ (hpow (k + 1 + 1) A hA).symm
    have h1 : Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS X (Stacks.AlgebraicGeometry.Space.succMultipleClosedSubspaces B S hS X D k) (op A) =
        Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS X D (op A) ^ (k + 1) :=
      (congrArg (fun N : (SheafOfModules.unit (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X)).Submodule =>
        N.obj (op A)) ih).trans (hpow (k + 1) A hA)
    rw [h1]
    exact (Submodule.pow_succ (M := Stacks.AlgebraicGeometry.Space.definingIdealAt B S hS X D (op A))).symm

/-! ### Extending a trivialization off a divisor to a monomorphism -/

/-- **A trivialization of a coherent module over `U = X ∖ V(ℐ)` extends to a monomorphism
`ℐ^{N + 1} ⟶ L`.**  Let `X` be Noetherian, `ℐ` quasi-coherent and `θ : 𝒪_U ≅ L|_U`.  By Stacks
07UM `θ` extends to `φ : ℐⁿ ⟶ L` and `θ⁻¹` to `χ : ℐᵐ L ⟶ 𝒪_X`.  The morphism `φ` carries
`ℐ^{n + m}` into `ℐᵐ L`, and the composite `ℐ^{n + m} ⟶ ℐᵐ L ⟶ 𝒪_X` restricts on `U` to
`θ⁻¹ ∘ θ`, which is also the restriction of the inclusion `ℐ^{n + m} ⊆ 𝒪_X`; by injectivity in
Stacks 07UM the two agree on a deeper `ℐ^{n + m + k}`.  There the composite is a monomorphism,
hence so is `φ`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_mono_idealPowModule_of_iso (hZ : B.Contains (⊤_ Scheme.{u}))
    (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (hN : Stacks.AlgebraicGeometry.Space.IsNoetherian B S hS hZ X.obj)
    (I : Stacks.AlgebraicGeometry.Space.IdealSheaves B S hS X.obj X.property) (hI : (Stacks.SheafOfModules.IsQuasicoherentOnSite I.toSheafOfModules))
    (L : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (hL : Stacks.AlgebraicGeometry.Space.IsCoherent B S hS X.obj X.property L)
    (θ : (Stacks.AlgebraicGeometry.Space.restrictToIdealComplement B S hS X I).obj
        (SheafOfModules.unit
          ((Stacks.SheafOfModules.Tensor.ringSheaf
              (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O))) ≅
      (Stacks.AlgebraicGeometry.Space.restrictToIdealComplement B S hS X I).obj L) :
    ∃ (N : ℕ) (φ : Stacks.AlgebraicGeometry.Space.idealPowModule I (N + 1)
        (SheafOfModules.unit
          ((Stacks.SheafOfModules.Tensor.ringSheaf
              (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O))) ⟶ L),
      Mono φ := by
  have : Fact (Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B S hS X.obj
      (fun V : Scheme.{u} => IsLocallyNoetherian V)) := ⟨hN.2.2⟩
  set O := SheafOfModules.unit
    ((Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.AlgebraicGeometry.Space.smallEtaleRingedSite B S hS X.obj X.property).O))
  have hO : Stacks.AlgebraicGeometry.Space.IsCoherent B S hS X.obj X.property O :=
    Stacks.AlgebraicGeometry.Space.isCoherent_structureSheaf B S hS X.obj X.property
  have : (Stacks.SheafOfModules.IsQuasicoherentOnSite L) := hL.toIsQuasicoherentOnSite
  have : (Stacks.SheafOfModules.IsQuasicoherentOnSite O) := hO.toIsQuasicoherentOnSite
  have hforget : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u + 1}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  have hext : ∀ (G F : Stacks.AlgebraicGeometry.Space.Modules.{u, u} B S hS X.obj X.property) (_ : Stacks.AlgebraicGeometry.Space.IsCoherent B S hS X.obj
      X.property G)
      [(Stacks.SheafOfModules.IsQuasicoherentOnSite F)]
      (τ : (Stacks.AlgebraicGeometry.Space.restrictToIdealComplement B S hS X I).obj G ⟶
        (Stacks.AlgebraicGeometry.Space.restrictToIdealComplement B S hS X I).obj F),
      ∃ (n : ℕ) (φ : Stacks.AlgebraicGeometry.Space.idealPowModule I n G ⟶ F), Stacks.AlgebraicGeometry.Space.homRestrict B S hS X I φ = τ := by
    intro G F hG _ τ
    obtain ⟨z, hz⟩ := (Stacks.AlgebraicGeometry.Space.canonicalMapToHomRestrict_bijective B S hS X I hZ hN hI G F hG).2 τ
    obtain ⟨n, φ, rfl⟩ := Limits.Concrete.colimit_exists_rep (Stacks.AlgebraicGeometry.Space.homSystem B S hS X I G F) z
    exact ⟨n, φ, (Stacks.AlgebraicGeometry.Space.canonicalMapToHomRestrict_ι B S hS X I G F n φ).symm.trans hz⟩
  obtain ⟨n, φ, hφ⟩ := hext O L hO θ.hom
  obtain ⟨m, χ, hχ⟩ := hext L O hL θ.inv
  -- `φ` carries `ℐ^{n + m}` into `ℐᵐ L`.
  have hmem : ∀ (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
      (z : (Stacks.AlgebraicGeometry.Space.idealPowModule I (n + m) O).val.obj W),
      ((Stacks.AlgebraicGeometry.Space.idealPowModuleHomOfLE I O (Nat.le_add_right n m) ≫ φ).val.app W).hom z ∈
        (Stacks.AlgebraicGeometry.Space.idealPowSubmodule I m L).obj W := fun W z =>
    (Stacks.Sites.idealPowSmul_mono_right I m le_top) W
      (Stacks.Sites.idealPowSmul_top_map_le φ I m W _
        (Stacks.AlgebraicGeometry.Space.idealPowModuleHomOfLE_app_mem_idealPowSmul_top B S hS X I O n m W z))
  set φm := (Stacks.SheafOfModules.Submodule.factorThru (Stacks.AlgebraicGeometry.Space.idealPowSubmodule I m L)
    (Stacks.AlgebraicGeometry.Space.idealPowModuleHomOfLE I O (Nat.le_add_right n m) ≫ φ) hmem)
  have hφm : φm ≫ Stacks.AlgebraicGeometry.Space.idealPowModuleι I m L =
      Stacks.AlgebraicGeometry.Space.idealPowModuleHomOfLE I O (Nat.le_add_right n m) ≫ φ :=
    (Stacks.SheafOfModules.Submodule.factorThru_ι (Stacks.AlgebraicGeometry.Space.idealPowSubmodule I m L) _ hmem)
  -- On `U` the composite `ℐ^{n + m} ⟶ ℐᵐ L ⟶ 𝒪_X` is the inclusion.
  have hres : Stacks.AlgebraicGeometry.Space.homRestrict B S hS X I (φm ≫ χ) =
      Stacks.AlgebraicGeometry.Space.homRestrict B S hS X I (Stacks.AlgebraicGeometry.Space.idealPowModuleι I (n + m) O) := by
    have hRφm : (Stacks.AlgebraicGeometry.Space.restrictToIdealComplement B S hS X I).map φm =
        ((Stacks.AlgebraicGeometry.Space.restrictToIdealComplement B S hS X I).map
            (Stacks.AlgebraicGeometry.Space.idealPowModuleHomOfLE I O (Nat.le_add_right n m)) ≫
          (Stacks.AlgebraicGeometry.Space.restrictToIdealComplement B S hS X I).map φ) ≫
          (Stacks.AlgebraicGeometry.Space.idealPowRestrictIso B S hS X I m L).inv := by
      rw [Iso.eq_comp_inv, Stacks.AlgebraicGeometry.Space.idealPowRestrictIso_hom, ← Functor.map_comp, hφm, Functor.map_comp]
    have h1 : Stacks.AlgebraicGeometry.Space.homRestrict B S hS X I (φm ≫ χ) = θ.hom ≫ θ.inv := by
      rw [← hφ, ← hχ]
      simp only [Stacks.AlgebraicGeometry.Space.homRestrict, Functor.map_comp, hRφm, Category.assoc]
      rw [← Category.assoc (Stacks.AlgebraicGeometry.Space.idealPowRestrictIso B S hS X I (n + m) O).inv,
        Stacks.AlgebraicGeometry.Space.idealPowRestrictIso_inv_comp_map_idealPowModuleHomOfLE]
    rw [h1, Iso.hom_inv_id]
    simp only [Stacks.AlgebraicGeometry.Space.homRestrict, ← Stacks.AlgebraicGeometry.Space.idealPowRestrictIso_hom, Iso.inv_hom_id]
  -- By injectivity they agree on a deeper power.
  have hcol : Limits.colimit.ι (Stacks.AlgebraicGeometry.Space.homSystem B S hS X I O O) (n + m) (φm ≫ χ) =
      Limits.colimit.ι (Stacks.AlgebraicGeometry.Space.homSystem B S hS X I O O) (n + m) (Stacks.AlgebraicGeometry.Space.idealPowModuleι I (n + m) O) := by
    refine Stacks.AlgebraicGeometry.Space.canonicalMapToHomRestrict_injective B S hS X I hZ hN hI O O hO ?_
    rw [Stacks.AlgebraicGeometry.Space.canonicalMapToHomRestrict_ι, Stacks.AlgebraicGeometry.Space.canonicalMapToHomRestrict_ι, hres]
  obtain ⟨k, f, g, hfg⟩ := Limits.Concrete.colimit_exists_of_rep_eq _ _ _ hcol
  have hfg' : (Stacks.AlgebraicGeometry.Space.homSystem B S hS X I O O).map f (φm ≫ χ) =
      (Stacks.AlgebraicGeometry.Space.homSystem B S hS X I O O).map f (Stacks.AlgebraicGeometry.Space.idealPowModuleι I (n + m) O) := by
    rw [hfg, Subsingleton.elim f g]
  rw [Stacks.AlgebraicGeometry.Space.homSystem_map, Stacks.AlgebraicGeometry.Space.homSystem_map, Stacks.AlgebraicGeometry.Space.idealPowModuleHomOfLE_comp_ι] at hfg'
  have hmono₁ : Mono (Stacks.AlgebraicGeometry.Space.idealPowModuleHomOfLE I O (leOfHom f) ≫ φm) := by
    have : Mono ((Stacks.AlgebraicGeometry.Space.idealPowModuleHomOfLE I O (leOfHom f) ≫ φm) ≫ χ) := by
      rw [Category.assoc, hfg']
      infer_instance
    exact mono_of_mono _ χ
  have hk : n ≤ k + 1 := (Nat.le_add_right n m).trans ((leOfHom f).trans (Nat.le_succ k))
  refine ⟨k, Stacks.AlgebraicGeometry.Space.idealPowModuleHomOfLE I O hk ≫ φ, ?_⟩
  have hfac : Stacks.AlgebraicGeometry.Space.idealPowModuleHomOfLE I O hk ≫ φ =
      Stacks.AlgebraicGeometry.Space.idealPowModuleHomOfLE I O (Nat.le_succ k) ≫
        (Stacks.AlgebraicGeometry.Space.idealPowModuleHomOfLE I O (leOfHom f) ≫ φm) ≫ Stacks.AlgebraicGeometry.Space.idealPowModuleι I m L := by
    rw [Category.assoc, hφm, ← Category.assoc, ← Category.assoc,
      Stacks.SheafOfModules.Submodule.homOfLE_comp_homOfLE,
      Stacks.SheafOfModules.Submodule.homOfLE_comp_homOfLE]
  rw [hfac]
  have : Mono (Stacks.AlgebraicGeometry.Space.idealPowModuleHomOfLE I O (Nat.le_succ k)) :=
    mono_of_mono_fac (Stacks.AlgebraicGeometry.Space.idealPowModuleHomOfLE_comp_ι I O (Nat.le_succ k))
  infer_instance

/-! ### Stacks 0DMM -/

/-- **Stacks Project, Tag 0DMM.**  Let `S` be a scheme and let `X` be a regular Noetherian
separated algebraic space over `S`.  Then every invertible `𝒪_X`-module `L` is isomorphic to
`𝒪_X(D - D') = 𝒪_X(D) ⊗_{𝒪_X} 𝒪_X(D')^{⊗ -1}` for effective Cartier divisors `D, D' ⊆ X`.

Following the source: choose a dense affine open subspace `U ⊆ X` on which `L` is trivial
(`AlgebraicGeometry.Space.exists_denseAffineOpenChart_bijective_smul`); its complement is an
effective Cartier divisor `D₀` by Stacks 0DML; the trivialization `𝒪_U ≅ L|_U` extends to a
monomorphism `𝓘_{D₀}^{n} ⟶ L` for some `n > 0` by Stacks 07UM
(`AlgebraicGeometry.Space.exists_mono_idealPowModule_of_iso`), and `𝓘_{D₀}^{n}` is the ideal
sheaf of the effective Cartier divisor `n D₀` (Stacks 083U, 083V).  Twisting by `𝒪_X(n D₀)`
gives a regular global section of `L ⊗ 𝒪_X(n D₀)`, which is `𝒪_X(D)` for an effective Cartier
divisor `D` by Stacks 0847, part (2); so `L ≅ 𝒪_X(D - n D₀)`. -/
@[stacks 0DMM]
theorem _root_.Stacks.AlgebraicGeometry.Space.exists_isEffectiveCartierDivisor_iso_differenceDivisorSheaf
    (X : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (separated : Stacks.AlgebraicGeometry.Space.IsAbsolutelySeparated B S hS hZ X.obj)
    (noetherian : Stacks.AlgebraicGeometry.Space.IsNoetherian B S hS hZ X.obj)
    (regular : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B S hS X.obj
      (fun T : Scheme.{u} => Stacks.AlgebraicGeometry.IsRegular T))
    (L : SheafOfModules.{u} (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X))
    (invertible : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible (Stacks.AlgebraicGeometry.Space.structureCommRings B S hS X)
      (Stacks.AlgebraicGeometry.Space.structureRingSheaf B S hS X).property L) :
    ∃ (D D' : Stacks.AlgebraicGeometry.Space.ClosedSubspaces B S hS X.obj) (cD : Stacks.AlgebraicGeometry.Space.IsEffectiveCartierDivisor B S hS X D)
      (cD' : Stacks.AlgebraicGeometry.Space.IsEffectiveCartierDivisor B S hS X D'),
      Nonempty (L ≅ Stacks.AlgebraicGeometry.Space.differenceDivisorSheaf B S hS X D D' cD cD') := by
  have : Fact (Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty B S hS X.obj
      (fun V : Scheme.{u} => IsLocallyNoetherian V)) := ⟨noetherian.2.2⟩
  -- A dense affine open subspace on which `L` is trivial, and its complementary divisor.
  obtain ⟨C, hCaff, hC, hCdense, s, hs⟩ :=
    Stacks.AlgebraicGeometry.Space.exists_denseAffineOpenChart_bijective_smul B S hS hZ X noetherian L invertible
  obtain ⟨D₀, hD₀, hpt⟩ := Stacks.AlgebraicGeometry.Space.exists_isEffectiveCartierDivisor_compl_denseAffineOpen' B S hS hZ X
    separated noetherian regular C.obj.left hCaff C.obj.hom hC hCdense
  set I : Stacks.AlgebraicGeometry.Space.IdealSheaves B S hS X.obj X.property := Stacks.AlgebraicGeometry.Space.definingIdealSheaf B S hS X D₀ with hIdef
  have hIq : (Stacks.SheafOfModules.IsQuasicoherentOnSite I.toSheafOfModules) :=
    Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isInvertible B S hS X _ hD₀
  have hsub : Stacks.AlgebraicGeometry.Space.idealUnitLocus B S hS X I ⊆
      Set.range (Stacks.AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj C.obj.left) C.obj.hom) := by
    have h1 := Stacks.AlgebraicGeometry.Space.range_pointsMap_ι_eq_idealZeroLocus B S hS X D₀
    rw [hpt, Stacks.AlgebraicGeometry.Space.idealZeroLocus] at h1
    exact (compl_inj_iff.mp h1).symm.le
  -- The trivialization over `U = X ∖ D₀`.
  have hLq := Stacks.AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isInvertible B S hS X L invertible
  have hLc := Stacks.AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.obj X.property L hLq
  have hθ := Stacks.AlgebraicGeometry.Space.isIso_unitHomEquiv_symm_pcSection X I C hC hsub hCaff L hLc s hs
  have hLcoh : Stacks.AlgebraicGeometry.Space.IsCoherent B S hS X.obj X.property L :=
    Stacks.AlgebraicGeometry.Space.isCoherent_of_isInvertible L
      (Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry.{u, u + 1, u} _ _ _ invertible)
  -- It extends to a monomorphism out of a power of the ideal of `D₀`.
  obtain ⟨N, φ, hφ⟩ := Stacks.AlgebraicGeometry.Space.exists_mono_idealPowModule_of_iso B S hS hZ X noetherian I hIq L hLcoh
    (@asIso _ _ _ _ ((SheafOfModules.unitHomEquiv _).symm (Stacks.AlgebraicGeometry.Space.pcSection X I C hC hsub L s)) hθ)
  have hE : Stacks.AlgebraicGeometry.Space.IsEffectiveCartierDivisor B S hS X (Stacks.AlgebraicGeometry.Space.succMultipleClosedSubspaces B S hS X D₀ N) :=
    Stacks.AlgebraicGeometry.Space.isEffectiveCartierDivisor_succMultipleClosedSubspaces B S hS X D₀ hD₀ N
  have hEq := Stacks.AlgebraicGeometry.Space.definingIdealSheaf_succMultipleClosedSubspaces B S hS X D₀ hIq N
  have hmono : Mono (Stacks.SheafOfModules.Submodule.homOfLE hEq.le) :=
    mono_of_mono_fac (Stacks.SheafOfModules.Submodule.homOfLE_comp_ι hEq.le)
  obtain ⟨D, hD, hiso⟩ := Stacks.AlgebraicGeometry.Space.exists_isEffectiveCartierDivisor_iso_differenceDivisorSheaf_of_mono
    B S hS X L invertible _ hE (Stacks.SheafOfModules.Submodule.homOfLE hEq.le ≫ φ)
    (mono_comp' hmono hφ)
  exact ⟨D, Stacks.AlgebraicGeometry.Space.succMultipleClosedSubspaces B S hS X D₀ N, hD, hE, hiso⟩

end AlgebraicGeometry.Space

end
