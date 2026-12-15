module

public import StacksFrontier.AlgebraicGeometry.Crystalline.CompletedFormsOfCompletion
public import StacksFrontier.AlgebraicGeometry.Crystalline.Cosimplicial.Envelope
public import StacksFrontier.AlgebraicGeometry.Crystalline.EnvelopeRetractEquivalence
public import StacksFrontier.AlgebraicGeometry.Crystalline.PairFormsTransport

/-!
# The two spellings of `Ω_D` for the completed envelope of a presentation

Let `g : A[x_i] → C` be a surjective presentation in finitely many variables, `E` the divided
power envelope of the kernel of `A[x_{(0,i)}] → C` (the degree-zero tensor power of `g`, the
presentation [Stacks, Lemma 60.17.3, Tag 07JG] works with) and `D = Ê` its `p`-adic completion.
The library has two spellings of the module `Ω_D` of [Stacks, Tag 07J9]:

* `Crystalline.completedTensorPowerDifferentials`, the completion `Ω̂_{E/A,δ}` of the divided
  power differentials of `E`, with the derivation `Crystalline.tensorPowerDerivation`: where the
  connections of the pairs of [Stacks, Tag 07JG] take their values;
* `Crystalline.envelopeCompletionForms`, the completed one-forms `Ω̂¹_{D/A,γ̂}` of the completed
  ring `D` itself, with its universal differential: where the connections of the pairs of
  [Stacks, Lemma 60.17.5, Tag 07L5] take their values
  (`Crystalline.polynomialEnvelopeCoordinates`).

This module identifies the two, `D`-linearly and compatibly with the derivations
(`Crystalline.tensorPowerOneFormsEquiv`, `Crystalline.tensorPowerOneFormsEquiv_derivation`), and
deduces that the two categories of pairs are the same
(`Crystalline.tensorPowerPairFormsEquivalence`): a pair of [Stacks, Tag 07JG] for the presentation
`g` is a pair of [Stacks, Tag 07L5] by composing its connection with the identification.

## References

* [Stacks Project, Lemma 60.17.3, Tag 07JG](https://stacks.math.columbia.edu/tag/07JG)
* [Stacks Project, Lemma 60.17.5, Tag 07L5](https://stacks.math.columbia.edu/tag/07L5)
* [Stacks Project, Tag 07J9](https://stacks.math.columbia.edu/tag/07J9)
-/

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

attribute [local instance high]
  Stacks.Crystalline.GlobalCrystallineSituation.SmallSite.instHasSheafifyAddCommGrpCat

@[expose] public noncomputable section

open CategoryTheory DividedPowers

universe u v

namespace Crystalline

variable (s : Stacks.Crystalline.AffineCrystallineSituation.{u, v}) {ι : Type u} [Fintype ι] [DecidableEq ι]
  (g : MvPolynomial ι s.A →ₐ[s.A] s.C) (hg : Function.Surjective g)

/-- The envelope of the presentation `A[x_{(0,i)}] → C` of the degree-zero tensor power, as
`Crystalline.polynomialEnvelopeCoordinates` spells it. -/
local notation "E₀" => Stacks.Crystalline.presentationEnvelope s (Stacks.Crystalline.tensorPowerPresentation s g 0)

/-- The same envelope, as `Crystalline.completedTensorPowerDifferentials` spells it. -/
local notation "T₀" => Stacks.Crystalline.tensorPowerEnvelope s g 0

omit [Fintype ι] [DecidableEq ι] in
/-- `p` is nilpotent modulo the divided power ideal of the envelope; unlike
`Crystalline.presentationEnvelope_prime_nilpotent`, this does not mention the surjectivity of the
presentation, so that an instance stated with it can be found. -/
theorem _root_.Stacks.Crystalline.tensorPowerPresentationEnvelope_prime_nilpotent :
    IsNilpotent (Ideal.Quotient.mk
      (Stacks.Crystalline.presentationEnvelope s (Stacks.Crystalline.tensorPowerPresentation s g 0)).object.ideal
      (s.p : (Stacks.Crystalline.presentationEnvelope s (Stacks.Crystalline.tensorPowerPresentation s g 0)).object)) :=
  Stacks.Crystalline.polynomialDividedPowerEnvelope_prime_nilpotent s (Stacks.Crystalline.tensorPowerPresentation s g 0)

/-- `p` is nilpotent modulo the divided power ideal of the envelope. -/
local notation "hE₀" => Stacks.Crystalline.tensorPowerPresentationEnvelope_prime_nilpotent s g

/-- The coordinates of the completed envelope `D` of the degree-zero tensor power. -/
local notation "C₀" => Stacks.Crystalline.polynomialEnvelopeCoordinates s (Stacks.Crystalline.tensorPowerPresentation s g 0)
  (Stacks.Crystalline.tensorPowerPresentation_surjective s g hg 0)

omit [Fintype ι] [DecidableEq ι] in
/-- `Ω̂_{E/A,δ}` is a module over the completed envelope `D`, as the completion of a module over
the envelope `E`. -/
instance _root_.Stacks.Crystalline.moduleEnvelopeCompletionTensorPowerDifferentials :
    Module (Stacks.Crystalline.envelopeCompletion E₀ s.p hE₀) (Stacks.Crystalline.completedTensorPowerDifferentials s g 0) :=
  inferInstanceAs (Module
    (AdicCompletion (Stacks.DividedPowers.pAdicIdeal (A := ((T₀).object : Type u)) s.p) (T₀).object)
    (Stacks.Crystalline.completedTensorPowerDifferentials s g 0))

omit [Fintype ι] [DecidableEq ι] in
/-- **The universal derivation `d : D → Ω̂_{E/A,δ}` is the completion of the universal divided
power differential of the envelope.** -/
theorem _root_.Stacks.Crystalline.tensorPowerDerivation_eq_mapAddHom
    (x : AdicCompletion (Stacks.DividedPowers.pAdicIdeal (A := ((T₀).object : Type u)) s.p) (T₀).object) :
    letI : Algebra (s.A : Type u) (T₀).object := (T₀).structureMap.toRingHom.toAlgebra
    Stacks.Crystalline.tensorPowerDerivation s g hg 0 x = Stacks.Crystalline.PAdicCompletion.mapAddHom s.p (T₀).object (T₀).object
      (AddMonoidHom.mk' (Stacks.Crystalline.dividedPowerDifferential (A := (s.A : Type u))
        (T₀).object.dividedPowers) (Stacks.Crystalline.dividedPowerDifferential_add _)) x := by
  let : Algebra (s.A : Type u) (T₀).object := (T₀).structureMap.toRingHom.toAlgebra
  have h := Stacks.Crystalline.adicCompletion_addMonoidHom_ext_of_of s.p
    (f := (Stacks.Crystalline.tensorPowerDerivation s g hg 0).toDerivation.toLinearMap.toAddMonoidHom)
    (g := Stacks.Crystalline.PAdicCompletion.mapAddHom s.p (T₀).object (T₀).object
      (AddMonoidHom.mk' (Stacks.Crystalline.dividedPowerDifferential (A := (s.A : Type u))
        (T₀).object.dividedPowers) (Stacks.Crystalline.dividedPowerDifferential_add _))) fun b ↦
      (Stacks.Crystalline.tensorPowerDerivation_of s g hg 0 b).trans
        (Stacks.Crystalline.PAdicCompletion.mapAddHom_of s.p (T₀).object (T₀).object
          (AddMonoidHom.mk' (Stacks.Crystalline.dividedPowerDifferential (A := (s.A : Type u))
            (T₀).object.dividedPowers) (Stacks.Crystalline.dividedPowerDifferential_add _)) b).symm
  exact DFunLike.congr_fun h x

omit [Fintype ι] [DecidableEq ι] in
/-- Step one: `Ω̂_{E/A,δ} ≃ Ω̂¹_{E/A,δ}`. -/
def _root_.Stacks.Crystalline.tensorPowerOneFormsEquivAux₁ :
    letI : Algebra (s.A : Type u) (T₀).object := (T₀).structureMap.toRingHom.toAlgebra
    Stacks.Crystalline.completedTensorPowerDifferentials s g 0 ≃ₗ[AdicCompletion
        (Stacks.DividedPowers.pAdicIdeal (A := ((T₀).object : Type u)) s.p) (T₀).object]
      Stacks.Crystalline.completedDividedPowerForms s.p (s.A : Type u) (T₀).object.dividedPowers 1 :=
  letI : Algebra (s.A : Type u) (T₀).object := (T₀).structureMap.toRingHom.toAlgebra
  (Stacks.Crystalline.completedOneFormsEquiv s.p (s.A : Type u) (T₀).object.dividedPowers).symm

omit [Fintype ι] [DecidableEq ι] in
/-- **The two spellings of `Ω_D` agree, for any family of variables**: the completion
`Ω̂_{E/A,δ}` of the divided power differentials of the envelope `E`
(`Crystalline.completedTensorPowerDifferentials`), and the completed one-forms `Ω̂¹_{D/A,γ̂}` of
the completed ring `D = Ê` itself (`Crystalline.envelopeCompletionForms`), linearly over `D`. -/
def _root_.Stacks.Crystalline.tensorPowerOneFormsEquivForms :
    Stacks.Crystalline.completedTensorPowerDifferentials s g 0 ≃ₗ[Stacks.Crystalline.envelopeCompletion E₀ s.p hE₀]
      Stacks.Crystalline.envelopeCompletionForms E₀ s.p hE₀ 1 :=
  letI : Algebra (s.A : Type u) (T₀).object := (T₀).structureMap.toRingHom.toAlgebra
  ((Stacks.Crystalline.tensorPowerOneFormsEquivAux₁ s g).trans
    ((Stacks.Crystalline.completedFormsOfCompletionEquiv s.p (s.A : Type u) (T₀).object.dividedPowers hE₀ 1).trans
    (Stacks.Crystalline.completedDividedPowerFormsAlgebraCongr s.p (s.A : Type u)
      (B := AdicCompletion (Stacks.DividedPowers.pAdicIdeal (A := ((T₀).object : Type u)) s.p) (T₀).object)
      (Stacks.DividedPowers.completedDividedPowers (T₀).object.ideal (T₀).object.dividedPowers s.p hE₀).val 1
      inferInstance (Stacks.Crystalline.algebraBaseEnvelopeCompletion E₀ s.p hE₀)
      (Algebra.algebra_ext _ _ fun _ ↦ rfl))) :
    _ ≃ₗ[AdicCompletion (Stacks.DividedPowers.pAdicIdeal (A := ((T₀).object : Type u)) s.p) (T₀).object] _)

/-- **The two spellings of `Ω_D` agree**: the completion `Ω̂_{E/A,δ}` of the divided power
differentials of the envelope `E` (`Crystalline.completedTensorPowerDifferentials`), and the
completed one-forms `Ω̂¹_{D/A,γ̂}` of the completed ring `D = Ê` itself
(`Crystalline.envelopeCompletionForms`), linearly over `D`. -/
def _root_.Stacks.Crystalline.tensorPowerOneFormsEquiv :
    Stacks.Crystalline.completedTensorPowerDifferentials s g 0 ≃ₗ[Stacks.Crystalline.envelopeCompletion E₀ s.p hE₀] (C₀).forms :=
  Stacks.Crystalline.tensorPowerOneFormsEquivForms s g

omit [Fintype ι] [DecidableEq ι] in
/-- Step one carries the universal derivation of [Stacks, Tag 07JA] to the universal
differential of `Ω̂¹_{E/A,δ}`. -/
theorem _root_.Stacks.Crystalline.tensorPowerOneFormsEquivAux₁_derivation
    (x : AdicCompletion (Stacks.DividedPowers.pAdicIdeal (A := ((T₀).object : Type u)) s.p) (T₀).object) :
    letI : Algebra (s.A : Type u) (T₀).object := (T₀).structureMap.toRingHom.toAlgebra
    Stacks.Crystalline.tensorPowerOneFormsEquivAux₁ s g (Stacks.Crystalline.tensorPowerDerivation s g hg 0 x) =
      Stacks.Crystalline.completedFormsDifferential s.p (s.A : Type u) (T₀).object.dividedPowers x := by
  let : Algebra (s.A : Type u) (T₀).object := (T₀).structureMap.toRingHom.toAlgebra
  refine (LinearEquiv.symm_apply_eq _).mpr ?_
  refine (Stacks.Crystalline.tensorPowerDerivation_eq_mapAddHom s g hg x).trans ?_
  exact (Stacks.Crystalline.completedOneFormsEquiv_completedFormsDifferential s.p (s.A : Type u)
    (T₀).object.dividedPowers x).symm

/-- The value of `Crystalline.tensorPowerOneFormsEquiv`. -/
theorem _root_.Stacks.Crystalline.tensorPowerOneFormsEquiv_apply (ω : Stacks.Crystalline.completedTensorPowerDifferentials s g 0) :
    letI : Algebra (s.A : Type u) (T₀).object := (T₀).structureMap.toRingHom.toAlgebra
    Stacks.Crystalline.tensorPowerOneFormsEquiv s g hg ω = Stacks.Crystalline.completedDividedPowerFormsAlgebraCongr s.p (s.A : Type u)
      (B := AdicCompletion (Stacks.DividedPowers.pAdicIdeal (A := ((T₀).object : Type u)) s.p) (T₀).object)
      (Stacks.DividedPowers.completedDividedPowers (T₀).object.ideal (T₀).object.dividedPowers s.p hE₀).val 1
      inferInstance (Stacks.Crystalline.algebraBaseEnvelopeCompletion E₀ s.p hE₀)
      (Algebra.algebra_ext _ _ fun _ ↦ rfl)
      (Stacks.Crystalline.completedFormsOfCompletionEquiv s.p (s.A : Type u) (T₀).object.dividedPowers hE₀ 1
        (Stacks.Crystalline.tensorPowerOneFormsEquivAux₁ s g ω)) :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Steps one and two carry the universal derivation to the universal differential. -/
theorem _root_.Stacks.Crystalline.tensorPowerOneFormsEquivAux_derivation
    (x : AdicCompletion (Stacks.DividedPowers.pAdicIdeal (A := ((T₀).object : Type u)) s.p) (T₀).object) :
    letI : Algebra (s.A : Type u) (T₀).object := (T₀).structureMap.toRingHom.toAlgebra
    Stacks.Crystalline.completedDividedPowerFormsAlgebraCongr s.p (s.A : Type u)
      (B := AdicCompletion (Stacks.DividedPowers.pAdicIdeal (A := ((T₀).object : Type u)) s.p) (T₀).object)
      (Stacks.DividedPowers.completedDividedPowers (T₀).object.ideal (T₀).object.dividedPowers s.p hE₀).val 1
      inferInstance (Stacks.Crystalline.algebraBaseEnvelopeCompletion E₀ s.p hE₀)
      (Algebra.algebra_ext _ _ fun _ ↦ rfl)
      (Stacks.Crystalline.completedFormsOfCompletionEquiv s.p (s.A : Type u) (T₀).object.dividedPowers hE₀ 1
        (Stacks.Crystalline.tensorPowerOneFormsEquivAux₁ s g (Stacks.Crystalline.tensorPowerDerivation s g hg 0 x))) =
    @Stacks.Crystalline.completedDividedPowerDifferentialOnRing s.p (s.A : Type u) _
      (AdicCompletion (Stacks.DividedPowers.pAdicIdeal (A := ((T₀).object : Type u)) s.p) (T₀).object) _
      (Stacks.Crystalline.algebraBaseEnvelopeCompletion E₀ s.p hE₀) _
      (Stacks.DividedPowers.completedDividedPowers (T₀).object.ideal (T₀).object.dividedPowers s.p hE₀).val x := by
  let : Algebra (s.A : Type u) (T₀).object := (T₀).structureMap.toRingHom.toAlgebra
  have h1 := Stacks.Crystalline.tensorPowerOneFormsEquivAux₁_derivation s g hg x
  have h2 := Stacks.Crystalline.completedFormsOfCompletionEquiv_completedFormsDifferential s.p (s.A : Type u)
    (T₀).object.dividedPowers hE₀ x
  have h3 := Stacks.Crystalline.completedDividedPowerFormsAlgebraCongr_differentialOnRing s.p (s.A : Type u)
    (B := AdicCompletion (Stacks.DividedPowers.pAdicIdeal (A := ((T₀).object : Type u)) s.p) (T₀).object)
    (Stacks.DividedPowers.completedDividedPowers (T₀).object.ideal (T₀).object.dividedPowers s.p hE₀).val
    inferInstance (Stacks.Crystalline.algebraBaseEnvelopeCompletion E₀ s.p hE₀)
    (Algebra.algebra_ext _ _ fun _ ↦ rfl) x
  refine (DFunLike.congr_arg _ ((DFunLike.congr_arg _ h1).trans h2)).trans h3

/-- **The identification carries the universal derivation `d : D → Ω̂_{E/A,δ}` of
[Stacks, Tag 07JA] to the universal differential `D → Ω̂¹_{D/A,γ̂}`.** -/
theorem _root_.Stacks.Crystalline.tensorPowerOneFormsEquiv_derivation (x : Stacks.Crystalline.envelopeCompletion E₀ s.p hE₀) :
    Stacks.Crystalline.tensorPowerOneFormsEquiv s g hg (Stacks.Crystalline.tensorPowerDerivation s g hg 0 x) = (C₀).diff x :=
  (Stacks.Crystalline.tensorPowerOneFormsEquiv_apply s g hg _).trans (Stacks.Crystalline.tensorPowerOneFormsEquivAux_derivation s g hg x)

omit [Fintype ι] [DecidableEq ι] in
/-- **The differentials `d x_i ∈ Ω̂_{E/A,δ}` of the variables** of the presentation, the
coordinates of the pairs of [Stacks, Lemma 60.17.3, Tag 07JG]. -/
def _root_.Stacks.Crystalline.tensorPowerVariableDifferential (i : ι) : Stacks.Crystalline.completedTensorPowerDifferentials s g 0 :=
  Stacks.Crystalline.tensorPowerDerivation s g hg 0 (algebraMap (T₀).object
    (AdicCompletion (Stacks.DividedPowers.pAdicIdeal (A := ((T₀).object : Type u)) s.p) (T₀).object)
    ((T₀).algebraMap.toRingHom (MvPolynomial.X ((0 : Fin 1), i))))

omit [Fintype ι] [DecidableEq ι] in
/-- The value of `Crystalline.tensorPowerOneFormsEquivForms`. -/
theorem _root_.Stacks.Crystalline.tensorPowerOneFormsEquivForms_apply (ω : Stacks.Crystalline.completedTensorPowerDifferentials s g 0) :
    letI : Algebra (s.A : Type u) (T₀).object := (T₀).structureMap.toRingHom.toAlgebra
    Stacks.Crystalline.tensorPowerOneFormsEquivForms s g ω = Stacks.Crystalline.completedDividedPowerFormsAlgebraCongr s.p (s.A : Type u)
      (B := AdicCompletion (Stacks.DividedPowers.pAdicIdeal (A := ((T₀).object : Type u)) s.p) (T₀).object)
      (Stacks.DividedPowers.completedDividedPowers (T₀).object.ideal (T₀).object.dividedPowers s.p hE₀).val 1
      inferInstance (Stacks.Crystalline.algebraBaseEnvelopeCompletion E₀ s.p hE₀)
      (Algebra.algebra_ext _ _ fun _ ↦ rfl)
      (Stacks.Crystalline.completedFormsOfCompletionEquiv s.p (s.A : Type u) (T₀).object.dividedPowers hE₀ 1
        (Stacks.Crystalline.tensorPowerOneFormsEquivAux₁ s g ω)) :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- **The identification carries the universal derivation `d : D → Ω̂_{E/A,δ}` of
[Stacks, Tag 07JA] to the universal differential `D → Ω̂¹_{D/A,γ̂}`**, for any family of
variables. -/
theorem _root_.Stacks.Crystalline.tensorPowerOneFormsEquivForms_derivation (x : Stacks.Crystalline.envelopeCompletion E₀ s.p hE₀) :
    Stacks.Crystalline.tensorPowerOneFormsEquivForms s g (Stacks.Crystalline.tensorPowerDerivation s g hg 0 x) =
      Stacks.Crystalline.envelopeCompletionFormsDifferential E₀ s.p hE₀ x :=
  (Stacks.Crystalline.tensorPowerOneFormsEquivForms_apply s g _).trans (Stacks.Crystalline.tensorPowerOneFormsEquivAux_derivation s g hg
      x)

omit [Fintype ι] [DecidableEq ι] in
/-- The identification carries `d x_i` to the coordinate differential `d x_{(0,i)}`, for any
family of variables. -/
theorem _root_.Stacks.Crystalline.tensorPowerOneFormsEquivForms_variableDifferential (i : ι) :
    Stacks.Crystalline.tensorPowerOneFormsEquivForms s g (Stacks.Crystalline.tensorPowerVariableDifferential s g hg i) =
      Stacks.Crystalline.envelopeCompletionFormsDifferential E₀ s.p hE₀
        (Stacks.Crystalline.envelopeCompletionCoord E₀ s.p hE₀ ((Equiv.uniqueProd ι (Fin 1)).symm i)) :=
  Stacks.Crystalline.tensorPowerOneFormsEquivForms_derivation s g hg _

/-- The identification carries `d x_i` to the coordinate differential `d x_{(0,i)}`. -/
theorem _root_.Stacks.Crystalline.tensorPowerOneFormsEquiv_variableDifferential (i : ι) :
    Stacks.Crystalline.tensorPowerOneFormsEquiv s g hg (Stacks.Crystalline.tensorPowerVariableDifferential s g hg i) =
      (C₀).dx ((Equiv.uniqueProd ι (Fin 1)).symm i) :=
  Stacks.Crystalline.tensorPowerOneFormsEquiv_derivation s g hg _

/-- The basis of `Ω̂_{E/A,δ}` on the `d x_i`, carried from the basis of the completed one-forms
of `D`. -/
def _root_.Stacks.Crystalline.tensorPowerOneFormsBasis :
    Module.Basis ι (Stacks.Crystalline.envelopeCompletion E₀ s.p hE₀) (Stacks.Crystalline.completedTensorPowerDifferentials s g 0) :=
  (((C₀).basis.map (Stacks.Crystalline.tensorPowerOneFormsEquiv s g hg).symm)).reindex
    (Equiv.uniqueProd ι (Fin 1))

/-- The identification carries the basis vector `d x_i` to the basis vector `d x_{(0,i)}`. -/
theorem _root_.Stacks.Crystalline.tensorPowerOneFormsEquiv_basis (i : ι) :
    Stacks.Crystalline.tensorPowerOneFormsEquiv s g hg (Stacks.Crystalline.tensorPowerOneFormsBasis s g hg i) =
      (C₀).basis ((Equiv.uniqueProd ι (Fin 1)).symm i) :=
  (congrArg (Stacks.Crystalline.tensorPowerOneFormsEquiv s g hg)
    (((C₀).basis.map (Stacks.Crystalline.tensorPowerOneFormsEquiv s g hg).symm).reindex_apply
      (Equiv.uniqueProd ι (Fin 1)) i)).trans
    ((congrArg (Stacks.Crystalline.tensorPowerOneFormsEquiv s g hg) (Module.Basis.map_apply _ _ _)).trans
      (LinearEquiv.apply_symm_apply _ _))

/-- The basis of `Ω̂_{E/A,δ}` is the family of the `d x_i`. -/
theorem _root_.Stacks.Crystalline.tensorPowerVariableDifferential_eq_basis (i : ι) :
    Stacks.Crystalline.tensorPowerVariableDifferential s g hg i = Stacks.Crystalline.tensorPowerOneFormsBasis s g hg i := by
  refine (Stacks.Crystalline.tensorPowerOneFormsEquiv s g hg).injective ?_
  exact (Stacks.Crystalline.tensorPowerOneFormsEquiv_variableDifferential s g hg i).trans
    (((C₀).dx_eq _).trans (Stacks.Crystalline.tensorPowerOneFormsEquiv_basis s g hg i).symm)

/-- **The pairs over `D` for the two spellings of `Ω_D` are the same**: the pairs `(M, ∇)` of
[Stacks, Lemma 60.17.3, Tag 07JG], with values in `M ⊗̂ Ω̂_{E/A,δ}` and coordinates the `d x_i`,
and the pairs with values in `M ⊗̂ Ω̂¹_{D/A,γ̂}` and coordinates the `d x_{(0,i)}`, which are those
of [Stacks, Lemma 60.17.5, Tag 07L5] (`Crystalline.exists_presentation_retract_pairEquivalence`).
The functor composes the connection with the identification
`Crystalline.tensorPowerOneFormsEquiv`; the module is unchanged. -/
def _root_.Stacks.Crystalline.tensorPowerPairFormsEquivalence :
    Stacks.Crystalline.Pair.{u, u, u, u} s.p (Stacks.Crystalline.envelopeCompletion E₀ s.p hE₀) (Stacks.Crystalline.completedTensorPowerDifferentials s g 0)
        (Stacks.Crystalline.tensorPowerVariableDifferential s g hg)
        (fun x : Stacks.Crystalline.envelopeCompletion E₀ s.p hE₀ ↦ Stacks.Crystalline.tensorPowerDerivation s g hg 0 x) ≌
      Stacks.Crystalline.Pair.{u, u, u, u} s.p (Stacks.Crystalline.envelopeCompletion E₀ s.p hE₀) (C₀).forms (C₀).dx (C₀).diff :=
  Stacks.Crystalline.Pair.formsTransportEquivalence s.p (Stacks.Crystalline.tensorPowerOneFormsEquiv s g hg)
    (Stacks.Crystalline.tensorPowerOneFormsEquiv_derivation s g hg) (Equiv.uniqueProd ι (Fin 1)).symm
    (Stacks.Crystalline.tensorPowerOneFormsBasis s g hg) (C₀).basis (Stacks.Crystalline.tensorPowerOneFormsEquiv_basis s g hg)
    (Stacks.Crystalline.tensorPowerVariableDifferential_eq_basis s g hg) (C₀).dx_eq
    (fun x ↦ (LinearEquiv.symm_apply_eq _).mpr (Stacks.Crystalline.tensorPowerOneFormsEquiv_derivation s g hg x).symm)
    (fun j ↦ (LinearEquiv.symm_apply_eq _).mpr ((Stacks.Crystalline.tensorPowerOneFormsEquiv_basis s g hg _).trans
      (congrArg (C₀).basis ((Equiv.uniqueProd ι (Fin 1)).symm.apply_symm_apply j))).symm)

/-- The functor of `Crystalline.tensorPowerPairFormsEquivalence` keeps the module and composes
the connection with `1 ⊗ Crystalline.tensorPowerOneFormsEquiv`. -/
theorem _root_.Stacks.Crystalline.tensorPowerPairFormsEquivalence_functor_obj_nabla
    (P : Stacks.Crystalline.Pair.{u, u, u, u} s.p (Stacks.Crystalline.envelopeCompletion E₀ s.p hE₀)
      (Stacks.Crystalline.completedTensorPowerDifferentials s g 0) (Stacks.Crystalline.tensorPowerVariableDifferential s g hg)
      (fun x : Stacks.Crystalline.envelopeCompletion E₀ s.p hE₀ ↦ Stacks.Crystalline.tensorPowerDerivation s g hg 0 x))
    (m : P.carrier) :
    ((Stacks.Crystalline.tensorPowerPairFormsEquivalence s g hg).functor.obj P).nabla m =
      AdicCompletion.map (Stacks.DividedPowers.pAdicIdeal (A := (Stacks.Crystalline.envelopeCompletion E₀ s.p hE₀ : Type u)) s.p)
        (LinearMap.lTensor P.carrier (Stacks.Crystalline.tensorPowerOneFormsEquiv s g hg).toLinearMap) (P.nabla m) :=
  rfl

end Crystalline

end
