module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.RetractionStructureSheaf
public import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.NilpotentApproximation
public import StacksFrontier.AlgebraicGeometry.Spaces.TensorByBaseModuleAffineChartComparison
public import StacksFrontier.AlgebraicGeometry.Quot.TwistedEulerCharacteristic
public import StacksFrontier.Deformation.ToposThickening.SplitSquareZeroExtension
public import StacksFrontier.Deformation.ToposThickening.CoefficientSquareZeroReduction

/-!
# The ideal of a thickening with a retraction, base changed from a split thickening of schemes

Let `i : X ⟶ X'` be a thickening of algebraic spaces with a retraction `q : X' ⟶ X`, and suppose
the pair is the base change of a pair of morphisms `β : T₀ ⟶ T`, `τ : T ⟶ T₀` of affine schemes of
the site with `β ≫ τ = 𝟙`: `q` is the base change of `τ` along `p : X ⟶ T₀` and `i ≫ p' = p ≫ β`.
On the small étale site of `X` the structure sheaf of `X'` is the sheaf of rings
`A = q_* 𝒪_{X'}` (`AlgebraicGeometry.Space.thickeningRetractionRing`) with the section
`s : 𝒪_X ⟶ A` and the restriction `r : A ⟶ 𝒪_X`. Let `R ≅ Γ(T₀)` and let `j : M ⟶ Γ(T)` be an
`R`-linear isomorphism of an `R`-module onto the kernel of `Γ(T) ⟶ Γ(T₀)`. Then

* the kernel of `r` is `𝒪_X ⊗_R M`, by `a ⊗ m ↦ s(a) · j(m)`
  (`AlgebraicGeometry.Space.retractionIdealIso`), `𝒪_X` being an `R`-algebra through
  `X ⟶ T₀` (`AlgebraicGeometry.Space.retractionCoefficientMap`);
* the kernel of `r` has square zero when that of `Γ(T) ⟶ Γ(T₀)` has
  (`AlgebraicGeometry.Space.thickeningRetraction_mul_eq_zero`);
* hence `A ≅ 𝒪_X[𝒪_X ⊗_R M]`, the trivial square-zero extension, compatibly with `r` and the
  projection (`AlgebraicGeometry.Space.thickeningRetractionRingIso`,
  `AlgebraicGeometry.Space.thickeningRetractionRingIso_hom_comp`).

The affine-chart computation is `Γ(W ×_X X') = Γ(W) ⊗_R Γ(T)`
(`AlgebraicGeometry.Space.retractionChartTensorIso`), followed by base change of the split exact
sequence `0 ⟶ M ⟶ Γ(T) ⟶ R ⟶ 0` (`Stacks.SplitKernel.exact_lTensor`,
`Stacks.SplitKernel.injective_lTensor`); the comparison is glued over the affine charts by
`Stacks.TensorByBaseModule.tensorByBaseModuleIsoOfComparisonOfHom`.

## References

* [Stacks Project, Tag 0DLL](https://stacks.math.columbia.edu/tag/0DLL)
* [Stacks Project, Tag 08RR](https://stacks.math.columbia.edu/tag/08RR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

namespace Stacks.SplitKernel

variable {R P M : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
  (Q : Type*) [AddCommGroup Q] [Module R Q]
  {j : M →ₗ[R] P} {β : P →ₗ[R] R} (hj : Function.Injective j) (hjβ : Function.Exact j β)
  {e : R →ₗ[R] P} (he : ∀ c, β (e c) = c)

include hjβ he in
/-- **Base change of a split exact sequence `0 ⟶ M ⟶ P ⟶ R ⟶ 0` is exact in the middle.** -/
theorem exact_lTensor : Function.Exact (j.lTensor Q) (β.lTensor Q) :=
  lTensor_exact Q hjβ (fun c => ⟨e c, he c⟩)

include hj hjβ he in
/-- The retraction `P ⟶ M`, `x ↦ j⁻¹(x - e(β x))`, of the kernel inclusion. -/
def splitKernelRetraction : P →ₗ[R] M :=
  (LinearEquiv.ofInjective j hj).symm.toLinearMap ∘ₗ
    (LinearMap.id - e ∘ₗ β).codRestrict (LinearMap.range j) (fun x =>
      LinearMap.mem_range.2 ((hjβ _).1 (by simp [he])))

/-- The retraction `splitKernelRetraction` is a left inverse of `j`. -/
theorem splitKernelRetraction_apply_j (m : M) : splitKernelRetraction hj hjβ he (j m) = m := by
  apply hj
  simp only [splitKernelRetraction, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply,
    LinearEquiv.ofInjective_symm_apply]
  rw [LinearMap.codRestrict_apply]
  simp [hjβ.apply_apply_eq_zero m]

include hj hjβ he in
/-- **Base change of a split injection is injective.** -/
theorem injective_lTensor : Function.Injective (j.lTensor Q) := by
  have hret : (splitKernelRetraction hj hjβ he).lTensor Q ∘ₗ j.lTensor Q = LinearMap.id := by
    rw [← LinearMap.lTensor_comp]
    have : splitKernelRetraction hj hjβ he ∘ₗ j = LinearMap.id :=
      LinearMap.ext fun m => splitKernelRetraction_apply_j hj hjβ he m
    rw [this, LinearMap.lTensor_id]
  exact Function.LeftInverse.injective (g := (splitKernelRetraction hj hjβ he).lTensor Q)
    (fun x => congrArg (fun φ : Q ⊗[R] M →ₗ[R] Q ⊗[R] M => φ x) hret)

end Stacks.SplitKernel


namespace Deformation.ComplexLift

open CategoryTheory.Limits PresheafOfModules

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {O₀ A : Sheaf J CommRingCat.{u}} (s : O₀ ⟶ A) (r : A ⟶ O₀)

/-- **Multiplication by a compatible family of sections of the kernel**, as a morphism from the
unit to the kernel: `a ↦ a • ε_U`. -/
def _root_.Stacks.Deformation.ComplexLift.splitIdealSectionHom (ε : ∀ U : Cᵒᵖ, (Stacks.Deformation.ComplexLift.splitIdeal s r).val.obj U)
    (hε : ∀ {U V : Cᵒᵖ} (g : U ⟶ V), (Stacks.Deformation.ComplexLift.splitIdeal s r).val.map g (ε U) = ε V) :
    (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf O₀)).val ⟶
      (SheafOfModules.forget _).obj (Stacks.Deformation.ComplexLift.splitIdeal s r) :=
  PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun a => (show (Stacks.SheafOfModules.Tensor.ringSheaf O₀).obj.obj U from a) • ε U)
        (fun a b => add_smul _ _ _))
      naturality {U V} g := by
        ext a
        change (Stacks.SheafOfModules.Tensor.ringSheaf O₀).obj.map g a • ε V =
          (Stacks.Deformation.ComplexLift.splitIdeal s r).val.map g
            ((show (Stacks.SheafOfModules.Tensor.ringSheaf O₀).obj.obj U from a) • ε U)
        rw [PresheafOfModules.map_smul, hε]
        rfl }
    (fun U b a => mul_smul _ _ _)

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The section `splitIdealSectionHom` sends `a` to `s(a) · ε U` over `U`. -/
theorem _root_.Stacks.Deformation.ComplexLift.splitIdealSectionHom_app_val (ε : ∀ U : Cᵒᵖ, (Stacks.Deformation.ComplexLift.splitIdeal s r).val.obj U)
    (hε : ∀ {U V : Cᵒᵖ} (g : U ⟶ V), (Stacks.Deformation.ComplexLift.splitIdeal s r).val.map g (ε U) = ε V) (U : Cᵒᵖ)
    (a : O₀.obj.obj U) :
    Stacks.Deformation.ComplexLift.splitIdealVal s r ((Stacks.Deformation.ComplexLift.splitIdealSectionHom s r ε hε).app U a) =
      s.hom.app U a * Stacks.Deformation.ComplexLift.splitIdealVal s r (ε U) := rfl

/-- An isomorphism of sheaves of modules induces an isomorphism of trivial square-zero
extensions over `O₀`. -/
def _root_.Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMapIso
    {M N : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O₀)}
    (e : M ≅ N) : Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySite O₀ M ≅ Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySite O₀ N where
  hom := Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap e.hom
  inv := Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap e.inv
  hom_inv_id := by rw [← Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap_comp, e.hom_inv_id, Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap_id]
  inv_hom_id := by rw [← Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap_comp, e.inv_hom_id, Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMap_id]

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The isomorphism `sqZeroExtSheafAnySiteMapIso e` commutes with the projections. -/
theorem _root_.Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMapIso_hom_comp_proj
    {M N : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O₀)} (e : M ≅ N) :
    (Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMapIso e).hom ≫ Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteProj N =
      Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteProj M :=
  rfl

end Deformation.ComplexLift

namespace AlgebraicGeometry.Space

variable (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X X' : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} {i : X ⟶ X'} (hi : Stacks.AlgebraicGeometry.Space.IsThickeningHom B S hS i)
  {q : X' ⟶ X} (h : i ≫ q = 𝟙 X) (hq : yoneda.relativelyRepresentable q.hom)
  {T T₀ : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {τ : T ⟶ T₀} {β : T₀ ⟶ T}
  {p : X.obj ⟶ yoneda.obj T₀} {p' : X'.obj ⟶ yoneda.obj T}

/-- The map of a base-changed chart `W ×_X X' ⟶ T`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.retractionChartToBase (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    hq.pullback W.obj.hom ⟶ T :=
  Stacks.AlgebraicGeometry.Space.chartToScheme B S hS X'.obj p' ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS q hq).obj W)

/-- **The functions of `T` on the base-changed charts**: a function on `T` pulled back along
`W ×_X X' ⟶ X' ⟶ T`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Space.retractionBaseFunction (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)) ⟶
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hq).obj.obj (op W) :=
  Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.retractionChartToBase B S hS hq (p' := p') W)).op

/-- The functions of `T` restrict along the base change of a morphism of charts. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionBaseFunction_naturality {W W' : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj} (g : W ⟶ W')
    (t : Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))) :
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hq).obj.map g.op
        (Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hq (p' := p') W' t) =
      Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hq (p' := p') W t :=
  (Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply B S hS
      ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X'.obj).map ((Stacks.AlgebraicGeometry.Space.smallBaseChange B S hS q hq).map g))
      (Stacks.AlgebraicGeometry.Space.retractionChartToBase B S hS hq (p' := p') W') t).symm.trans (by
    rw [Stacks.AlgebraicGeometry.Space.chartToScheme_naturality]; rfl)

variable {B S hS hq} in
/-- The square of the base change: `W ×_X X' ⟶ W ⟶ T₀` is `W ×_X X' ⟶ T ⟶ T₀`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionChartToBase_comp (hpb : IsPullback q.hom p' p (yoneda.map τ))
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    Stacks.AlgebraicGeometry.Space.retractionChartToBase B S hS hq (p' := p') W ≫ τ =
      hq.snd W.obj.hom ≫ Stacks.AlgebraicGeometry.Space.chartToScheme B S hS X.obj p W := by
  apply Yoneda.fullyFaithful.map_injective
  rw [Functor.map_comp, Functor.map_comp]
  change yoneda.map (Yoneda.fullyFaithful.preimage (hq.fst W.obj.hom ≫ p')) ≫ yoneda.map τ =
    yoneda.map (hq.snd W.obj.hom) ≫ yoneda.map (Yoneda.fullyFaithful.preimage (W.obj.hom ≫ p))
  rw [Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage, Category.assoc,
    ← hpb.w, ← Category.assoc, hq.w, Category.assoc]

variable {B S hS hq} in
/-- A chart map `W ⟶ (W ×_X X') ×_{X'} X` over `W`, followed by the projections to `W ×_X X'`
and to `T`, is `W ⟶ T₀ ⟶ T`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.comp_snd_comp_chartToBase (hir : yoneda.relativelyRepresentable i.hom)
    (hip : i.hom ≫ p' = p ≫ yoneda.map β) (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (a : W.obj.left ⟶ hir.pullback (hq.fst W.obj.hom))
    (ha : yoneda.map a ≫ hir.fst (hq.fst W.obj.hom) = W.obj.hom) :
    a ≫ hir.snd (hq.fst W.obj.hom) ≫ Stacks.AlgebraicGeometry.Space.retractionChartToBase B S hS hq (p' := p') W =
      Stacks.AlgebraicGeometry.Space.chartToScheme B S hS X.obj p W ≫ β := by
  apply Yoneda.fullyFaithful.map_injective
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  change yoneda.map a ≫ yoneda.map (hir.snd (hq.fst W.obj.hom)) ≫
      yoneda.map (Yoneda.fullyFaithful.preimage (hq.fst W.obj.hom ≫ p')) =
    yoneda.map (Yoneda.fullyFaithful.preimage (W.obj.hom ≫ p)) ≫ yoneda.map β
  rw [Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage,
    ← Category.assoc (yoneda.map (hir.snd _)), ← hir.w]
  simp only [Category.assoc]
  rw [hip, reassoc_of% ha]

variable {B S hS hq} in
/-- **The section `X ⟶ X'` read on the charts**: `W ≅ (W ×_X X') ×_{X'} X ⟶ W ×_X X' ⟶ T` is
`W ⟶ T₀ ⟶ T`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionInv_comp_chartToBase (hir : yoneda.relativelyRepresentable i.hom)
    (hip : i.hom ≫ p' = p ≫ yoneda.map β) (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) :
    ((Stacks.AlgebraicGeometry.Space.smallBaseChangeRetractionIso B S hS i q h hir hq).inv.app W).hom.left ≫
        hir.snd (hq.fst W.obj.hom) ≫ Stacks.AlgebraicGeometry.Space.retractionChartToBase B S hS hq (p' := p') W =
      Stacks.AlgebraicGeometry.Space.chartToScheme B S hS X.obj p W ≫ β :=
  Stacks.AlgebraicGeometry.Space.comp_snd_comp_chartToBase hir hip W _
    (CostructuredArrow.w ((Stacks.AlgebraicGeometry.Space.smallBaseChangeRetractionIso B S hS i q h hir hq).inv.app W).hom)

/-- **Restriction to `X` of a function of `T`** on a base-changed chart is its pullback along
`W ⟶ T₀ ⟶ T`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction_baseFunction (hip : i.hom ≫ p' = p ≫ yoneda.map β)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) (t : Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))) :
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq).hom.app (op W)
        (Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hq (p' := p') W t) =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.chartToScheme B S hS X.obj p W)).op
        (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t) :=
  ((congrArg (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
      ((Stacks.AlgebraicGeometry.Space.smallBaseChangeRetractionIso B S hS i q h hi.isClosedImmersion.rep hq).inv.app
        W).hom.left).op)
      (Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply B S hS (hi.isClosedImmersion.rep.snd (hq.fst W.obj.hom))
        (Stacks.AlgebraicGeometry.Space.retractionChartToBase B S hS hq (p' := p') W) t).symm).trans
    (Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply B S hS _ _ t).symm).trans
  ((congrArg (fun m => Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map m).op t)
      (Stacks.AlgebraicGeometry.Space.retractionInv_comp_chartToBase h hi.isClosedImmersion.rep hip W)).trans
    (Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply B S hS _ _ t))

/-! ### The ideal sections pulled back from `T` -/

section IdealSection

open Deformation.ComplexLift

variable (hip : i.hom ≫ p' = p ≫ yoneda.map β)

/-- A function `t` on `T` vanishing on `T₀`, pulled back to the base-changed chart `W ×_X X'`, is
a section of the ideal of `X` over `W`. -/
def _root_.Stacks.AlgebraicGeometry.Space.retractionIdealElem (t : Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))
    (ht : Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t = 0)
    (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ) :
    (Stacks.Deformation.ComplexLift.splitIdeal (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq)).val.obj W :=
  Stacks.Deformation.ComplexLift.splitIdealMk _ _ (Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hq (p' := p') W.unop t) (by
    rw [Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction_baseFunction B S hS hi h hq hip W.unop t, ht, map_zero]
    rfl)

/-- The value of `retractionIdealElem` on a chart `W` is the pullback of `t` to `W ×_X X'`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionIdealElem_val (t : Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))
    (ht : Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t = 0)
    (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ) :
    Stacks.Deformation.ComplexLift.splitIdealVal _ _ (Stacks.AlgebraicGeometry.Space.retractionIdealElem B S hS hi h hq hip t ht W) =
      Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hq (p' := p') W.unop t := rfl

/-- The sections `retractionIdealElem` are compatible with restriction along chart morphisms. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionIdealElem_restrict (t : Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))
    (ht : Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t = 0)
    {W W' : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ} (g : W ⟶ W') :
    (Stacks.Deformation.ComplexLift.splitIdeal (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq)).val.map g
        (Stacks.AlgebraicGeometry.Space.retractionIdealElem B S hS hi h hq hip t ht W) =
      Stacks.AlgebraicGeometry.Space.retractionIdealElem B S hS hi h hq hip t ht W' :=
  Stacks.Deformation.ComplexLift.splitIdealVal_injective _ _ ((Stacks.Deformation.ComplexLift.splitIdealVal_restrict _ _ _ _).trans
    (Stacks.AlgebraicGeometry.Space.retractionBaseFunction_naturality B S hS hq g.unop t))

/-- **Multiplication by a function of `T` vanishing on `T₀`**, as a morphism from `𝒪_X` to the
ideal of `X`: `a ↦ s(a) · t`. -/
def _root_.Stacks.AlgebraicGeometry.Space.retractionIdealSection (t : Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))
    (ht : Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t = 0) :
    (SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property))).val ⟶
    (SheafOfModules.forget _).obj (Stacks.Deformation.ComplexLift.splitIdeal (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
        (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq)) :=
  Stacks.Deformation.ComplexLift.splitIdealSectionHom (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq)
    (Stacks.AlgebraicGeometry.Space.retractionIdealElem B S hS hi h hq hip t ht)
    (Stacks.AlgebraicGeometry.Space.retractionIdealElem_restrict B S hS hi h hq hip t ht)

/-- The section `retractionIdealSection` sends `a` to `s(a) · t` on the chart `W`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionIdealSection_app_val (t : Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))
    (ht : Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t = 0)
    (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ) (a : (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj W) :
    Stacks.Deformation.ComplexLift.splitIdealVal _ _ ((Stacks.AlgebraicGeometry.Space.retractionIdealSection B S hS hi h hq hip t ht).app W a) =
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq).hom.app W a *
        Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hq (p' := p') W.unop t := rfl

end IdealSection

/-! ### The coefficient map of `X ⟶ T₀` -/

section Coefficient

variable (R : Type u) [CommRing R]
  (φ₀ : CommRingCat.of R ⟶ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)))

/-- **The coefficient map of `p : X ⟶ T₀`**, through a ring map `φ₀ : R ⟶ Γ(T₀)`: over a chart
`W` of `X` a scalar is sent to its pullback along `W ⟶ X ⟶ T₀`. -/
def _root_.Stacks.AlgebraicGeometry.Space.retractionCoefficientMap :
    Stacks.TensorByBaseModule.constantRingPresheaf (C := Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) R ⟶
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj where
  app W := φ₀ ≫ Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
    (Stacks.AlgebraicGeometry.Space.chartToScheme B S hS X.obj p W.unop)).op
  naturality {W W'} g := by
    ext c
    exact (Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply B S hS ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).map g.unop)
      (Stacks.AlgebraicGeometry.Space.chartToScheme B S hS X.obj p W.unop) (φ₀ c)).symm.trans
        (by rw [Stacks.AlgebraicGeometry.Space.chartToScheme_naturality]; rfl) |>.symm

/-- Over a chart `W`, the coefficient map sends `c` to the pullback of `φ₀ c` along the chart. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionCoefficientMap_app_apply (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ) (c : R) :
    ((Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀).app W).hom c =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.chartToScheme B S hS X.obj p W.unop)).op
        (φ₀ c) := rfl

end Coefficient

variable {B S hS hq} in
/-- **Pulling back a function of `T₀` to a base-changed chart through `T` or through `W`.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionBaseFunction_comp (hpb : IsPullback q.hom p' p (yoneda.map τ))
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) (y : Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀))) :
    Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hq (p' := p') W
        (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op y) =
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq).hom.app (op W)
        (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.chartToScheme B S hS X.obj p W)).op y) :=
  (Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply B S hS _ _ y).symm.trans
    ((congrArg (fun m => Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map m).op y)
      (Stacks.AlgebraicGeometry.Space.retractionChartToBase_comp hpb W)).trans (Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply B S hS _ _ y))

/-! ### The comparison `𝒪_X ⊗_R M ⟶ I` -/

section Comparison

open Deformation.ComplexLift Stacks.TensorByBaseModule

variable (hip : i.hom ≫ p' = p ≫ yoneda.map β) (R : Type u) [CommRing R]
  (φ₀ : CommRingCat.of R ⟶ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)))
  {M : Type u} [AddCommGroup M] [Module R M]
  (j : M →+ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))
  (hjβ : ∀ m, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op (j m) = 0)

/-- The family `m ↦ (a ↦ s(a) · j(m))` of morphisms from `𝒪_X` to the ideal of `X`. -/
def _root_.Stacks.AlgebraicGeometry.Space.retractionComparisonFamily (m : ModuleCat.of R M) :
    (SheafOfModules.unit (ringSheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property))).val ⟶
    (PresheafOfModules.restrictScalars (𝟙 (ringSheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property)).obj)).obj
      ((SheafOfModules.forget (ringSheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property))).obj
        (Stacks.Deformation.ComplexLift.splitIdeal (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
          (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq))) :=
  Stacks.AlgebraicGeometry.Space.retractionIdealSection B S hS hi h hq hip (j m) (hjβ m)

/-- The underlying section of `A` of `retractionComparisonFamily m` at `x` is `s(x) · j(m)`. -/
private theorem _root_.Stacks.AlgebraicGeometry.Space.splitIdealVal_retractionComparisonFamily (m : ModuleCat.of R M)
    (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (x : (SheafOfModules.unit (ringSheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property))).val.obj W) :
    Stacks.Deformation.ComplexLift.splitIdealVal (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
        (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq)
        (((Stacks.AlgebraicGeometry.Space.retractionComparisonFamily B S hS hi h hq hip R j hjβ m).app W).hom x) =
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq).hom.app W
        (show (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj W from x) *
          Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hq (p' := p') W.unop (j m) := rfl

/-- The comparison family is additive in `m`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_add (m₁ m₂ : ModuleCat.of R M) (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (x : (SheafOfModules.unit (ringSheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property))).val.obj W) :
    ((Stacks.AlgebraicGeometry.Space.retractionComparisonFamily B S hS hi h hq hip R j hjβ (m₁ + m₂)).app W).hom x =
      ((Stacks.AlgebraicGeometry.Space.retractionComparisonFamily B S hS hi h hq hip R j hjβ m₁).app W).hom x +
        ((Stacks.AlgebraicGeometry.Space.retractionComparisonFamily B S hS hi h hq hip R j hjβ m₂).app W).hom x := by
  apply Stacks.Deformation.ComplexLift.splitIdealVal_injective (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq)
  refine (Stacks.AlgebraicGeometry.Space.splitIdealVal_retractionComparisonFamily B S hS hi h hq hip R j hjβ _ _ _).trans
    (Eq.trans ?_ (Stacks.Deformation.ComplexLift.splitIdealVal_add _ _ _ _).symm)
  rw [Stacks.AlgebraicGeometry.Space.splitIdealVal_retractionComparisonFamily B S hS hi h hq hip R j hjβ,
    Stacks.AlgebraicGeometry.Space.splitIdealVal_retractionComparisonFamily B S hS hi h hq hip R j hjβ, map_add, map_add, mul_add]

variable {R φ₀} in
/-- The comparison family is `R`-linear: `c • m` acts as multiplication by the image of `c`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_smul (hpb : IsPullback q.hom p' p (yoneda.map τ))
    (hjs : ∀ (c : R) (m : M), j (c • m) =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op (φ₀ c) * j m)
    (c : R) (m : ModuleCat.of R M) (W : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (x : (SheafOfModules.unit (ringSheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property))).val.obj W) :
    ((Stacks.AlgebraicGeometry.Space.retractionComparisonFamily B S hS hi h hq hip R j hjβ (c • m)).app W).hom x =
      ((Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀).app W).hom c •
        ((Stacks.AlgebraicGeometry.Space.retractionComparisonFamily B S hS hi h hq hip R j hjβ m).app W).hom x := by
  apply Stacks.Deformation.ComplexLift.splitIdealVal_injective (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq)
  refine (Stacks.AlgebraicGeometry.Space.splitIdealVal_retractionComparisonFamily B S hS hi h hq hip R j hjβ _ _ _).trans
    (Eq.trans ?_ (Stacks.Deformation.ComplexLift.splitIdealVal_smul _ _ _ _).symm)
  rw [Stacks.AlgebraicGeometry.Space.splitIdealVal_retractionComparisonFamily B S hS hi h hq hip R j hjβ,
    Stacks.AlgebraicGeometry.Space.retractionCoefficientMap_app_apply]
  rw [hjs, map_mul, Stacks.AlgebraicGeometry.Space.retractionBaseFunction_comp hpb W.unop]
  ring

variable {R φ₀} in
/-- **The ideal of `X` in `X'` is `𝒪_X ⊗_R M`**, given that the comparison
`a ⊗ m ↦ s(a) · j(m)` is bijective over the affine charts. -/
def _root_.Stacks.AlgebraicGeometry.Space.retractionIdealIsoOfBijective (hpb : IsPullback q.hom p' p (yoneda.map τ))
    (hjs : ∀ (c : R) (m : M), j (c • m) =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op (φ₀ c) * j m)
    (hbij : ∀ W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj,
      IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W) →
        Function.Bijective (comparisonCancelled R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
          (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (SheafOfModules.unit _)
          (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀) (ModuleCat.of R M) _
          (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily B S hS hi h hq hip R j hjβ)
          (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_add B S hS hi h hq hip R j hjβ)
          (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_smul B S hS hi h hq hip j hjβ hpb hjs) (op W))) :
    (tensorByBaseModuleOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property)
        (SheafOfModules.unit _) (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀)).obj
        (ModuleCat.of R M) ≅
      Stacks.Deformation.ComplexLift.splitIdeal (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
        (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq) :=
  tensorByBaseModuleIsoOfComparisonOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (SheafOfModules.unit _)
    (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀) (ModuleCat.of R M)
    (Stacks.Deformation.ComplexLift.splitIdeal (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq))
    (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily B S hS hi h hq hip R j hjβ)
    (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_add B S hS hi h hq hip R j hjβ)
    (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_smul B S hS hi h hq hip j hjβ hpb hjs)
    (fun W => IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W))
    (Stacks.AlgebraicGeometry.Space.generate_isAffine_chart_mem B S hS X)
    (fun W hW => (bijective_comparisonApp_iff R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (SheafOfModules.unit _)
      (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀) (ModuleCat.of R M) _ _ _ _ (op W)).mpr
      (hbij W hW))

end Comparison

/-! ### The affine charts -/

section AffineChart

open Deformation.ComplexLift Stacks.TensorByBaseModule

variable {B S hS hq} in
/-- **On an affine chart the base-changed chart is a pushout of rings**:
`Γ(W ×_X X') = Γ(W) ⊗_{Γ(T₀)} Γ(T)`, through `s` and the functions of `T`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isPushout_retractionChart (hpb : IsPullback q.hom p' p (yoneda.map τ))
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)]
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (hW : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)) :
    IsPushout (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op)
      (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Stacks.AlgebraicGeometry.Space.chartToScheme B S hS X.obj p W)).op)
      (Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hq (p' := p') W)
      ((Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq).hom.app (op W)) :=
  have : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj).obj W)) := hW
  isPushout_appTop_of_isPullback (Stacks.AlgebraicGeometry.Space.isPullback_toScheme_smallBaseChange_of_isPullback B S hS hq hpb W
    (Functor.FullyFaithful.map_preimage _ _) (Functor.FullyFaithful.map_preimage _ _))

variable (R : Type u) [CommRing R]
  (φ₀ : CommRingCat.of R ≅ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)))

variable {B S hS hq R φ₀} in
/-- The pushout square of an affine chart, with `Γ(T₀)` replaced by `R` along `φ₀`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.isPushout_retractionChart' (hpb : IsPullback q.hom p' p (yoneda.map τ))
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)]
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (hW : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)) :
    IsPushout ((Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀.hom).app (op W))
      (φ₀.hom ≫ Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op)
      ((Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq).hom.app (op W))
      (Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hq (p' := p') W) :=
  (Stacks.AlgebraicGeometry.Space.isPushout_retractionChart hpb W hW).flip.of_iso φ₀.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (φ₀.inv_hom_id_assoc _).symm)
    ((Category.comp_id _).trans (φ₀.inv_hom_id_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {B S hS hq R φ₀} in
/-- **`Γ(W ×_X X') = Γ(W) ⊗_R Γ(T)` on an affine chart `W`**, `g ⊗ t ↦ s(g) · t`. -/
def _root_.Stacks.AlgebraicGeometry.Space.retractionChartTensorIso (hpb : IsPullback q.hom p' p (yoneda.map τ))
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)]
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (hW : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)) :
    letI := coefficientAlgebraOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R
          φ₀.hom) (op W)
    letI : Algebra R (Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))) :=
      (φ₀.hom ≫ Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op).hom.toAlgebra
    CommRingCat.of ((Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj (op W) ⊗[R]
        Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))) ≅
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hq).obj.obj (op W) :=
  letI := coefficientAlgebraOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R
        φ₀.hom) (op W)
  letI : Algebra R (Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))) :=
    (φ₀.hom ≫ Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op).hom.toAlgebra
  (CommRingCat.isPushout_tensorProduct R _ _).isoIsPushout _ _
    (Stacks.AlgebraicGeometry.Space.isPushout_retractionChart' hpb W hW)

variable {B S hS hq R φ₀} in
/-- `retractionChartTensorIso` sends `g ⊗ t` to `s(g) · t`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionChartTensorIso_tmul (hpb : IsPullback q.hom p' p (yoneda.map τ))
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)]
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (hW : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W))
    (g : (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj (op W))
    (t : Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))) :
    letI := coefficientAlgebraOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R
          φ₀.hom) (op W)
    letI : Algebra R (Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))) :=
      (φ₀.hom ≫ Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op).hom.toAlgebra
    (Stacks.AlgebraicGeometry.Space.retractionChartTensorIso hpb W hW).hom (g ⊗ₜ[R] t) =
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq).hom.app (op W) g *
        Stacks.AlgebraicGeometry.Space.retractionBaseFunction B S hS hq (p' := p') W t := by
  let := coefficientAlgebraOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R
        φ₀.hom) (op W)
  let : Algebra R (Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))) :=
    (φ₀.hom ≫ Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op).hom.toAlgebra
  have hl := congrArg (fun φ => CommRingCat.Hom.hom φ g) (IsPushout.inl_isoIsPushout_hom _ _
    (CommRingCat.isPushout_tensorProduct R _ _) (Stacks.AlgebraicGeometry.Space.isPushout_retractionChart' (hq := hq) hpb W hW))
  have hr := congrArg (fun φ => CommRingCat.Hom.hom φ t) (IsPushout.inr_isoIsPushout_hom _ _
    (CommRingCat.isPushout_tensorProduct R _ _) (Stacks.AlgebraicGeometry.Space.isPushout_retractionChart' (hq := hq) hpb W hW))
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at hl hr
  rw [← hl, ← hr, ← map_mul]
  congr 1
  change g ⊗ₜ[R] t = (g ⊗ₜ[R] (1 : Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))) *
    ((1 : (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj (op W)) ⊗ₜ[R] t)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable {B S hS} in
/-- `T₀ ⟶ T ⟶ T₀` is the identity on functions. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.Γ_map_section_retraction (hβτ : β ≫ τ = 𝟙 T₀)
    (y : Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀))) :
    Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op
      (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op y) = y := by
  refine (Stacks.AlgebraicGeometry.Space.Γ_map_toScheme_comp_apply B S hS β τ y).symm.trans ?_
  rw [hβτ, CategoryTheory.Functor.map_id, op_id, Scheme.Γ.map_id]
  rfl

variable {B S hS R φ₀} in
/-- The map `j : M ⟶ Γ(T)`, `R`-linear for the `R`-algebra structure of `Γ(T)` through
`R ≅ Γ(T₀) ⟶ Γ(T)`. -/
def _root_.Stacks.AlgebraicGeometry.Space.retractionKernelLinearMap {M : Type u} [AddCommGroup M] [Module R M]
    (j : M →+ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))
    (hjs : ∀ (c : R) (m : M), j (c • m) =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op (φ₀.hom c) * j m) :
    letI : Algebra R (Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))) :=
      (φ₀.hom ≫ Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op).hom.toAlgebra
    M →ₗ[R] Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)) :=
  letI : Algebra R (Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))) :=
    (φ₀.hom ≫ Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op).hom.toAlgebra
  { toFun := j, map_add' := j.map_add, map_smul' := fun c m => hjs c m }

variable {B S hS hq R φ₀} in
/-- **The kernel of `Γ(W ×_X X') ⟶ Γ(W)` is `Γ(W) ⊗_R M` on an affine chart `W`**: the map
`g ⊗ m ↦ s(g) · j(m)` is injective, with image the kernel of the restriction `r`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionChartTensor_kernel (hip : i.hom ≫ p' = p ≫ yoneda.map β)
    (hpb : IsPullback q.hom p' p (yoneda.map τ)) (hβτ : β ≫ τ = 𝟙 T₀)
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)]
    {M : Type u} [AddCommGroup M] [Module R M]
    (j : M →+ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))
    (hjβ : ∀ m, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op (j m) = 0)
    (hjs : ∀ (c : R) (m : M), j (c • m) =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op (φ₀.hom c) * j m)
    (hjinj : Function.Injective j)
    (hjker : ∀ t, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t = 0 → ∃ m, j m = t)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (hW : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)) :
    letI := coefficientAlgebraOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R
          φ₀.hom) (op W)
    letI : Algebra R (Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))) :=
      (φ₀.hom ≫ Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op).hom.toAlgebra
    Function.Injective (fun x => (Stacks.AlgebraicGeometry.Space.retractionChartTensorIso (hq := hq) (φ₀ := φ₀) hpb W hW).hom
        ((Stacks.AlgebraicGeometry.Space.retractionKernelLinearMap (φ₀ := φ₀) j hjs).lTensor _ x)) ∧
      ∀ v, (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq).hom.app (op W) v = 0 →
        ∃ x, (Stacks.AlgebraicGeometry.Space.retractionChartTensorIso (hq := hq) (φ₀ := φ₀) hpb W hW).hom
          ((Stacks.AlgebraicGeometry.Space.retractionKernelLinearMap (φ₀ := φ₀) j hjs).lTensor _ x) = v := by
  let := coefficientAlgebraOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R
        φ₀.hom) (op W)
  let : Algebra R (Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))) :=
    (φ₀.hom ≫ Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op).hom.toAlgebra
  let jl := Stacks.AlgebraicGeometry.Space.retractionKernelLinearMap (φ₀ := φ₀) j hjs
  let βl : Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)) →ₗ[R] R :=
    { toFun := fun t => φ₀.inv (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t)
      map_add' := fun t t' => by rw [map_add, map_add]
      map_smul' := fun c t => by
        change φ₀.inv (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op
          (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op (φ₀.hom c) * t)) =
            c * φ₀.inv (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t)
        rw [map_mul, Stacks.AlgebraicGeometry.Space.Γ_map_section_retraction hβτ, map_mul, Iso.hom_inv_id_apply] }
  have he : ∀ c, βl (Algebra.linearMap R _ c) = c := fun c => by
    change φ₀.inv (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op
      (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op (φ₀.hom c))) = c
    rw [Stacks.AlgebraicGeometry.Space.Γ_map_section_retraction hβτ, Iso.hom_inv_id_apply]
  have hexact : Function.Exact jl βl := by
    intro t
    constructor
    · intro ht
      have h0 : φ₀.hom (φ₀.inv (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t)) = 0 := by
        rw [show φ₀.inv (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t) = 0 from ht,
          map_zero]
      rw [Iso.inv_hom_id_apply] at h0
      exact hjker t h0
    · rintro ⟨m, rfl⟩
      change φ₀.inv (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op (j m)) = 0
      rw [hjβ, map_zero]
  have hinjT := Stacks.SplitKernel.injective_lTensor (R := R)
    ((Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj (op W)) (j := jl) (β := βl)
    (e := Algebra.linearMap R _) hjinj hexact he
  have hexT := Stacks.SplitKernel.exact_lTensor (R := R)
    ((Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj (op W)) (j := jl) (β := βl)
    (e := Algebra.linearMap R _) hexact he
  have hFinv : ∀ a, (Stacks.AlgebraicGeometry.Space.retractionChartTensorIso (hq := hq) (φ₀ := φ₀) hpb W hW).inv
      ((Stacks.AlgebraicGeometry.Space.retractionChartTensorIso (hq := hq) (φ₀ := φ₀) hpb W hW).hom a) = a :=
    fun a => Iso.hom_inv_id_apply _ _
  have hFinv' : ∀ v, (Stacks.AlgebraicGeometry.Space.retractionChartTensorIso (hq := hq) (φ₀ := φ₀) hpb W hW).hom
      ((Stacks.AlgebraicGeometry.Space.retractionChartTensorIso (hq := hq) (φ₀ := φ₀) hpb W hW).inv v) = v :=
    fun v => Iso.inv_hom_id_apply _ _
  refine ⟨fun x₁ x₂ h12 => hinjT ?_, fun v hv => ?_⟩
  · change jl.lTensor _ x₁ = jl.lTensor _ x₂
    rw [← hFinv (jl.lTensor _ x₁)]
    exact (congrArg _ h12).trans (hFinv _)
  · have hrid : ∀ u, (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq).hom.app (op W)
        ((Stacks.AlgebraicGeometry.Space.retractionChartTensorIso (hq := hq) (φ₀ := φ₀) hpb W hW).hom u) =
        TensorProduct.rid R ((Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj (op W))
          (βl.lTensor ((Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj (op W)) u) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul g t =>
        rw [Stacks.AlgebraicGeometry.Space.retractionChartTensorIso_tmul (hq := hq) (φ₀ := φ₀) hpb W hW g t, map_mul,
          Stacks.Deformation.ComplexLift.split_app_apply _ _ (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection_comp_restriction B S hS hi h hq),
          Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction_baseFunction B S hS hi h hq hip W t,
          LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
        congr 1
        change _ = Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
          (Stacks.AlgebraicGeometry.Space.chartToScheme B S hS X.obj p W)).op (φ₀.hom (φ₀.inv
            (Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t)))
        rw [Iso.inv_hom_id_apply]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    have hu : βl.lTensor ((Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj (op W))
        ((Stacks.AlgebraicGeometry.Space.retractionChartTensorIso (hq := hq) (φ₀ := φ₀) hpb W hW).inv v) = 0 := by
      apply (TensorProduct.rid R
          ((Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj (op W))).injective
      rwa [map_zero, ← hrid, hFinv']
    obtain ⟨x, hx⟩ := (hexT _).1 hu
    exact ⟨x, (congrArg _ hx).trans (hFinv' v)⟩

variable {B S hS hq R φ₀} in
/-- **The comparison `𝒪_X(W) ⊗_R M ⟶ I(W)` is bijective on an affine chart `W`**, when `T` and
`T₀` are affine, `T₀ ⟶ T ⟶ T₀` is the identity and `j` identifies `M` with the kernel of
`Γ(T) ⟶ Γ(T₀)`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.bijective_retractionComparison (hip : i.hom ≫ p' = p ≫ yoneda.map β)
    (hpb : IsPullback q.hom p' p (yoneda.map τ)) (hβτ : β ≫ τ = 𝟙 T₀)
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)]
    {M : Type u} [AddCommGroup M] [Module R M]
    (j : M →+ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))
    (hjβ : ∀ m, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op (j m) = 0)
    (hjs : ∀ (c : R) (m : M), j (c • m) =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op (φ₀.hom c) * j m)
    (hjinj : Function.Injective j)
    (hjker : ∀ t, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t = 0 → ∃ m, j m = t)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (hW : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)) :
    Function.Bijective (comparisonCancelled R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (SheafOfModules.unit _)
      (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀.hom) (ModuleCat.of R M) _
      (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily B S hS hi h hq hip R j hjβ)
      (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_add B S hS hi h hq hip R j hjβ)
      (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_smul B S hS hi h hq hip j hjβ hpb hjs) (op W)) := by
  obtain ⟨hinj, hsurj⟩ := Stacks.AlgebraicGeometry.Space.retractionChartTensor_kernel hi h hip hpb hβτ j hjβ hjs hjinj hjker W hW
  let := coefficientAlgebraOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R
        φ₀.hom) (op W)
  let : Algebra R (Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))) :=
    (φ₀.hom ≫ Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op).hom.toAlgebra
  let := sectionsModuleOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property)
    (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀.hom)
    (SheafOfModules.unit (ringSheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property))).val (op W)
  let eQ : (SheafOfModules.unit (ringSheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property))).val.obj (op W) ≃ₗ[R]
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj (op W) :=
    { toFun := fun x => x, invFun := fun x => x, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let castL := TensorProduct.congr eQ (LinearEquiv.refl R M)
  have key : ∀ t, Stacks.Deformation.ComplexLift.splitIdealVal (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq)
      (comparisonCancelled R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (SheafOfModules.unit _)
        (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀.hom) (ModuleCat.of R M) _
        (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily B S hS hi h hq hip R j hjβ)
        (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_add B S hS hi h hq hip R j hjβ)
        (Stacks.AlgebraicGeometry.Space.retractionComparisonFamily_smul B S hS hi h hq hip j hjβ hpb hjs) (op W) t) =
      (Stacks.AlgebraicGeometry.Space.retractionChartTensorIso (hq := hq) (φ₀ := φ₀) hpb W hW).hom
        ((Stacks.AlgebraicGeometry.Space.retractionKernelLinearMap (φ₀ := φ₀) j hjs).lTensor _ (castL t)) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x m => exact (Stacks.AlgebraicGeometry.Space.retractionChartTensorIso_tmul (hq := hq) (φ₀ := φ₀) hpb W hW x (j m)).symm
    | add a b ha hb =>
      rw [map_add, map_add, map_add, map_add, ← ha, ← hb]
      rfl
  refine ⟨fun t₁ t₂ h12 => castL.injective (hinj ?_), fun y => ?_⟩
  · have h' := congrArg (Stacks.Deformation.ComplexLift.splitIdealVal (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq)) h12
    rwa [key, key] at h'
  · obtain ⟨x, hx⟩ := hsurj _ (Stacks.Deformation.ComplexLift.splitIdealVal_mem (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq)
      (show (Stacks.Deformation.ComplexLift.splitIdeal (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
        (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq)).val.obj (op W) from y))
    refine ⟨castL.symm x, Stacks.Deformation.ComplexLift.splitIdealVal_injective (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq) ?_⟩
    rwa [key, LinearEquiv.apply_symm_apply]

variable {B S hS hq R φ₀} in
/-- **The ideal of `X` in `X'` is `𝒪_X ⊗_R M`** (Stacks 0DLL, the identification of the ideal of
`X₀ ⊂ X_V` with `𝒪_{X₀} ⊗_k V`): for `X ⟶ X' ⟶ X` the base change of `T₀ ⟶ T ⟶ T₀` with `T`,
`T₀` affine, and `j : M ⟶ Γ(T)` an `R`-linear isomorphism onto the kernel of `Γ(T) ⟶ Γ(T₀)`. -/
def _root_.Stacks.AlgebraicGeometry.Space.retractionIdealIso (hip : i.hom ≫ p' = p ≫ yoneda.map β)
    (hpb : IsPullback q.hom p' p (yoneda.map τ)) (hβτ : β ≫ τ = 𝟙 T₀)
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)]
    {M : Type u} [AddCommGroup M] [Module R M]
    (j : M →+ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))
    (hjβ : ∀ m, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op (j m) = 0)
    (hjs : ∀ (c : R) (m : M), j (c • m) =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op (φ₀.hom c) * j m)
    (hjinj : Function.Injective j)
    (hjker : ∀ t, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t = 0 → ∃ m, j m = t) :
    (tensorByBaseModuleOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
        (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property)
        (SheafOfModules.unit _) (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀.hom)).obj
        (ModuleCat.of R M) ≅
      Stacks.Deformation.ComplexLift.splitIdeal (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
        (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq) :=
  Stacks.AlgebraicGeometry.Space.retractionIdealIsoOfBijective B S hS hi h hq hip j hjβ hpb hjs
    (fun W hW => Stacks.AlgebraicGeometry.Space.bijective_retractionComparison hi h hip hpb hβτ j hjβ hjs hjinj hjker W hW)

variable {B S hS hq R φ₀} in
/-- **The ideal of `X` in `X'` has square zero on an affine chart** when the kernel of
`Γ(T) ⟶ Γ(T₀)` has. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.retractionChart_mul_eq_zero (hip : i.hom ≫ p' = p ≫ yoneda.map β)
    (hpb : IsPullback q.hom p' p (yoneda.map τ)) (hβτ : β ≫ τ = 𝟙 T₀)
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)]
    {M : Type u} [AddCommGroup M] [Module R M]
    (j : M →+ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))
    (hjβ : ∀ m, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op (j m) = 0)
    (hjs : ∀ (c : R) (m : M), j (c • m) =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op (φ₀.hom c) * j m)
    (hjinj : Function.Injective j)
    (hjker : ∀ t, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t = 0 → ∃ m, j m = t)
    (hjsq : ∀ m m', j m * j m' = 0)
    (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)
    (hW : IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W))
    (a b : (Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hq).obj.obj (op W))
    (ha : (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq).hom.app (op W) a = 0)
    (hb : (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq).hom.app (op W) b = 0) :
    a * b = 0 := by
  obtain ⟨-, hsurj⟩ := Stacks.AlgebraicGeometry.Space.retractionChartTensor_kernel hi h hip hpb hβτ j hjβ hjs hjinj hjker W hW
  let := coefficientAlgebraOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
    (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property) (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R
        φ₀.hom) (op W)
  let : Algebra R (Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T))) :=
    (φ₀.hom ≫ Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op).hom.toAlgebra
  obtain ⟨x, rfl⟩ := hsurj a ha
  obtain ⟨y, rfl⟩ := hsurj b hb
  rw [← map_mul]
  suffices h0 : ∀ x y : (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property).obj.obj (op W) ⊗[R] M,
      (Stacks.AlgebraicGeometry.Space.retractionKernelLinearMap (φ₀ := φ₀) j hjs).lTensor _ x *
        (Stacks.AlgebraicGeometry.Space.retractionKernelLinearMap (φ₀ := φ₀) j hjs).lTensor _ y = 0 by
    rw [h0, map_zero]
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [map_add, add_mul, hx, hx', add_zero]
  | tmul g m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [map_add, mul_add, hy, hy', add_zero]
    | tmul g' m' =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      change (g * g') ⊗ₜ[R] (j m * j m') = 0
      rw [hjsq, TensorProduct.tmul_zero]

/-- **A section of a sheaf of rings on the small étale site vanishing on every affine chart is
zero.** -/
theorem _root_.Stacks.AlgebraicGeometry.Space.eq_zero_of_isAffine_restrict
    (A : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) CommRingCat.{u}) (U : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ)
    (z : A.obj.obj U)
    (hz : ∀ (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) (e : W ⟶ U.unop),
      IsAffine ((Stacks.AlgebraicGeometry.Space.SmallEtale.toOver B S hS X.obj ⋙ Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W) →
        A.obj.map e.op z = 0) :
    z = 0 := by
  have hsh : Presieve.IsSheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
      (A.obj ⋙ CategoryTheory.forget CommRingCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      ((sheafCompose _ (CategoryTheory.forget CommRingCat.{u})).obj A).property
  refine hsh.isSeparated _ (Stacks.AlgebraicGeometry.Space.generate_isAffine_chart_mem B S hS X U.unop) (fun _ _ _ => 0) z 0 ?_ ?_
  · rintro V f ⟨W, g, e, hW, rfl⟩
    change A.obj.map (g ≫ e).op z = 0
    rw [op_comp, Functor.map_comp, CommRingCat.comp_apply, hz W e hW, map_zero]
  · intro V f _
    exact map_zero (A.obj.map f.op).hom

variable {B S hS hq R φ₀} in
/-- **The ideal of `X` in `X'` has square zero** when the kernel of `Γ(T) ⟶ Γ(T₀)` has. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickeningRetraction_mul_eq_zero (hip : i.hom ≫ p' = p ≫ yoneda.map β)
    (hpb : IsPullback q.hom p' p (yoneda.map τ)) (hβτ : β ≫ τ = 𝟙 T₀)
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)]
    {M : Type u} [AddCommGroup M] [Module R M]
    (j : M →+ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))
    (hjβ : ∀ m, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op (j m) = 0)
    (hjs : ∀ (c : R) (m : M), j (c • m) =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op (φ₀.hom c) * j m)
    (hjinj : Function.Injective j)
    (hjker : ∀ t, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t = 0 → ∃ m, j m = t)
    (hjsq : ∀ m m', j m * j m' = 0)
    (U : (Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj)ᵒᵖ) (a b : (Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hq).obj.obj U)
    (ha : (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq).hom.app U a = 0)
    (hb : (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq).hom.app U b = 0) :
    a * b = 0 := by
  have hres : ∀ (W : Stacks.AlgebraicGeometry.Space.SmallEtale B S hS X.obj) (e : W ⟶ U.unop)
      (c : (Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hq).obj.obj U),
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq).hom.app U c = 0 →
        (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq).hom.app (op W)
          ((Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hq).obj.map e.op c) = 0 := by
    intro W e c hc
    change ((Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hq).obj.map e.op ≫
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq).hom.app (op W)) c = 0
    rw [(Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq).hom.naturality, CommRingCat.comp_apply,
      hc, map_zero]
  refine Stacks.AlgebraicGeometry.Space.eq_zero_of_isAffine_restrict B S hS (Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hq) U _
    (fun W e hW => ?_)
  rw [map_mul]
  exact Stacks.AlgebraicGeometry.Space.retractionChart_mul_eq_zero hi h hip hpb hβτ j hjβ hjs hjinj hjker hjsq W hW _ _
    (hres W e a ha) (hres W e b hb)

variable {B S hS hq R φ₀} in
/-- **The structure sheaf of `X'` on the site of `X` is the trivial square-zero extension
`𝒪_X[𝒪_X ⊗_R M]`**, compatibly with restriction to `X`
(`AlgebraicGeometry.Space.thickeningRetractionRingIso_hom_comp`). -/
def _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionRingIso (hip : i.hom ≫ p' = p ≫ yoneda.map β)
    (hpb : IsPullback q.hom p' p (yoneda.map τ)) (hβτ : β ≫ τ = 𝟙 T₀)
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)]
    {M : Type u} [AddCommGroup M] [Module R M]
    (j : M →+ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))
    (hjβ : ∀ m, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op (j m) = 0)
    (hjs : ∀ (c : R) (m : M), j (c • m) =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op (φ₀.hom c) * j m)
    (hjinj : Function.Injective j)
    (hjker : ∀ t, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t = 0 → ∃ m, j m = t)
    (hjsq : ∀ m m', j m * j m' = 0) :
    Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hq ≅ Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySite (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj
        X.property)
      ((tensorByBaseModuleOfHom R (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj)
          (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property)
        (SheafOfModules.unit _) (Stacks.AlgebraicGeometry.Space.retractionCoefficientMap B S hS (p := p) R φ₀.hom)).obj
        (ModuleCat.of R M)) :=
  (Stacks.Deformation.ComplexLift.splitSqZeroExtIso (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq)
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection_comp_restriction B S hS hi h hq)
      (Stacks.AlgebraicGeometry.Space.thickeningRetraction_mul_eq_zero hi h hip hpb hβτ j hjβ hjs hjinj hjker hjsq)).symm ≪≫
    Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteMapIso (Stacks.AlgebraicGeometry.Space.retractionIdealIso hi h hip hpb hβτ j hjβ hjs hjinj hjker).symm

variable {B S hS hq R φ₀} in
/-- The isomorphism `q_*𝒪_{X'} ≅ 𝒪_X[𝒪_X ⊗_R M]` carries restriction to `X` to the projection. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionRingIso_hom_comp (hip : i.hom ≫ p' = p ≫ yoneda.map β)
    (hpb : IsPullback q.hom p' p (yoneda.map τ)) (hβτ : β ≫ τ = 𝟙 T₀)
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)]
    [IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T₀)]
    {M : Type u} [AddCommGroup M] [Module R M]
    (j : M →+ Scheme.Γ.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))
    (hjβ : ∀ m, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op (j m) = 0)
    (hjs : ∀ (c : R) (m : M), j (c • m) =
      Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map τ).op (φ₀.hom c) * j m)
    (hjinj : Function.Injective j)
    (hjker : ∀ t, Scheme.Γ.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map β).op t = 0 → ∃ m, j m = t)
    (hjsq : ∀ m m', j m * j m' = 0) :
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionRingIso hi h hip hpb hβτ j hjβ hjs hjinj hjker hjsq).hom ≫
        Stacks.Deformation.ComplexLift.sqZeroExtSheafAnySiteProj _ =
      Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq :=
  (Iso.inv_comp_eq _).2 (Stacks.Deformation.ComplexLift.splitSqZeroExtIso_hom_comp (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection B S hS hq)
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq)
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionSection_comp_restriction B S hS hi h hq)
      (Stacks.AlgebraicGeometry.Space.thickeningRetraction_mul_eq_zero hi h hip hpb hβτ j hjβ hjs hjinj hjker hjsq)).symm

end AffineChart

/-! ### Back on the site of `X'` -/

section Transpose

/-- Transposing an isomorphism under an equivalence gives an isomorphism. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.equivalence_isIso_homEquiv {C D : Type*} [Category* C] [Category* D] (E : C ≌ D) {P : C}
    {R : D} (f : E.functor.obj P ⟶ R) (hf : IsIso f) : IsIso (E.toAdjunction.homEquiv P R f) := by
  rw [Adjunction.homEquiv_unit]
  infer_instance

/-- A transpose followed by `G.map π` is `s` as soon as `y ≫ π` is the transpose of `s`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.adjunction_homEquiv_comp_map_eq {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {P : C} {R Q : D} (y : F.obj P ⟶ R) (π : R ⟶ Q)
    (s : P ⟶ G.obj Q) (hy : y ≫ π = (adj.homEquiv P Q).symm s) :
    adj.homEquiv P R y ≫ G.map π = s := by
  rw [← Adjunction.homEquiv_naturality_right, hy, Equiv.apply_symm_apply]

variable {Rr : Sheaf (Stacks.AlgebraicGeometry.Space.SmallEtale.topology B S hS X.obj) CommRingCat.{u}}

/-- **The structure sheaf of `X'` on its own site from its restriction to the charts of `X`**:
an isomorphism `y : q_* 𝒪_{X'} ≅ Rr` on the site of `X` transposes, under the Comparison Lemma
equivalence `AlgebraicGeometry.Space.thickeningRetractionEquivalence`, to an isomorphism
`𝒪_{X'} ≅ i^* Rr` on the site of `X'` (`i^*` restriction along chart base change along `i`). -/
def _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionTranspose (y : Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hq ≅ Rr) :
    Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X'.obj X'.property ≅
      (Stacks.AlgebraicGeometry.Space.thickeningRetractionEquivalence B S hS hi h hq CommRingCat.{u}).functor.obj Rr :=
  haveI := Stacks.AlgebraicGeometry.Space.equivalence_isIso_homEquiv
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionEquivalence B S hS hi h hq CommRingCat.{u}).symm
    (P := Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X'.obj X'.property) (R := Rr) y.hom (Iso.isIso_hom y)
  asIso
    (((Stacks.AlgebraicGeometry.Space.thickeningRetractionEquivalence B S hS hi h hq CommRingCat.{u}).symm.toAdjunction.homEquiv
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X'.obj X'.property) Rr) y.hom)

/-- **The transpose is compatible with the structure maps**: if `y` carries the restriction
`q_* 𝒪_{X'} ⟶ 𝒪_X` to `π : Rr ⟶ 𝒪_X`, then its transpose followed by `i^* π` is the structure map
`𝒪_{X'} ⟶ i^* 𝒪_X` of chart base change along `i`. -/
theorem _root_.Stacks.AlgebraicGeometry.Space.thickeningRetractionTranspose_hom_comp (y : Stacks.AlgebraicGeometry.Space.thickeningRetractionRing B S hS hq ≅ Rr)
    (π : Rr ⟶ Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property)
    (hπ : y.hom ≫ π = Stacks.AlgebraicGeometry.Space.thickeningRetractionRestriction B S hS hi h hq) :
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionTranspose B S hS hi h hq y).hom ≫
        (Stacks.AlgebraicGeometry.Space.thickeningRetractionEquivalence B S hS hi h hq CommRingCat.{u}).functor.map π =
      Stacks.AlgebraicGeometry.Space.smallBaseChangeSharpCommRingCat B S hS i hi.isClosedImmersion.rep :=
  Stacks.AlgebraicGeometry.Space.adjunction_homEquiv_comp_map_eq
    (Stacks.AlgebraicGeometry.Space.thickeningRetractionEquivalence B S hS hi h hq CommRingCat.{u}).symm.toAdjunction y.hom π
    (Stacks.AlgebraicGeometry.Space.smallBaseChangeSharpCommRingCat B S hS i hi.isClosedImmersion.rep)
    (hπ.trans (Stacks.AlgebraicGeometry.Space.thickeningRetractionEquivalence_homEquiv_symm B S hS hi h hq CommRingCat.{u}
      (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X'.obj X'.property) (Stacks.AlgebraicGeometry.Space.structureSheaf B S hS X.obj X.property)
      (Stacks.AlgebraicGeometry.Space.smallBaseChangeSharpCommRingCat B S hS i hi.isClosedImmersion.rep)).symm)

end Transpose

end AlgebraicGeometry.Space

end
