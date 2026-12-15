module

public import StacksFrontier.AlgebraicGeometry.DeRham.LogPoles.LogResidueSequence
public import StacksCore.Tactic.StacksAttribute

/-!
# The de Rham complex of log poles

Let `f : X ⟶ S` be a morphism of schemes and let `Y ⊆ X` be an effective Cartier divisor, cut out
by `I`, for which the de Rham complex of log poles is defined ([Stacks, Tag 0FMV],
`AlgebraicGeometry.Scheme.Hom.HasLogPolesDeRhamComplex`). [Stacks, Tag 0FUA] names the complex
`Ω^•_{X/S}(log Y)` of [Stacks, Tag 0FMW] the *de Rham complex of log poles for `Y ⊆ X` over `S`*.
This file constructs it as a complex of sheaves of `f⁻¹𝒪_S`-modules on `X`, in the category in
which the relative de Rham complex `AlgebraicGeometry.Scheme.Hom.deRhamComplex` lives.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.logDBaseHom`: the differential
  `Ω^p_{X/S}(log Y) ⟶ Ω^{p+1}_{X/S}(log Y)`, as a morphism of sheaves of `f⁻¹𝒪_S`-modules.
* `AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPoles`: the de Rham complex of log poles
  `Ω^•_{X/S}(log Y)`.
* `AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPolesInclusion`: the inclusion
  `Ω^•_{X/S} ⟶ Ω^•_{X/S}(log Y)` of the forms with no pole, a monomorphism of complexes
  (`AlgebraicGeometry.Scheme.Hom.mono_deRhamComplexLogPolesInclusion`).
* `AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPolesAbIso`: forgetting the module structure gives
  the complex of abelian sheaves `AlgebraicGeometry.Scheme.Hom.logDeRhamComplex` of the residue
  sequence `AlgebraicGeometry.Scheme.Hom.logResidueShortComplex_shortExact` ([Stacks, Tag 0FMW]).
* `AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPolesInt`: the same complex indexed by `ℤ`, in the
  shape of `AlgebraicGeometry.SheafOfModules.deRhamComplexInt`, with its inclusion
  `AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPolesIntInclusion`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.logD_baseSMul`: the differential is `f⁻¹𝒪_S`-linear.

On an open `U` carrying a trivialization of the ideal sheaf with local equation `t`, write
`ω + dlog t ∧ η` for the section `Stacks.Divisors.IdealTrivialization.logPolesChartForm`:

* `Stacks.Divisors.IdealTrivialization.exists_map_eq_logPolesChartForm`: every local section is,
  near every point, of the form `ω + dlog t ∧ η`;
* `Stacks.Divisors.IdealTrivialization.logPolesFormsInclusion_eq_logPolesChartForm`: the forms
  with no pole are the `ω + dlog t ∧ 0`;
* `Stacks.Divisors.IdealTrivialization.logPolesChartForm_eq_zero_iff`: `ω + dlog t ∧ η = 0`
  exactly when `t ω + dt ∧ η = 0`, the relations of the pair model
  `Stacks.LogPoles.deRhamComplexLogPoles` of the affine case;
* `Stacks.Divisors.IdealTrivialization.logD_logPolesChartForm`: the differential is
  `d(ω + dlog t ∧ η) = dω - dlog t ∧ dη`, the differential `(ω, η) ↦ (dω, -dη)` of the pair model;
* `Stacks.Divisors.IdealTrivialization.logRes_logPolesChartForm`: the residue is `η|_Y`.

## References

* [Stacks Project, Tag 0FUA](https://stacks.math.columbia.edu/tag/0FUA)
* [Stacks Project, Tag 0FMW](https://stacks.math.columbia.edu/tag/0FMW)
* [Stacks Project, Tag 0FMV](https://stacks.math.columbia.edu/tag/0FMV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Perfect.AbelianFraction

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The ring sheaf `f⁻¹𝒪_S` over which `Ω^•_{X/S}` is a complex. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Hom.baseRingSheaf : Sheaf (Opens.grothendieckTopology X.carrier) RingCat.{u} :=
  Stacks.AlgebraicGeometry.SheafOfModules.underlyingRingSheaf
    ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf)

/-- The structural map `f⁻¹𝒪_S ⟶ 𝒪_X`, on the underlying sheaves of rings. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Hom.baseRingHom : Stacks.AlgebraicGeometry.Scheme.Hom.baseRingSheaf f ⟶ X.ringCatSheaf :=
  Stacks.AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := Stacks.AlgebraicGeometry.inverseImageStructureMap f)

/-- A local section of `f⁻¹𝒪_S`, read as a local function on `X` through the structural map. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Hom.baseFn {V : X.Opens} (s : (Stacks.AlgebraicGeometry.Scheme.Hom.baseRingSheaf f).obj.obj (op V)) : Γ(X, V) :=
  (Stacks.AlgebraicGeometry.Scheme.Hom.baseRingHom f).hom.app (op V) s

/-- The relative de Rham differential is `f⁻¹𝒪_S`-linear on sections. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamD_baseSMul (p : ℕ) (V : X.Opens) (s : (Stacks.AlgebraicGeometry.Scheme.Hom.baseRingSheaf f).obj.obj (op V))
    (β : Γ(Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (p : ℤ), V)) :
    Stacks.AlgebraicGeometry.Scheme.Hom.deRhamD f p V (Stacks.AlgebraicGeometry.Scheme.Hom.baseFn f s • β) = Stacks.AlgebraicGeometry.Scheme.Hom.baseFn f s • Stacks.AlgebraicGeometry.Scheme.Hom.deRhamD f p V β :=
  (((Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplex f).d p (p + 1)).val.app (op V)).hom.map_smul s β

variable {f}

/-- `d s ∧ β = 0` for a local section `s` of `f⁻¹𝒪_S`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.exactWedge_baseFn (p : ℕ) (V : X.Opens) (s : (Stacks.AlgebraicGeometry.Scheme.Hom.baseRingSheaf f).obj.obj (op V))
    (β : Γ(Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (p : ℤ), V)) :
    Stacks.AlgebraicGeometry.Scheme.Hom.exactWedge f p V (Stacks.AlgebraicGeometry.Scheme.Hom.baseFn f s) β = 0 := by
  have h := Stacks.AlgebraicGeometry.Scheme.Hom.deRhamD_baseSMul f p V s β
  rwa [Stacks.AlgebraicGeometry.Scheme.Hom.deRhamD_smul, add_eq_right] at h

/-- The structural map commutes with restriction to a smaller open. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.baseFn_res {V V' : X.Opens} (h : V' ≤ V) (s : (Stacks.AlgebraicGeometry.Scheme.Hom.baseRingSheaf f).obj.obj (op V)) :
    X.presheaf.map (homOfLE h).op (Stacks.AlgebraicGeometry.Scheme.Hom.baseFn f s) =
      Stacks.AlgebraicGeometry.Scheme.Hom.baseFn f ((Stacks.AlgebraicGeometry.Scheme.Hom.baseRingSheaf f).obj.map (homOfLE h).op s) :=
  (ConcreteCategory.congr_hom ((Stacks.AlgebraicGeometry.Scheme.Hom.baseRingHom f).hom.naturality (homOfLE h).op) s).symm

variable {I : X.IdealSheafData} (hI : Stacks.Divisors.IsEffectiveCartierDivisor I)
  (hlog : (Stacks.AlgebraicGeometry.Scheme.Hom.HasLogPolesDeRhamComplex f I))

/-- **The differential of forms with logarithmic poles is `f⁻¹𝒪_S`-linear.** -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.logD_baseSMul {p : ℕ} {W : X.Opens} (s : (Stacks.AlgebraicGeometry.Scheme.Hom.baseRingSheaf f).obj.obj (op W))
    (φ : (Stacks.AlgebraicGeometry.Scheme.Hom.logPolesForms f I p).val.obj (op W)) :
    Stacks.AlgebraicGeometry.Scheme.Hom.logD hI hlog ((show X.ringCatSheaf.obj.obj (op W) from Stacks.AlgebraicGeometry.Scheme.Hom.baseFn f s) • φ) =
      (show X.ringCatSheaf.obj.obj (op W) from Stacks.AlgebraicGeometry.Scheme.Hom.baseFn f s) • Stacks.AlgebraicGeometry.Scheme.Hom.logD hI hlog φ := by
  refine Stacks.AlgebraicGeometry.Scheme.Hom.logD_eq hI hlog _ _ fun W' hW' b V' hV' a => ?_
  have key := Stacks.AlgebraicGeometry.Scheme.Hom.leibnizRel_logDValue hI hlog φ hW' b V' hV' a
  rw [Stacks.AlgebraicGeometry.Scheme.Hom.leibnizRHS] at key
  have hres : X.presheaf.map (homOfLE hV').op (X.presheaf.map (homOfLE hW').op (Stacks.AlgebraicGeometry.Scheme.Hom.baseFn f s)) =
      X.presheaf.map (homOfLE (hV'.trans hW')).op (Stacks.AlgebraicGeometry.Scheme.Hom.baseFn f s) := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [Stacks.AlgebraicGeometry.Scheme.Hom.logEval_smul_left, Stacks.AlgebraicGeometry.Scheme.Hom.logEval_logD, Stacks.AlgebraicGeometry.Scheme.Hom.forms_map_smul, hres, Stacks.AlgebraicGeometry.Scheme.Hom.leibnizRHS,
    Stacks.AlgebraicGeometry.Scheme.Hom.logEval_smul_left, Stacks.AlgebraicGeometry.Scheme.Hom.logEval_smul_left, Stacks.AlgebraicGeometry.Scheme.Hom.baseFn_res, Stacks.AlgebraicGeometry.Scheme.Hom.deRhamD_smul, Stacks.AlgebraicGeometry.Scheme.Hom.exactWedge_baseFn,
    zero_add, Stacks.AlgebraicGeometry.Scheme.Hom.exactWedge_smul_right, smul_comm, key]
  module

/-! ### The complex of sheaves of `f⁻¹𝒪_S`-modules -/

variable (f I)

/-- The sheaf `Ω^p_{X/S}(log Y)`, read as a sheaf of `f⁻¹𝒪_S`-modules along the structural map. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Hom.logPolesFormsBase (p : ℕ) : _root_.SheafOfModules.{u} (Stacks.AlgebraicGeometry.Scheme.Hom.baseRingSheaf f) :=
  (_root_.SheafOfModules.restrictScalars (Stacks.AlgebraicGeometry.Scheme.Hom.baseRingHom f)).obj (Stacks.AlgebraicGeometry.Scheme.Hom.logPolesForms f I p)

/-- **The differential `d : Ω^p_{X/S}(log Y) ⟶ Ω^{p+1}_{X/S}(log Y)`**, a morphism of sheaves of
`f⁻¹𝒪_S`-modules. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.logDBaseHom (p : ℕ) : Stacks.AlgebraicGeometry.Scheme.Hom.logPolesFormsBase f I p ⟶ Stacks.AlgebraicGeometry.Scheme.Hom.logPolesFormsBase f I (p + 1) :=
  ⟨PresheafOfModules.homMk (Stacks.AlgebraicGeometry.Scheme.Hom.logDPresheafHom f I hI hlog p) fun W s φ =>
    Stacks.AlgebraicGeometry.Scheme.Hom.logD_baseSMul hI hlog (W := W.unop) s φ⟩

/-- On sections the differential is `AlgebraicGeometry.Scheme.Hom.logD`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.logDBaseHom_app (p : ℕ) (W : X.Opens) (φ : (Stacks.AlgebraicGeometry.Scheme.Hom.logPolesForms f I p).val.obj (op W)) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.logDBaseHom f I hI hlog p).val.app (op W) φ = Stacks.AlgebraicGeometry.Scheme.Hom.logD hI hlog φ :=
  rfl

/-- `d ∘ d = 0`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.logDBaseHom_comp_logDBaseHom (p : ℕ) :
    Stacks.AlgebraicGeometry.Scheme.Hom.logDBaseHom f I hI hlog p ≫ Stacks.AlgebraicGeometry.Scheme.Hom.logDBaseHom f I hI hlog (p + 1) = 0 := by
  refine _root_.SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W =>
    ModuleCat.hom_ext (LinearMap.ext fun φ => ?_))
  exact Stacks.AlgebraicGeometry.Scheme.Hom.logD_logD hI hlog (W := W.unop) φ

/-- **The de Rham complex of log poles** `Ω^•_{X/S}(log Y)` for a
morphism of schemes `f : X ⟶ S` and an effective Cartier divisor `Y ⊆ X`, cut out by `I`, for
which the de Rham complex of log poles is defined ([Stacks, Tag 0FMV]): the complex of sheaves
of `f⁻¹𝒪_S`-modules on `X` constructed in [Stacks, Tag 0FMW]. -/
@[stacks 0FUA "the complex of sheaves of f⁻¹𝒪_S-modules on X, for an arbitrary morphism of \
schemes and an arbitrary effective Cartier divisor for which the de Rham complex of log poles is \
defined (0FMV)"]
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPoles :
    CochainComplex (_root_.SheafOfModules.{u} (Stacks.AlgebraicGeometry.Scheme.Hom.baseRingSheaf f)) ℕ :=
  CochainComplex.of (Stacks.AlgebraicGeometry.Scheme.Hom.logPolesFormsBase f I) (Stacks.AlgebraicGeometry.Scheme.Hom.logDBaseHom f I hI hlog)
    (Stacks.AlgebraicGeometry.Scheme.Hom.logDBaseHom_comp_logDBaseHom f I hI hlog)

/-- The degree-`p` term is `Ω^p_{X/S}(log Y)`, read as a sheaf of `f⁻¹𝒪_S`-modules. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPoles_X (p : ℕ) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPoles f I hI hlog).X p = Stacks.AlgebraicGeometry.Scheme.Hom.logPolesFormsBase f I p :=
  rfl

/-- The differential out of degree `p` is `AlgebraicGeometry.Scheme.Hom.logDBaseHom`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPoles_d (p : ℕ) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPoles f I hI hlog).d p (p + 1) = Stacks.AlgebraicGeometry.Scheme.Hom.logDBaseHom f I hI hlog p :=
  CochainComplex.of_d _ _ p

/-- **The forms with no pole form a subcomplex**: the inclusion `Ω^•_{X/S} ⟶ Ω^•_{X/S}(log Y)`
is a map of complexes of sheaves of `f⁻¹𝒪_S`-modules. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPolesInclusion : (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplex f) ⟶ Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPoles f I hI hlog where
  f p := (_root_.SheafOfModules.restrictScalars (Stacks.AlgebraicGeometry.Scheme.Hom.baseRingHom f)).map (Stacks.AlgebraicGeometry.Scheme.Hom.logPolesFormsInclusion f I p)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPoles_d]
    refine _root_.SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W =>
      ModuleCat.hom_ext (LinearMap.ext fun ω => ?_))
    exact Stacks.AlgebraicGeometry.Scheme.Hom.logD_logPolesFormsInclusion hI hlog (W := W.unop) ω

/-- In degree `p` the inclusion is `AlgebraicGeometry.Scheme.Hom.logPolesFormsInclusion`. -/
theorem _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPolesInclusion_f (p : ℕ) :
    (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPolesInclusion f I hI hlog).f p =
      (_root_.SheafOfModules.restrictScalars (Stacks.AlgebraicGeometry.Scheme.Hom.baseRingHom f)).map
        (Stacks.AlgebraicGeometry.Scheme.Hom.logPolesFormsInclusion f I p) :=
  rfl

/-- The forms with no pole are a subcomplex: the inclusion is a monomorphism of complexes of
sheaves of `f⁻¹𝒪_S`-modules. -/
instance _root_.Stacks.AlgebraicGeometry.Scheme.Hom.mono_deRhamComplexLogPolesInclusion :
    Mono (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPolesInclusion f I hI hlog) := by
  refine HomologicalComplex.mono_of_mono_f _ fun p => ?_
  have hmono : Mono (Stacks.AlgebraicGeometry.Scheme.Hom.logInclusionMap f I hI hlog) :=
    (Stacks.AlgebraicGeometry.Scheme.Hom.logResidueShortComplex_shortExact f I hI hlog).mono_f
  have hp : Mono ((HomologicalComplex.eval _ _ p).map (Stacks.AlgebraicGeometry.Scheme.Hom.logInclusionMap f I hI hlog)) :=
    inferInstance
  exact (_root_.SheafOfModules.toSheaf (Stacks.AlgebraicGeometry.Scheme.Hom.baseRingSheaf f)).mono_of_mono_map hp

/-- Forgetting the `f⁻¹𝒪_S`-module structure, the de Rham complex of log poles is the complex of
sheaves of abelian groups `AlgebraicGeometry.Scheme.Hom.logDeRhamComplex` of [Stacks, Tag 0FMW]. -/
def _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPolesAbIso :
    ((_root_.SheafOfModules.toSheaf (Stacks.AlgebraicGeometry.Scheme.Hom.baseRingSheaf f)).mapHomologicalComplex _).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPoles f I hI hlog) ≅ Stacks.AlgebraicGeometry.Scheme.Hom.logDeRhamComplex f I hI hlog :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun i j hij => by
    obtain rfl : i + 1 = j := hij
    simp only [Iso.refl_hom, Functor.mapHomologicalComplex_obj_d, Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPoles_d,
      Stacks.AlgebraicGeometry.Scheme.Hom.logDeRhamComplex_d]
    rfl

/-- The de Rham complex of log poles, extended by zero to a complex indexed by `ℤ`, in the shape
of `AlgebraicGeometry.SheafOfModules.deRhamComplexInt`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPolesInt :
    CochainComplex (_root_.SheafOfModules.{u} (Stacks.AlgebraicGeometry.Scheme.Hom.baseRingSheaf f)) ℤ :=
  (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPoles f I hI hlog).extend ComplexShape.embeddingUpNat

/-- The inclusion `Ω^•_{X/S} ⟶ Ω^•_{X/S}(log Y)` of complexes indexed by `ℤ`. -/
abbrev _root_.Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPolesIntInclusion :
    Stacks.AlgebraicGeometry.SheafOfModules.deRhamComplexInt (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras f)
        (Stacks.AlgebraicGeometry.SheafOfModules.deRhamDifferential (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamAlgebras f)) ⟶
      Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPolesInt f I hI hlog :=
  HomologicalComplex.extendMap (Stacks.AlgebraicGeometry.Scheme.Hom.deRhamComplexLogPolesInclusion f I hI hlog)
    ComplexShape.embeddingUpNat

end AlgebraicGeometry.Scheme.Hom

/-! ### Agreement with the local construction on a chart -/

namespace Stacks.Divisors.IdealTrivialization

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {I : X.IdealSheafData} {U : X.Opens}
  (e : IdealTrivialization I U)

/-- The local equation is the function of the basis element of the ideal sheaf. -/
theorem equationAt_eq_idealFn {W : X.Opens} (hW : W ≤ U) :
    e.equationAt hW = AlgebraicGeometry.Scheme.Hom.idealFn (e.basisLE hW) :=
  rfl

/-- `t ω + dt ∧ η` vanishes on `Y`, for `t` the local equation. -/
theorem formRes_smul_add_exactWedge {p : ℕ} {W : X.Opens} (hW : W ≤ U)
    (ω : Γ(AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f ((p + 1 : ℕ) : ℤ), W))
    (η : Γ(AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (p : ℤ), W)) :
    AlgebraicGeometry.Scheme.Hom.formRes I.subschemeι ((p + 1 : ℕ) : ℤ) W
      (e.equationAt hW • ω + AlgebraicGeometry.Scheme.Hom.exactWedge f p W (e.equationAt hW) η) = 0 := by
  rw [AlgebraicGeometry.Scheme.Hom.formRes_add, e.equationAt_eq_idealFn hW, AlgebraicGeometry.Scheme.Hom.formRes_idealFn_smul, AlgebraicGeometry.Scheme.Hom.formRes_exactWedge_idealFn,
    add_zero]

/-- **The form `ω + dlog t ∧ η` with a logarithmic pole**, over an open `W` inside a chart `U`
of the ideal sheaf with local equation `t`: the section `t⁻¹(t ω + dt ∧ η)` of
`Ω^{p+1}_{X/S}(log Y)`. -/
def logPolesChartForm {p : ℕ} {W : X.Opens} (hW : W ≤ U)
    (ω : Γ(AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f ((p + 1 : ℕ) : ℤ), W))
    (η : Γ(AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (p : ℤ), W)) :
    (AlgebraicGeometry.Scheme.Hom.logPolesForms f I (p + 1)).val.obj (op W) :=
  e.logOfCoord hW _ (e.formRes_smul_add_exactWedge hW ω η)

/-- A form with logarithmic poles over an open inside the chart is `t⁻¹` times its value at the
basis element. -/
theorem logOfCoord_logEval_basisLE {p : ℕ} {W : X.Opens} (hW : W ≤ U)
    (φ : (AlgebraicGeometry.Scheme.Hom.logPolesForms f I p).val.obj (op W)) :
    e.logOfCoord hW (AlgebraicGeometry.Scheme.Hom.logEval f I φ (le_refl W) (e.basisLE hW))
      (AlgebraicGeometry.Scheme.Hom.formRestriction_logEval φ _ _) = φ := by
  refine AlgebraicGeometry.Scheme.Hom.logEval_ext fun W' h a => ?_
  rw [logEval_logOfCoord, e.logEval_eq_coord_smul φ h (h.trans hW) a,
    ← e.logEval_basisLE_res φ (le_refl W) hW h]

/-- **On a chart, `Ω^{p+1}_{X/S}(log Y)` is generated by `Ω^{p+1}_{X/S}` and
`dlog t ∧ Ω^p_{X/S}`**: every local section is, near every point, of the form `ω + dlog t ∧ η`. -/
theorem exists_map_eq_logPolesChartForm {p : ℕ} {W : X.Opens} (hW : W ≤ U)
    (φ : (AlgebraicGeometry.Scheme.Hom.logPolesForms f I (p + 1)).val.obj (op W)) (x : X) (hx : x ∈ W) :
    ∃ (V : X.Opens) (hV : V ≤ W), x ∈ V ∧
      ∃ (ω : Γ(AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f ((p + 1 : ℕ) : ℤ), V))
        (η : Γ(AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (p : ℤ), V)),
        (AlgebraicGeometry.Scheme.Hom.logPolesForms f I (p + 1)).val.map (homOfLE hV).op φ =
          e.logPolesChartForm (hV.trans hW) ω η := by
  obtain ⟨V, hV, hxV, ω, η, hωη⟩ := e.exists_local_eq_smul_add_exactWedge hW p
    (AlgebraicGeometry.Scheme.Hom.logEval f I φ (le_refl W) (e.basisLE hW)) (AlgebraicGeometry.Scheme.Hom.formRestriction_logEval φ _ _) x hx
  refine ⟨V, hV, hxV, ω, η, ?_⟩
  rw [← e.logOfCoord_logEval_basisLE (hV.trans hW)
    ((AlgebraicGeometry.Scheme.Hom.logPolesForms f I (p + 1)).val.map (homOfLE hV).op φ)]
  refine e.logOfCoord_congr (hV.trans hW) ?_ _ _
  rw [AlgebraicGeometry.Scheme.Hom.logEval_res, e.logEval_basisLE_res φ (le_refl W) hW hV]
  exact hωη

/-- **The forms with no pole** are the forms `ω + dlog t ∧ 0`. -/
theorem logPolesFormsInclusion_eq_logPolesChartForm {p : ℕ} {W : X.Opens} (hW : W ≤ U)
    (ω : Γ(AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f ((p + 1 : ℕ) : ℤ), W)) :
    (AlgebraicGeometry.Scheme.Hom.logPolesFormsInclusion f I (p + 1)).val.app (op W) ω = e.logPolesChartForm hW ω 0 := by
  refine AlgebraicGeometry.Scheme.Hom.logEval_ext fun W' h a => ?_
  rw [AlgebraicGeometry.Scheme.Hom.logEval_logPolesFormsInclusion]
  change _ = e.coordLE (h.trans hW) a • (AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f ((p + 1 : ℕ) : ℤ)).presheaf.map
    (homOfLE h).op (e.equationAt hW • ω + AlgebraicGeometry.Scheme.Hom.exactWedge f p W (e.equationAt hW) 0)
  rw [AlgebraicGeometry.Scheme.Hom.exactWedge_zero_right, add_zero, AlgebraicGeometry.Scheme.Hom.forms_map_smul, smul_smul, e.equationAt_res hW h,
    ← e.idealFn_eq_mul (h.trans hW) a]

/-- `ω + dlog t ∧ η = 0` exactly when `t ω + dt ∧ η = 0`. -/
theorem logPolesChartForm_eq_zero_iff {p : ℕ} {W : X.Opens} (hW : W ≤ U)
    (ω : Γ(AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f ((p + 1 : ℕ) : ℤ), W))
    (η : Γ(AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (p : ℤ), W)) :
    e.logPolesChartForm hW ω η = 0 ↔
      e.equationAt hW • ω + AlgebraicGeometry.Scheme.Hom.exactWedge f p W (e.equationAt hW) η = 0 := by
  refine ⟨fun h => ?_, fun h =>
    (e.logOfCoord_congr hW h _ (AlgebraicGeometry.Scheme.Hom.formRes_zero _ _ _)).trans (e.logOfCoord_zero hW _)⟩
  rw [← e.logEval_logOfCoord_basisLE hW _ (e.formRes_smul_add_exactWedge hW ω η)]
  change AlgebraicGeometry.Scheme.Hom.logEval f I (e.logPolesChartForm hW ω η) (le_refl W) (e.basisLE hW) = 0
  rw [h]
  exact AlgebraicGeometry.Scheme.Hom.logEval_zero _ _

variable (hI : Stacks.Divisors.IsEffectiveCartierDivisor I) (hlog : (AlgebraicGeometry.Scheme.Hom.HasLogPolesDeRhamComplex f I))

/-- On a chart, the differential is `d(ω + dlog t ∧ η) = dω - dlog t ∧ dη`. -/
theorem logD_logPolesChartForm {p : ℕ} {W : X.Opens} (hW : W ≤ U)
    (ω : Γ(AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f ((p + 1 : ℕ) : ℤ), W))
    (η : Γ(AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (p : ℤ), W)) :
    AlgebraicGeometry.Scheme.Hom.logD hI hlog (e.logPolesChartForm hW ω η) =
      e.logPolesChartForm hW (AlgebraicGeometry.Scheme.Hom.deRhamD f (p + 1) W ω) (-AlgebraicGeometry.Scheme.Hom.deRhamD f p W η) := by
  have hz : AlgebraicGeometry.Scheme.Hom.logEval f I (e.logPolesChartForm hW ω η) (le_refl W) (e.basisLE hW) =
      e.equationAt hW • ω + AlgebraicGeometry.Scheme.Hom.exactWedge f p W (e.equationAt hW) η :=
    e.logEval_logOfCoord_basisLE hW _ _
  have hd : e.IsChartDecomp hW
      (AlgebraicGeometry.Scheme.Hom.logEval f I (e.logPolesChartForm hW ω η) (le_refl W) (e.basisLE hW))
      ω (AlgebraicGeometry.Scheme.Hom.exactWedge f p W (e.equationAt hW) η) := by
    rw [hz]
    refine ⟨rfl, AlgebraicGeometry.Scheme.Hom.exactWedge_exactWedge_self p W _ η, ?_, ?_⟩
    · rw [AlgebraicGeometry.Scheme.Hom.deRhamD_exactWedge, AlgebraicGeometry.Scheme.Hom.exactWedge_neg_right, AlgebraicGeometry.Scheme.Hom.exactWedge_exactWedge_self, neg_zero]
    · rw [AlgebraicGeometry.Scheme.Hom.deRhamD_exactWedge, AlgebraicGeometry.Scheme.Hom.formRes_neg, e.equationAt_eq_idealFn hW,
        AlgebraicGeometry.Scheme.Hom.formRes_exactWedge_idealFn, neg_zero]
  have key := e.logD_map_eq_logOfCoord hI hlog (e.logPolesChartForm hW ω η) (le_refl W) hW hd
  have hmap : (AlgebraicGeometry.Scheme.Hom.logPolesForms f I (p + 1)).val.map (homOfLE (le_refl W)).op
      (e.logPolesChartForm hW ω η) = e.logPolesChartForm hW ω η := by
    rw [show homOfLE (le_refl W) = 𝟙 W from Subsingleton.elim _ _, op_id,
      PresheafOfModules.map_id]
    rfl
  rw [hmap] at key
  refine key.trans (e.logOfCoord_congr hW ?_ _ _)
  rw [AlgebraicGeometry.Scheme.Hom.deRhamD_exactWedge, AlgebraicGeometry.Scheme.Hom.exactWedge_neg_right]

/-- On a chart, the residue is `Res(ω + dlog t ∧ η) = η|_Y`. -/
theorem logRes_logPolesChartForm {p : ℕ} {W : X.Opens} (hW : W ≤ U)
    (ω : Γ(AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f ((p + 1 : ℕ) : ℤ), W))
    (η : Γ(AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms f (p : ℤ), W)) :
    AlgebraicGeometry.Scheme.Hom.logRes hI hlog (e.logPolesChartForm hW ω η) = AlgebraicGeometry.Scheme.Hom.formRes I.subschemeι (p : ℤ) W η := by
  have hd : e.IsResidueDecomp (e.logPolesChartForm hW ω η) (le_refl W) hW ω η :=
    e.logEval_logOfCoord_basisLE hW _ _
  have key := AlgebraicGeometry.Scheme.Hom.logRes_map_eq hI hlog e (e.logPolesChartForm hW ω η) (le_refl W) hW hd
  rwa [show homOfLE (le_refl W) = 𝟙 W from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id] at key

end Stacks.Divisors.IdealTrivialization

end
